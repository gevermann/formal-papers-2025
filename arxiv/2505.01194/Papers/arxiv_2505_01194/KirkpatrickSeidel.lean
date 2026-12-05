module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "A Combinatorial Proof of Universal Optimality for Computing a Planar Convex
   Hull", arXiv:2505.01194, https://arxiv.org/abs/2505.01194. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01194.KirkpatrickSeidelUpper

/-!
# Full Planar Kirkpatrick–McQueen–Seidel Algorithm (`arXiv:2505.01194`, Section 4)

Formalization of the full planar Kirkpatrick–McQueen–Seidel algorithm (`algo:mcqueen_kirk_seidel`,
`main.tex:420-464`), Observation `obs:quadrangle_tree` (`main.tex:494-496`), and Theorem
`thm:upper_bound` (`main.tex:559-566`), establishing correctness and the universal upper bound
$O(n + n \log_2 n - \log_2 |\mathcal{D}_P|)$ on every input array $I_P \in \mathbb{I}_P$.

## Main definitions

* `Papers.arxiv_2505_01194.buildWitnessList`: pure assembly of a `WitnessList n` from witness
  entries.
* `Papers.arxiv_2505_01194.kmsFullTree`, `Papers.arxiv_2505_01194.kmsAlgorithm`: full planar
  Kirkpatrick–McQueen–Seidel query decision tree and `ComparisonAlgorithm`.

## Main results

* `Papers.arxiv_2505_01194.kmsAlgorithm_isCorrect`: correctness of `kmsAlgorithm` on all
  general-position planar point sets.
* `Papers.arxiv_2505_01194.kms_quadrangleTree_independent_of_order` (Observation
  `obs:quadrangle_tree`): balanced upper and lower quadrangle trees depend solely on `P`.
* `Papers.arxiv_2505_01194.kms_upper_bound_rooted`,
  `Papers.arxiv_2505_01194.kms_universal_upper_bound` (Theorem `thm:upper_bound`): explicit
  upper bound on the running time of `kmsAlgorithm` on every input permutation.
-/

public section

namespace Papers.arxiv_2505_01194

open Cslib

/-! ### Full Planar Kirkpatrick–McQueen–Seidel Algorithm and Correctness -/

/-- Pure assembly of a `WitnessList n` from a list of `(u, a, b, c)` triangle-witness entries. -/
def buildWitnessList {n : ℕ} (entries : List (Fin n × Fin n × Fin n × Fin n)) : WitnessList n :=
  fun i ↦
    match entries.find? (fun e ↦ e.1 == i) with
    | some (_, a, b, c) => ((a.val : ℤ), (b.val : ℤ), (c.val : ℤ))
    | none => (-1, -1, -1)

/-- Full planar Kirkpatrick–McQueen–Seidel query decision tree for `n` input points: finds the
lexicographic extrema `i_ℓ, i_r`, splits into upper and reflected lower subproblems, runs
`kmsUpperTree` on both, and combines their hull chains and triangle witnesses. -/
noncomputable def kmsFullTree (n : ℕ) : QueryDecisionTree n :=
  match List.finRange n with
  | [] => .leaf ([], fun _ ↦ (-1, -1, -1))
  | [x₀] => .leaf ([x₀], fun _ ↦ (-1, -1, -1))
  | x₀ :: x₁ :: rest => by
      classical
      let allIdx := x₀ :: x₁ :: rest
      exact dtBind (dtLexMin x₀ (x₁ :: rest)) fun i_ℓ ↦
        dtBind (dtLexMax x₀ (x₁ :: rest)) fun i_r ↦
        dtBind (dtFilter (fun u I ↦ decide (0 ≤ orient (I i_ℓ) (I i_r) (I u))) allIdx) fun uL ↦
        dtBind (dtFilter (fun u I ↦ decide (0 ≤ orient (I i_r) (I i_ℓ) (I u))) allIdx) fun lL ↦
        dtBind (kmsUpperTree i_ℓ i_r uL) fun (hU, wU) ↦
        dtBind (dtComap (fun q I ↦ q (fun i ↦ -I i)) (kmsUpperTree i_r i_ℓ lL)) fun (hL, wL) ↦
        .leaf (hU ++ hL.tail.dropLast, buildWitnessList (wU ++ wL))

/-- The Kirkpatrick–McQueen–Seidel comparison-based algorithm (`algo:mcqueen_kirk_seidel`,
`main.tex:420-464`), charging `n` steps to read the input plus one unit per binary query. -/
noncomputable def kmsAlgorithm : ComparisonAlgorithm where
  tree := kmsFullTree
  runtime := fun n I ↦ n + queryPathLength (kmsFullTree n) I
  input_le_runtime := fun _ _ ↦ Nat.le_add_right _ _
  pathLength_le_runtime := fun _ _ ↦ Nat.le_add_left _ _

private lemma eq_of_perm_of_pairwise {α : Type*} {r : α → α → Prop}
    (hanti : ∀ a b, r a b → r b a → a = b) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise r → l₂.Pairwise r → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hperm, _, _ => absurd hperm.length_eq (by simp)
  | _ :: _, [], hperm, _, _ => absurd hperm.length_eq (by simp)
  | a :: s, b :: t, hperm, hp1, hp2 => by
    rcases List.pairwise_cons.mp hp1 with ⟨ha_s, hs⟩
    rcases List.pairwise_cons.mp hp2 with ⟨hb_t, ht⟩
    have hab : a = b := by
      by_contra hne
      have ha_t : a ∈ t := by
        have ha_bt : a ∈ b :: t := hperm.subset (List.mem_cons_self ..)
        exact (List.mem_cons.mp ha_bt).resolve_left hne
      have hb_s : b ∈ s := by
        have hb_as : b ∈ a :: s := hperm.symm.subset (List.mem_cons_self ..)
        exact (List.mem_cons.mp hb_as).resolve_left (Ne.symm hne)
      exact hne (hanti a b (ha_s b hb_s) (hb_t a ha_t))
    subst hab
    have hperm' : s.Perm t := (List.perm_cons a).mp hperm
    exact congrArg (a :: ·) (eq_of_perm_of_pairwise hanti hperm' hs ht)

private lemma orient_neg_upper_hull_pair {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) {a b : Point2D}
    (haH : a ∈ hullVertices (upperHalfSet P hP)) (hbH : b ∈ hullVertices (upperHalfSet P hP))
    (ha_ne_o : a ≠ leftmost P hP) (hab : lexLt a b) :
    orient (leftmost P hP) a b < 0 := by
  let o := leftmost P hP
  let r := rightmost P hP
  have haU : a ∈ upperHalfSet P hP := hullVertices_subset _ haH
  have hbU : b ∈ upperHalfSet P hP := hullVertices_subset _ hbH
  have haP : a ∈ P := (mem_upperHalfSet_iff hP).mp haU |>.1
  have hbP : b ∈ P := (mem_upperHalfSet_iff hP).mp hbU |>.1
  have ho_lt_a : lexLt o a := lexLt_iff_lexLe_and_ne.mpr ⟨leftmost_le hP haP, ha_ne_o.symm⟩
  have ho_lt_b : lexLt o b := lexLt_trans ho_lt_a hab
  have hb_ne_o : b ≠ o := (lexLt_iff_lexLe_and_ne.mp ho_lt_b).2.symm
  have hab_ne : a ≠ b := (lexLt_iff_lexLe_and_ne.mp hab).2
  have hor_ne : orient o a b ≠ 0 :=
    hgen.orient_ne_zero (leftmost_mem hP) haP hbP ha_ne_o.symm hb_ne_o.symm hab_ne
  rcases lt_or_gt_of_ne hor_ne with hneg | hpos
  · exact hneg
  · exfalso
    have ha_ne_r : a ≠ r := by
      intro h
      rw [h] at hab
      exact lexLe_iff_not_lexLt.mp (le_rightmost hP hbP) hab
    have ho_ne_r : o ≠ r := by
      intro h
      have h1 : lexLe a o := by rw [h]; exact le_rightmost hP haP
      exact ha_ne_o (lexLe_antisymm h1 (leftmost_le hP haP))
    have hor_a_pos : 0 < orient o r a := lt_of_le_of_ne ((mem_upperHalfSet_iff hP).mp haU).2
      (Ne.symm (hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP) haP
        ho_ne_r ha_ne_o.symm ha_ne_r.symm))
    by_cases hbr : b = r
    · subst hbr
      rw [orient_swap_bc] at hpos
      linarith
    · have hb_lt_r : lexLt b r := lexLt_iff_lexLe_and_ne.mpr ⟨le_rightmost hP hbP, hbr⟩
      have hor_b_pos : 0 < orient o r b := lt_of_le_of_ne ((mem_upperHalfSet_iff hP).mp hbU).2
        (Ne.symm (hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP) hbP
          ho_ne_r hb_ne_o.symm (Ne.symm hbr)))
      have hox_le_ax : o 0 ≤ a 0 := by rcases ho_lt_a with h | ⟨h, _⟩ <;> linarith
      have hax_le_bx : a 0 ≤ b 0 := by rcases hab with h | ⟨h, _⟩ <;> linarith
      have hbx_le_rx : b 0 ≤ r 0 := by rcases hb_lt_r with h | ⟨h, _⟩ <;> linarith
      have hox_lt_bx : o 0 < b 0 := by
        rcases eq_or_lt_of_le (hox_le_ax.trans hax_le_bx) with heq | hlt
        · have hax0 : a 0 = o 0 := le_antisymm (by linarith) hox_le_ax
          have h0 : orient o a b = 0 := by simp [orient_eq_det, hax0, ← heq]
          exact absurd h0 hor_ne
        · exact hlt
      have hax_lt_rx : a 0 < r 0 := by
        rcases eq_or_lt_of_le (hax_le_bx.trans hbx_le_rx) with heq | hlt
        · have hbx0 : b 0 = a 0 := le_antisymm (by linarith) hax_le_bx
          have h0 : orient a b r = 0 := by simp [orient_eq_det, hbx0, ← heq]
          exact absurd h0 (hgen.orient_ne_zero haP hbP (rightmost_mem hP) hab_ne ha_ne_r hbr)
        · exact hlt
      have hid : (b 0 - o 0) * orient r b a =
          (r 0 - b 0) * orient o a b + (b 0 - a 0) * orient o r b := by
        simp only [orient_eq_det]; ring
      have hsum_pos : 0 < (r 0 - b 0) * orient o a b + (b 0 - a 0) * orient o r b := by
        by_cases h1 : b 0 = r 0
        · have h2 : 0 < b 0 - a 0 := by linarith
          nlinarith [mul_pos h2 hor_b_pos]
        · have h2 : 0 < r 0 - b 0 := sub_pos.mpr (lt_of_le_of_ne hbx_le_rx h1)
          have h3 : 0 ≤ (b 0 - a 0) * orient o r b :=
            mul_nonneg (sub_nonneg.mpr hax_le_bx) hor_b_pos.le
          nlinarith [mul_pos h2 hpos]
      have hor_rba : 0 < orient r b a := by
        have hpos' : 0 < (b 0 - o 0) * orient r b a := by linarith
        exact pos_of_mul_pos_right hpos' (sub_pos.mpr hox_lt_bx).le
      have hor_boa : 0 < orient b o a := by rwa [orient_cyclic]
      have hint : a ∈ interior (convexHull ℝ ({o, r, b} : Set Point2D)) :=
        mem_interior_triangle_iff_orient.mpr (Or.inl ⟨hor_rba, hor_boa, hor_a_pos⟩)
      have hsub_tri : ({o, r, b} : Set Point2D) ⊆ (upperHalfSet P hP : Set Point2D) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact (isRootedUpperSet_upperHalfSet hP hgen).left_mem
        · exact (isRootedUpperSet_upperHalfSet hP hgen).right_mem
        · exact hbU
      have ha_int : a ∈ interior (convexHullRegion (upperHalfSet P hP)) :=
        interior_mono (convexHull_mono hsub_tri) hint
      exact (mem_hullVertices_iff.mp haH).2.2 ha_int

private lemma orient_neg_lower_hull_pair {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) {a b : Point2D}
    (haH : -a ∈ hullVertices (lowerHalfSetNeg P hP))
    (hbH : -b ∈ hullVertices (lowerHalfSetNeg P hP))
    (ha_ne_o : a ≠ leftmost P hP) (ha_ne_r : a ≠ rightmost P hP)
    (hb_ne_o : b ≠ leftmost P hP) (hb_ne_r : b ≠ rightmost P hP)
    (hba : lexLt b a) :
    orient (leftmost P hP) a b < 0 := by
  let o := leftmost P hP
  let r := rightmost P hP
  have haL : -a ∈ lowerHalfSetNeg P hP := hullVertices_subset _ haH
  have hbL : -b ∈ lowerHalfSetNeg P hP := hullVertices_subset _ hbH
  rcases (mem_lowerHalfSetNeg_iff hP).mp haL with ⟨a', ha'P, ha'or, ha'eq⟩
  have ha'_eq : a' = a := neg_inj.mp ha'eq
  rw [ha'_eq] at ha'P ha'or
  rcases (mem_lowerHalfSetNeg_iff hP).mp hbL with ⟨b', hb'P, hb'or, hb'eq⟩
  have hb'_eq : b' = b := neg_inj.mp hb'eq
  rw [hb'_eq] at hb'P hb'or
  have ho_lt_b : lexLt o b := lexLt_iff_lexLe_and_ne.mpr ⟨leftmost_le hP hb'P, hb_ne_o.symm⟩
  have ho_lt_a : lexLt o a := lexLt_trans ho_lt_b hba
  have ha_lt_r : lexLt a r := lexLt_iff_lexLe_and_ne.mpr ⟨le_rightmost hP ha'P, ha_ne_r⟩
  have hab_ne : a ≠ b := (lexLt_iff_lexLe_and_ne.mp hba).2.symm
  have hor_ne : orient o a b ≠ 0 :=
    hgen.orient_ne_zero (leftmost_mem hP) ha'P hb'P ha_ne_o.symm hb_ne_o.symm hab_ne
  rcases lt_or_gt_of_ne hor_ne with hneg | hpos
  · exact hneg
  · exfalso
    have ho_ne_r : o ≠ r := (lexLt_iff_lexLe_and_ne.mp (lexLt_trans ho_lt_a ha_lt_r)).2
    have hor_a_pos : 0 < orient o a r := by
      have h1 : 0 ≤ orient o a r := by
        rw [orient_swap_bc, orient_swap_ab]; linarith
      exact lt_of_le_of_ne h1 (Ne.symm (hgen.orient_ne_zero (leftmost_mem hP) ha'P
        (rightmost_mem hP) ha_ne_o.symm ho_ne_r ha_ne_r))
    have hor_rob : 0 < orient r o b :=
      lt_of_le_of_ne hb'or (Ne.symm (hgen.orient_ne_zero (rightmost_mem hP) (leftmost_mem hP) hb'P
        ho_ne_r.symm hb_ne_r.symm hb_ne_o.symm))
    have hox_le_bx : o 0 ≤ b 0 := by rcases ho_lt_b with h | ⟨h, _⟩ <;> linarith
    have hbx_le_ax : b 0 ≤ a 0 := by rcases hba with h | ⟨h, _⟩ <;> linarith
    have hax_le_rx : a 0 ≤ r 0 := by rcases ha_lt_r with h | ⟨h, _⟩ <;> linarith
    have hox_lt_ax : o 0 < a 0 := by
      rcases eq_or_lt_of_le (hox_le_bx.trans hbx_le_ax) with heq | hlt
      · have hbx0 : b 0 = o 0 := le_antisymm (by linarith) hox_le_bx
        have h0 : orient o a b = 0 := by simp [orient_eq_det, hbx0, ← heq]
        exact absurd h0 hor_ne
      · exact hlt
    have hbx_lt_rx : b 0 < r 0 := by
      rcases eq_or_lt_of_le (hbx_le_ax.trans hax_le_rx) with heq | hlt
      · have hax0 : a 0 = b 0 := le_antisymm (by linarith) hbx_le_ax
        have h0 : orient b a r = 0 := by simp [orient_eq_det, hax0, ← heq]
        exact absurd h0 (hgen.orient_ne_zero hb'P ha'P (rightmost_mem hP) hab_ne.symm hb_ne_r
          ha_ne_r)
      · exact hlt
    have hid : (a 0 - o 0) * orient a r b =
        (r 0 - a 0) * orient o a b + (a 0 - b 0) * orient o a r := by
      simp only [orient_eq_det]; ring
    have hsum_pos : 0 < (r 0 - a 0) * orient o a b + (a 0 - b 0) * orient o a r := by
      by_cases h1 : a 0 = r 0
      · have h2 : 0 < a 0 - b 0 := by linarith
        nlinarith [mul_pos h2 hor_a_pos]
      · have h2 : 0 < r 0 - a 0 := sub_pos.mpr (lt_of_le_of_ne hax_le_rx h1)
        have h3 : 0 ≤ (a 0 - b 0) * orient o a r :=
          mul_nonneg (sub_nonneg.mpr hbx_le_ax) hor_a_pos.le
        nlinarith [mul_pos h2 hpos]
    have hor_arb : 0 < orient a r b :=
      pos_of_mul_pos_right (by linarith) (sub_pos.mpr hox_lt_ax).le
    have hint : b ∈ interior (convexHull ℝ ({o, a, r} : Set Point2D)) :=
      mem_interior_triangle_iff_orient.mpr (Or.inl ⟨hor_arb, hor_rob, hpos⟩)
    have hsub_tri : ({o, a, r} : Set Point2D) ⊆ (P : Set Point2D) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact leftmost_mem hP
      · exact ha'P
      · exact rightmost_mem hP
    have hb_int : b ∈ interior (convexHullRegion P) :=
      interior_mono (convexHull_mono hsub_tri) hint
    have hb_hullP : b ∈ hullVertices P := by
      rw [hullVertices_lowerHalfSetNeg hP hgen, Finset.mem_inter, Finset.mem_image] at hbH
      rcases hbH.1 with ⟨q, hqH, hqb⟩
      exact (neg_inj.mp hqb) ▸ hqH
    exact (mem_hullVertices_iff.mp hb_hullP).2.2 hb_int

private lemma canonicalHullOrder_eq_upper_append_lower {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) (h2 : 2 ≤ P.card)
    {uChain lChain : List Point2D}
    (hu_nd : uChain.Nodup) (hu_pw : uChain.Pairwise lexLt)
    (hu_head : uChain.head? = some (leftmost P hP))
    (hu_mem : ∀ p, p ∈ uChain ↔ p ∈ hullVertices (upperHalfSet P hP))
    (hl_nd : lChain.Nodup) (hl_pw : (lChain.map (fun p ↦ -p)).Pairwise lexLt)
    (hl_head : lChain.head? = some (rightmost P hP))
    (hl_last : lChain.getLast? = some (leftmost P hP))
    (hl_mem : ∀ p, -p ∈ lChain.map (fun q ↦ -q) ↔ -p ∈ hullVertices (lowerHalfSetNeg P hP)) :
    uChain ++ lChain.tail.dropLast = canonicalHullOrder P := by
  classical
  let o := leftmost P hP
  let r := rightmost P hP
  have ho_ne_r : o ≠ r := by
    intro heq
    have hsing : P = {o} := by
      ext p
      simp only [Finset.mem_singleton]
      exact ⟨fun hp ↦ lexLe_antisymm (heq ▸ le_rightmost hP hp) (leftmost_le hP hp),
        fun h ↦ h ▸ leftmost_mem hP⟩
    rw [hsing, Finset.card_singleton] at h2
    omega
  have hu_cons : ∃ uTail, uChain = o :: uTail := by
    cases hu : uChain with
    | nil => rw [hu] at hu_head; simp at hu_head
    | cons x xs =>
      rw [hu] at hu_head
      simp only [List.head?_cons, Option.some.injEq] at hu_head
      exact ⟨xs, by rw [hu_head]⟩
  rcases hu_cons with ⟨uTail, hu_eq⟩
  have hl_cons : ∃ lMid, lChain = r :: (lMid ++ [o]) := by
    cases hl : lChain with
    | nil => rw [hl] at hl_head; simp at hl_head
    | cons x xs =>
      rw [hl] at hl_head hl_last
      simp only [List.head?_cons, Option.some.injEq] at hl_head
      subst hl_head
      cases hxs : xs with
      | nil =>
        rw [hxs] at hl_last
        simp only [List.getLast?_singleton, Option.some.injEq] at hl_last
        exact absurd hl_last.symm ho_ne_r
      | cons y ys =>
        have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
        have hlast_eq : (y :: ys).getLast hne = o := by
          rw [hxs] at hl_last
          rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne] at hl_last
          exact Option.some.inj hl_last
        refine ⟨(y :: ys).dropLast, ?_⟩
        rw [← hlast_eq, List.dropLast_append_getLast hne]
  rcases hl_cons with ⟨lMid, hl_eq⟩
  have hmid_eq : lChain.tail.dropLast = lMid := by
    rw [hl_eq, List.tail_cons, List.dropLast_concat]
  rw [hu_eq, hmid_eq, List.cons_append]
  have hcanon_cons : ∃ cTail, canonicalHullOrder P = o :: cTail := by
    have hh := canonicalHullOrder_head hP
    cases hc : canonicalHullOrder P with
    | nil => rw [hc] at hh; simp at hh
    | cons x xs =>
      rw [hc] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact ⟨xs, by rw [hh]⟩
  rcases hcanon_cons with ⟨cTail, hc_eq⟩
  rw [hc_eq]
  congr 1
  -- Show uTail ++ lMid is a permutation of cTail and both are sorted by cwOrderLe o.
  have huTail_nd : uTail.Nodup := (List.nodup_cons.mp (hu_eq ▸ hu_nd)).2
  have ho_not_uTail : o ∉ uTail := (List.nodup_cons.mp (hu_eq ▸ hu_nd)).1
  have hl_nd' : (r :: (lMid ++ [o])).Nodup := hl_eq ▸ hl_nd
  have hr_not_mid : r ∉ lMid := fun h ↦
    (List.nodup_cons.mp hl_nd').1 (List.mem_append_left _ h)
  have hlMid_nd : lMid.Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp hl_nd').2).1
  have ho_not_mid : o ∉ lMid := fun h ↦
    (List.nodup_append.mp (List.nodup_cons.mp hl_nd').2).2.2 o h o (List.mem_singleton_self o) rfl
  have hl_mem_iff : ∀ p, p ∈ lChain ↔ -p ∈ hullVertices (lowerHalfSetNeg P hP) := fun p ↦ by
    rw [← hl_mem p, List.mem_map]
    exact ⟨fun hp ↦ ⟨p, hp, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ (neg_inj.mp hqp) ▸ hq⟩
  have hmid_neg_or : ∀ p ∈ lMid, orient o r p < 0 := fun p hp ↦ by
    have hpL : -p ∈ hullVertices (lowerHalfSetNeg P hP) :=
      (hl_mem_iff p).mp (hl_eq ▸ List.mem_cons_of_mem r (List.mem_append_left _ hp))
    rcases (mem_lowerHalfSetNeg_iff hP).mp (hullVertices_subset _ hpL) with ⟨q, hqP, hqor, hqp⟩
    have hqe : q = p := neg_inj.mp hqp
    rw [hqe] at hqP hqor
    have hp_ne_o : p ≠ o := fun h ↦ ho_not_mid (h ▸ hp)
    have hp_ne_r : p ≠ r := fun h ↦ hr_not_mid (h ▸ hp)
    rw [orient_swap_ab] at hqor
    exact lt_of_le_of_ne (by linarith) (hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP)
      hqP ho_ne_r hp_ne_o.symm hp_ne_r.symm)
  have hu_ge_or : ∀ p ∈ uTail, 0 ≤ orient o r p := fun p hp ↦ by
    have hpU : p ∈ upperHalfSet P hP :=
      hullVertices_subset _ ((hu_mem p).mp (hu_eq ▸ List.mem_cons_of_mem o hp))
    exact ((mem_upperHalfSet_iff hP).mp hpU).2
  have hdisj : ∀ a ∈ uTail, ∀ b ∈ lMid, a ≠ b := fun a ha b hb hab ↦ by
    have h1 := hu_ge_or a ha
    have h2 := hmid_neg_or b hb
    rw [hab] at h1
    linarith
  have hcomb_nd : (uTail ++ lMid).Nodup := List.nodup_append.mpr ⟨huTail_nd, hlMid_nd, hdisj⟩
  have hmem_comb : ∀ p, p ∈ uTail ++ lMid ↔ p ∈ (hullVertices P).erase o := by
    intro p
    rw [List.mem_append, Finset.mem_erase]
    constructor
    · rintro (hp1 | hp2)
      · have hpU : p ∈ hullVertices (upperHalfSet P hP) :=
          (hu_mem p).mp (hu_eq ▸ List.mem_cons_of_mem o hp1)
        rw [hullVertices_upperHalfSet hP hgen, Finset.mem_inter] at hpU
        exact ⟨fun h ↦ ho_not_uTail (h ▸ hp1), hpU.1⟩
      · have hpL : -p ∈ hullVertices (lowerHalfSetNeg P hP) :=
          (hl_mem_iff p).mp (hl_eq ▸ List.mem_cons_of_mem r (List.mem_append_left _ hp2))
        rw [hullVertices_lowerHalfSetNeg hP hgen, Finset.mem_inter, Finset.mem_image] at hpL
        rcases hpL.1 with ⟨q, hqH, hqp⟩
        exact ⟨fun h ↦ ho_not_mid (h ▸ hp2), (neg_inj.mp hqp) ▸ hqH⟩
    · rintro ⟨hp_ne_o, hpH⟩
      have hpP : p ∈ P := hullVertices_subset P hpH
      by_cases hor : 0 ≤ orient o r p
      · left
        have hpU : p ∈ hullVertices (upperHalfSet P hP) := by
          rw [hullVertices_upperHalfSet hP hgen, Finset.mem_inter]
          exact ⟨hpH, (mem_upperHalfSet_iff hP).mpr ⟨hpP, hor⟩⟩
        have hpm := (hu_mem p).mpr hpU
        rw [hu_eq, List.mem_cons] at hpm
        exact hpm.resolve_left hp_ne_o
      · right
        have hor' : 0 ≤ orient r o p := by rw [orient_swap_ab]; linarith
        have hp_ne_r : p ≠ r := fun h ↦ hor (by simp [h])
        have hpL : -p ∈ hullVertices (lowerHalfSetNeg P hP) := by
          rw [hullVertices_lowerHalfSetNeg hP hgen, Finset.mem_inter]
          exact ⟨Finset.mem_image_of_mem _ hpH,
            (mem_lowerHalfSetNeg_iff hP).mpr ⟨p, hpP, hor', rfl⟩⟩
        have hpm := (hl_mem_iff p).mpr hpL
        rw [hl_eq, List.mem_cons, List.mem_append, List.mem_singleton] at hpm
        rcases hpm with rfl | (hmid | rfl)
        · exact absurd rfl hp_ne_r
        · exact hmid
        · exact absurd rfl hp_ne_o
  have hcTail_nd : cTail.Nodup := (List.nodup_cons.mp (hc_eq ▸ canonicalHullOrder_nodup P)).2
  have ho_not_cTail : o ∉ cTail := (List.nodup_cons.mp (hc_eq ▸ canonicalHullOrder_nodup P)).1
  have hmem_cTail : ∀ p, p ∈ cTail ↔ p ∈ (hullVertices P).erase o := fun p ↦ by
    rw [Finset.mem_erase, ← mem_canonicalHullOrder_iff, hc_eq, List.mem_cons]
    exact ⟨fun hp ↦ ⟨fun h ↦ ho_not_cTail (h ▸ hp), Or.inr hp⟩,
      fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩
  have hperm : (uTail ++ lMid).Perm cTail :=
    (List.perm_ext_iff_of_nodup hcomb_nd hcTail_nd).mpr fun p ↦ by rw [hmem_comb, hmem_cTail]
  have hpw_cTail : cTail.Pairwise (cwOrderLe o) := by
    have hpw := canonicalHullOrder_tail_pairwise hP
    rwa [hc_eq, List.tail_cons] at hpw
  have hpw_comb : (uTail ++ lMid).Pairwise (cwOrderLe o) := by
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · have hpw_u : uTail.Pairwise lexLt := (List.pairwise_cons.mp (hu_eq ▸ hu_pw)).2
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab ↦ ?_) hpw_u
      have haH : a ∈ hullVertices (upperHalfSet P hP) :=
        (hu_mem a).mp (hu_eq ▸ List.mem_cons_of_mem o ha)
      have hbH : b ∈ hullVertices (upperHalfSet P hP) :=
        (hu_mem b).mp (hu_eq ▸ List.mem_cons_of_mem o hb)
      have ha_ne_o : a ≠ o := fun h ↦ ho_not_uTail (h ▸ ha)
      have hb_ne_o : b ≠ o := fun h ↦ ho_not_uTail (h ▸ hb)
      have ho_lt_a : lexLt o a := lexLt_iff_lexLe_and_ne.mpr
        ⟨leftmost_le hP (upperHalfSet_subset hP (hullVertices_subset _ haH)), ha_ne_o.symm⟩
      have ho_lt_b : lexLt o b := lexLt_iff_lexLe_and_ne.mpr
        ⟨leftmost_le hP (upperHalfSet_subset hP (hullVertices_subset _ hbH)), hb_ne_o.symm⟩
      exact cwOrderLe_of_lt ((cwSlopeKey_lt_iff_orient_neg ho_lt_a ho_lt_b).mpr
        (orient_neg_upper_hull_pair hP hgen haH hbH ha_ne_o hab))
    · have hpw_l : (lMid.map (fun p ↦ -p)).Pairwise lexLt := by
        rw [hl_eq, List.map_cons, List.map_append] at hl_pw
        exact (List.pairwise_append.mp (List.pairwise_cons.mp hl_pw).2).1
      rw [List.pairwise_map] at hpw_l
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab ↦ ?_) hpw_l
      have hba : lexLt b a := lexLt_neg_iff.mp hab
      have haH : -a ∈ hullVertices (lowerHalfSetNeg P hP) :=
        (hl_mem_iff a).mp (hl_eq ▸ List.mem_cons_of_mem r (List.mem_append_left _ ha))
      have hbH : -b ∈ hullVertices (lowerHalfSetNeg P hP) :=
        (hl_mem_iff b).mp (hl_eq ▸ List.mem_cons_of_mem r (List.mem_append_left _ hb))
      have ha_ne_o : a ≠ o := fun h ↦ ho_not_mid (h ▸ ha)
      have hb_ne_o : b ≠ o := fun h ↦ ho_not_mid (h ▸ hb)
      have ha_ne_r : a ≠ r := fun h ↦ hr_not_mid (h ▸ ha)
      have hb_ne_r : b ≠ r := fun h ↦ hr_not_mid (h ▸ hb)
      have haP : a ∈ P := by
        rcases (mem_lowerHalfSetNeg_iff hP).mp (hullVertices_subset _ haH) with ⟨q, hqP, _, hqa⟩
        exact (neg_inj.mp hqa) ▸ hqP
      have hbP : b ∈ P := by
        rcases (mem_lowerHalfSetNeg_iff hP).mp (hullVertices_subset _ hbH) with ⟨q, hqP, _, hqb⟩
        exact (neg_inj.mp hqb) ▸ hqP
      have ho_lt_a : lexLt o a := lexLt_iff_lexLe_and_ne.mpr ⟨leftmost_le hP haP, ha_ne_o.symm⟩
      have ho_lt_b : lexLt o b := lexLt_iff_lexLe_and_ne.mpr ⟨leftmost_le hP hbP, hb_ne_o.symm⟩
      exact cwOrderLe_of_lt ((cwSlopeKey_lt_iff_orient_neg ho_lt_a ho_lt_b).mpr
        (orient_neg_lower_hull_pair hP hgen haH hbH ha_ne_o ha_ne_r hb_ne_o hb_ne_r hba))
    · intro a ha b hb
      have haH : a ∈ hullVertices (upperHalfSet P hP) :=
        (hu_mem a).mp (hu_eq ▸ List.mem_cons_of_mem o ha)
      have hbH : -b ∈ hullVertices (lowerHalfSetNeg P hP) :=
        (hl_mem_iff b).mp (hl_eq ▸ List.mem_cons_of_mem r (List.mem_append_left _ hb))
      have haP : a ∈ P := upperHalfSet_subset hP (hullVertices_subset _ haH)
      have hbP : b ∈ P := by
        rcases (mem_lowerHalfSetNeg_iff hP).mp (hullVertices_subset _ hbH) with ⟨q, hqP, _, hqb⟩
        exact (neg_inj.mp hqb) ▸ hqP
      have ho_lt_a : lexLt o a := lexLt_iff_lexLe_and_ne.mpr
        ⟨leftmost_le hP haP, fun h ↦ ho_not_uTail (h.symm ▸ ha)⟩
      have ho_lt_b : lexLt o b := lexLt_iff_lexLe_and_ne.mpr
        ⟨leftmost_le hP hbP, fun h ↦ ho_not_mid (h.symm ▸ hb)⟩
      have ho_lt_r : lexLt o r := lexLt_iff_lexLe_and_ne.mpr ⟨leftmost_le hP (rightmost_mem hP),
        ho_ne_r⟩
      have hor_b : orient o r b < 0 := hmid_neg_or b hb
      have hk_rb : cwSlopeKey o b < cwSlopeKey o r :=
        (cwSlopeKey_lt_iff_orient_neg ho_lt_r ho_lt_b).mpr hor_b
      by_cases har : a = r
      · subst har; exact cwOrderLe_of_lt hk_rb
      · have hor_a_pos : 0 < orient o r a := lt_of_le_of_ne (hu_ge_or a ha)
          (Ne.symm (hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP) haP ho_ne_r
            (fun h ↦ ho_not_uTail (h.symm ▸ ha)) (Ne.symm har)))
        have hk_ar : cwSlopeKey o r < cwSlopeKey o a :=
          (cwSlopeKey_lt_iff_orient_neg ho_lt_a ho_lt_r).mpr (by rw [orient_swap_bc]; linarith)
        exact cwOrderLe_of_lt (hk_rb.trans hk_ar)
  exact eq_of_perm_of_pairwise (fun _ _ ↦ cwOrderLe_antisymm) hperm hpw_comb hpw_cTail

private lemma isTriangleWitness_of_neg_lower {P : Finset Point2D} (hP : P.Nonempty)
    {p a b c : Point2D}
    (hw : IsTriangleWitness (lowerHalfSetNeg P hP) (-p) (-a) (-b) (-c)) :
    IsTriangleWitness P p a b c := by
  rcases isTriangleWitness_iff.mp hw with ⟨ha, hb, hc, hint⟩
  rcases (mem_lowerHalfSetNeg_iff hP).mp ha with ⟨a', ha'P, _, ha'eq⟩
  rcases (mem_lowerHalfSetNeg_iff hP).mp hb with ⟨b', hb'P, _, hb'eq⟩
  rcases (mem_lowerHalfSetNeg_iff hP).mp hc with ⟨c', hc'P, _, hc'eq⟩
  refine isTriangleWitness_iff.mpr
    ⟨(neg_inj.mp ha'eq) ▸ ha'P, (neg_inj.mp hb'eq) ▸ hb'P, (neg_inj.mp hc'eq) ▸ hc'P, ?_⟩
  rw [mem_interior_triangle_iff_orient] at hint ⊢
  simpa [orient_neg_points] using hint

private lemma notMem_hullVertices_of_witness {P : Finset Point2D} {p a b c : Point2D}
    (hw : IsTriangleWitness P p a b c) : p ∉ hullVertices P := by
  intro hpH
  rcases isTriangleWitness_iff.mp hw with ⟨ha, hb, hc, hint⟩
  have hsub : ({a, b, c} : Set Point2D) ⊆ (P : Set Point2D) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  exact (mem_hullVertices_iff.mp hpH).2.2 (interior_mono (convexHull_mono hsub) hint)

/-- **Correctness of Kirkpatrick–McQueen–Seidel (`algo:mcqueen_kirk_seidel`)**: `kmsAlgorithm`
is a correct comparison-based algorithm on all general-position planar point sets. -/
theorem kmsAlgorithm_isCorrect : IsCorrectAlgorithm kmsAlgorithm := by
  rw [isCorrectAlgorithm_iff]
  intro n P hgen I_eq
  let I : PointArray n := fun i ↦ (I_eq i).1
  have hcard : n = P.card := by
    have h1 := Fintype.card_congr I_eq
    simpa [Fintype.card_fin] using h1
  have hinj_I : Function.Injective I := fun i j hij ↦ I_eq.injective (Subtype.ext hij)
  have hmem_I : ∀ i : Fin n, I i ∈ P := fun i ↦ (I_eq i).2
  have hsurj_I : ∀ p ∈ P, ∃ i : Fin n, I i = p := fun p hp ↦
    ⟨I_eq.symm ⟨p, hp⟩, by simp [I]⟩
  dsimp only [kmsAlgorithm]
  rw [evalQuery_eq_eval]
  change IsHullList P I ((kmsFullTree n).eval (fun q ↦ q I)).1 ∧
    IsWitnessList P I ((kmsFullTree n).eval (fun q ↦ q I)).2
  cases hfr : List.finRange n with
  | nil =>
    have hn0 : n = 0 := by
      have := congrArg List.length hfr; simpa using this
    have hP0 : P = ∅ := Finset.card_eq_zero.mp (hcard.symm.trans hn0)
    subst hP0
    have ht : kmsFullTree n = .leaf ([], fun _ ↦ (-1, -1, -1)) := by
      unfold kmsFullTree; rw [hfr]
    rw [ht, DecisionTree.eval_leaf]
    refine ⟨?_, ?_⟩
    · rw [isHullList_iff, canonicalHullOrder_empty]; rfl
    · rw [isWitnessList_iff]; intro i; exact absurd i.isLt (by omega)
  | cons x₀ xs =>
    cases hxs : xs with
    | nil =>
      have hfr1 : List.finRange n = [x₀] := by rw [hfr, hxs]
      have hn1 : n = 1 := by
        have hl := congrArg List.length hfr1
        rw [List.length_finRange, List.length_singleton] at hl
        exact hl
      have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
      have hPsing : P = {I x₀} := by
        refine (Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem_I x₀, fun p hp ↦ ?_⟩)
        obtain ⟨j, rfl⟩ := hsurj_I p hp
        have hj : j = x₀ := Fin.ext (by omega)
        rw [hj]
      have ht : kmsFullTree n = .leaf ([x₀], fun _ ↦ (-1, -1, -1)) := by
        unfold kmsFullTree; rw [hfr1]
      rw [ht, DecisionTree.eval_leaf]
      have hlo : leftmost P hPne = I x₀ :=
        Finset.mem_singleton.mp (hPsing ▸ leftmost_mem hPne)
      have hhull : hullVertices P = {I x₀} := by
        ext p
        rw [Finset.mem_singleton]
        constructor
        · intro hp; have := hullVertices_subset P hp; rwa [hPsing, Finset.mem_singleton] at this
        · rintro rfl; exact hlo ▸ leftmost_mem_hullVertices hPne
      refine ⟨?_, ?_⟩
      · rw [isHullList_iff]
        have hcan : canonicalHullOrder P = [I x₀] := by
          have hlen_c : (canonicalHullOrder P).length = 1 := by
            rw [length_canonicalHullOrder, hhull, Finset.card_singleton]
          have hhd := canonicalHullOrder_head hPne
          rw [hlo] at hhd
          cases hc : canonicalHullOrder P with
          | nil => rw [hc] at hlen_c; simp at hlen_c
          | cons y ys =>
            rw [hc] at hlen_c hhd
            cases ys with
            | nil => simp only [List.head?_cons, Option.some.injEq] at hhd; rw [hhd]
            | cons _ _ => simp at hlen_c
        simp [hcan]
      · rw [isWitnessList_iff]
        intro i
        have hi : I i ∈ hullVertices P := by
          rw [hhull, Finset.mem_singleton]
          exact congrArg I (Fin.ext (by omega))
        exact ⟨fun _ ↦ rfl, fun h ↦ absurd hi h⟩
    | cons x₁ rest =>
      classical
      have hn2 : 2 ≤ n := by
        have := congrArg List.length hfr; rw [hxs] at this; simp at this; omega
      have hP2 : 2 ≤ P.card := by omega
      have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
      have hfr_eq : List.finRange n = x₀ :: x₁ :: rest := by rw [hfr, hxs]
      have hall_nd : (x₀ :: x₁ :: rest).Nodup := hfr_eq ▸ List.nodup_finRange n
      have hall_mem : ∀ i : Fin n, i ∈ x₀ :: x₁ :: rest := fun i ↦
        hfr_eq ▸ List.mem_finRange i
      have ht : kmsFullTree n =
          dtBind (dtLexMin x₀ (x₁ :: rest)) fun i_ℓ ↦
          dtBind (dtLexMax x₀ (x₁ :: rest)) fun i_r ↦
          dtBind (dtFilter (fun u I ↦ decide (0 ≤ orient (I i_ℓ) (I i_r) (I u)))
            (x₀ :: x₁ :: rest)) fun uL ↦
          dtBind (dtFilter (fun u I ↦ decide (0 ≤ orient (I i_r) (I i_ℓ) (I u)))
            (x₀ :: x₁ :: rest)) fun lL ↦
          dtBind (kmsUpperTree i_ℓ i_r uL) fun (hU, wU) ↦
          dtBind (dtComap (fun q I ↦ q (fun i ↦ -I i)) (kmsUpperTree i_r i_ℓ lL)) fun (hL, wL) ↦
          .leaf (hU ++ hL.tail.dropLast, buildWitnessList (wU ++ wL)) := by
        unfold kmsFullTree
        rw [hfr, hxs]
      set i_ℓ := (dtLexMin x₀ (x₁ :: rest)).eval (fun q ↦ q I)
      set i_r := (dtLexMax x₀ (x₁ :: rest)).eval (fun q ↦ q I)
      have hmin := eval_dtLexMin_spec x₀ (x₁ :: rest) I
      have hmax := eval_dtLexMax_spec x₀ (x₁ :: rest) I
      have hℓ : I i_ℓ = leftmost P hPne := by
        refine eq_leftmost_of_le hPne (hmem_I i_ℓ) fun q hq ↦ ?_
        obtain ⟨j, rfl⟩ := hsurj_I q hq
        exact hmin.2 j (hall_mem j)
      have hr : I i_r = rightmost P hPne := by
        refine eq_rightmost_of_ge hPne (hmem_I i_r) fun q hq ↦ ?_
        obtain ⟨j, rfl⟩ := hsurj_I q hq
        exact hmax.2 j (hall_mem j)
      set uL := (x₀ :: x₁ :: rest).filter (fun u ↦ decide (0 ≤ orient (I i_ℓ) (I i_r) (I u)))
      set lL := (x₀ :: x₁ :: rest).filter (fun u ↦ decide (0 ≤ orient (I i_r) (I i_ℓ) (I u)))
      have huL_nd : uL.Nodup := hall_nd.filter _
      have hlL_nd : lL.Nodup := hall_nd.filter _
      have huL_mem : ∀ u, u ∈ uL ↔ I u ∈ upperHalfSet P hPne := fun u ↦ by
        simp only [uL, List.mem_filter, hall_mem u, true_and, decide_eq_true_eq,
          mem_upperHalfSet_iff hPne, hmem_I u, hℓ, hr]
      have hlL_mem : ∀ u, u ∈ lL ↔ -(I u) ∈ lowerHalfSetNeg P hPne := fun u ↦ by
        simp only [lL, List.mem_filter, hall_mem u, true_and, decide_eq_true_eq,
          mem_lowerHalfSetNeg_iff hPne, hℓ, hr]
        constructor
        · intro hor; exact ⟨I u, hmem_I u, hor, rfl⟩
        · rintro ⟨q, _, hor, hqu⟩
          exact (neg_inj.mp hqu) ▸ hor
      have huL_len : uL.length = (upperHalfSet P hPne).card := by
        have hmap_nd : (uL.map I).Nodup := huL_nd.map hinj_I
        have htf : (uL.map I).toFinset = upperHalfSet P hPne := by
          ext p
          simp only [List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact (huL_mem u).mp hu
          · intro hp
            obtain ⟨u, rfl⟩ := hsurj_I p (upperHalfSet_subset hPne hp)
            exact ⟨u, (huL_mem u).mpr hp, rfl⟩
        rw [← htf, List.toFinset_card_of_nodup hmap_nd, List.length_map]
      have hlL_len : lL.length = (lowerHalfSetNeg P hPne).card := by
        have hmap_nd : (lL.map (fun i ↦ -I i)).Nodup :=
          hlL_nd.map (neg_injective.comp hinj_I)
        have htf : (lL.map (fun i ↦ -I i)).toFinset = lowerHalfSetNeg P hPne := by
          ext x
          simp only [List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact (hlL_mem u).mp hu
          · intro hx
            rcases (mem_lowerHalfSetNeg_iff hPne).mp hx with ⟨p, hpP, _, rfl⟩
            obtain ⟨u, rfl⟩ := hsurj_I p hpP
            exact ⟨u, (hlL_mem u).mpr hx, rfl⟩
        rw [← htf, List.toFinset_card_of_nodup hmap_nd, List.length_map]
      have hspecU := kmsUpperTree_spec (isRootedUpperSet_upperHalfSet hPne hgen) hℓ hr
        huL_nd (fun x _ y _ h ↦ hinj_I h) (fun x hx ↦ (huL_mem x).mp hx) huL_len
        ((huL_mem i_ℓ).mpr (hℓ ▸ (isRootedUpperSet_upperHalfSet hPne hgen).left_mem))
        ((huL_mem i_r).mpr (hr ▸ (isRootedUpperSet_upperHalfSet hPne hgen).right_mem))
      have hspecL := kmsUpperTree_spec (I := fun i ↦ -I i)
        (isRootedUpperSet_lowerHalfSetNeg hPne hgen)
        (congrArg Neg.neg hr) (congrArg Neg.neg hℓ) hlL_nd
        (fun x _ y _ h ↦ hinj_I (neg_inj.mp h)) (fun x hx ↦ (hlL_mem x).mp hx) hlL_len
        ((hlL_mem i_r).mpr (hr ▸ (isRootedUpperSet_lowerHalfSetNeg hPne hgen).left_mem))
        ((hlL_mem i_ℓ).mpr (hℓ ▸ (isRootedUpperSet_lowerHalfSetNeg hPne hgen).right_mem))
      set rU := (kmsUpperTree i_ℓ i_r uL).eval (fun q ↦ q I)
      set rL := (kmsUpperTree i_r i_ℓ lL).eval (fun q ↦ q (fun i ↦ -I i))
      have heval_full : (kmsFullTree n).eval (fun q ↦ q I) =
          (rU.1 ++ rL.1.tail.dropLast, buildWitnessList (rU.2 ++ rL.2)) := by
        rw [ht, eval_dtBind, eval_dtBind, eval_dtBind, eval_dtFilter, eval_dtBind, eval_dtFilter,
          eval_dtBind, eval_dtBind, eval_dtComap, DecisionTree.eval_leaf]
        rfl
      rw [heval_full]
      rcases hspecU with ⟨hU_nd, hU_pw, hU_head, _, _, hU_hull, hU_wcov, hU_wval, _⟩
      rcases hspecL with ⟨hL_nd, hL_pw, hL_head, hL_last, _, hL_hull, hL_wcov, hL_wval, _⟩
      refine ⟨?_, ?_⟩
      · rw [isHullList_iff, List.map_append, List.map_dropLast, List.map_tail]
        refine canonicalHullOrder_eq_upper_append_lower hPne hgen hP2
          (hU_nd.map hinj_I) hU_pw ?_ hU_hull
          (hL_nd.map hinj_I) ?_ ?_ ?_ ?_
        · rw [List.head?_map, hU_head, Option.map_some, hℓ]
        · rwa [List.map_map]
        · rw [List.head?_map, hL_head, Option.map_some, hr]
        · rw [List.getLast?_map, hL_last, Option.map_some, hℓ]
        · intro p; rw [List.map_map]; exact hL_hull (-p)
      · rw [isWitnessList_iff]
        have hvalid_entry : ∀ e ∈ rU.2 ++ rL.2,
            IsTriangleWitness P (I e.1) (I e.2.1) (I e.2.2.1) (I e.2.2.2) := by
          intro e he'
          rcases List.mem_append.mp he' with heU | heL
          · rcases isTriangleWitness_iff.mp (hU_wval e heU).2 with ⟨ha, hb, hc, hint⟩
            exact isTriangleWitness_iff.mpr ⟨upperHalfSet_subset hPne ha,
              upperHalfSet_subset hPne hb, upperHalfSet_subset hPne hc, hint⟩
          · exact isTriangleWitness_of_neg_lower hPne (hL_wval e heL).2
        intro i
        constructor
        · intro hiH
          dsimp only
          unfold buildWitnessList
          cases hfind : (rU.2 ++ rL.2).find? (fun e ↦ e.1 == i) with
          | none => rfl
          | some e =>
            have he_mem : e ∈ rU.2 ++ rL.2 := List.mem_of_find?_eq_some hfind
            have he_eq : e.1 = i := by simpa using List.find?_some hfind
            exact absurd (he_eq ▸ hiH) (notMem_hullVertices_of_witness (hvalid_entry e he_mem))
        · intro hi_not
          dsimp only
          have hex : ∃ e ∈ rU.2 ++ rL.2, (e.1 == i) = true := by
            by_cases hor : 0 ≤ orient (leftmost P hPne) (rightmost P hPne) (I i)
            · have hiU : i ∈ uL := (huL_mem i).mpr ((mem_upperHalfSet_iff hPne).mpr
                ⟨hmem_I i, hor⟩)
              have hi_notU : I i ∉ hullVertices (upperHalfSet P hPne) := fun h ↦
                hi_not ((Finset.mem_inter.mp ((hullVertices_upperHalfSet hPne hgen) ▸ h)).1)
              rcases hU_wcov i hiU hi_notU with ⟨a, b, c, hmem⟩
              exact ⟨(i, a, b, c), List.mem_append_left _ hmem, beq_self_eq_true i⟩
            · have hor' : 0 ≤ orient (rightmost P hPne) (leftmost P hPne) (I i) := by
                rw [orient_swap_ab]; linarith
              have hiL : i ∈ lL := (hlL_mem i).mpr ((mem_lowerHalfSetNeg_iff hPne).mpr
                ⟨I i, hmem_I i, hor', rfl⟩)
              have hi_notL : -(I i) ∉ hullVertices (lowerHalfSetNeg P hPne) := fun h ↦ by
                rw [hullVertices_lowerHalfSetNeg hPne hgen, Finset.mem_inter, Finset.mem_image] at h
                rcases h.1 with ⟨q, hqH, hqi⟩
                exact hi_not ((neg_inj.mp hqi) ▸ hqH)
              rcases hL_wcov i hiL hi_notL with ⟨a, b, c, hmem⟩
              exact ⟨(i, a, b, c), List.mem_append_right _ hmem, beq_self_eq_true i⟩
          cases hfind : (rU.2 ++ rL.2).find? (fun e ↦ e.1 == i) with
          | none =>
            rcases hex with ⟨e, he_mem, he_b⟩
            exact absurd he_b (by simpa using List.find?_eq_none.mp hfind e he_mem)
          | some e =>
            rcases e with ⟨u, a, b, c⟩
            have he_mem : (u, a, b, c) ∈ rU.2 ++ rL.2 := List.mem_of_find?_eq_some hfind
            have hu_eq : u = i := by simpa using List.find?_some hfind
            refine ⟨a, b, c, ?_, hu_eq ▸ hvalid_entry (u, a, b, c) he_mem⟩
            simp [buildWitnessList, hfind]

/-! ### Observation `obs:quadrangle_tree` and Theorem `thm:upper_bound` -/

/-- **Observation (`obs:quadrangle_tree`, `main.tex:494-496`)**: for any nonempty general-position
planar point set `P`, the canonical upper and lower quadrangle trees `(Qpos, Qneg)` built by
Kirkpatrick–McQueen–Seidel depend strictly on the point set `P` (not on any input permutation
`I : InputArray P`) and are both balanced. -/
theorem kms_quadrangleTree_independent_of_order {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) :
    IsBalancedQuadTree (upperHalfSet P hP) (leftmost P hP) (rightmost P hP)
      (canonicalUpperQuadTree (upperHalfSet P hP) (leftmost P hP) (rightmost P hP)) ∧
    IsBalancedQuadTree (lowerHalfSetNeg P hP) (-(rightmost P hP)) (-(leftmost P hP))
      (canonicalUpperQuadTree (lowerHalfSetNeg P hP) (-(rightmost P hP)) (-(leftmost P hP))) :=
  ⟨isBalancedQuadTree_canonicalUpperQuadTree (isRootedUpperSet_upperHalfSet hP hgen),
   isBalancedQuadTree_canonicalUpperQuadTree (isRootedUpperSet_lowerHalfSetNeg hP hgen)⟩

/-- **Theorem (`thm:upper_bound`, rooted upper-hull form, `main.tex:559-566`)**: on any rooted
upper set `S`, the query complexity of `kmsUpperTree` on any input list `S_list` is at most
`540 * (|S| + |S| log₂ |S| - log₂ |OD(S, Q)|)` where `Q = canonicalUpperQuadTree S p_ℓ p_r`. -/
theorem kms_upper_bound_rooted {n : ℕ} {S : Finset Point2D} {p_ℓ p_r : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) {I : PointArray n} {i_ℓ i_r : Fin n}
    (hℓ : I i_ℓ = p_ℓ) (hr : I i_r = p_r)
    {S_list : List (Fin n)} (hnd : S_list.Nodup)
    (hinj : ∀ x ∈ S_list, ∀ y ∈ S_list, I x = I y → x = y)
    (hsub : ∀ x ∈ S_list, I x ∈ S) (hlen : S_list.length = S.card)
    (hℓm : i_ℓ ∈ S_list) (hrm : i_r ∈ S_list) :
    (dtPathLen (kmsUpperTree i_ℓ i_r S_list) (fun q ↦ q I) : ℝ) ≤
      540 * ((S.card : ℝ) + (S.card : ℝ) * Real.logb 2 S.card -
        Real.logb 2 (Fintype.card (OrderedDowndraft S (hullVertices S)
          (quadLt (canonicalUpperQuadTree S p_ℓ p_r))))) := by
  have hspec := (kmsUpperTree_spec hS hℓ hr hnd hinj hsub hlen hℓm hrm).2.2.2.2.2.2.2.2
  have hmc := quadTreeWork_le_mcqueen (isBalancedQuadTree_canonicalUpperQuadTree hS)
    (by norm_num : (0 : ℝ) ≤ 180)
  linarith

/-- **Theorem (`thm:upper_bound`, full planar form, `main.tex:559-566`)**: for every nonempty
general-position planar point set `P` and every input array `I : InputArray P`, the running time of
`kmsAlgorithm` is bounded by `2200 * (n + n log₂ n - log₂ |OD(P, Qpos, Qneg)|)` for the
input-order-independent balanced quadrangle trees `(Qpos, Qneg)`. -/
theorem kms_universal_upper_bound {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) (I : InputArray P) :
    let Qpos := canonicalUpperQuadTree (upperHalfSet P hP) (leftmost P hP) (rightmost P hP)
    let Qneg := canonicalUpperQuadTree (lowerHalfSetNeg P hP) (-(rightmost P hP)) (-(leftmost P hP))
    (kmsAlgorithm.runtime P.card I.toPointArray : ℝ) ≤
      2200 * ((P.card : ℝ) + (P.card : ℝ) * Real.logb 2 P.card -
        Real.logb 2 (Fintype.card (OrderedDowndraft P (hullVertices P) (doubleQuadLt Qpos Qneg))))
          := by
  classical
  dsimp only
  let Qpos := canonicalUpperQuadTree (upperHalfSet P hP) (leftmost P hP) (rightmost P hP)
  let Qneg := canonicalUpperQuadTree (lowerHalfSetNeg P hP) (-(rightmost P hP)) (-(leftmost P hP))
  have hbal := kms_quadrangleTree_independent_of_order hP hgen
  have hcard_pos : 1 ≤ P.card := Finset.one_le_card.mpr hP
  by_cases h1 : P.card = 1
  · have hfr : ∃ x₀, List.finRange P.card = [x₀] := by
      rw [h1]; exact ⟨⟨0, by omega⟩, rfl⟩
    rcases hfr with ⟨x₀, hx₀⟩
    have htree : kmsFullTree P.card = .leaf ([x₀], fun _ ↦ (-1, -1, -1)) := by
      unfold kmsFullTree; rw [hx₀]
    have hrt : kmsAlgorithm.runtime P.card I.toPointArray = 1 := by
      simp [kmsAlgorithm, htree, queryPathLength_leaf, h1]
    have hod_eq : Fintype.card (OrderedDowndraft P (hullVertices P) (doubleQuadLt Qpos Qneg)) =
      1 := by
      have hod_pos : 0 < Fintype.card (OrderedDowndraft P (hullVertices P)
          (doubleQuadLt Qpos Qneg)) := by
        rw [card_orderedDowndraft_doubleQuadLt hP hgen hbal.1.toValid hbal.2.toValid]
        exact Nat.mul_pos (card_orderedDowndraft_pos_of_valid hbal.1.toValid)
          (card_orderedDowndraft_pos_of_valid hbal.2.toValid)
      have hod_le : Fintype.card (OrderedDowndraft P (hullVertices P)
          (doubleQuadLt Qpos Qneg)) ≤ P.card ^ P.card :=
        card_orderedDowndraft_le_pow (doubleQuadLt_irrefl Qpos Qneg)
          (fun _ _ _ ↦ doubleQuadLt_trans hP hbal.1.toValid hbal.2.toValid)
      rw [h1] at hod_le
      omega
    rw [hrt, h1, hod_eq]
    norm_num
  · have h2 : 2 ≤ P.card := by omega
    cases hfr : List.finRange P.card with
    | nil =>
      have hl := congrArg List.length hfr
      rw [List.length_finRange, List.length_nil] at hl
      omega
    | cons x₀ xs =>
      cases hxs : xs with
      | nil =>
        have hl := congrArg List.length hfr
        rw [hxs, List.length_finRange, List.length_singleton] at hl
        omega
      | cons x₁ rest =>
        have hfr_eq : List.finRange P.card = x₀ :: x₁ :: rest := by rw [hfr, hxs]
        have hall_nd : (x₀ :: x₁ :: rest).Nodup := hfr_eq ▸ List.nodup_finRange P.card
        have hall_mem : ∀ i : Fin P.card, i ∈ x₀ :: x₁ :: rest := fun i ↦
          hfr_eq ▸ List.mem_finRange i
        have hall_len : (x₀ :: x₁ :: rest).length = P.card := by
          have hl := congrArg List.length hfr_eq
          rw [List.length_finRange] at hl
          exact hl.symm
        have hrest_len : (x₁ :: rest).length = P.card - 1 := by
          have hl : (x₀ :: x₁ :: rest).length = (x₁ :: rest).length + 1 := rfl
          omega
        have ht : kmsFullTree P.card =
            dtBind (dtLexMin x₀ (x₁ :: rest)) fun i_ℓ ↦
            dtBind (dtLexMax x₀ (x₁ :: rest)) fun i_r ↦
            dtBind (dtFilter (fun u J ↦ decide (0 ≤ orient (J i_ℓ) (J i_r) (J u)))
              (x₀ :: x₁ :: rest)) fun uL ↦
            dtBind (dtFilter (fun u J ↦ decide (0 ≤ orient (J i_r) (J i_ℓ) (J u)))
              (x₀ :: x₁ :: rest)) fun lL ↦
            dtBind (kmsUpperTree i_ℓ i_r uL) fun (hU, wU) ↦
            dtBind (dtComap (fun q J ↦ q (fun i ↦ -J i)) (kmsUpperTree i_r i_ℓ lL)) fun (hL, wL) ↦
            .leaf (hU ++ hL.tail.dropLast, buildWitnessList (wU ++ wL)) := by
          unfold kmsFullTree
          rw [hfr, hxs]
        let J : PointArray P.card := I.toPointArray
        have hinj_J : Function.Injective J := I.toPointArray_injective
        have hmem_J : ∀ i, J i ∈ P := I.toPointArray_mem
        have hsurj_J : ∀ p ∈ P, ∃ i, J i = p :=
          fun p hp ↦ ⟨I.symm ⟨p, hp⟩, by simp [J, InputArray.toPointArray_eq_val]⟩
        set i_ℓ := (dtLexMin x₀ (x₁ :: rest)).eval (fun q ↦ q J)
        set i_r := (dtLexMax x₀ (x₁ :: rest)).eval (fun q ↦ q J)
        have hmin := eval_dtLexMin_spec x₀ (x₁ :: rest) J
        have hmax := eval_dtLexMax_spec x₀ (x₁ :: rest) J
        have hℓ : J i_ℓ = leftmost P hP := by
          refine eq_leftmost_of_le hP (hmem_J i_ℓ) fun q hq ↦ ?_
          obtain ⟨j, rfl⟩ := hsurj_J q hq
          exact hmin.2 j (hall_mem j)
        have hr : J i_r = rightmost P hP := by
          refine eq_rightmost_of_ge hP (hmem_J i_r) fun q hq ↦ ?_
          obtain ⟨j, rfl⟩ := hsurj_J q hq
          exact hmax.2 j (hall_mem j)
        set uL := (x₀ :: x₁ :: rest).filter (fun u ↦ decide (0 ≤ orient (J i_ℓ) (J i_r) (J u)))
        set lL := (x₀ :: x₁ :: rest).filter (fun u ↦ decide (0 ≤ orient (J i_r) (J i_ℓ) (J u)))
        have huL_nd : uL.Nodup := hall_nd.filter _
        have hlL_nd : lL.Nodup := hall_nd.filter _
        have huL_mem : ∀ u, u ∈ uL ↔ J u ∈ upperHalfSet P hP := fun u ↦ by
          simp only [uL, List.mem_filter, hall_mem u, true_and, decide_eq_true_eq,
            mem_upperHalfSet_iff hP, hmem_J u, hℓ, hr]
        have hlL_mem : ∀ u, u ∈ lL ↔ -(J u) ∈ lowerHalfSetNeg P hP := fun u ↦ by
          simp only [lL, List.mem_filter, hall_mem u, true_and, decide_eq_true_eq,
            mem_lowerHalfSetNeg_iff hP, hℓ, hr]
          constructor
          · intro hor; exact ⟨J u, hmem_J u, hor, rfl⟩
          · rintro ⟨q, _, hor, hqu⟩; exact (neg_inj.mp hqu) ▸ hor
        have huL_len : uL.length = (upperHalfSet P hP).card := by
          have hmap_nd : (uL.map J).Nodup := huL_nd.map hinj_J
          have htf : (uL.map J).toFinset = upperHalfSet P hP := by
            ext p
            simp only [List.mem_toFinset, List.mem_map]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact (huL_mem u).mp hu
            · intro hp
              obtain ⟨u, rfl⟩ := hsurj_J p (upperHalfSet_subset hP hp)
              exact ⟨u, (huL_mem u).mpr hp, rfl⟩
          rw [← htf, List.toFinset_card_of_nodup hmap_nd, List.length_map]
        have hlL_len : lL.length = (lowerHalfSetNeg P hP).card := by
          have hmap_nd : (lL.map (fun i ↦ -J i)).Nodup := hlL_nd.map (neg_injective.comp hinj_J)
          have htf : (lL.map (fun i ↦ -J i)).toFinset = lowerHalfSetNeg P hP := by
            ext x
            simp only [List.mem_toFinset, List.mem_map]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact (hlL_mem u).mp hu
            · intro hx
              rcases (mem_lowerHalfSetNeg_iff hP).mp hx with ⟨p, hpP, _, rfl⟩
              obtain ⟨u, rfl⟩ := hsurj_J p hpP
              exact ⟨u, (hlL_mem u).mpr hx, rfl⟩
          rw [← htf, List.toFinset_card_of_nodup hmap_nd, List.length_map]
        have hqlen : queryPathLength (kmsFullTree P.card) J =
            (P.card - 1) + (P.card - 1) + P.card + P.card +
            dtPathLen (kmsUpperTree i_ℓ i_r uL) (fun q ↦ q J) +
            dtPathLen (kmsUpperTree i_r i_ℓ lL) (fun q ↦ q (fun i ↦ -J i)) := by
          change dtPathLen (kmsFullTree P.card) (fun q ↦ q J) = _
          rw [ht, dtPathLen_dtBind, dtPathLen_dtLexMin, dtPathLen_dtBind, dtPathLen_dtLexMax,
            dtPathLen_dtBind, dtPathLen_dtFilter, eval_dtFilter,
            dtPathLen_dtBind, dtPathLen_dtFilter, eval_dtFilter,
            dtPathLen_dtBind, dtPathLen_dtBind, dtPathLen_dtComap, dtPathLen_leaf,
            hrest_len, hall_len]
          change (P.card - 1) + ((P.card - 1) + (P.card + (P.card +
            (dtPathLen (kmsUpperTree i_ℓ i_r uL) (fun q ↦ q J) +
            (dtPathLen (kmsUpperTree i_r i_ℓ lL) (fun q ↦ q (fun i ↦ -J i)) + 0))))) = _
          omega
        have hbdU := kms_upper_bound_rooted (isRootedUpperSet_upperHalfSet hP hgen) hℓ hr
          huL_nd (fun x _ y _ h ↦ hinj_J h) (fun x hx ↦ (huL_mem x).mp hx) huL_len
          ((huL_mem i_ℓ).mpr (hℓ ▸ (isRootedUpperSet_upperHalfSet hP hgen).left_mem))
          ((huL_mem i_r).mpr (hr ▸ (isRootedUpperSet_upperHalfSet hP hgen).right_mem))
        have hbdL := kms_upper_bound_rooted (I := fun i ↦ -J i)
          (isRootedUpperSet_lowerHalfSetNeg hP hgen)
          (congrArg Neg.neg hr) (congrArg Neg.neg hℓ) hlL_nd
          (fun x _ y _ h ↦ hinj_J (neg_inj.mp h)) (fun x hx ↦ (hlL_mem x).mp hx) hlL_len
          ((hlL_mem i_r).mpr (hr ▸ (isRootedUpperSet_lowerHalfSetNeg hP hgen).left_mem))
          ((hlL_mem i_ℓ).mpr (hℓ ▸ (isRootedUpperSet_lowerHalfSetNeg hP hgen).right_mem))
        -- Cardinality relation: |U| + |Lneg| = |P| + 2, and |U| ≤ |P|, |Lneg| ≤ |P|.
        let Lpos := P.filter (fun p ↦ 0 ≤ orient (rightmost P hP) (leftmost P hP) p)
        have hLneg_card : (lowerHalfSetNeg P hP).card = Lpos.card := by
          have hEq : lowerHalfSetNeg P hP = Lpos.image (fun p ↦ -p) := by
            ext x; simp [mem_lowerHalfSetNeg_iff hP, Lpos, and_assoc]
          rw [hEq, Finset.card_image_of_injective _ neg_injective]
        have ho_ne_r : leftmost P hP ≠ rightmost P hP := by
          intro heq
          have hsing : P = {leftmost P hP} := by
            ext p
            simp only [Finset.mem_singleton]
            exact ⟨fun hp ↦ lexLe_antisymm (heq ▸ le_rightmost hP hp) (leftmost_le hP hp),
              fun h ↦ h ▸ leftmost_mem hP⟩
          rw [hsing, Finset.card_singleton] at h2; omega
        have hunion : upperHalfSet P hP ∪ Lpos = P := by
          ext p
          simp only [Finset.mem_union, mem_upperHalfSet_iff hP, Finset.mem_filter, Lpos]
          constructor
          · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
          · intro hp
            by_cases hor : 0 ≤ orient (leftmost P hP) (rightmost P hP) p
            · exact Or.inl ⟨hp, hor⟩
            · exact Or.inr ⟨hp, by rw [orient_swap_ab]; linarith⟩
        have hinter : upperHalfSet P hP ∩ Lpos = {leftmost P hP, rightmost P hP} := by
          ext p
          simp only [Finset.mem_inter, mem_upperHalfSet_iff hP, Finset.mem_filter, Lpos,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hpP, h1⟩, ⟨_, h2⟩⟩
            rw [orient_swap_ab] at h2
            have hor0 : orient (leftmost P hP) (rightmost P hP) p = 0 := by linarith
            by_contra hne
            push Not at hne
            exact hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP) hpP ho_ne_r
              (Ne.symm hne.1) (Ne.symm hne.2) hor0
          · rintro (rfl | rfl)
            · exact ⟨⟨leftmost_mem hP, by simp⟩, ⟨leftmost_mem hP, by simp⟩⟩
            · exact ⟨⟨rightmost_mem hP, by simp⟩, ⟨rightmost_mem hP, by simp⟩⟩
        have hsum_card : (upperHalfSet P hP).card + (lowerHalfSetNeg P hP).card = P.card + 2 := by
          rw [hLneg_card]
          have h := Finset.card_union_add_card_inter (upperHalfSet P hP) Lpos
          rw [hunion, hinter, Finset.card_pair ho_ne_r] at h
          omega
        have hU_le : (upperHalfSet P hP).card ≤ P.card :=
          Finset.card_le_card (upperHalfSet_subset hP)
        have hL_le : (lowerHalfSetNeg P hP).card ≤ P.card := by
          rw [hLneg_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
        have hU_pos : (0 : ℝ) < (upperHalfSet P hP).card := by
          have : 0 < (upperHalfSet P hP).card :=
            Finset.card_pos.mpr ⟨leftmost P hP, (isRootedUpperSet_upperHalfSet hP hgen).left_mem⟩
          exact_mod_cast this
        have hL_pos : (0 : ℝ) < (lowerHalfSetNeg P hP).card := by
          have : 0 < (lowerHalfSetNeg P hP).card :=
            Finset.card_pos.mpr ⟨-(rightmost P hP),
              (isRootedUpperSet_lowerHalfSetNeg hP hgen).left_mem⟩
          exact_mod_cast this
        have hlogU : Real.logb 2 (upperHalfSet P hP).card ≤ Real.logb 2 P.card :=
          Real.logb_le_logb_of_le (by norm_num) hU_pos (by exact_mod_cast hU_le)
        have hlogL : Real.logb 2 (lowerHalfSetNeg P hP).card ≤ Real.logb 2 P.card :=
          Real.logb_le_logb_of_le (by norm_num) hL_pos (by exact_mod_cast hL_le)
        have hlog_le_n : Real.logb 2 P.card ≤ (P.card : ℝ) := by
          have hP_pos : (0 : ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
          have hpow : (P.card : ℝ) ≤ (2 : ℝ) ^ P.card := by
            exact_mod_cast (Nat.lt_two_pow_self (n := P.card)).le
          have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hP_pos hpow
          rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
        have hodU_pos : (0 : ℝ) < Fintype.card (OrderedDowndraft (upperHalfSet P hP)
            (hullVertices (upperHalfSet P hP)) (quadLt Qpos)) := by
          exact_mod_cast card_orderedDowndraft_pos_of_valid hbal.1.toValid
        have hodL_pos : (0 : ℝ) < Fintype.card (OrderedDowndraft (lowerHalfSetNeg P hP)
            (hullVertices (lowerHalfSetNeg P hP)) (quadLt Qneg)) := by
          exact_mod_cast card_orderedDowndraft_pos_of_valid hbal.2.toValid
        have hlog_prod : Real.logb 2 (Fintype.card (OrderedDowndraft P (hullVertices P)
              (doubleQuadLt Qpos Qneg))) =
            Real.logb 2 (Fintype.card (OrderedDowndraft (upperHalfSet P hP)
              (hullVertices (upperHalfSet P hP)) (quadLt Qpos))) +
            Real.logb 2 (Fintype.card (OrderedDowndraft (lowerHalfSetNeg P hP)
              (hullVertices (lowerHalfSetNeg P hP)) (quadLt Qneg))) := by
          rw [card_orderedDowndraft_doubleQuadLt hP hgen hbal.1.toValid hbal.2.toValid,
            Nat.cast_mul, Real.logb_mul hodU_pos.ne' hodL_pos.ne']
        have hod_le : (Fintype.card (OrderedDowndraft P (hullVertices P)
            (doubleQuadLt Qpos Qneg)) : ℝ) ≤ (P.card : ℝ) ^ P.card := by
          exact_mod_cast card_orderedDowndraft_le_pow (doubleQuadLt_irrefl Qpos Qneg)
            (fun _ _ _ ↦ doubleQuadLt_trans hP hbal.1.toValid hbal.2.toValid)
        have hod_pos : (0 : ℝ) < Fintype.card (OrderedDowndraft P (hullVertices P)
            (doubleQuadLt Qpos Qneg)) := by
          rw [card_orderedDowndraft_doubleQuadLt hP hgen hbal.1.toValid hbal.2.toValid,
            Nat.cast_mul]
          exact mul_pos hodU_pos hodL_pos
        have hlog_nn : 0 ≤ (P.card : ℝ) * Real.logb 2 P.card -
            Real.logb 2 (Fintype.card (OrderedDowndraft P (hullVertices P)
              (doubleQuadLt Qpos Qneg))) := by
          have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hod_pos hod_le
          rw [Real.logb_pow] at hl
          linarith
        have hrt_le : (kmsAlgorithm.runtime P.card I.toPointArray : ℝ) ≤
            5 * (P.card : ℝ) +
            (dtPathLen (kmsUpperTree i_ℓ i_r uL) (fun q ↦ q J) : ℝ) +
            (dtPathLen (kmsUpperTree i_r i_ℓ lL) (fun q ↦ q (fun i ↦ -J i)) : ℝ) := by
          have hnat : kmsAlgorithm.runtime P.card I.toPointArray ≤
              5 * P.card +
              dtPathLen (kmsUpperTree i_ℓ i_r uL) (fun q ↦ q J) +
              dtPathLen (kmsUpperTree i_r i_ℓ lL) (fun q ↦ q (fun i ↦ -J i)) := by
            change P.card + queryPathLength (kmsFullTree P.card) J ≤ _
            rw [hqlen]; omega
          exact_mod_cast hnat
        have hsum_r : ((upperHalfSet P hP).card : ℝ) + ((lowerHalfSetNeg P hP).card : ℝ) =
            (P.card : ℝ) + 2 := by exact_mod_cast hsum_card
        have hn2_r : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast h2
        have hm1 : ((upperHalfSet P hP).card : ℝ) * Real.logb 2 (upperHalfSet P hP).card ≤
            ((upperHalfSet P hP).card : ℝ) * Real.logb 2 P.card :=
          mul_le_mul_of_nonneg_left hlogU hU_pos.le
        have hm2 : ((lowerHalfSetNeg P hP).card : ℝ) * Real.logb 2 (lowerHalfSetNeg P hP).card ≤
            ((lowerHalfSetNeg P hP).card : ℝ) * Real.logb 2 P.card :=
          mul_le_mul_of_nonneg_left hlogL hL_pos.le
        have hsum_log : ((upperHalfSet P hP).card : ℝ) * Real.logb 2 (upperHalfSet P hP).card +
            ((lowerHalfSetNeg P hP).card : ℝ) * Real.logb 2 (lowerHalfSetNeg P hP).card ≤
            (P.card : ℝ) * Real.logb 2 P.card + 2 * (P.card : ℝ) := by
          have h1 : ((upperHalfSet P hP).card : ℝ) * Real.logb 2 P.card +
              ((lowerHalfSetNeg P hP).card : ℝ) * Real.logb 2 P.card =
              ((P.card : ℝ) + 2) * Real.logb 2 P.card := by
            rw [← add_mul, hsum_r]
          linarith
        linarith

end Papers.arxiv_2505_01194
