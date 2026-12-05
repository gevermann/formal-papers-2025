module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.Preclustering
public import Papers.arxiv_2507_15417.BSCLP
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Case-1 Source Discrepancies (`main.tex`)

This module provides compiling, `sorry`-free counterexamples on standard Lean axioms for three of
the four Case-1 source discrepancies in Dahoon Lee, Chenglin Fan, and Euiwoong Lee,
*1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP*
(`arXiv:2507.15417`); the fourth (`lemma72_colorSpecific_counterexample`) is in the companion
module `Lemma72Counterexample.lean`:

1. `binaryFunction_not_injective_on_coloredPartitions` (`main.tex:362-369`): raw colored
   partitions are not in 1-to-1 correspondence with `ChromaticClustering` because singletons carry
   arbitrary colors; repaired in `Defs.lean` via `nonSingletonColoredPartitionEquiv`.
2. `lemma70_colorSpecific_counterexample` (`main.tex:794-819`, eq. `eq:phi1_ub1` at
   `main.tex:810`): a 35-vertex, 2-color instance satisfying all standing hypotheses where
   `Φ₁*(u, v) = color 0` and `v ∉ K_u`, yet both `eq:phi1_ub1` (`-8 < 4`) and Lemma 70
   (`w_u^0 = 3 ≤ 3.4 = (1/10) * w_v^0`) fail; repaired in `Preclustering.lean` via `posWeight`.
3. `bsclp_size_le_r_infeasible_counterexample` (`main.tex:839, 855-862`): for every `r : ℕ`, a
   monochromatic clique of size `r + 1` has no feasible bounded chromatic sub-cluster LP solution
   if cluster sizes `s` are restricted to `s ≤ r`; repaired in `BSCLP.lean` by letting
   `1 ≤ s ≤ |V|`.
-/

public section

namespace Papers.arxiv_2507_15417

/-! ### Shared helpers for `allSingletons` -/

private theorem le_allSingletons {V L : Type*} [DecidableEq V] (Φ : ChromaticClustering V L) :
    Φ ≤ ChromaticClustering.allSingletons V L := by
  rw [ChromaticClustering.le_iff]
  intro u v
  rw [ChromaticClustering.allSingletons_val]
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right huv]; exact CCCLabel.le_neg _

/-- `constructAtoms` fixes `allSingletons`. -/
theorem constructAtoms_allSingletons {V L : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq L] (φ : CCCInstance V L) (β : ℝ) :
    constructAtoms φ (ChromaticClustering.allSingletons V L) β =
      ChromaticClustering.allSingletons V L :=
  le_antisymm (le_allSingletons _) (le_constructAtoms φ _ β)

/-- Every cluster of `allSingletons` is a singleton `{u}`. -/
theorem allSingletons_clusterOf {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (u : V) : (ChromaticClustering.allSingletons V L).clusterOf u = {u} := by
  ext v
  simp only [ChromaticClustering.mem_clusterOf, ChromaticClustering.sameCluster_iff,
    Finset.mem_singleton, ChromaticClustering.allSingletons_val]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

/-- Normalized color weight on `allSingletons`. -/
theorem colorWeight_allSingletons {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (φ : CCCInstance V L) (c : L) (u v : V) :
    colorWeight φ (ChromaticClustering.allSingletons V L) c u v =
      if φ.edge u v = CCCLabel.color c then 1 else 0 := by
  rw [colorWeight_eq]
  simp only [allSingletons_clusterOf, Finset.card_singleton, Nat.cast_one, mul_one, div_one]
  have hprod : ({u} : Finset V) ×ˢ ({v} : Finset V) = {(u, v)} := Finset.singleton_product_singleton
  rw [hprod]
  by_cases h : φ.edge u v = CCCLabel.color c
  · simp [Finset.filter_singleton, h]
  · simp [Finset.filter_singleton, h]

/-- Normalized color degree on `allSingletons`. -/
theorem colorDeg_allSingletons {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (φ : CCCInstance V L) (c : L) (u : V) :
    colorDeg φ (ChromaticClustering.allSingletons V L) c u =
      ((Finset.univ.filter fun v ↦ φ.edge u v = CCCLabel.color c).card : ℝ) + 1 := by
  rw [colorDeg_eq]
  have hcl := allSingletons_clusterOf (L := L) u
  have hcard : ((ChromaticClustering.allSingletons V L).clusterOf u).card = 1 := by
    rw [hcl, Finset.card_singleton]
  have hlbl : (ChromaticClustering.allSingletons V L).clusterLabel u = CCCLabel.diag :=
    (ChromaticClustering.allSingletons V L).clusterLabel_eq_diag_of_card_eq_one hcard
  rw [hlbl, hcl, Finset.card_singleton, Nat.cast_one, ite_eq_left (CCCLabel.diag_le _)]
  congr 1
  simp_rw [colorWeight_allSingletons]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext v
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    simp at h

private theorem d0K_singleton_splitAtom {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (φ : CCCInstance V L) (Φ : ChromaticClustering V L) (x : V) :
    d0K {x} (φ.row x) ((splitAtom Φ {x}).row x) =
      2 * (Finset.univ.filter fun y ↦ y ≠ x ∧ φ.edge x y ≠ CCCLabel.neg).card := by
  rw [d0K_eq_add_two_mul]
  have h1 : (({x} : Finset V).filter fun y ↦ φ.row x y ≠ (splitAtom Φ {x}).row x y) = ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro hy; subst hy
    change ¬ φ.edge y y ≠ (splitAtom Φ {y}).val y y
    simp
  have h2 : (Finset.univ \ ({x} : Finset V)).filter
        (fun y ↦ φ.row x y ≠ (splitAtom Φ {x}).row x y) =
      Finset.univ.filter (fun y ↦ y ≠ x ∧ φ.edge x y ≠ CCCLabel.neg) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    by_cases hyx : y = x
    · simp [hyx]
    · have hval : (splitAtom Φ {x}).row x y = CCCLabel.neg := by
        change (splitAtom Φ {x}).val x y = CCCLabel.neg
        rw [splitAtom_val]
        simp [hyx]
      simp [hyx, hval, CCCInstance.row_apply]
  rw [h1, Finset.card_empty, zero_add, h2]

private theorem d0K_singleton_eq_two_mul_d0 {V L : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq L] (φ : CCCInstance V L) (Φ : ChromaticClustering V L) (x : V) :
    d0K {x} (φ.row x) (Φ.row x) = 2 * d0 (φ.row x) (Φ.row x) := by
  rw [d0K_eq_add_two_mul]
  have h1 : (({x} : Finset V).filter fun y ↦ φ.row x y ≠ Φ.row x y) = ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro hy; subst hy
    change ¬ φ.edge y y ≠ Φ.val y y
    simp
  have h2 : (Finset.univ \ ({x} : Finset V)).filter (fun y ↦ φ.row x y ≠ Φ.row x y) =
      Finset.univ.filter (fun y ↦ φ.row x y ≠ Φ.row x y) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro h
      refine ⟨?_, h⟩
      intro hy; subst hy
      exact h (by change φ.edge y y = Φ.val y y; simp)
  rw [h1, Finset.card_empty, zero_add, h2]; rfl

/-- Strict inequality criterion ruling out `canSplit1` on `allSingletons`. -/
theorem not_canSplit1_allSingletons_of_lt {V L : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq L] (φ : CCCInstance V L) (Φ : ChromaticClustering V L) (ε : ℝ)
    (hstrict : ∀ x : V, (∃ v ≠ x, Φ.sameCluster x v) →
      (d0 (φ.row x) (Φ.row x) : ℝ) <
        (1 - 2 * ε) * ((Finset.univ.filter fun y ↦ y ≠ x ∧ φ.edge x y ≠ CCCLabel.neg).card : ℝ)) :
    ∀ K, ¬ canSplit1 φ (ChromaticClustering.allSingletons V L) Φ ε K := by
  intro K hcan
  rcases (canSplit1_iff _ _ _ _ _).1 hcan with ⟨hKmem, ⟨u, huK, v, hvK, hsame⟩, hineq⟩
  rcases ((ChromaticClustering.allSingletons V L).mem_clusters_iff K).1 hKmem with ⟨x, hx⟩
  rw [allSingletons_clusterOf] at hx
  subst hx
  have hux : u = x := Finset.mem_singleton.1 huK
  subst hux
  have hvx : v ≠ u := fun h ↦ hvK (Finset.mem_singleton.2 h)
  have hlt := hstrict u ⟨v, hvx, hsame⟩
  rw [Finset.sum_singleton, Finset.sum_singleton, d0K_singleton_splitAtom,
    d0K_singleton_eq_two_mul_d0] at hineq
  push_cast at hineq
  linarith

/-- Ordered-pair cardinality form of `2 * obj φ Φ`. -/
theorem two_mul_obj_eq_sum_pairs {V L : Type*} [Fintype V] [DecidableEq L]
    (φ : CCCInstance V L) (Φ : ChromaticClustering V L) :
    2 * obj φ Φ =
      ((Finset.univ : Finset (V × V)).filter fun p ↦ φ.edge p.1 p.2 ≠ Φ.val p.1 p.2).card := by
  rw [two_mul_obj, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [d0_eq_sum_ite_nat]
  rfl

/-- Cardinality of off-diagonal pairs in `S ×ˢ S`. -/
theorem card_off_diag_filter {α : Type*} [DecidableEq α] (S : Finset α) :
    ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2).card = S.card * (S.card - 1) := by
  have heq : (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2) = S.offDiag := by
    ext p; simp [Finset.mem_offDiag, and_assoc]
  rw [heq, Finset.offDiag_card]
  cases h : S.card with
  | zero => simp
  | succ k => simp [Nat.mul_succ]

/-- `CCCLabel.color (0 : Fin 2) ≠ CCCLabel.color 1`. -/
theorem color0_ne_color1 : (CCCLabel.color (0 : Fin 2)) ≠ CCCLabel.color 1 := by
  intro h; injection h with h'; exact absurd h' (by decide)

/-! ### Counterexample 1: Singleton colors break 1-to-1 bijection (`main.tex:362-369`) -/

/-- Counterexample to the literal proposition "Chromatic Clustering as a Binary Function"
(`main.tex:362-369`): on `V = Fin 1`, `L = Fin 2`, two distinct raw `ColoredPartition`s (differing
only in the color assigned to singleton `{0}`) map to the same `ChromaticClustering`. Repaired in
`Defs.lean` via `nonSingletonColoredPartitionEquiv`. -/
theorem binaryFunction_not_injective_on_coloredPartitions :
    ∃ P₁ P₂ : ColoredPartition (Fin 1) (Fin 2),
      P₁ ≠ P₂ ∧ P₁.toChromaticClustering = P₂.toChromaticClustering := by
  let P₁ : ColoredPartition (Fin 1) (Fin 2) :=
    { parts := {{0}}
      nonempty := fun C hC ↦ by rw [Finset.mem_singleton.1 hC]; exact ⟨0, by simp⟩
      cover := fun v ↦ ⟨{0}, by simp, Finset.mem_singleton.2 (Subsingleton.elim v 0)⟩
      disjoint := fun C₁ h₁ C₂ h₂ hne ↦ by
        rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂] at hne
        exact absurd rfl hne
      color := fun _ _ ↦ 0 }
  let P₂ : ColoredPartition (Fin 1) (Fin 2) :=
    { parts := {{0}}
      nonempty := fun C hC ↦ by rw [Finset.mem_singleton.1 hC]; exact ⟨0, by simp⟩
      cover := fun v ↦ ⟨{0}, by simp, Finset.mem_singleton.2 (Subsingleton.elim v 0)⟩
      disjoint := fun C₁ h₁ C₂ h₂ hne ↦ by
        rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂] at hne
        exact absurd rfl hne
      color := fun _ _ ↦ 1 }
  refine ⟨P₁, P₂, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun P : ColoredPartition (Fin 1) (Fin 2) ↦
      if h : ({0} : Finset (Fin 1)) ∈ P.parts then P.color {0} h else 0) heq
    simp [P₁, P₂] at h0
  · ext u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp

/-! ### Counterexample 2: Equation `eq:phi1_ub1` and Lemma 70 (`main.tex:794-819`) -/

private def ce70Edge (x y : Fin 35) : CCCLabel (Fin 2) :=
  if x = y then CCCLabel.diag
  else if (x.val < 7 ∧ y.val < 7) ∨ (x.val < 7 ∧ y.val = 8) ∨ (y.val < 7 ∧ x.val = 8) ∨
      (x.val < 2 ∧ y.val = 7) ∨ (y.val < 2 ∧ x.val = 7) ∨
      (x.val = 8 ∧ 9 ≤ y.val) ∨ (9 ≤ x.val ∧ y.val = 8) then CCCLabel.color 0
  else if (2 ≤ x.val ∧ x.val < 7 ∧ y.val = 7) ∨ (2 ≤ y.val ∧ y.val < 7 ∧ x.val = 7) ∨
      (x.val = 7 ∧ y.val = 8) ∨ (x.val = 8 ∧ y.val = 7) then CCCLabel.color 1
  else CCCLabel.neg

private def ce70Instance : CCCInstance (Fin 35) (Fin 2) where
  edge := ce70Edge
  symm x y := by
    unfold ce70Edge
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, Ne.symm hxy, ↓reduceIte]
      have h1 : ((x.val < 7 ∧ y.val < 7) ∨ (x.val < 7 ∧ y.val = 8) ∨ (y.val < 7 ∧ x.val = 8) ∨
          (x.val < 2 ∧ y.val = 7) ∨ (y.val < 2 ∧ x.val = 7) ∨
          (x.val = 8 ∧ 9 ≤ y.val) ∨ (9 ≤ x.val ∧ y.val = 8)) ↔
          ((y.val < 7 ∧ x.val < 7) ∨ (y.val < 7 ∧ x.val = 8) ∨ (x.val < 7 ∧ y.val = 8) ∨
          (y.val < 2 ∧ x.val = 7) ∨ (x.val < 2 ∧ y.val = 7) ∨
          (y.val = 8 ∧ 9 ≤ x.val) ∨ (9 ≤ y.val ∧ x.val = 8)) := by omega
      have h2 : ((2 ≤ x.val ∧ x.val < 7 ∧ y.val = 7) ∨ (2 ≤ y.val ∧ y.val < 7 ∧ x.val = 7) ∨
          (x.val = 7 ∧ y.val = 8) ∨ (x.val = 8 ∧ y.val = 7)) ↔
          ((2 ≤ y.val ∧ y.val < 7 ∧ x.val = 7) ∨ (2 ≤ x.val ∧ x.val < 7 ∧ y.val = 7) ∨
          (y.val = 7 ∧ x.val = 8) ∨ (y.val = 8 ∧ x.val = 7)) := by omega
      simp only [h1, h2]
  eq_diag_iff x y := by
    unfold ce70Edge
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]; split_ifs <;> simp

private theorem ce70Edge_of_c0 {x y : Fin 35} (hne : x ≠ y)
    (h : (x.val < 7 ∧ y.val < 7) ∨ (x.val < 7 ∧ y.val = 8) ∨ (y.val < 7 ∧ x.val = 8) ∨
      (x.val < 2 ∧ y.val = 7) ∨ (y.val < 2 ∧ x.val = 7) ∨
      (x.val = 8 ∧ 9 ≤ y.val) ∨ (9 ≤ x.val ∧ y.val = 8)) :
    ce70Instance.edge x y = CCCLabel.color 0 := by
  change ce70Edge x y = _; unfold ce70Edge
  rw [ite_eq_right hne, ite_eq_left h]

private theorem ce70Edge_of_c1 {x y : Fin 35} (hne : x ≠ y)
    (h : (2 ≤ x.val ∧ x.val < 7 ∧ y.val = 7) ∨ (2 ≤ y.val ∧ y.val < 7 ∧ x.val = 7) ∨
      (x.val = 7 ∧ y.val = 8) ∨ (x.val = 8 ∧ y.val = 7)) :
    ce70Instance.edge x y = CCCLabel.color 1 := by
  change ce70Edge x y = _; unfold ce70Edge
  have hno1 : ¬ ((x.val < 7 ∧ y.val < 7) ∨ (x.val < 7 ∧ y.val = 8) ∨ (y.val < 7 ∧ x.val = 8) ∨
      (x.val < 2 ∧ y.val = 7) ∨ (y.val < 2 ∧ x.val = 7) ∨
      (x.val = 8 ∧ 9 ≤ y.val) ∨ (9 ≤ x.val ∧ y.val = 8)) := by omega
  rw [ite_eq_right hne, ite_eq_right hno1, ite_eq_left h]

private theorem ce70Edge_of_neg {x y : Fin 35} (hne : x ≠ y)
    (hno1 : ¬ ((x.val < 7 ∧ y.val < 7) ∨ (x.val < 7 ∧ y.val = 8) ∨ (y.val < 7 ∧ x.val = 8) ∨
      (x.val < 2 ∧ y.val = 7) ∨ (y.val < 2 ∧ x.val = 7) ∨
      (x.val = 8 ∧ 9 ≤ y.val) ∨ (9 ≤ x.val ∧ y.val = 8)))
    (hno2 : ¬ ((2 ≤ x.val ∧ x.val < 7 ∧ y.val = 7) ∨ (2 ≤ y.val ∧ y.val < 7 ∧ x.val = 7) ∨
      (x.val = 7 ∧ y.val = 8) ∨ (x.val = 8 ∧ y.val = 7))) :
    ce70Instance.edge x y = CCCLabel.neg := by
  change ce70Edge x y = _; unfold ce70Edge
  rw [ite_eq_right hne, ite_eq_right hno1, ite_eq_right hno2]

private def ce70Opt : ChromaticClustering (Fin 35) (Fin 2) where
  val x y :=
    if x = y then CCCLabel.diag
    else if x.val < 9 ∧ y.val < 9 then CCCLabel.color 0
    else CCCLabel.neg
  symm x y := by
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, Ne.symm hxy, ↓reduceIte, and_comm]
  eq_diag_iff x y := by
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]; split_ifs <;> simp
  color_trans x y c h w hwu hwv := by
    have hxy : x ≠ y := by rintro rfl; simp at h
    simp only [hxy, ↓reduceIte] at h
    split_ifs at h with hlt
    · injection h with hc; subst hc
      simp only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte]
      by_cases hw : w.val < 9
      · simp [hlt.1, hlt.2, hw]
      · simp [hw]

private theorem ce70Opt_val_of_lt9 {x y : Fin 35} (hne : x ≠ y) (hx : x.val < 9) (hy : y.val < 9) :
    ce70Opt.val x y = CCCLabel.color 0 := by
  change (if x = y then _ else if x.val < 9 ∧ y.val < 9 then _ else _) = _
  rw [ite_eq_right hne, ite_eq_left ⟨hx, hy⟩]

private theorem ce70Opt_val_of_ge9 {x y : Fin 35} (hne : x ≠ y) (h : ¬ (x.val < 9 ∧ y.val < 9)) :
    ce70Opt.val x y = CCCLabel.neg := by
  change (if x = y then _ else if x.val < 9 ∧ y.val < 9 then _ else _) = _
  rw [ite_eq_right hne, ite_eq_right h]

private theorem ce70_d0_opt (x : Fin 35) :
    d0 (ce70Instance.row x) (ce70Opt.row x) =
      if x.val < 2 then 0
      else if x.val < 7 then 1
      else if x.val = 7 then 6
      else if x.val = 8 then 27
      else 1 := by
  rw [d0_eq_card_filter]
  by_cases h1 : x.val < 2
  · rw [ite_eq_left h1]
    have hset : Finset.univ.filter
        (fun y : Fin 35 ↦ ce70Instance.row x y ≠ ce70Opt.row x y) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_not]
      change ce70Instance.edge x y = ce70Opt.val x y
      by_cases hxy : x = y
      · subst hxy; simp
      · by_cases hy9 : y.val < 9
        · rw [ce70Edge_of_c0 hxy (by omega), ce70Opt_val_of_lt9 hxy (by omega) hy9]
        · rw [ce70Edge_of_neg hxy (by omega) (by omega), ce70Opt_val_of_ge9 hxy (by omega)]
    rw [hset, Finset.card_empty]
  · rw [ite_eq_right h1]
    by_cases h2 : x.val < 7
    · rw [ite_eq_left h2]
      have hset : Finset.univ.filter
          (fun y : Fin 35 ↦ ce70Instance.row x y ≠ ce70Opt.row x y) = {⟨7, by decide⟩} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        change ce70Instance.edge x y ≠ ce70Opt.val x y ↔ y = ⟨7, by decide⟩
        by_cases hy7 : y = ⟨7, by decide⟩
        · subst hy7
          have hxy : x ≠ ⟨7, by decide⟩ := fun heq ↦ by
            have := congrArg Fin.val heq; simp at this; omega
          rw [ce70Edge_of_c1 hxy (by simp; omega), ce70Opt_val_of_lt9 hxy (by omega) (by simp)]
          exact ⟨fun _ ↦ rfl, fun _ ↦ color0_ne_color1.symm⟩
        · simp only [hy7, iff_false, not_not]
          have hyv : y.val ≠ 7 := fun h ↦ hy7 (Fin.ext h)
          by_cases hxy : x = y
          · subst hxy; simp
          · by_cases hy9 : y.val < 9
            · rw [ce70Edge_of_c0 hxy (by omega), ce70Opt_val_of_lt9 hxy (by omega) hy9]
            · rw [ce70Edge_of_neg hxy (by omega) (by omega), ce70Opt_val_of_ge9 hxy (by omega)]
      rw [hset, Finset.card_singleton]
    · rw [ite_eq_right h2]
      by_cases h3 : x.val = 7
      · rw [ite_eq_left h3]
        have hset : Finset.univ.filter
            (fun y : Fin 35 ↦ ce70Instance.row x y ≠ ce70Opt.row x y) =
            Finset.univ.filter fun y : Fin 35 ↦ (2 ≤ y.val ∧ y.val < 7) ∨ y.val = 8 := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change ce70Instance.edge x y ≠ ce70Opt.val x y ↔ (2 ≤ y.val ∧ y.val < 7) ∨ y.val = 8
          by_cases hxy : x = y
          · subst hxy; simp [h3]
          · by_cases hy : (2 ≤ y.val ∧ y.val < 7) ∨ y.val = 8
            · rw [ce70Edge_of_c1 hxy (by omega), ce70Opt_val_of_lt9 hxy (by omega) (by omega)]
              exact ⟨fun _ ↦ hy, fun _ ↦ color0_ne_color1.symm⟩
            · simp only [hy, iff_false, not_not]
              by_cases hy2 : y.val < 2
              · rw [ce70Edge_of_c0 hxy (by omega), ce70Opt_val_of_lt9 hxy (by omega) (by omega)]
              · have hyv : y.val ≠ 7 := fun h ↦ hxy (Fin.ext (h3.trans h.symm))
                rw [ce70Edge_of_neg hxy (by omega) (by omega), ce70Opt_val_of_ge9 hxy (by omega)]
        rw [hset]; decide
      · rw [ite_eq_right h3]
        by_cases h4 : x.val = 8
        · rw [ite_eq_left h4]
          have hset : Finset.univ.filter
              (fun y : Fin 35 ↦ ce70Instance.row x y ≠ ce70Opt.row x y) =
              Finset.univ.filter fun y : Fin 35 ↦ y.val = 7 ∨ 9 ≤ y.val := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change ce70Instance.edge x y ≠ ce70Opt.val x y ↔ y.val = 7 ∨ 9 ≤ y.val
            by_cases hxy : x = y
            · subst hxy; simp [h4]
            · by_cases hy7 : y.val = 7
              · rw [ce70Edge_of_c1 hxy (by omega), ce70Opt_val_of_lt9 hxy (by omega) (by omega)]
                exact ⟨fun _ ↦ Or.inl hy7, fun _ ↦ color0_ne_color1.symm⟩
              · by_cases hy9 : 9 ≤ y.val
                · rw [ce70Edge_of_c0 hxy (by omega), ce70Opt_val_of_ge9 hxy (by omega)]
                  exact ⟨fun _ ↦ Or.inr hy9, fun _ ↦ by simp⟩
                · have hyv : y.val ≠ 8 := fun h ↦ hxy (Fin.ext (h4.trans h.symm))
                  rw [ce70Edge_of_c0 hxy (by omega), ce70Opt_val_of_lt9 hxy (by omega) (by omega)]
                  simp [hy7, hy9]
          rw [hset]; decide
        · rw [ite_eq_right h4]
          have hset : Finset.univ.filter
              (fun y : Fin 35 ↦ ce70Instance.row x y ≠ ce70Opt.row x y) = {⟨8, by decide⟩} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            change ce70Instance.edge x y ≠ ce70Opt.val x y ↔ y = ⟨8, by decide⟩
            by_cases hy8 : y = ⟨8, by decide⟩
            · subst hy8
              have hxy : x ≠ ⟨8, by decide⟩ := fun heq ↦ h4 (congrArg Fin.val heq)
              rw [ce70Edge_of_c0 hxy (by simp; omega), ce70Opt_val_of_ge9 hxy (by simp; omega)]
              exact ⟨fun _ ↦ rfl, fun _ ↦ by simp⟩
            · simp only [hy8, iff_false, not_not]
              have hyv : y.val ≠ 8 := fun h ↦ hy8 (Fin.ext h)
              by_cases hxy : x = y
              · subst hxy; simp
              · rw [ce70Edge_of_neg hxy (by omega) (by omega), ce70Opt_val_of_ge9 hxy (by omega)]
          rw [hset, Finset.card_singleton]

private theorem ce70_obj_opt : obj ce70Instance ce70Opt = 32 := by
  have h2 : 2 * obj ce70Instance ce70Opt = 64 := by
    rw [two_mul_obj]
    simp_rw [ce70_d0_opt]
    decide
  omega

private theorem ce70_pos_deg (x : Fin 35) :
    (Finset.univ.filter fun y : Fin 35 ↦ y ≠ x ∧ ce70Instance.edge x y ≠ CCCLabel.neg).card =
      if x.val < 7 then 8
      else if x.val = 7 then 8
      else if x.val = 8 then 34
      else 1 := by
  by_cases h1 : x.val < 7
  · rw [ite_eq_left h1]
    have hset : (Finset.univ.filter fun y : Fin 35 ↦
        y ≠ x ∧ ce70Instance.edge x y ≠ CCCLabel.neg) =
        (Finset.univ.filter fun y : Fin 35 ↦ y.val < 9).erase x := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [ne_eq, hyx, not_false_eq_true, true_and]
        by_cases hy9 : y.val < 9
        · simp only [hy9, iff_true]
          by_cases hc1 : 2 ≤ x.val ∧ y.val = 7
          · rw [ce70Edge_of_c1 (Ne.symm hyx) (by omega)]; simp
          · rw [ce70Edge_of_c0 (Ne.symm hyx) (by omega)]; simp
        · rw [ce70Edge_of_neg (Ne.symm hyx) (by omega) (by omega)]
          simp [hy9]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ x, by omega⟩)]
    have h9 : (Finset.univ.filter fun y : Fin 35 ↦ y.val < 9).card = 9 := by decide
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : x.val = 7
    · rw [ite_eq_left h2]
      have hset : (Finset.univ.filter fun y : Fin 35 ↦
          y ≠ x ∧ ce70Instance.edge x y ≠ CCCLabel.neg) =
          Finset.univ.filter fun y : Fin 35 ↦ y.val < 7 ∨ y.val = 8 := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hyx : y = x
        · subst hyx; simp [h2]
        · simp only [ne_eq, hyx, not_false_eq_true, true_and]
          by_cases hy : y.val < 7 ∨ y.val = 8
          · simp only [hy, iff_true]
            by_cases hy2 : y.val < 2
            · rw [ce70Edge_of_c0 (Ne.symm hyx) (by omega)]; simp
            · rw [ce70Edge_of_c1 (Ne.symm hyx) (by omega)]; simp
          · have hyv : y.val ≠ 7 := fun h ↦ hyx (Fin.ext (h.trans h2.symm))
            rw [ce70Edge_of_neg (Ne.symm hyx) (by omega) (by omega)]; simp [hy]
      rw [hset]; decide
    · rw [ite_eq_right h2]
      by_cases h3 : x.val = 8
      · rw [ite_eq_left h3]
        have hset : (Finset.univ.filter fun y : Fin 35 ↦
            y ≠ x ∧ ce70Instance.edge x y ≠ CCCLabel.neg) = Finset.univ.erase x := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hyx : y = x
          · simp [hyx]
          · simp only [ne_eq, hyx, not_false_eq_true, true_and, iff_true]
            by_cases hy7 : y.val = 7
            · rw [ce70Edge_of_c1 (Ne.symm hyx) (by omega)]; simp
            · have hyv : y.val ≠ 8 := fun h ↦ hyx (Fin.ext (h.trans h3.symm))
              rw [ce70Edge_of_c0 (Ne.symm hyx) (by omega)]; simp
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      · rw [ite_eq_right h3]
        have hset : (Finset.univ.filter fun y : Fin 35 ↦
            y ≠ x ∧ ce70Instance.edge x y ≠ CCCLabel.neg) = {⟨8, by decide⟩} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hy8 : y = ⟨8, by decide⟩
          · subst hy8
            have hyx : (⟨8, by decide⟩ : Fin 35) ≠ x := fun h ↦ h3 (congrArg Fin.val h.symm)
            rw [ce70Edge_of_c0 (Ne.symm hyx) (by simp; omega)]
            exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨hyx, by simp⟩⟩
          · simp only [hy8, iff_false, not_and, not_not]
            intro hyx
            have hyv : y.val ≠ 8 := fun h ↦ hy8 (Fin.ext h)
            exact ce70Edge_of_neg (Ne.symm hyx) (by omega) (by omega)
        rw [hset, Finset.card_singleton]

private theorem ce70_obj_allSingletons :
    obj ce70Instance (ChromaticClustering.allSingletons (Fin 35) (Fin 2)) = 62 := by
  have hd0 : ∀ x : Fin 35, d0 (ce70Instance.row x)
      ((ChromaticClustering.allSingletons (Fin 35) (Fin 2)).row x) =
      (Finset.univ.filter fun y : Fin 35 ↦ y ≠ x ∧ ce70Instance.edge x y ≠ CCCLabel.neg).card := by
    intro x; rw [d0_eq_card_filter]; congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [CCCInstance.row_apply, ChromaticClustering.row_apply, ChromaticClustering.allSingletons_val]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  have h2 : 2 * obj ce70Instance (ChromaticClustering.allSingletons (Fin 35) (Fin 2)) = 124 := by
    rw [two_mul_obj]
    simp_rw [hd0, ce70_pos_deg]
    decide
  omega

private theorem ce70_opt_le (Ψ : ChromaticClustering (Fin 35) (Fin 2)) :
    32 ≤ obj ce70Instance Ψ := by
  suffices h64 : 64 ≤ 2 * obj ce70Instance Ψ by omega
  rw [two_mul_obj_eq_sum_pairs]
  set E := (Finset.univ : Finset (Fin 35 × Fin 35)).filter
    (fun p ↦ ce70Instance.edge p.1 p.2 ≠ Ψ.val p.1 p.2)
  set EA := E.filter fun p ↦ p.1.val < 9 ∧ p.2.val < 9
  set EB := E.filter fun p ↦ ¬ (p.1.val < 9 ∧ p.2.val < 9)
  have hE_eq : E.card = EA.card + EB.card := by
    have hunion : E = EA ∪ EB := by
      ext p; simp only [EA, EB, Finset.mem_union, Finset.mem_filter]
      by_cases h : p.1.val < 9 ∧ p.2.val < 9 <;> simp [h]
    have hdisj : Disjoint EA EB := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  let u : Fin 35 := ⟨7, by decide⟩
  let v : Fin 35 := ⟨8, by decide⟩
  let W : Finset (Fin 35) := Finset.univ.filter fun x ↦ x.val < 7
  let W0 : Finset (Fin 35) := Finset.univ.filter fun x ↦ x.val < 2
  let Wu : Finset (Fin 35) := Finset.univ.filter fun x ↦ x.val < 8
  let Wv : Finset (Fin 35) := Finset.univ.filter fun x ↦ x.val < 7 ∨ x.val = 8
  let R : Finset (Fin 35) := Finset.univ.filter fun x ↦ 9 ≤ x.val
  let D : Finset (Fin 35) := Ψ.clusterOf v
  let DR := D ∩ R
  let D_Wu := D ∩ Wu
  let R_out := R \ D
  have hR_card : R.card = 26 := by decide
  have hW_card : W.card = 7 := by decide
  have hW0_card : W0.card = 2 := by decide
  have hWv_card : Wv.card = 8 := by decide
  have hR_split : DR.card + R_out.card = 26 := by
    dsimp only [DR, R_out]
    have h := Finset.card_inter_add_card_sdiff R D
    rw [Finset.inter_comm] at h; omega
  let B1l := ({v} : Finset (Fin 35)) ×ˢ R_out
  let B1r := R_out ×ˢ ({v} : Finset (Fin 35))
  let B2 := (DR ×ˢ DR).filter fun p ↦ p.1 ≠ p.2
  let B3l := D_Wu ×ˢ DR
  let B3r := DR ×ˢ D_Wu
  have hB1l_sub : B1l ⊆ EB := by
    intro p hp
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    have hp1' : p.1 = v := Finset.mem_singleton.1 hp1
    rcases Finset.mem_sdiff.1 hp2 with ⟨hp2R, hp2D⟩
    have hp2v : 9 ≤ p.2.val := (Finset.mem_filter.1 hp2R).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩, by omega⟩
    have hne : v ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; simp [v] at this; omega
    have hφ : ce70Instance.edge p.1 p.2 = CCCLabel.color 0 := by
      rw [hp1']; exact ce70Edge_of_c0 hne (by simp [v]; omega)
    have hΨ : Ψ.val p.1 p.2 = CCCLabel.neg := by
      rw [hp1']; by_contra hne'
      exact hp2D ((Ψ.mem_clusterOf v p.2).2 ((Ψ.sameCluster_iff v p.2).2 hne'))
    rw [hφ, hΨ]; simp
  have hB1r_sub : B1r ⊆ EB := by
    intro p hp
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    have hp' : p.swap ∈ B1l := Finset.mem_product.2 ⟨hp2, hp1⟩
    have hswap := hB1l_sub hp'
    simp only [EB, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
      Prod.snd_swap] at hswap ⊢
    exact ⟨by rw [ce70Instance.symm, Ψ.symm]; exact hswap.1, by tauto⟩
  have hB2_sub : B2 ⊆ EB := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hprod, hne⟩
    rcases Finset.mem_product.1 hprod with ⟨hp1, hp2⟩
    have h1D : p.1 ∈ D := (Finset.mem_inter.1 hp1).1
    have h1R : 9 ≤ p.1.val := (Finset.mem_filter.1 (Finset.mem_inter.1 hp1).2).2
    have h2D : p.2 ∈ D := (Finset.mem_inter.1 hp2).1
    have h2R : 9 ≤ p.2.val := (Finset.mem_filter.1 (Finset.mem_inter.1 hp2).2).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩, by omega⟩
    have hφ : ce70Instance.edge p.1 p.2 = CCCLabel.neg :=
      ce70Edge_of_neg hne (by omega) (by omega)
    have hΨ : Ψ.val p.1 p.2 ≠ CCCLabel.neg :=
      (Ψ.sameCluster_iff p.1 p.2).1
        (Ψ.sameCluster_trans (Ψ.sameCluster_symm ((Ψ.mem_clusterOf v p.1).1 h1D))
          ((Ψ.mem_clusterOf v p.2).1 h2D))
    rw [hφ]; exact hΨ.symm
  have hB3l_sub : B3l ⊆ EB := by
    intro p hp
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    have h1D : p.1 ∈ D := (Finset.mem_inter.1 hp1).1
    have h1W : p.1.val < 8 := (Finset.mem_filter.1 (Finset.mem_inter.1 hp1).2).2
    have h2D : p.2 ∈ D := (Finset.mem_inter.1 hp2).1
    have h2R : 9 ≤ p.2.val := (Finset.mem_filter.1 (Finset.mem_inter.1 hp2).2).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩, by omega⟩
    have hne : p.1 ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; omega
    have hφ : ce70Instance.edge p.1 p.2 = CCCLabel.neg :=
      ce70Edge_of_neg hne (by omega) (by omega)
    have hΨ : Ψ.val p.1 p.2 ≠ CCCLabel.neg :=
      (Ψ.sameCluster_iff p.1 p.2).1
        (Ψ.sameCluster_trans (Ψ.sameCluster_symm ((Ψ.mem_clusterOf v p.1).1 h1D))
          ((Ψ.mem_clusterOf v p.2).1 h2D))
    rw [hφ]; exact hΨ.symm
  have hB3r_sub : B3r ⊆ EB := by
    intro p hp
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    have hp' : p.swap ∈ B3l := Finset.mem_product.2 ⟨hp2, hp1⟩
    have hswap := hB3l_sub hp'
    simp only [EB, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
      Prod.snd_swap] at hswap ⊢
    exact ⟨by rw [ce70Instance.symm, Ψ.symm]; exact hswap.1, by tauto⟩
  have hB_card : B1l.card + B1r.card + B2.card + B3l.card + B3r.card ≤ EB.card := by
    have hdisj_all :
        Disjoint B1l B1r ∧ Disjoint (B1l ∪ B1r) B2 ∧ Disjoint (B1l ∪ B1r ∪ B2) B3l ∧
        Disjoint (B1l ∪ B1r ∪ B2 ∪ B3l) B3r := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro p h1 h2
      · simp only [B1l, B1r, R_out, R, v, Finset.mem_product, Finset.mem_singleton,
          Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have := congrArg Fin.val h1.1; simp at this; omega
      · simp only [B1l, B1r, B2, DR, R_out, R, v, Finset.mem_union, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1 h2
        rcases h1 with ⟨h1a, _⟩ | ⟨_, h1b⟩
        · have := congrArg Fin.val h1a; simp at this; omega
        · have := congrArg Fin.val h1b; simp at this; omega
      · simp only [B1l, B1r, B2, B3l, D_Wu, Wu, DR, R_out, R, v, Finset.mem_union,
          Finset.mem_product, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_inter,
          Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with (⟨h1a, _⟩ | ⟨h1a, _⟩) | ⟨⟨h1a, _⟩, _⟩
        · have := congrArg Fin.val h1a; simp at this; omega
        · omega
        · omega
      · simp only [B1l, B1r, B2, B3l, B3r, D_Wu, Wu, DR, R_out, R, v, Finset.mem_union,
          Finset.mem_product, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_inter,
          Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with ((⟨_, h1b⟩ | ⟨_, h1b⟩) | ⟨⟨_, h1b⟩, _⟩) | ⟨_, h1b⟩
        · omega
        · have := congrArg Fin.val h1b; simp at this; omega
        · omega
        · omega
    have hsub : B1l ∪ B1r ∪ B2 ∪ B3l ∪ B3r ⊆ EB := by
      intro p hp; simp only [Finset.mem_union] at hp
      rcases hp with (((h | h) | h) | h) | h
      · exact hB1l_sub h
      · exact hB1r_sub h
      · exact hB2_sub h
      · exact hB3l_sub h
      · exact hB3r_sub h
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_all.2.2.2,
      Finset.card_union_of_disjoint hdisj_all.2.2.1,
      Finset.card_union_of_disjoint hdisj_all.2.1,
      Finset.card_union_of_disjoint hdisj_all.1] at hc
    exact hc
  have hB2_eq : B2.card = DR.card * (DR.card - 1) := card_off_diag_filter DR
  have hEB_bound :
      2 * R_out.card + DR.card * (DR.card - 1) + 2 * D_Wu.card * DR.card ≤ EB.card := by
    have c1 : B1l.card = R_out.card := by simp [B1l]
    have c2 : B1r.card = R_out.card := by simp [B1r]
    have c3 : B3l.card = D_Wu.card * DR.card := Finset.card_product _ _
    have c4 : B3r.card = DR.card * D_Wu.card := Finset.card_product _ _
    linarith
  have hEB_ge50 : 50 ≤ EB.card := by
    have hquad : 50 ≤ 2 * R_out.card + DR.card * (DR.card - 1) := by
      rcases h : DR.card with _ | _ | _ | k
      · omega
      · omega
      · omega
      · have hmul : 2 * (k + 3) ≤ (k + 3) * (k + 2) := by nlinarith
        have hsub : k + 1 + 1 + 1 - 1 = k + 2 := by omega
        have hadd : k + 1 + 1 + 1 = k + 3 := by omega
        rw [hsub, hadd]
        omega
    omega
  have hEB_ge52_of_pos : 1 ≤ D_Wu.card → 52 ≤ EB.card := by
    intro hs
    have : 2 * DR.card ≤ 2 * D_Wu.card * DR.card := by nlinarith
    omega
  by_cases hcol1 : ∃ w ∈ Wv, Ψ.val u w = CCCLabel.color 1
  · rcases hcol1 with ⟨w₀, hw₀Wv, hw₀⟩
    let Eu := Ψ.clusterOf u
    let Ew := Eu ∩ Wv
    let Ew_out := Wv \ Eu
    have hm1 : 1 ≤ Ew.card := Finset.card_pos.2 ⟨w₀, Finset.mem_inter.2
      ⟨(Ψ.mem_clusterOf u w₀).2 ((Ψ.sameCluster_iff u w₀).2 (by rw [hw₀]; simp)), hw₀Wv⟩⟩
    have hEw_split : Ew.card + Ew_out.card = 8 := by
      dsimp only [Ew, Ew_out]
      have h := Finset.card_inter_add_card_sdiff Wv Eu
      rw [Finset.inter_comm] at h; omega
    have hEu_col : ∀ a ∈ Eu, ∀ b ∈ Eu, a ≠ b → Ψ.val a b = CCCLabel.color 1 := by
      intro a ha b hb hab
      have huw : u ≠ w₀ := fun heq ↦ by subst heq; simp at hw₀
      have h1 := Ψ.val_eq_of_sameCluster huw hab
        ((Ψ.sameCluster_iff u w₀).2 (by rw [hw₀]; simp))
        ((Ψ.mem_clusterOf u a).1 ha) ((Ψ.mem_clusterOf u b).1 hb)
      rw [← h1, hw₀]
    let A1 := (Ew ×ˢ Ew).filter fun p ↦ p.1 ≠ p.2
    let A2l := Ew ×ˢ Ew_out
    let A2r := Ew_out ×ˢ Ew
    let A3l := ({u} : Finset (Fin 35)) ×ˢ W0
    let A3r := W0 ×ˢ ({u} : Finset (Fin 35))
    have hWv_col0 : ∀ x ∈ Wv, ∀ y ∈ Wv, x ≠ y → ce70Instance.edge x y = CCCLabel.color 0 := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      have hne_val : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
      exact ce70Edge_of_c0 hxy (by omega)
    have hA1_sub : A1 ⊆ EA := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hprod, hne⟩
      rcases Finset.mem_product.1 hprod with ⟨hp1, hp2⟩
      have h1Wv := (Finset.mem_inter.1 hp1).2
      have h2Wv := (Finset.mem_inter.1 hp2).2
      have h1v := (Finset.mem_filter.1 h1Wv).2
      have h2v := (Finset.mem_filter.1 h2Wv).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩, by omega⟩
      rw [hWv_col0 p.1 h1Wv p.2 h2Wv hne,
        hEu_col p.1 (Finset.mem_inter.1 hp1).1 p.2 (Finset.mem_inter.1 hp2).1 hne]
      exact color0_ne_color1
    have hA2l_sub : A2l ⊆ EA := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have h1Eu := (Finset.mem_inter.1 hp1).1
      have h1Wv := (Finset.mem_inter.1 hp1).2
      have h2Wv := (Finset.mem_sdiff.1 hp2).1
      have h2nEu := (Finset.mem_sdiff.1 hp2).2
      have h1v := (Finset.mem_filter.1 h1Wv).2
      have h2v := (Finset.mem_filter.1 h2Wv).2
      have hne : p.1 ≠ p.2 := fun h ↦ h2nEu (h ▸ h1Eu)
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩, by omega⟩
      have hΨ : Ψ.val p.1 p.2 = CCCLabel.neg := by
        by_contra hneg
        exact h2nEu ((Ψ.mem_clusterOf u p.2).2
          (Ψ.sameCluster_trans ((Ψ.mem_clusterOf u p.1).1 h1Eu) ((Ψ.sameCluster_iff _ _).2 hneg)))
      rw [hWv_col0 p.1 h1Wv p.2 h2Wv hne, hΨ]; simp
    have hA2r_sub : A2r ⊆ EA := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp' : p.swap ∈ A2l := Finset.mem_product.2 ⟨hp2, hp1⟩
      have hswap := hA2l_sub hp'
      simp only [EA, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hswap ⊢
      exact ⟨by rw [ce70Instance.symm, Ψ.symm]; exact hswap.1, hswap.2.2, hswap.2.1⟩
    have hA3l_sub : A3l ⊆ EA := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp1u : p.1 = u := Finset.mem_singleton.1 hp1
      have h2v : p.2.val < 2 := (Finset.mem_filter.1 hp2).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩,
        by rw [hp1u]; simp [u]; omega⟩
      rw [hp1u]
      have hne : u ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; simp [u] at this; omega
      rw [ce70Edge_of_c0 hne (by simp [u]; omega)]
      by_cases h2Eu : p.2 ∈ Eu
      · rw [hEu_col u (Ψ.self_mem_clusterOf u) p.2 h2Eu hne]; exact color0_ne_color1
      · have hΨ : Ψ.val u p.2 = CCCLabel.neg := by
          by_contra hneg; exact h2Eu ((Ψ.mem_clusterOf u p.2).2 ((Ψ.sameCluster_iff _ _).2 hneg))
        rw [hΨ]; simp
    have hA3r_sub : A3r ⊆ EA := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp' : p.swap ∈ A3l := Finset.mem_product.2 ⟨hp2, hp1⟩
      have hswap := hA3l_sub hp'
      simp only [EA, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hswap ⊢
      exact ⟨by rw [ce70Instance.symm, Ψ.symm]; exact hswap.1, hswap.2.2, hswap.2.1⟩
    have hA_card : A1.card + A2l.card + A2r.card + A3l.card + A3r.card ≤ EA.card := by
      have hdisj_all :
          Disjoint A1 A2l ∧ Disjoint (A1 ∪ A2l) A2r ∧ Disjoint (A1 ∪ A2l ∪ A2r) A3l ∧
          Disjoint (A1 ∪ A2l ∪ A2r ∪ A3l) A3r := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro p h1 h2
        · simp only [A1, A2l, Ew, Ew_out, Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
            Finset.mem_sdiff] at h1 h2
          exact h2.2.2 h1.1.2.1
        · simp only [A1, A2l, A2r, Ew, Ew_out, Finset.mem_union, Finset.mem_filter,
            Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at h1 h2
          rcases h1 with ⟨⟨h1a, _⟩, _⟩ | ⟨h1a, _⟩
          · exact h2.1.2 h1a.1
          · exact h2.1.2 h1a.1
        · simp only [A1, A2l, A2r, A3l, Ew, Ew_out, Wv, u, Finset.mem_union, Finset.mem_filter,
            Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton,
            Finset.mem_univ, true_and] at h1 h2
          have hu := congrArg Fin.val h2.1; simp at hu
          rcases h1 with (⟨⟨⟨_, h1a⟩, _⟩, _⟩ | ⟨⟨_, h1a⟩, _⟩) | ⟨⟨h1a, _⟩, _⟩ <;> omega
        · simp only [A1, A2l, A2r, A3l, A3r, Ew, Ew_out, Wv, W0, u, Finset.mem_union,
            Finset.mem_filter, Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff,
            Finset.mem_singleton, Finset.mem_univ, true_and] at h1 h2
          have hu := congrArg Fin.val h2.2; simp at hu
          rcases h1 with ((⟨⟨_, ⟨_, h1b⟩⟩, _⟩ | ⟨_, ⟨h1b, _⟩⟩) | ⟨_, ⟨_, h1b⟩⟩) | ⟨_, h1b⟩ <;> omega
      have hsub : A1 ∪ A2l ∪ A2r ∪ A3l ∪ A3r ⊆ EA := by
        intro p hp; simp only [Finset.mem_union] at hp
        rcases hp with (((h | h) | h) | h) | h
        · exact hA1_sub h
        · exact hA2l_sub h
        · exact hA2r_sub h
        · exact hA3l_sub h
        · exact hA3r_sub h
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_all.2.2.2,
        Finset.card_union_of_disjoint hdisj_all.2.2.1,
        Finset.card_union_of_disjoint hdisj_all.2.1,
        Finset.card_union_of_disjoint hdisj_all.1] at hc
      exact hc
    have hA1_eq : A1.card = Ew.card * (Ew.card - 1) := card_off_diag_filter Ew
    have hA2l_eq : A2l.card = Ew.card * Ew_out.card := Finset.card_product _ _
    have hA2r_eq : A2r.card = Ew_out.card * Ew.card := Finset.card_product _ _
    have hA3l_eq : A3l.card = 2 := by simp [A3l, hW0_card]
    have hA3r_eq : A3r.card = 2 := by simp [A3r, hW0_card]
    have hEA_ge18 : 18 ≤ EA.card := by
      have hq : 14 ≤ Ew.card * (Ew.card - 1) + 2 * (Ew.card * Ew_out.card) := by
        have hm8 : Ew.card ≤ 8 := by omega
        have h1 : Ew.card * (Ew.card - 1) + 2 * (Ew.card * (8 - Ew.card)) ≥ 14 := by
          interval_cases Ew.card <;> decide
        have heq : Ew_out.card = 8 - Ew.card := by omega
        rw [heq]; exact h1
      linarith
    omega
  · push Not at hcol1
    let C1 : Finset (Fin 35) := Finset.univ.filter fun x ↦ (2 ≤ x.val ∧ x.val < 7) ∨ x.val = 8
    have hC1_card : C1.card = 6 := by decide
    let U1l := ({u} : Finset (Fin 35)) ×ˢ C1
    let U1r := C1 ×ˢ ({u} : Finset (Fin 35))
    have hU1l_sub : U1l ⊆ EA := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp1u : p.1 = u := Finset.mem_singleton.1 hp1
      have hp2c := (Finset.mem_filter.1 hp2).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩,
        by rw [hp1u]; simp [u]; omega⟩
      rw [hp1u]
      have hne : u ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; simp [u] at this; omega
      rw [ce70Edge_of_c1 hne (by simp [u]; omega)]
      exact (hcol1 p.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)).symm
    have hU1r_sub : U1r ⊆ EA := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp' : p.swap ∈ U1l := Finset.mem_product.2 ⟨hp2, hp1⟩
      have hswap := hU1l_sub hp'
      simp only [EA, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hswap ⊢
      exact ⟨by rw [ce70Instance.symm, Ψ.symm]; exact hswap.1, hswap.2.2, hswap.2.1⟩
    have hdisjU : Disjoint U1l U1r := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [U1l, U1r, C1, u, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      have := congrArg Fin.val h1.1; simp at this; omega
    by_cases hs : 1 ≤ D_Wu.card
    · have hEB52 := hEB_ge52_of_pos hs
      have hEA12 : 12 ≤ EA.card := by
        have hc := Finset.card_le_card (Finset.union_subset hU1l_sub hU1r_sub)
        rw [Finset.card_union_of_disjoint hdisjU] at hc
        simp only [U1l, U1r, Finset.card_product, Finset.card_singleton, one_mul, mul_one,
          hC1_card] at hc
        omega
      omega
    · have hDW_empty : ∀ w ∈ W, w ∉ D := by
        intro w hw hwD
        have hmem : w ∈ D_Wu := Finset.mem_inter.2 ⟨hwD,
          Finset.mem_filter.2 ⟨Finset.mem_univ w, by have := (Finset.mem_filter.1 hw).2; omega⟩⟩
        have : 1 ≤ D_Wu.card := Finset.card_pos.2 ⟨w, hmem⟩
        omega
      let V1l := ({v} : Finset (Fin 35)) ×ˢ W
      let V1r := W ×ˢ ({v} : Finset (Fin 35))
      have hV1l_sub : V1l ⊆ EA := by
        intro p hp
        rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
        have hp1v : p.1 = v := Finset.mem_singleton.1 hp1
        have hp2w : p.2.val < 7 := (Finset.mem_filter.1 hp2).2
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩,
          by rw [hp1v]; simp [v]; omega⟩
        rw [hp1v]
        have hne : v ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; simp [v] at this; omega
        rw [ce70Edge_of_c0 hne (by simp [v]; omega)]
        have hΨ : Ψ.val v p.2 = CCCLabel.neg := by
          by_contra hneg
          exact hDW_empty p.2 hp2 ((Ψ.mem_clusterOf v p.2).2 ((Ψ.sameCluster_iff v p.2).2 hneg))
        rw [hΨ]; simp
      have hV1r_sub : V1r ⊆ EA := by
        intro p hp
        rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
        have hp' : p.swap ∈ V1l := Finset.mem_product.2 ⟨hp2, hp1⟩
        have hswap := hV1l_sub hp'
        simp only [EA, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
          Prod.snd_swap] at hswap ⊢
        exact ⟨by rw [ce70Instance.symm, Ψ.symm]; exact hswap.1, hswap.2.2, hswap.2.1⟩
      have hdisj_UV : Disjoint (U1l ∪ U1r) V1l ∧ Disjoint (U1l ∪ U1r ∪ V1l) V1r := by
        refine ⟨?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro p h1 h2
        · simp only [U1l, U1r, V1l, C1, W, u, v, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hv := congrArg Fin.val h2.1; simp at hv
          rcases h1 with ⟨h1a, _⟩ | ⟨_, h1b⟩
          · have hu := congrArg Fin.val h1a; simp at hu; omega
          · have hu := congrArg Fin.val h1b; simp at hu; omega
        · simp only [U1l, U1r, V1l, V1r, C1, W, u, v, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hv := congrArg Fin.val h2.2; simp at hv
          rcases h1 with (⟨h1a, _⟩ | ⟨_, h1b⟩) | ⟨h1a, _⟩
          · have hu := congrArg Fin.val h1a; simp at hu; omega
          · have hu := congrArg Fin.val h1b; simp at hu; omega
          · have hv' := congrArg Fin.val h1a; simp at hv'; omega
      have hEA26 : 26 ≤ EA.card := by
        have hsub : U1l ∪ U1r ∪ V1l ∪ V1r ⊆ EA := by
          intro p hp; simp only [Finset.mem_union] at hp
          rcases hp with ((h | h) | h) | h
          · exact hU1l_sub h
          · exact hU1r_sub h
          · exact hV1l_sub h
          · exact hV1r_sub h
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_UV.2, Finset.card_union_of_disjoint hdisj_UV.1,
          Finset.card_union_of_disjoint hdisjU] at hc
        simp only [U1l, U1r, V1l, V1r, Finset.card_product, Finset.card_singleton, one_mul,
          mul_one, hC1_card, hW_card] at hc
        omega
      omega

/-- Counterexample to Lemma 70 (`main.tex:794-819`) and inequality `eq:phi1_ub1` (`main.tex:810`)
with color-specific normalized degrees `w_u^c`, verified under all standing hypotheses of Section
4.1 (`IsOptimal φ Φ*`, `obj φ Φ3 ≤ 3 * opt φ`, `Φp = constructAtoms φ Φ3 (1 / 10)`,
`Φ₁* = conceptualSplit1 φ Φp (1 / 10) Φ*`). Repaired in `Preclustering.lean` via `posWeight` and
`repaired_lemma70`. -/
theorem lemma70_colorSpecific_counterexample :
    ∃ (φ : CCCInstance (Fin 35) (Fin 2)) (Φstar Φ3 : ChromaticClustering (Fin 35) (Fin 2))
      (u v : Fin 35),
      let ε : ℝ := 1 / 10
      let Φp := constructAtoms φ Φ3 (1 / 10)
      let Φ₁star := conceptualSplit1 φ Φp ε Φstar
      IsOptimal φ Φstar ∧
      obj φ Φ3 ≤ 3 * opt φ ∧
      Φ₁star.val u v = CCCLabel.color 0 ∧
      v ∉ Φp.clusterOf u ∧
      ¬ (colorDeg φ Φp 0 u > ε * colorDeg φ Φp 0 v) ∧
      4 * ((Φp.clusterOf u).card : ℝ) *
          (∑ y ∈ Φ₁star.clusterOf u \ Φp.clusterOf u, colorWeight φ Φp 0 u y) -
        2 * ((Φp.clusterOf u).card : ℝ) * ((Φ₁star.clusterOf u \ Φp.clusterOf u).card : ℝ) <
      ∑ x ∈ Φp.clusterOf u,
        ((d0K (Φp.clusterOf u) (φ.row x) ((splitAtom Φ₁star (Φp.clusterOf u)).row x) : ℝ) -
         (d0K (Φp.clusterOf u) (φ.row x) (Φ₁star.row x) : ℝ)) := by
  let u : Fin 35 := ⟨7, by decide⟩
  let v : Fin 35 := ⟨8, by decide⟩
  let Φ3 := ChromaticClustering.allSingletons (Fin 35) (Fin 2)
  refine ⟨ce70Instance, ce70Opt, Φ3, u, v, ?_⟩
  dsimp only
  have hΦp : constructAtoms ce70Instance Φ3 (1 / 10) = Φ3 :=
    constructAtoms_allSingletons ce70Instance (1 / 10)
  have hopt : IsOptimal ce70Instance ce70Opt := fun Ψ ↦ by
    rw [ce70_obj_opt]; exact ce70_opt_le Ψ
  have hopt_val : opt ce70Instance = 32 := by
    rw [← hopt.obj_eq_opt, ce70_obj_opt]
  have h3approx : obj ce70Instance Φ3 ≤ 3 * opt ce70Instance := by
    rw [ce70_obj_allSingletons, hopt_val]; omega
  have hno_split : ∀ K, ¬ canSplit1 ce70Instance Φ3 ce70Opt (1 / 10) K := by
    refine not_canSplit1_allSingletons_of_lt ce70Instance ce70Opt (1 / 10) fun x hsame ↦ ?_
    rcases hsame with ⟨w, hwx, hx_same⟩
    have hx9 : x.val < 9 := by
      by_contra hge
      rw [ChromaticClustering.sameCluster_iff] at hx_same
      exact hx_same (ce70Opt_val_of_ge9 (Ne.symm hwx) (by omega))
    rw [ce70_d0_opt x, ce70_pos_deg x]
    by_cases h1 : x.val < 2
    · have h7 : x.val < 7 := by omega
      simp [h1, h7]; norm_num
    · by_cases h2 : x.val < 7
      · simp [h1, h2]; norm_num
      · by_cases h3 : x.val = 7
        · simp [h3]; norm_num
        · have h4 : x.val = 8 := by omega
          simp [h4]; norm_num
  have hΦ₁ : conceptualSplit1 ce70Instance Φ3 (1 / 10) ce70Opt = ce70Opt :=
    conceptualSplit1_eq_self_of_no_split ce70Instance Φ3 ce70Opt (1 / 10) hno_split
  rw [hΦp, hΦ₁]
  have hu0_set : (Finset.univ.filter fun y : Fin 35 ↦ ce70Instance.edge u y = CCCLabel.color 0) =
      Finset.univ.filter fun y : Fin 35 ↦ y.val < 2 := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases huy : u = y
    · subst huy; simp [u]
    · by_cases hy2 : y.val < 2
      · rw [ce70Edge_of_c0 huy (by simp [u]; omega)]; simp [hy2]
      · by_cases hc1 : (2 ≤ y.val ∧ y.val < 7) ∨ y.val = 8
        · rw [ce70Edge_of_c1 huy (by simp [u]; omega)]
          exact ⟨fun h ↦ absurd h color0_ne_color1.symm, fun h ↦ absurd h hy2⟩
        · have hyv : y.val ≠ 7 := fun h ↦ huy (Fin.ext (by simp [u, h]))
          rw [ce70Edge_of_neg huy (by simp [u]; omega) (by simp [u]; omega)]; simp [hy2]
  have hv0_set : (Finset.univ.filter fun y : Fin 35 ↦ ce70Instance.edge v y = CCCLabel.color 0) =
      Finset.univ.filter fun y : Fin 35 ↦ y.val < 7 ∨ 9 ≤ y.val := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hvy : v = y
    · subst hvy; simp [v]
    · by_cases hy : y.val < 7 ∨ 9 ≤ y.val
      · rw [ce70Edge_of_c0 hvy (by simp [v]; omega)]; simp [hy]
      · have hyv : y.val ≠ 8 := fun h ↦ hvy (Fin.ext (by simp [v, h]))
        rw [ce70Edge_of_c1 hvy (by simp [v]; omega)]
        exact ⟨fun h ↦ absurd h color0_ne_color1.symm, fun h ↦ absurd h hy⟩
  refine ⟨hopt, h3approx, ce70Opt_val_of_lt9 (by decide) (by decide) (by decide),
    by rw [allSingletons_clusterOf]; decide, ?_, ?_⟩
  · rw [colorDeg_allSingletons, colorDeg_allSingletons, hu0_set, hv0_set]
    have hu0 : (Finset.univ.filter fun y : Fin 35 ↦ y.val < 2).card = 2 := by decide
    have hv0 : (Finset.univ.filter fun y : Fin 35 ↦ y.val < 7 ∨ 9 ≤ y.val).card = 33 := by decide
    rw [hu0, hv0]; norm_num
  · have hKu : Φ3.clusterOf u = {u} := allSingletons_clusterOf u
    have hCu : ce70Opt.clusterOf u = Finset.univ.filter fun y : Fin 35 ↦ y.val < 9 := by
      ext y; simp only [ChromaticClustering.mem_clusterOf, ChromaticClustering.sameCluster_iff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases huy : u = y
      · subst huy; simp [u]
      · by_cases hy9 : y.val < 9
        · rw [ce70Opt_val_of_lt9 huy (by decide) hy9]; simp [hy9]
        · rw [ce70Opt_val_of_ge9 huy (by omega)]; simp [hy9]
    rw [hKu, Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, d0K_singleton_splitAtom,
      d0K_singleton_eq_two_mul_d0, ce70_d0_opt u, ce70_pos_deg u, hCu]
    have hcard_sdiff : ((Finset.univ.filter fun y : Fin 35 ↦ y.val < 9) \ {u}).card = 8 := by decide
    have hsum_cw : ∑ y ∈ (Finset.univ.filter fun y : Fin 35 ↦ y.val < 9) \ {u},
        colorWeight ce70Instance Φ3 0 u y = 2 := by
      dsimp only [Φ3]
      simp_rw [colorWeight_allSingletons]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt : ((Finset.univ.filter fun y : Fin 35 ↦ y.val < 9) \ {u}).filter
          (fun y ↦ ce70Instance.edge u y = CCCLabel.color 0) =
          Finset.univ.filter fun y : Fin 35 ↦ y.val < 2 := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
          true_and]
        have hmem := (Finset.ext_iff.1 hu0_set y)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [hmem]
        constructor
        · exact fun h ↦ h.2
        · intro hy2
          refine ⟨⟨by omega, fun heq ↦ by subst heq; simp [u] at hy2⟩, hy2⟩
      rw [hflt]
      have hc : (Finset.univ.filter fun y : Fin 35 ↦ y.val < 2).card = 2 := by decide
      rw [hc]; norm_num
    rw [hcard_sdiff, hsum_cw]
    have hu_val : u.val = 7 := rfl
    simp only [hu_val]
    norm_num

/-! ### Counterexample 4: BSCLP infeasibility under `s ≤ r` (`main.tex:839, 855-862`) -/

/-- Counterexample to restricting the cluster-size index `s` in the bounded chromatic sub-cluster LP
(`main.tex:839, 855-862`) to `s ≤ r`: for every `r : ℕ`, on the monochromatic color-0 clique of
size `r + 1`, the unique optimal clustering `Φp` (which is also its own atom clustering) has a
single atom of size `r + 1 > r`, and no nonnegative assignment `y` indexed by `1 ≤ s ≤ r` can
simultaneously satisfy `vertex_one`, `cond:sLP_CCC_trans`, and `atom_preserve`. Repaired in
`BSCLP.lean` by allowing `1 ≤ s ≤ |V|` while keeping subset sizes `|S| ≤ r`. -/
theorem bsclp_size_le_r_infeasible_counterexample (r : ℕ) :
    ∃ (φ : CCCInstance (Fin (r + 1)) (Fin 1)) (Φp : ChromaticClustering (Fin (r + 1)) (Fin 1)),
      IsOptimal φ Φp ∧
      constructAtoms φ Φp (1 / 10) = Φp ∧
      (∀ u v : Fin (r + 1), u ≠ v → Φp.val u v = CCCLabel.color 0) ∧
      ¬ ∃ y : ℕ → Fin 1 → Finset (Fin (r + 1)) → ℝ,
        (∀ s c S, 0 ≤ y s c S) ∧
        (∀ u : Fin (r + 1), ∑ c : Fin 1, ∑ s ∈ Finset.Icc 1 r, y s c {u} = 1) ∧
        (∀ s ∈ Finset.Icc 1 r, ∀ (c : Fin 1) (u : Fin (r + 1)),
          (1 / (s : ℝ)) * ∑ v : Fin (r + 1), y s c {u, v} = y s c {u}) ∧
        (∀ u v : Fin (r + 1), u ≠ v → ∑ s ∈ Finset.Icc 1 r, y s 0 {u, v} = 1) := by
  let φ : CCCInstance (Fin (r + 1)) (Fin 1) :=
    { edge := fun u v ↦ if u = v then CCCLabel.diag else CCCLabel.color 0
      symm := fun u v ↦ by by_cases h : u = v <;> simp [h, Ne.symm]
      eq_diag_iff := fun u v ↦ by by_cases h : u = v <;> simp [h] }
  let Φp : ChromaticClustering (Fin (r + 1)) (Fin 1) :=
    { val := fun u v ↦ if u = v then CCCLabel.diag else CCCLabel.color 0
      symm := fun u v ↦ by by_cases h : u = v <;> simp [h, Ne.symm]
      eq_diag_iff := fun u v ↦ by by_cases h : u = v <;> simp [h]
      color_trans := fun u v c h w hwu hwv ↦ by
        have huv : u ≠ v := by rintro rfl; simp at h
        simp only [huv, ↓reduceIte] at h
        injection h with hc; subst hc
        simp [Ne.symm hwu, Ne.symm hwv] }
  have hobj0 : obj φ Φp = 0 := by
    have h2 : 2 * obj φ Φp = 0 := by
      rw [two_mul_obj]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [d0_eq_sum_ite_nat]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      change (if φ.edge u v ≠ Φp.val u v then 1 else 0) = 0
      simp [φ, Φp]
    omega
  have hopt : IsOptimal φ Φp := fun Ψ ↦ by rw [hobj0]; exact Nat.zero_le _
  have hatom : constructAtoms φ Φp (1 / 10) = Φp :=
    constructAtoms_eq_self_of_obj_eq_zero φ Φp (by norm_num) hobj0
  refine ⟨φ, Φp, hopt, hatom, fun u v huv ↦ by simp [Φp, huv], ?_⟩
  rintro ⟨y, hnn, hone, htrans, hatom_pres⟩
  let u₀ : Fin (r + 1) := ⟨0, Nat.succ_pos r⟩
  have hlhs : ∑ v : Fin (r + 1), ∑ s ∈ Finset.Icc 1 r, y s 0 {u₀, v} = (r + 1 : ℝ) := by
    have hpt : ∀ v : Fin (r + 1), ∑ s ∈ Finset.Icc 1 r, y s 0 {u₀, v} = 1 := by
      intro v
      by_cases hv : v = u₀
      · subst hv
        have hpair : ({u₀, u₀} : Finset (Fin (r + 1))) = {u₀} := Finset.pair_eq_singleton u₀
        rw [hpair]
        have h1 := hone u₀
        rw [Fin.sum_univ_one] at h1
        exact h1
      · exact hatom_pres u₀ v (Ne.symm hv)
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rfl
  have hrhs : ∑ v : Fin (r + 1), ∑ s ∈ Finset.Icc 1 r, y s 0 {u₀, v} ≤ (r : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ s ∈ Finset.Icc 1 r, ∑ v : Fin (r + 1), y s 0 {u₀, v}
        = ∑ s ∈ Finset.Icc 1 r, (s : ℝ) * y s 0 {u₀} := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hs_pos : (s : ℝ) ≠ 0 := by
            have := (Finset.mem_Icc.1 hs).1; positivity
          have ht := htrans s hs 0 u₀
          rw [one_div, inv_mul_eq_iff_eq_mul₀ hs_pos] at ht
          exact ht
      _ ≤ ∑ s ∈ Finset.Icc 1 r, (r : ℝ) * y s 0 {u₀} := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hsr : (s : ℝ) ≤ (r : ℝ) := Nat.cast_le.2 (Finset.mem_Icc.1 hs).2
          exact mul_le_mul_of_nonneg_right hsr (hnn s 0 {u₀})
      _ = (r : ℝ) * ∑ s ∈ Finset.Icc 1 r, y s 0 {u₀} := by rw [← Finset.mul_sum]
      _ = (r : ℝ) := by
          have h1 := hone u₀
          rw [Fin.sum_univ_one] at h1
          rw [h1, mul_one]
  linarith

end Papers.arxiv_2507_15417
