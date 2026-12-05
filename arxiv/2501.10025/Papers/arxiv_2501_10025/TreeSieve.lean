module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10025.Defs
import Mathlib.Data.List.Dedup
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Pruned Multistage Sieve Tree Construction and Packing/Covering Bounds

Formalizes the pre-data pruned packing-tree construction of the multistage sieve estimator and
its structural covering, packing, cardinality, and path-diameter bounds on `L2Member` and
`localPackingNumber` from `Defs`, proved under standard Lean axioms.

## Source correspondence
- Algorithm `alg:sieve_estimator_tree` (`main.tex:430-499`): `pruneList`, `PrunedSieveTree`,
  `buildPrunedSieveTree`.
- Lemma `lemma:Upper bound for the cardinality of the offspring` (`main.tex:527-529`):
  `prunedTree_level_isSeparated`, `prunedTree_level_cover`, `prunedTree_offspring_cover`,
  `prunedTree_offspring_card_le`.
- Step and path bounds in `main.tex:1010, 1027` (Lemma 3.3 of Prasadan & Neykov 2024):
  `prunedTree_offspring_dist_le`, `prunedTree_path_dist_le`, `prunedTree_indexPath_dist_le`.
- Lemma `lemma:Upper bound for the cardinality2` (`main.tex:531-533`):
  `prunedTree_level_ball_card_le`, `prunedTree_level_ball_card_le_two_mul`,
  `prunedTree_levelSet_inter_ball_encard_le`.

## Formalization Notes
None in this module.
-/

public section
open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2501_10025

/-! ### 1. Greedy $L_2(\mu)$ List Pruning -/
section GreedyPrune
variable {B : Type*} [MeasurableSpace B]

private lemma l2Norm_sub_comm (μ : Measure B) (f g : B → ℝ) :
    l2Norm μ (f - g) = l2Norm μ (g - f) := by rw [← l2Norm_neg μ (f - g), neg_sub]
private lemma l2Norm_sub_triangle {μ : Measure B} {f g h : B → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    l2Norm μ (f - h) ≤ l2Norm μ (f - g) + l2Norm μ (g - h) := by
  have h1 := l2Norm_add_le (hf.sub hg) (hg.sub hh)
  rwa [show (f - g) + (g - h) = f - h by ext x; simp] at h1
private noncomputable def l2SepBool (μ : Measure B) (r : ℝ) (u v : B → ℝ) : Bool :=
  @decide (r < l2Norm μ (u - v)) (Classical.propDecidable _)
private lemma l2SepBool_iff {μ : Measure B} {r : ℝ} {u v : B → ℝ} :
    l2SepBool μ r u v = true ↔ r < l2Norm μ (u - v) :=
  @decide_eq_true_iff _ (Classical.propDecidable _)
private noncomputable def pruneListAux (μ : Measure B) (r : ℝ) : ℕ → List (B → ℝ) → List (B → ℝ)
  | 0, _ | _ + 1, [] => []
  | fuel + 1, head :: tail => head :: pruneListAux μ r fuel (tail.filter (l2SepBool μ r head))
private lemma pruneListAux_eq_of_le (μ : Measure B) (r : ℝ) :
    ∀ {fuel₁ fuel₂ : ℕ} {Q : List (B → ℝ)}, Q.length ≤ fuel₁ → Q.length ≤ fuel₂ →
      pruneListAux μ r fuel₁ Q = pruneListAux μ r fuel₂ Q
  | 0, 0, _, _, _ | 0, _ + 1, [], _, _ | _ + 1, 0, [], _, _ | _ + 1, _ + 1, [], _, _ => rfl
  | 0, _ + 1, _ :: _, h₁, _ => by simp at h₁
  | _ + 1, 0, _ :: _, _, h₂ => by simp at h₂
  | _ + 1, _ + 1, head :: tail, h₁, h₂ => by
    simp only [pruneListAux, List.cons.injEq, true_and]
    have hfl := List.length_filter_le (l2SepBool μ r head) tail
    exact pruneListAux_eq_of_le μ r (hfl.trans (Nat.le_of_succ_le_succ h₁))
      (hfl.trans (Nat.le_of_succ_le_succ h₂))
/-- Greedy $L_2(\mu)$-pruning of a candidate list `Q` at radius `r`. -/
noncomputable def pruneList (μ : Measure B) (r : ℝ) (Q : List (B → ℝ)) : List (B → ℝ) :=
  pruneListAux μ r Q.length Q
@[simp] theorem pruneList_nil (μ : Measure B) (r : ℝ) : pruneList μ r [] = [] := by
  simp [pruneList, pruneListAux]
private lemma pruneList_cons (μ : Measure B) (r : ℝ) (head : B → ℝ) (tail : List (B → ℝ)) :
    pruneList μ r (head :: tail) = head :: pruneList μ r (tail.filter (l2SepBool μ r head)) := by
  simp only [pruneList, List.length_cons, pruneListAux, List.cons.injEq, true_and]
  exact pruneListAux_eq_of_le μ r (List.length_filter_le _ tail) le_rfl
/-- A nonempty candidate list prunes to a nonempty list. -/
theorem pruneList_ne_nil {μ : Measure B} {r : ℝ} {Q : List (B → ℝ)} (hQ : Q ≠ []) :
    pruneList μ r Q ≠ [] := by
  cases Q with
  | nil => exact absurd rfl hQ
  | cons head tail => simp [pruneList_cons]
/-- Every element retained by `pruneList` belongs to the input candidate list. -/
theorem mem_pruneList {μ : Measure B} {r : ℝ} {Q : List (B → ℝ)} {u : B → ℝ}
    (hu : u ∈ pruneList μ r Q) : u ∈ Q := by
  suffices ∀ fuel L, u ∈ pruneListAux μ r fuel L → u ∈ L from this Q.length Q hu
  intro fuel; induction fuel with
  | zero => simp [pruneListAux]
  | succ fuel ih =>
    rintro (_ | ⟨head, tail⟩) hL
    · simp [pruneListAux] at hL
    · exact (List.mem_cons.mp hL).elim (fun h ↦ h ▸ List.mem_cons_self)
        fun htail ↦ List.mem_cons_of_mem head (List.mem_of_mem_filter (ih _ htail))
/-- Ordered elements of `pruneList μ r Q` are pairwise strictly `r`-separated in `l2Norm μ`. -/
theorem pruneList_pairwise_sep (μ : Measure B) (r : ℝ) (Q : List (B → ℝ)) :
    List.Pairwise (fun u v ↦ r < l2Norm μ (u - v)) (pruneList μ r Q) := by
  suffices ∀ (fuel : ℕ) (L : List (B → ℝ)), L.length ≤ fuel →
      List.Pairwise (fun u v ↦ r < l2Norm μ (u - v)) (pruneListAux μ r fuel L) from
    this Q.length Q le_rfl
  intro fuel; induction fuel with
  | zero => simp [pruneListAux]
  | succ fuel ih =>
    rintro (_ | ⟨head, tail⟩) hlen
    · simp [pruneListAux]
    · rw [pruneListAux, List.pairwise_cons]
      have hfl : (tail.filter (l2SepBool μ r head)).length ≤ fuel :=
        (List.length_filter_le _ tail).trans (Nat.le_of_succ_le_succ hlen)
      refine ⟨fun v hv ↦ ?_, ih _ hfl⟩
      rw [pruneListAux_eq_of_le μ r hfl le_rfl] at hv
      exact l2SepBool_iff.mp (List.mem_filter.mp (mem_pruneList hv)).2
/-- Distinct indices in `pruneList μ r Q` are strictly `r`-separated in `l2Norm μ`. -/
theorem pruneList_getElem_sep {μ : Measure B} {r : ℝ} {Q : List (B → ℝ)}
    {i₁ i₂ : Fin (pruneList μ r Q).length} (hne : i₁ ≠ i₂) :
    r < l2Norm μ ((pruneList μ r Q)[i₁.1] - (pruneList μ r Q)[i₂.1]) := by
  have hpw := List.pairwise_iff_getElem.mp (pruneList_pairwise_sep μ r Q)
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hpw i₁.1 i₂.1 i₁.2 i₂.2 hlt
  · rw [l2Norm_sub_comm]; exact hpw i₂.1 i₁.1 i₂.2 i₁.2 hgt
/-- When `0 ≤ r`, `pruneList μ r Q` contains no duplicate functions. -/
theorem pruneList_nodup {μ : Measure B} {r : ℝ} (hr : 0 ≤ r) (Q : List (B → ℝ)) :
    (pruneList μ r Q).Nodup := by
  refine List.Pairwise.imp (fun {u v} (h : r < l2Norm μ (u - v)) heq ↦ ?_)
    (pruneList_pairwise_sep μ r Q)
  subst heq; simp only [sub_self, l2Norm_zero] at h; linarith
/-- Greedy pruning redirect: when `0 ≤ r`, every `x ∈ Q` lies within `r` of `pruneList μ r Q`. -/
theorem pruneList_exists_le {μ : Measure B} {r : ℝ} (hr : 0 ≤ r) {Q : List (B → ℝ)} {x : B → ℝ}
    (hx : x ∈ Q) : ∃ y ∈ pruneList μ r Q, l2Norm μ (y - x) ≤ r := by
  suffices ∀ (fuel : ℕ) (L : List (B → ℝ)), L.length ≤ fuel → x ∈ L →
      ∃ y ∈ pruneListAux μ r fuel L, l2Norm μ (y - x) ≤ r from this Q.length Q le_rfl hx
  intro fuel; induction fuel with
  | zero => rintro (_ | ⟨_, _⟩) hlen hxL <;> simp at hlen hxL
  | succ fuel ih =>
    rintro (_ | ⟨head, tail⟩) hlen hxL
    · cases hxL
    · rw [pruneListAux]
      rcases List.mem_cons.mp hxL with rfl | hxtail
      · exact ⟨x, List.mem_cons_self, by simpa [sub_self] using hr⟩
      · by_cases hle : l2Norm μ (head - x) ≤ r
        · exact ⟨head, List.mem_cons_self, hle⟩
        · have hxfilt : x ∈ tail.filter (l2SepBool μ r head) :=
            List.mem_filter.mpr ⟨hxtail, l2SepBool_iff.mpr (lt_of_not_ge hle)⟩
          obtain ⟨y, hy, hyx⟩ :=
            ih _ ((List.length_filter_le _ tail).trans (Nat.le_of_succ_le_succ hlen)) hxfilt
          exact ⟨y, List.mem_cons_of_mem head hy, hyx⟩
private lemma pruneList_exists_fin_le {μ : Measure B} {r : ℝ} (hr : 0 ≤ r) {Q : List (B → ℝ)}
    {x : B → ℝ} (hx : x ∈ Q) :
    ∃ idx : Fin (pruneList μ r Q).length, l2Norm μ ((pruneList μ r Q)[idx.1] - x) ≤ r := by
  obtain ⟨y, hy, hyx⟩ := pruneList_exists_le hr hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy; exact ⟨⟨k, hk⟩, hyx⟩
end GreedyPrune
/-! ### 2. Pruned Multistage Sieve Tree Structure and Concrete Construction -/
section TreeConstruction
variable {B : Type*} [MeasurableSpace B]
/-- Packing radius at level `j`: `d / c` at `j = 2` and `d / (2 ^ (j - 1) * c)` for `j ≠ 2`. -/
@[expose] noncomputable def sievePackRadius (d c : ℝ) (j : ℕ) : ℝ :=
  if j = 2 then d / c else d / (2 ^ (j - 1) * c)
@[simp] theorem sievePackRadius_two (d c : ℝ) : sievePackRadius d c 2 = d / c := rfl
theorem sievePackRadius_of_three_le (d c : ℝ) {j : ℕ} (hj : 3 ≤ j) :
    sievePackRadius d c j = d / (2 ^ (j - 1) * c) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
/-- Redirect slack radius at level `j`: `0` at `j = 2` and `d / (2 ^ (j - 1) * c)` for `j ≠ 2`. -/
@[expose] noncomputable def sievePruneSlack (d c : ℝ) (j : ℕ) : ℝ :=
  if j = 2 then 0 else d / (2 ^ (j - 1) * c)
@[simp] theorem sievePruneSlack_two (d c : ℝ) : sievePruneSlack d c 2 = 0 := rfl
theorem sievePruneSlack_of_three_le (d c : ℝ) {j : ℕ} (hj : 3 ≤ j) :
    sievePruneSlack d c j = d / (2 ^ (j - 1) * c) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
/-- Finite indexed layered tree produced by the pre-data packing and greedy-pruning stages of the
multistage sieve estimator up to depth `J_max`, rooted at `ν₁ ∈ F`. -/
structure PrunedSieveTree (μ : Measure B) (F : Set (B → ℝ)) (ν₁ : B → ℝ) (c : ℝ) (J_max : ℕ) where
  /-- Number of retained nodes at level `j`. -/
  levelCard : ℕ → ℕ
  /-- Retained node function at level `j` and index `i`. -/
  levelNode : (j : ℕ) → Fin (levelCard j) → B → ℝ
  /-- Number of offspring of parent `p` (at level `j - 1`) in level `j`. -/
  offspringCard : (j : ℕ) → Fin (levelCard (j - 1)) → ℕ
  /-- Level-`j` node indices of the offspring of parent `p` at level `j - 1`. -/
  offspringIdx :
    (j : ℕ) → (p : Fin (levelCard (j - 1))) → Fin (offspringCard j p) → Fin (levelCard j)
  /-- Pre-pruning maximal local packing list around parent `p` for level `j`. -/
  candList : (j : ℕ) → Fin (levelCard (j - 1)) → List (B → ℝ)
  /-- Tree depth is at least `1`. -/
  depth_pos : 1 ≤ J_max
  /-- Level `1` consists of a single root index. -/
  levelCard_one : levelCard 1 = 1
  /-- Every index at level `1` evaluates to the root density `ν₁`. -/
  levelNode_root : ∀ i : Fin (levelCard 1), levelNode 1 i = ν₁
  /-- Every active level `1 ≤ j ≤ J_max` is nonempty. -/
  levelCard_pos : ∀ j, 1 ≤ j → j ≤ J_max → 1 ≤ levelCard j
  /-- Every retained node at active levels `1 ≤ j ≤ J_max` belongs to `F`. -/
  levelNode_mem : ∀ j, 1 ≤ j → j ≤ J_max → ∀ i : Fin (levelCard j), levelNode j i ∈ F
  /-- Every parent has at least one offspring at active levels `2 ≤ j ≤ J_max`. -/
  offspringCard_pos : ∀ j, 2 ≤ j → j ≤ J_max → ∀ p, 1 ≤ offspringCard j p
  /-- Offspring index lists have no duplicate indices at active levels `2 ≤ j ≤ J_max`. -/
  offspringIdx_injective : ∀ j, 2 ≤ j → j ≤ J_max → ∀ p, Function.Injective (offspringIdx j p)
  /-- Deduplicated redirected offspring count never exceeds the candidate packing count. -/
  offspringCard_le_candLength :
    ∀ j, 2 ≤ j → j ≤ J_max → ∀ p, offspringCard j p ≤ (candList j p).length
  /-- Each candidate list is duplicate-free and contained in `F ∩ B_2(q_p, d / 2 ^ (j - 2))`. -/
  candList_nodup_and_mem : ∀ j, 2 ≤ j → j ≤ J_max → ∀ p : Fin (levelCard (j - 1)),
    (candList j p).Nodup ∧ ∀ x ∈ candList j p,
      x ∈ F ∧ l2Norm μ (x - levelNode (j - 1) p) ≤ l2Diam μ F / 2 ^ (j - 2)
  /-- Distinct candidate points around each parent are separated by `sievePackRadius d c j`. -/
  candList_sep : ∀ j, 2 ≤ j → j ≤ J_max → ∀ p : Fin (levelCard (j - 1)),
    ∀ x ∈ candList j p, ∀ y ∈ candList j p, x ≠ y →
      sievePackRadius (l2Diam μ F) c j < l2Norm μ (x - y)
  /-- Maximality of each parent's candidate packing inside `F ∩ B_2(q_p, d / 2 ^ (j - 2))`. -/
  candList_maximal : ∀ j, 2 ≤ j → j ≤ J_max → ∀ (p : Fin (levelCard (j - 1))) {f : B → ℝ},
    f ∈ F → l2Norm μ (f - levelNode (j - 1) p) ≤ l2Diam μ F / 2 ^ (j - 2) →
      ∃ x ∈ candList j p, l2Norm μ (f - x) ≤ sievePackRadius (l2Diam μ F) c j
  /-- Retained nodes at active levels `2 ≤ j ≤ J_max` are separated by `sievePackRadius d c j`. -/
  level_sep : ∀ j, 2 ≤ j → j ≤ J_max → ∀ i₁ i₂ : Fin (levelCard j), i₁ ≠ i₂ →
    sievePackRadius (l2Diam μ F) c j < l2Norm μ (levelNode j i₁ - levelNode j i₂)
  /-- Every candidate of `p` redirects to an offspring within `sievePruneSlack d c j`. -/
  cand_redirect : ∀ j, 2 ≤ j → j ≤ J_max → ∀ p : Fin (levelCard (j - 1)), ∀ x ∈ candList j p,
    ∃ k : Fin (offspringCard j p),
      l2Norm μ (levelNode j (offspringIdx j p k) - x) ≤ sievePruneSlack (l2Diam μ F) c j
  /-- Every offspring of `p` originates from some candidate of `p` within `sievePruneSlack`. -/
  offspring_from_cand : ∀ j, 2 ≤ j → j ≤ J_max →
    ∀ (p : Fin (levelCard (j - 1))) (k : Fin (offspringCard j p)), ∃ x ∈ candList j p,
      l2Norm μ (levelNode j (offspringIdx j p k) - x) ≤ sievePruneSlack (l2Diam μ F) c j
/-- Set of retained density functions at level `j` of a `PrunedSieveTree`. -/
def PrunedSieveTree.levelSet {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ} {c : ℝ} {J_max : ℕ}
    (T : PrunedSieveTree μ F ν₁ c J_max) (j : ℕ) : Set (B → ℝ) := Set.range (T.levelNode j)
lemma PrunedSieveTree.levelSet_def {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ} {c : ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ c J_max) (j : ℕ) :
    T.levelSet j = Set.range (T.levelNode j) := by rfl
@[simp] theorem PrunedSieveTree.mem_levelSet_iff {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ}
    {c : ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ c J_max) (j : ℕ) (g : B → ℝ) :
    g ∈ T.levelSet j ↔ ∃ i : Fin (T.levelCard j), T.levelNode j i = g := by rfl
/-- Set of offspring density functions of parent `p` at level `j` of a `PrunedSieveTree`. -/
def PrunedSieveTree.offspringSet {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ} {c : ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ c J_max) (j : ℕ) (p : Fin (T.levelCard (j - 1))) :
    Set (B → ℝ) := Set.range fun k ↦ T.levelNode j (T.offspringIdx j p k)
lemma PrunedSieveTree.offspringSet_def {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ} {c : ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ c J_max) (j : ℕ) (p : Fin (T.levelCard (j - 1))) :
    T.offspringSet j p = Set.range fun k ↦ T.levelNode j (T.offspringIdx j p k) := by rfl
@[simp] theorem PrunedSieveTree.mem_offspringSet_iff {μ : Measure B} {F : Set (B → ℝ)}
    {ν₁ : B → ℝ} {c : ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ c J_max) (j : ℕ)
    (p : Fin (T.levelCard (j - 1))) (g : B → ℝ) :
    g ∈ T.offspringSet j p ↔
      ∃ k : Fin (T.offspringCard j p), T.levelNode j (T.offspringIdx j p k) = g := by rfl
private lemma edist_le_toNNReal_iff {μ : Measure B} {u v : L2Member μ} {r : ℝ} (hr : 0 ≤ r) :
    edist u v ≤ (r.toNNReal : ℝ≥0∞) ↔ l2Norm μ (u.toFun - v.toFun) ≤ r := by
  rw [edist_dist, ENNReal.ofReal_eq_coe_nnreal dist_nonneg, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe, NNReal.coe_mk, Real.coe_toNNReal _ hr, dist_l2Member_eq]
private lemma toNNReal_lt_edist_iff {μ : Measure B} {u v : L2Member μ} {r : ℝ} (hr : 0 ≤ r) :
    (r.toNNReal : ℝ≥0∞) < edist u v ↔ r < l2Norm μ (u.toFun - v.toFun) := by
  rw [edist_dist, ENNReal.ofReal_eq_coe_nnreal dist_nonneg, ENNReal.coe_lt_coe,
    ← NNReal.coe_lt_coe, NNReal.coe_mk, Real.coe_toNNReal _ hr, dist_l2Member_eq]
private noncomputable def candPackingList (μ : Measure B) (F : Set (B → ℝ)) (ν₁ : B → ℝ)
    (c : ℝ) (j : ℕ) (q : B → ℝ) : List (B → ℝ) :=
  let U := Metric.maximalSeparatedSet (sievePackRadius (l2Diam μ F) c j).toNNReal
    (toL2MemSet μ (F ∩ l2ClosedBall μ q (l2Diam μ F / 2 ^ (j - 2))))
  @dite _ (U.Finite ∧ U.Nonempty) (Classical.propDecidable _)
    (fun hU ↦ hU.1.toFinset.toList.map L2Member.toFun) (fun _ ↦ [ν₁])
private lemma candPackingList_props {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (ν₁ : B → ℝ)
    {c : ℝ} (hc : 2 < c) {J_max : ℕ}
    (hfin : ∀ j, 2 ≤ j → j ≤ J_max →
      localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (2 * c) < ⊤)
    {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max) {q : B → ℝ} (hq : q ∈ F) :
    let L := candPackingList μ F ν₁ c j q
    1 ≤ L.length ∧ L.Nodup ∧
      (∀ x ∈ L, x ∈ F ∧ l2Norm μ (x - q) ≤ l2Diam μ F / 2 ^ (j - 2)) ∧
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → sievePackRadius (l2Diam μ F) c j < l2Norm μ (x - y)) ∧
      (∀ f ∈ F, l2Norm μ (f - q) ≤ l2Diam μ F / 2 ^ (j - 2) →
        ∃ x ∈ L, l2Norm μ (f - x) ≤ sievePackRadius (l2Diam μ F) c j) := by
  set d := l2Diam μ F; set rBall := d / 2 ^ (j - 2); set rSep := sievePackRadius d c j
  set A := toL2MemSet μ (F ∩ l2ClosedBall μ q rBall)
  set U := Metric.maximalSeparatedSet rSep.toNNReal A
  have hd0 : 0 ≤ d := l2Diam_nonneg μ F; have hc0 : 0 < c := by linarith
  have hrSep0 : 0 ≤ rSep := by dsimp [rSep, sievePackRadius]; split_ifs <;> positivity
  have hpack_lt : Metric.packingNumber rSep.toNNReal A < ⊤ := by
    rcases eq_or_lt_of_le hj2 with rfl | hj3
    · exact ((show Metric.packingNumber rSep.toNNReal A ≤ localPackingNumber μ F d c by
          rw [show rSep = d / c from sievePackRadius_two d c]
          exact le_iSup₂_of_le q hq (by simp [l2PackingNumber_def, A, rBall])).trans
        (localPackingNumber_mono_c F hd0 hc0 (by linarith : c ≤ 2 * c))).trans_lt
          (by simpa [d] using hfin 2 le_rfl hjJ)
    · have hEq : rSep = rBall / (2 * c) := by
        rw [show rSep = d / (2 ^ (j - 1) * c) from sievePackRadius_of_three_le d c hj3,
          show (2 : ℝ) ^ (j - 1) = 2 ^ (j - 2) * 2 by
            rw [show j - 1 = (j - 2) + 1 by omega, pow_succ], div_div]; ring
      exact (show Metric.packingNumber rSep.toNNReal A ≤ localPackingNumber μ F rBall (2 * c) by
        rw [hEq]; exact le_iSup₂_of_le q hq le_rfl).trans_lt (hfin j hj2 hjJ)
  have hAne : A.Nonempty := ⟨toL2Member μ q (memLp_two_of_mem_ambientDensityClass hα (hF hq)), hq,
    by simpa [sub_self] using (div_nonneg hd0 (by positivity) : 0 ≤ rBall)⟩
  have hU_encard : U.encard = Metric.packingNumber rSep.toNNReal A :=
    Metric.encard_maximalSeparatedSet hpack_lt.ne
  have hU : U.Finite ∧ U.Nonempty := ⟨Set.encard_ne_top_iff.mp (hU_encard.trans_lt hpack_lt).ne,
    Set.encard_pos.mp (hU_encard.symm ▸ Metric.packingNumber_pos_iff.mpr hAne)⟩
  have hL_eq : candPackingList μ F ν₁ c j q = hU.1.toFinset.toList.map L2Member.toFun := by
    simp [candPackingList, rBall, rSep, d, U, A, hU]
  have hmemL : ∀ x, x ∈ candPackingList μ F ν₁ c j q ↔ ∃ u ∈ U, u.toFun = x := fun x ↦ by
    rw [hL_eq, List.mem_map]; simp
  refine ⟨?_, ?_, fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_, fun f hf hfb ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hU.2; exact List.length_pos_of_mem ((hmemL _).mpr ⟨u, hu, rfl⟩)
  · rw [hL_eq]; exact (Finset.nodup_toList _).map fun u v huv ↦ by ext x; exact congrFun huv x
  · obtain ⟨u, huU, rfl⟩ := (hmemL x).mp hx; exact Metric.maximalSeparatedSet_subset huU
  · obtain ⟨u₁, hu₁U, rfl⟩ := (hmemL x).mp hx; obtain ⟨u₂, hu₂U, rfl⟩ := (hmemL y).mp hy
    exact (toNNReal_lt_edist_iff hrSep0).mp
      (Metric.isSeparated_maximalSeparatedSet hu₁U hu₂U fun h ↦ hne (congrArg L2Member.toFun h))
  · obtain ⟨u, huU, hudist⟩ := Metric.isCover_maximalSeparatedSet hpack_lt.ne
      (x := toL2Member μ f (memLp_two_of_mem_ambientDensityClass hα (hF hf))) ⟨hf, hfb⟩
    change edist _ u ≤ _ at hudist
    exact ⟨u.toFun, (hmemL _).mpr ⟨u, huU, rfl⟩, (edist_le_toNNReal_iff hrSep0).mp hudist⟩
private noncomputable def rawNodes (μ : Measure B) (F : Set (B → ℝ)) (ν₁ : B → ℝ) (c : ℝ)
    (J_max : ℕ) : ℕ → List (B → ℝ)
  | 0 | 1 => [ν₁]
  | 2 => if 2 ≤ J_max then candPackingList μ F ν₁ c 2 ν₁ else [ν₁]
  | m + 3 => if m + 3 ≤ J_max then
      pruneList μ (l2Diam μ F / (2 ^ ((m + 3) - 1) * c))
        ((rawNodes μ F ν₁ c J_max (m + 2)).flatMap fun q ↦ candPackingList μ F ν₁ c (m + 3) q)
    else [ν₁]
private lemma rawNodes_pos_and_mem {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ}
    (hν₁ : ν₁ ∈ F) {c : ℝ} (hc : 2 < c) {J_max : ℕ}
    (hfin : ∀ j, 2 ≤ j → j ≤ J_max →
      localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (2 * c) < ⊤) :
    ∀ j, 1 ≤ j → j ≤ J_max →
      1 ≤ (rawNodes μ F ν₁ c J_max j).length ∧ ∀ x ∈ rawNodes μ F ν₁ c J_max j, x ∈ F := by
  intro j hj1 hjJ; induction j with
  | zero => omega
  | succ k ih =>
    rcases k with _ | _ | m
    · simp [rawNodes, hν₁]
    · simp only [rawNodes, hjJ, ↓reduceIte]
      have hp := candPackingList_props hα hF ν₁ hc hfin le_rfl hjJ hν₁
      exact ⟨hp.1, fun x hx ↦ (hp.2.2.1 x hx).1⟩
    · obtain ⟨hprev_pos, hprev_mem⟩ := ih (by omega) (by omega)
      simp only [rawNodes, hjJ, ↓reduceIte]; set prev := rawNodes μ F ν₁ c J_max (m + 2)
      obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil prev (List.ne_nil_of_length_pos hprev_pos)
      have hp₀ := candPackingList_props hα hF ν₁ hc hfin (by omega) hjJ (hprev_mem q₀ hq₀)
      obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hp₀.1)
      have hQne : (prev.flatMap fun q ↦ candPackingList μ F ν₁ c (m + 3) q) ≠ [] :=
        List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨q₀, hq₀, hu₀⟩)
      refine ⟨Nat.pos_of_ne_zero (List.length_pos_iff.mpr (pruneList_ne_nil hQne)).ne',
        fun x hx ↦ ?_⟩
      obtain ⟨q, hq_prev, hxq⟩ := List.mem_flatMap.mp (mem_pruneList hx)
      exact ((candPackingList_props hα hF ν₁ hc hfin (by omega) hjJ
        (hprev_mem q hq_prev)).2.2.1 x hxq).1
private lemma rawParent_mem {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ} (hν₁ : ν₁ ∈ F)
    {c : ℝ} (hc : 2 < c) {J_max : ℕ}
    (hfin : ∀ j, 2 ≤ j → j ≤ J_max →
      localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (2 * c) < ⊤)
    {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max)
    (p : Fin (rawNodes μ F ν₁ c J_max (j - 1)).length) :
    (rawNodes μ F ν₁ c J_max (j - 1))[p.1] ∈ F :=
  (rawNodes_pos_and_mem hα hF hν₁ hc hfin _ (by omega) (by omega)).2 _ (List.getElem_mem p.2)
private noncomputable def l2LeBool (μ : Measure B) (r : ℝ) (u v : B → ℝ) : Bool :=
  @decide (l2Norm μ (u - v) ≤ r) (Classical.propDecidable _)
private lemma l2LeBool_iff {μ : Measure B} {r : ℝ} {u v : B → ℝ} :
    l2LeBool μ r u v = true ↔ l2Norm μ (u - v) ≤ r :=
  @decide_eq_true_iff _ (Classical.propDecidable _)
private noncomputable def redirectIdx (μ : Measure B) (nodes : List (B → ℝ)) (r : ℝ)
    (x : B → ℝ) : Option (Fin nodes.length) :=
  (List.finRange nodes.length).find? fun idx ↦ l2LeBool μ r (nodes[idx.1]'idx.2) x
private lemma redirectIdx_eq_some_imp {μ : Measure B} {nodes : List (B → ℝ)} {r : ℝ} {x : B → ℝ}
    {idx : Fin nodes.length} (h : redirectIdx μ nodes r x = some idx) :
    l2Norm μ (nodes[idx.1] - x) ≤ r := by
  rw [redirectIdx] at h; have hp := List.find?_some h; exact l2LeBool_iff.mp hp
private lemma redirectIdx_spec {μ : Measure B} {nodes : List (B → ℝ)} {r : ℝ} {x : B → ℝ}
    (hex : ∃ idx : Fin nodes.length, l2Norm μ (nodes[idx.1] - x) ≤ r) :
    ∃ idx : Fin nodes.length,
      redirectIdx μ nodes r x = some idx ∧ l2Norm μ (nodes[idx.1] - x) ≤ r := by
  have hisSome : (redirectIdx μ nodes r x).isSome := by
    rw [redirectIdx, List.find?_isSome]
    obtain ⟨idx, hidx⟩ := hex; exact ⟨idx, List.mem_finRange idx, l2LeBool_iff.mpr hidx⟩
  obtain ⟨idx, hidx_eq⟩ := Option.isSome_iff_exists.mp hisSome
  exact ⟨idx, hidx_eq, redirectIdx_eq_some_imp hidx_eq⟩
private noncomputable def rawOffspringList (μ : Measure B) (F : Set (B → ℝ)) (ν₁ : B → ℝ)
    (c : ℝ) (J_max j : ℕ) (p : Fin (rawNodes μ F ν₁ c J_max (j - 1)).length) :
    List (Fin (rawNodes μ F ν₁ c J_max j).length) :=
  if 2 ≤ j ∧ j ≤ J_max then
    if j = 2 then List.finRange (rawNodes μ F ν₁ c J_max j).length
    else ((candPackingList μ F ν₁ c j (rawNodes μ F ν₁ c J_max (j - 1))[p.1]).filterMap
        (redirectIdx μ (rawNodes μ F ν₁ c J_max j) (l2Diam μ F / (2 ^ (j - 1) * c)))).dedup
  else []
private lemma mem_rawOffspringList_ge3 {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ} {c : ℝ}
    {J_max j : ℕ} (hj3 : 3 ≤ j) (hjJ : j ≤ J_max)
    (p : Fin (rawNodes μ F ν₁ c J_max (j - 1)).length)
    (idx : Fin (rawNodes μ F ν₁ c J_max j).length) :
    idx ∈ rawOffspringList μ F ν₁ c J_max j p ↔
      ∃ x ∈ candPackingList μ F ν₁ c j (rawNodes μ F ν₁ c J_max (j - 1))[p.1],
        redirectIdx μ (rawNodes μ F ν₁ c J_max j) (l2Diam μ F / (2 ^ (j - 1) * c)) x =
          some idx := by
  have hj : 2 ≤ j ∧ j ≤ J_max := ⟨by omega, hjJ⟩; have hj_ne : j ≠ 2 := by omega
  simp [rawOffspringList, hj, hj_ne]
private lemma cand_mem_exists_offspring {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ} {c : ℝ}
    (hc : 2 < c) {J_max j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max)
    (p : Fin (rawNodes μ F ν₁ c J_max (j - 1)).length) {x : B → ℝ}
    (hx : x ∈ candPackingList μ F ν₁ c j (rawNodes μ F ν₁ c J_max (j - 1))[p.1]) :
    ∃ k : Fin (rawOffspringList μ F ν₁ c J_max j p).length,
      l2Norm μ ((rawNodes μ F ν₁ c J_max j)[(rawOffspringList μ F ν₁ c J_max j p)[k.1].1] - x) ≤
        sievePruneSlack (l2Diam μ F) c j := by
  rcases eq_or_lt_of_le hj2 with rfl | hj3
  · have hj : 2 ≤ 2 ∧ 2 ≤ J_max := ⟨le_rfl, hjJ⟩
    have hp0 : p.1 = 0 := by have hlt := p.2; simp [rawNodes] at hlt; omega
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem
      (show x ∈ rawNodes μ F ν₁ c J_max 2 by simpa [rawNodes, hjJ, hp0] using hx)
    exact ⟨⟨k, by simpa [rawOffspringList, hj] using hk⟩, by simp [rawOffspringList, hj]⟩
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
    set r := l2Diam μ F / (2 ^ ((n + 3) - 1) * c)
    have hr0 : 0 ≤ r := div_nonneg (l2Diam_nonneg μ F) (by positivity)
    have hxQ : x ∈ (rawNodes μ F ν₁ c J_max (n + 2)).flatMap
        (fun q ↦ candPackingList μ F ν₁ c (n + 3) q) :=
      List.mem_flatMap.mpr ⟨_, List.getElem_mem p.2, hx⟩
    have hnodes_eq : rawNodes μ F ν₁ c J_max (n + 3) =
        pruneList μ r ((rawNodes μ F ν₁ c J_max (n + 2)).flatMap
          fun q ↦ candPackingList μ F ν₁ c (n + 3) q) := by simp [rawNodes, hjJ, r]
    obtain ⟨idxPr, hidxPr⟩ := pruneList_exists_fin_le (μ := μ) hr0 hxQ
    have hex : ∃ idx : Fin (rawNodes μ F ν₁ c J_max (n + 3)).length,
        l2Norm μ ((rawNodes μ F ν₁ c J_max (n + 3))[idx.1] - x) ≤ r :=
      ⟨⟨idxPr.1, by rw [hnodes_eq]; exact idxPr.2⟩, by simpa [hnodes_eq] using hidxPr⟩
    obtain ⟨idx, hred, hdist⟩ := redirectIdx_spec hex
    obtain ⟨k, hk, hkeq⟩ :=
      List.getElem_of_mem ((mem_rawOffspringList_ge3 hj3 hjJ p idx).mpr ⟨x, hx, hred⟩)
    rw [sievePruneSlack_of_three_le _ _ hj3]; exact ⟨⟨k, hk⟩, by simpa [hkeq, r] using hdist⟩
/-- Constructs the pre-data `PrunedSieveTree` of depth `J_max` from `Metric.maximalSeparatedSet`
and `pruneList` whenever all local packing numbers up to depth `J_max` are finite. -/
noncomputable def buildPrunedSieveTree {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ}
    (hν₁ : ν₁ ∈ F) {c : ℝ} (hc : 2 < c) {J_max : ℕ} (hJ : 1 ≤ J_max)
    (hfin : ∀ j, 2 ≤ j → j ≤ J_max →
      localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (2 * c) < ⊤) :
    PrunedSieveTree μ F ν₁ c J_max where
  levelCard j := (rawNodes μ F ν₁ c J_max j).length
  levelNode j i := (rawNodes μ F ν₁ c J_max j)[i.1]
  offspringCard j p := (rawOffspringList μ F ν₁ c J_max j p).length
  offspringIdx j p k := (rawOffspringList μ F ν₁ c J_max j p)[k.1]
  candList j p := candPackingList μ F ν₁ c j (rawNodes μ F ν₁ c J_max (j - 1))[p.1]
  depth_pos := hJ
  levelCard_one := by simp [rawNodes]
  levelNode_root i := by
    have hi : i.1 = 0 := by have hlt := i.2; simp [rawNodes] at hlt; omega
    simp [rawNodes, hi]
  levelCard_pos j hj1 hjJ := (rawNodes_pos_and_mem hα hF hν₁ hc hfin j hj1 hjJ).1
  levelNode_mem j hj1 hjJ i :=
    (rawNodes_pos_and_mem hα hF hν₁ hc hfin j hj1 hjJ).2 _ (List.getElem_mem i.2)
  offspringCard_pos j hj2 hjJ p := by
    have hcp := candPackingList_props hα hF ν₁ hc hfin hj2 hjJ
      (rawParent_mem hα hF hν₁ hc hfin hj2 hjJ p)
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hcp.1)
    obtain ⟨k, -⟩ := cand_mem_exists_offspring hc hj2 hjJ p hx₀
    exact Nat.pos_of_ne_zero (by have := k.2; omega)
  offspringIdx_injective j hj2 hjJ p k₁ k₂ heq := by
    have hj : 2 ≤ j ∧ j ≤ J_max := ⟨hj2, hjJ⟩
    have hnodup : (rawOffspringList μ F ν₁ c J_max j p).Nodup := by
      rcases eq_or_lt_of_le hj2 with rfl | hj3
      · simp [rawOffspringList, hj, List.nodup_finRange]
      · have hj_ne : j ≠ 2 := by omega
        simp [rawOffspringList, hj, hj_ne, List.nodup_dedup]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  offspringCard_le_candLength j hj2 hjJ p := by
    have hj : 2 ≤ j ∧ j ≤ J_max := ⟨hj2, hjJ⟩
    rcases eq_or_lt_of_le hj2 with rfl | hj3
    · have hp0 : p.1 = 0 := by have hlt := p.2; simp [rawNodes] at hlt; omega
      simp [rawOffspringList, hj, rawNodes, hp0]
    · have hj_ne : j ≠ 2 := by omega
      simp only [rawOffspringList, hj, hj_ne, ↓reduceIte]
      exact (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)
  candList_nodup_and_mem j hj2 hjJ p := by
    have hcp := candPackingList_props hα hF ν₁ hc hfin hj2 hjJ
      (rawParent_mem hα hF hν₁ hc hfin hj2 hjJ p)
    exact ⟨hcp.2.1, hcp.2.2.1⟩
  candList_sep j hj2 hjJ p := (candPackingList_props hα hF ν₁ hc hfin hj2 hjJ
    (rawParent_mem hα hF hν₁ hc hfin hj2 hjJ p)).2.2.2.1
  candList_maximal j hj2 hjJ p {f} hf hfb := (candPackingList_props hα hF ν₁ hc hfin hj2 hjJ
    (rawParent_mem hα hF hν₁ hc hfin hj2 hjJ p)).2.2.2.2 f hf hfb
  level_sep j hj2 hjJ i₁ i₂ hne := by
    rcases eq_or_lt_of_le hj2 with rfl | hj3
    · have hcp := candPackingList_props hα hF ν₁ hc hfin le_rfl hjJ hν₁
      have h2eq : rawNodes μ F ν₁ c J_max 2 = candPackingList μ F ν₁ c 2 ν₁ := by
        simp [rawNodes, hjJ]
      have hnodup : (rawNodes μ F ν₁ c J_max 2).Nodup := h2eq ▸ hcp.2.1
      exact hcp.2.2.2.1 _ (h2eq ▸ List.getElem_mem i₁.2) _ (h2eq ▸ List.getElem_mem i₂.2)
        fun h ↦ hne (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h))
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
      set S := pruneList μ (l2Diam μ F / (2 ^ ((m + 3) - 1) * c))
        ((rawNodes μ F ν₁ c J_max (m + 2)).flatMap fun q ↦ candPackingList μ F ν₁ c (m + 3) q)
      have hnodes_eq : rawNodes μ F ν₁ c J_max (m + 3) = S := by simp [rawNodes, hjJ, S]
      let i₁' : Fin S.length := ⟨i₁.1, by rw [← hnodes_eq]; exact i₁.2⟩
      let i₂' : Fin S.length := ⟨i₂.1, by rw [← hnodes_eq]; exact i₂.2⟩
      rw [sievePackRadius_of_three_le _ _ hj3]
      simpa [hnodes_eq, S, i₁', i₂'] using pruneList_getElem_sep
        (i₁ := i₁') (i₂ := i₂') fun h ↦ hne (Fin.ext (congrArg (fun z : Fin S.length ↦ z.1) h))
  cand_redirect j hj2 hjJ p x hx := cand_mem_exists_offspring hc hj2 hjJ p hx
  offspring_from_cand j hj2 hjJ p k := by
    rcases eq_or_lt_of_le hj2 with rfl | hj3
    · have hp0 : p.1 = 0 := by have hlt := p.2; simp [rawNodes] at hlt; omega
      let x := (rawNodes μ F ν₁ c J_max 2)[(rawOffspringList μ F ν₁ c J_max 2 p)[k.1].1]
      have hm : x ∈ rawNodes μ F ν₁ c J_max 2 :=
        List.getElem_mem (rawOffspringList μ F ν₁ c J_max 2 p)[k.1].2
      exact ⟨x, by simpa [rawNodes, hjJ, hp0] using hm, by simp [x]⟩
    · obtain ⟨x, hx_mem, hred⟩ := (mem_rawOffspringList_ge3 hj3 hjJ p _).mp (List.getElem_mem k.2)
      rw [sievePruneSlack_of_three_le _ _ hj3]; exact ⟨x, hx_mem, redirectIdx_eq_some_imp hred⟩
end TreeConstruction

/-! ### 3. Separation, Covering, Offspring Cardinality, and Path Bounds -/
section TreeProperties
variable {B : Type*} [MeasurableSpace B] {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ}
  {c : ℝ} {J_max : ℕ}

private lemma memLp_levelNode [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (T : PrunedSieveTree μ F ν₁ c J_max) {j : ℕ}
    (hj1 : 1 ≤ j) (hjJ : j ≤ J_max) (i : Fin (T.levelCard j)) : MemLp (T.levelNode j i) 2 μ :=
  memLp_two_of_mem_ambientDensityClass hα (hF (T.levelNode_mem j hj1 hjJ i))
/-- Evaluating `levelNode 1` at `0` recovers the root density `ν₁`. -/
@[simp] theorem PrunedSieveTree.levelNode_one_zero (T : PrunedSieveTree μ F ν₁ c J_max)
    (h0 : 0 < T.levelCard 1) : T.levelNode 1 ⟨0, h0⟩ = ν₁ := T.levelNode_root ⟨0, h0⟩
/-- Stronger `(d / c)`-separation of distinct level-`2` nodes. -/
theorem levelNode_two_sep (T : PrunedSieveTree μ F ν₁ c J_max) (hjJ : 2 ≤ J_max)
    {i₁ i₂ : Fin (T.levelCard 2)} (hne : i₁ ≠ i₂) :
    l2Diam μ F / c < l2Norm μ (T.levelNode 2 i₁ - T.levelNode 2 i₂) := by
  simpa using T.level_sep 2 le_rfl hjJ i₁ i₂ hne
/-- Uniform `(d / (2 ^ (j - 1) * c))`-separation of distinct level-`j` nodes (`2 ≤ j ≤ J_max`). -/
theorem levelNode_injective_l2 (T : PrunedSieveTree μ F ν₁ c J_max) (hc : 0 < c) {j : ℕ}
    (hj2 : 2 ≤ j) (hjJ : j ≤ J_max) {i₁ i₂ : Fin (T.levelCard j)} (hne : i₁ ≠ i₂) :
    l2Diam μ F / (2 ^ (j - 1) * c) < l2Norm μ (T.levelNode j i₁ - T.levelNode j i₂) := by
  have hsep := T.level_sep j hj2 hjJ i₁ i₂ hne
  rcases eq_or_lt_of_le hj2 with rfl | hj3
  · simp only [sievePackRadius_two] at hsep
    exact (div_le_div_of_nonneg_left (l2Diam_nonneg μ F) hc (by norm_num; linarith)).trans_lt hsep
  · rwa [sievePackRadius_of_three_le _ _ hj3] at hsep
/-- Injectivity of `T.levelNode j` at every active level `1 ≤ j ≤ J_max` when `0 < c`. -/
theorem levelNode_injective (T : PrunedSieveTree μ F ν₁ c J_max) (hc : 0 < c) {j : ℕ}
    (hj1 : 1 ≤ j) (hjJ : j ≤ J_max) : Function.Injective (T.levelNode j) := by
  intro i₁ i₂ heq; rcases eq_or_lt_of_le hj1 with rfl | hj2
  · have h1 := T.levelCard_one; exact Fin.ext (by omega)
  · by_contra hne; have hsep := levelNode_injective_l2 T hc hj2 hjJ hne
    rw [heq, sub_self, l2Norm_zero] at hsep
    linarith [div_nonneg (l2Diam_nonneg μ F) (by positivity : (0 : ℝ) ≤ 2 ^ (j - 1) * c)]
/-- Metric `(d / c)`-separation of `toL2MemSet μ (T.levelSet 2)`. -/
theorem prunedTree_level_two_isSeparated (T : PrunedSieveTree μ F ν₁ c J_max) (hc : 0 < c)
    (hjJ : 2 ≤ J_max) :
    Metric.IsSeparated (l2Diam μ F / c).toNNReal (toL2MemSet μ (T.levelSet 2)) := by
  rintro u₁ ⟨i₁, hi₁⟩ u₂ ⟨i₂, hi₂⟩ hne
  rw [toNNReal_lt_edist_iff (div_nonneg (l2Diam_nonneg μ F) hc.le), ← hi₁, ← hi₂]
  exact levelNode_two_sep T hjJ fun h ↦ hne (by ext x; rw [← hi₁, ← hi₂, h])
/-- Metric `(d / (2 ^ (j - 1) * c))`-separation of `toL2MemSet μ (T.levelSet j)`. -/
theorem prunedTree_level_isSeparated (T : PrunedSieveTree μ F ν₁ c J_max) (hc : 0 < c)
    {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max) :
    Metric.IsSeparated (l2Diam μ F / (2 ^ (j - 1) * c)).toNNReal
      (toL2MemSet μ (T.levelSet j)) := by
  rintro u₁ ⟨i₁, hi₁⟩ u₂ ⟨i₂, hi₂⟩ hne
  rw [toNNReal_lt_edist_iff (div_nonneg (l2Diam_nonneg μ F) (by positivity)), ← hi₁, ← hi₂]
  exact levelNode_injective_l2 T hc hj2 hjJ fun h ↦ hne (by ext x; rw [← hi₁, ← hi₂, h])
/-- Offspring covering property: for every parent `p` at level `j - 1` (`2 ≤ j ≤ J_max`), its
offspring cover `F ∩ B_2(q_p, d / 2 ^ (j - 2))` within radius `d / (2 ^ (j - 2) * c)`. -/
theorem prunedTree_offspring_cover [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max) (p : Fin (T.levelCard (j - 1))) {f : B → ℝ}
    (hf : f ∈ F) (hdist : l2Norm μ (f - T.levelNode (j - 1) p) ≤ l2Diam μ F / 2 ^ (j - 2)) :
    ∃ k : Fin (T.offspringCard j p),
      l2Norm μ (f - T.levelNode j (T.offspringIdx j p k)) ≤ l2Diam μ F / (2 ^ (j - 2) * c) := by
  obtain ⟨x, hx_mem, hx_dist⟩ := T.candList_maximal j hj2 hjJ p hf hdist
  obtain ⟨k, hk_redir⟩ := T.cand_redirect j hj2 hjJ p x hx_mem
  have htri := l2Norm_sub_triangle (memLp_two_of_mem_ambientDensityClass hα (hF hf))
    (memLp_two_of_mem_ambientDensityClass hα
      (hF ((T.candList_nodup_and_mem j hj2 hjJ p).2 x hx_mem).1))
    (memLp_levelNode hα hF T (by omega) hjJ (T.offspringIdx j p k))
  rw [l2Norm_sub_comm μ x] at htri
  have hsum : sievePackRadius (l2Diam μ F) c j + sievePruneSlack (l2Diam μ F) c j =
      l2Diam μ F / (2 ^ (j - 2) * c) := by
    rcases eq_or_lt_of_le hj2 with rfl | hj3
    · simp
    · rw [sievePackRadius_of_three_le _ _ hj3, sievePruneSlack_of_three_le _ _ hj3,
        show (2 : ℝ) ^ (j - 1) = 2 * 2 ^ (j - 2) by
          rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']]
      field_simp [hc.ne']; ring
  exact ⟨k, (htri.trans (add_le_add hx_dist hk_redir)).trans_eq hsum⟩
/-- Global covering property at level `j` (`2 ≤ j ≤ J_max`) when `2 < c`: `levelNode j` forms a
`(d / (2 ^ (j - 2) * c))`-cover of `F`. -/
theorem prunedTree_level_cover [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 2 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max) {f : B → ℝ} (hf : f ∈ F) :
    ∃ i : Fin (T.levelCard j),
      l2Norm μ (f - T.levelNode j i) ≤ l2Diam μ F / (2 ^ (j - 2) * c) := by
  have hc0 : 0 < c := by linarith
  induction j with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hj2 with heq | hm2
    · obtain rfl : m = 1 := by omega
      let p₀ : Fin (T.levelCard 1) := ⟨0, T.levelCard_pos 1 le_rfl (by omega)⟩
      have hdist : l2Norm μ (f - T.levelNode 1 p₀) ≤ l2Diam μ F / 2 ^ (2 - 2) := by
        simpa using l2Norm_sub_le_l2Diam hF hf (T.levelNode_mem 1 le_rfl (by omega) p₀)
      obtain ⟨k, hk⟩ := prunedTree_offspring_cover hα hF hc0 T le_rfl hjJ p₀ hf hdist
      exact ⟨T.offspringIdx 2 p₀ k, hk⟩
    · obtain ⟨p, hp⟩ := ih (by omega) (by omega)
      have hball : l2Norm μ (f - T.levelNode m p) ≤ l2Diam μ F / 2 ^ ((m + 1) - 2) := by
        rw [show (2 : ℝ) ^ ((m + 1) - 2) = 2 ^ (m - 2) * 2 by
          rw [show (m + 1) - 2 = (m - 2) + 1 by omega, pow_succ]]
        exact hp.trans (div_le_div_of_nonneg_left (l2Diam_nonneg μ F) (by positivity)
          (mul_le_mul_of_nonneg_left hc.le (by positivity)))
      obtain ⟨k, hk⟩ := prunedTree_offspring_cover hα hF hc0 T (by omega) hjJ p hf hball
      exact ⟨T.offspringIdx (m + 1) p k, hk⟩
private lemma candLength_le_packingNumber [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max) (p : Fin (T.levelCard (j - 1))) :
    ((T.candList j p).length : ℕ∞) ≤ l2PackingNumber μ (sievePackRadius (l2Diam μ F) c j)
      (F ∩ l2ClosedBall μ (T.levelNode (j - 1) p) (l2Diam μ F / 2 ^ (j - 2))) := by
  obtain ⟨hnodup, hmem⟩ := T.candList_nodup_and_mem j hj2 hjJ p
  let g : Fin (T.candList j p).length → L2Member μ := fun m ↦ toL2Member μ (T.candList j p)[m.1]
    (memLp_two_of_mem_ambientDensityClass hα (hF (hmem _ (List.getElem_mem m.2)).1))
  have hr0 : 0 ≤ sievePackRadius (l2Diam μ F) c j := by
    dsimp [sievePackRadius]; split_ifs <;> exact div_nonneg (l2Diam_nonneg μ F) (by positivity)
  have hg_inj : Function.Injective g := fun m₁ m₂ heq ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp
      (show (T.candList j p)[m₁.1] = (T.candList j p)[m₂.1] from congrArg L2Member.toFun heq))
  have hg_sub : Set.range g ⊆
      toL2MemSet μ (F ∩ l2ClosedBall μ (T.levelNode (j - 1) p) (l2Diam μ F / 2 ^ (j - 2))) := by
    rintro _ ⟨m, rfl⟩; exact hmem _ (List.getElem_mem m.2)
  have hg_sep : Metric.IsSeparated (sievePackRadius (l2Diam μ F) c j).toNNReal (Set.range g) := by
    rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne
    exact (toNNReal_lt_edist_iff hr0).mpr (T.candList_sep j hj2 hjJ p _ (List.getElem_mem m₁.2)
      _ (List.getElem_mem m₂.2) fun h ↦ hne (by ext x; exact congrFun h x))
  calc ((T.candList j p).length : ℕ∞)
      = (Set.univ : Set (Fin (T.candList j p).length)).encard := by simp
    _ = (Set.range g).encard := by rw [← Set.image_univ, hg_inj.injOn.encard_image]
    _ ≤ _ := Metric.IsSeparated.encard_le_packingNumber hg_sub hg_sep
/-- Stronger level-`2` offspring cardinality bound in terms of `localPackingNumber μ F d c`. -/
theorem prunedTree_offspring_two_card_le [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    (hjJ : 2 ≤ J_max) (p : Fin (T.levelCard 1)) :
    (T.offspringCard 2 p : ℕ∞) ≤ localPackingNumber μ F (l2Diam μ F) c := by
  have hle_cand := ENat.natCast_le_natCast.mpr (T.offspringCard_le_candLength 2 le_rfl hjJ p)
  have hpack := candLength_le_packingNumber hα hF hc T le_rfl hjJ p
  simp only [sievePackRadius_two, Nat.sub_self, pow_zero, div_one] at hpack
  exact (hle_cand.trans hpack).trans
    (le_iSup₂_of_le (T.levelNode 1 p) (T.levelNode_mem 1 le_rfl (by omega) p) le_rfl)
/-- Upper bound on the offspring cardinality of any parent `p` at level `j - 1` (`2 ≤ j ≤ J_max`)
by `localPackingNumber μ F (d / 2 ^ (j - 2)) (2 * c)`. -/
theorem prunedTree_offspring_card_le [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max) (p : Fin (T.levelCard (j - 1))) :
    (T.offspringCard j p : ℕ∞) ≤ localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (2 * c) := by
  rcases eq_or_lt_of_le hj2 with rfl | hj3
  · exact (prunedTree_offspring_two_card_le hα hF hc T hjJ p).trans
      (by simpa using localPackingNumber_mono_c F (l2Diam_nonneg μ F) hc (by linarith))
  · have hle_cand := ENat.natCast_le_natCast.mpr (T.offspringCard_le_candLength j hj2 hjJ p)
    have hpack := candLength_le_packingNumber hα hF hc T hj2 hjJ p
    rw [show sievePackRadius (l2Diam μ F) c j = (l2Diam μ F / 2 ^ (j - 2)) / (2 * c) by
      rw [sievePackRadius_of_three_le _ _ hj3,
        show (2 : ℝ) ^ (j - 1) = 2 ^ (j - 2) * 2 by
          rw [show j - 1 = (j - 2) + 1 by omega, pow_succ], div_div]; ring] at hpack
    exact (hle_cand.trans hpack).trans (le_iSup₂_of_le (T.levelNode (j - 1) p)
      (T.levelNode_mem (j - 1) (by omega) (by omega) p) le_rfl)
private lemma prunedTree_offspring_dist_le_of_two_le [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c)
    (T : PrunedSieveTree μ F ν₁ c J_max) {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max)
    (p : Fin (T.levelCard (j - 1))) (k : Fin (T.offspringCard j p)) :
    l2Norm μ (T.levelNode j (T.offspringIdx j p k) - T.levelNode (j - 1) p) ≤
      l2Diam μ F * (2 * c + 1) / (c * 2 ^ (j - 1)) := by
  obtain ⟨x, hx_mem, hx_redir⟩ := T.offspring_from_cand j hj2 hjJ p k
  have hx_ball := (T.candList_nodup_and_mem j hj2 hjJ p).2 x hx_mem
  have htri := l2Norm_sub_triangle (memLp_levelNode hα hF T (by omega) hjJ (T.offspringIdx j p k))
    (memLp_two_of_mem_ambientDensityClass hα (hF hx_ball.1))
    (memLp_levelNode hα hF T (by omega) (by omega) p)
  have hsum : sievePruneSlack (l2Diam μ F) c j + l2Diam μ F / 2 ^ (j - 2) ≤
      l2Diam μ F * (2 * c + 1) / (c * 2 ^ (j - 1)) := by
    rcases eq_or_lt_of_le hj2 with rfl | hj3
    · simp only [sievePruneSlack_two, zero_add]; norm_num
      rw [le_div_iff₀ (by positivity)]; nlinarith [l2Diam_nonneg μ F]
    · rw [sievePruneSlack_of_three_le _ _ hj3,
        show (2 : ℝ) ^ (j - 1) = 2 * 2 ^ (j - 2) by
          rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']]
      exact le_of_eq (by field_simp [hc.ne']; ring)
  exact (htri.trans (add_le_add hx_redir hx_ball.2)).trans hsum
/-- Single-step $L_2(\mu)$ distance bound between a parent at level `j - 1` and any of its
offspring at level `j` (`3 ≤ j ≤ J_max`). -/
theorem prunedTree_offspring_dist_le [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    {j : ℕ} (hj3 : 3 ≤ j) (hjJ : j ≤ J_max) (p : Fin (T.levelCard (j - 1)))
    (k : Fin (T.offspringCard j p)) :
    l2Norm μ (T.levelNode j (T.offspringIdx j p k) - T.levelNode (j - 1) p) ≤
      l2Diam μ F * (2 * c + 1) / (c * 2 ^ (j - 1)) :=
  prunedTree_offspring_dist_le_of_two_le hα hF hc T (by omega) hjJ p k
/-- Geometric-series $L_2(\mu)$ path bound along any parent-to-offspring trajectory `γ`:
for `1 ≤ j ≤ m ≤ J_max`, `l2Norm μ (γ m - γ j) ≤ l2Diam μ F * (4 * c + 2) / (c * 2 ^ j)`. -/
theorem prunedTree_path_dist_le [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    {γ : ℕ → B → ℝ}
    (hpath : ∀ s, 2 ≤ s → s ≤ J_max →
      ∃ (p : Fin (T.levelCard (s - 1))) (k : Fin (T.offspringCard s p)),
        γ (s - 1) = T.levelNode (s - 1) p ∧ γ s = T.levelNode s (T.offspringIdx s p k))
    {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (hmJ : m ≤ J_max) :
    l2Norm μ (γ m - γ j) ≤ l2Diam μ F * (4 * c + 2) / (c * 2 ^ j) := by
  set coeff := l2Diam μ F * (2 * c + 1) / (c * 2 ^ j)
  have hcoeff : 0 ≤ coeff :=
    div_nonneg (mul_nonneg (l2Diam_nonneg μ F) (by positivity)) (by positivity)
  suffices hstrong : ∀ t : ℕ, j + t ≤ J_max →
      l2Norm μ (γ (j + t) - γ j) ≤ coeff * (2 - 2 / 2 ^ t) by
    obtain ⟨t, rfl⟩ : ∃ t, m = j + t := ⟨m - j, by omega⟩
    have h2 : 2 - (2 : ℝ) / 2 ^ t ≤ 2 := by linarith [show (0 : ℝ) ≤ 2 / 2 ^ t by positivity]
    exact ((hstrong t hmJ).trans (mul_le_mul_of_nonneg_left h2 hcoeff)).trans_eq
      (by dsimp [coeff]; ring)
  intro t hjt; induction t with
  | zero => simp [sub_self]
  | succ t ih =>
    obtain ⟨p, k, hp_eq, hk_eq⟩ := hpath (j + t + 1) (by omega) hjt
    have hp_eq' : γ (j + t) = T.levelNode (j + t) p := by simpa using hp_eq
    have hstep : l2Norm μ (γ (j + t + 1) - γ (j + t)) ≤
        l2Diam μ F * (2 * c + 1) / (c * 2 ^ (j + t)) := by
      rw [hp_eq', hk_eq]
      exact prunedTree_offspring_dist_le_of_two_le hα hF hc T (j := j + t + 1) (by omega) hjt p k
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [Nat.add_zero] at hstep ⊢
      rwa [show coeff * (2 - 2 / 2 ^ (0 + 1)) = l2Diam μ F * (2 * c + 1) / (c * 2 ^ j) by
        dsimp [coeff]; ring]
    · obtain ⟨p₀, -, hp₀_eq, -⟩ := hpath (j + 1) (by omega) (by omega)
      have hm1 : MemLp (γ (j + t + 1)) 2 μ :=
        hk_eq ▸ memLp_levelNode hα hF T (by omega) hjt (T.offspringIdx (j + t + 1) p k)
      have hm2 : MemLp (γ (j + t)) 2 μ := hp_eq' ▸ memLp_levelNode hα hF T (by omega) (by omega) p
      have hm3 : MemLp (γ j) 2 μ := (show γ j = T.levelNode j p₀ by simpa using hp₀_eq) ▸
        memLp_levelNode hα hF T hj1 (by omega) p₀
      have hstep_eq : l2Diam μ F * (2 * c + 1) / (c * 2 ^ (j + t)) = coeff * (1 / 2 ^ t) := by
        dsimp [coeff]; rw [pow_add]; field_simp [hc.ne']
      exact ((l2Norm_sub_triangle hm1 hm2 hm3).trans (add_le_add (hstep_eq ▸ hstep)
        (ih (by omega)))).trans_eq (by rw [pow_succ]; field_simp; ring)
/-- Index-trajectory specialization of `prunedTree_path_dist_le` for dependent level indices
`idx : (j : ℕ) → 1 ≤ j → j ≤ J_max → Fin (T.levelCard j)`. -/
theorem prunedTree_indexPath_dist_le [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    (idx : ∀ s, 1 ≤ s → s ≤ J_max → Fin (T.levelCard s))
    (hstep : ∀ s (hs2 : 2 ≤ s) (hsJ : s ≤ J_max),
      ∃ k : Fin (T.offspringCard s (idx (s - 1) (Nat.le_sub_one_of_lt hs2) (by omega))),
        idx s (by omega) hsJ =
          T.offspringIdx s (idx (s - 1) (Nat.le_sub_one_of_lt hs2) (by omega)) k)
    {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (hmJ : m ≤ J_max) :
    l2Norm μ (T.levelNode m (idx m (by omega) hmJ) - T.levelNode j (idx j hj1 (by omega))) ≤
      l2Diam μ F * (4 * c + 2) / (c * 2 ^ j) := by
  let γ : ℕ → B → ℝ := fun s ↦
    if hs : 1 ≤ s ∧ s ≤ J_max then T.levelNode s (idx s hs.1 hs.2) else ν₁
  have hγ_path : ∀ s, 2 ≤ s → s ≤ J_max →
      ∃ (p : Fin (T.levelCard (s - 1))) (k : Fin (T.offspringCard s p)),
        γ (s - 1) = T.levelNode (s - 1) p ∧ γ s = T.levelNode s (T.offspringIdx s p k) := by
    intro s hs2 hsJ; obtain ⟨k, hk⟩ := hstep s hs2 hsJ
    have hs1 : 1 ≤ s - 1 ∧ s - 1 ≤ J_max := ⟨Nat.le_sub_one_of_lt hs2, by omega⟩
    have hs0 : 1 ≤ s ∧ s ≤ J_max := ⟨by omega, hsJ⟩
    exact ⟨idx (s - 1) hs1.1 hs1.2, k, by simp [γ, hs1], by simp [γ, hs0, hk]⟩
  have hj_cond : 1 ≤ j ∧ j ≤ J_max := ⟨hj1, by omega⟩
  have hm_cond : 1 ≤ m ∧ m ≤ J_max := ⟨by omega, hmJ⟩
  simpa [γ, hj_cond, hm_cond] using prunedTree_path_dist_le hα hF hc T hγ_path hj1 hjm hmJ
/-- Extended-cardinality bound on level-`(j - 1)` indices inside `B_2(f, d / 2 ^ (j - 2))`. -/
theorem prunedTree_level_ball_encard_le [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max) {f : B → ℝ} (hf : f ∈ F) :
    {i : Fin (T.levelCard (j - 1)) |
        l2Norm μ (T.levelNode (j - 1) i - f) ≤ l2Diam μ F / 2 ^ (j - 2)}.encard ≤
      localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) c := by
  set S := {i : Fin (T.levelCard (j - 1)) |
    l2Norm μ (T.levelNode (j - 1) i - f) ≤ l2Diam μ F / 2 ^ (j - 2)}
  rcases eq_or_lt_of_le hj2 with rfl | hj3
  · exact ((Set.encard_mono (subset_univ S)).trans_eq (by simp [T.levelCard_one])).trans
      (one_le_localPackingNumber hα hF ⟨f, hf⟩ (div_nonneg (l2Diam_nonneg μ F) (by positivity)) c)
  · let φ : Fin (T.levelCard (j - 1)) → L2Member μ := fun i ↦
      toL2Member μ (T.levelNode (j - 1) i) (memLp_levelNode hα hF T (by omega) (by omega) i)
    have hφ_inj : Function.Injective φ := fun i₁ i₂ heq ↦
      levelNode_injective T hc (by omega) (by omega) (congrArg L2Member.toFun heq)
    have hφ_sub : φ '' S ⊆
        toL2MemSet μ (F ∩ l2ClosedBall μ f (l2Diam μ F / 2 ^ (j - 2))) := by
      rintro _ ⟨i, hiS, rfl⟩; exact ⟨T.levelNode_mem (j - 1) (by omega) (by omega) i, hiS⟩
    have hr0 : 0 ≤ (l2Diam μ F / 2 ^ (j - 2)) / c :=
      div_nonneg (div_nonneg (l2Diam_nonneg μ F) (by positivity)) hc.le
    have hφ_sep : Metric.IsSeparated ((l2Diam μ F / 2 ^ (j - 2)) / c).toNNReal (φ '' S) := by
      rintro _ ⟨i₁, -, rfl⟩ _ ⟨i₂, -, rfl⟩ hne
      have hsep := levelNode_injective_l2 T hc (j := j - 1) (by omega) (by omega)
        fun h ↦ hne (congrArg φ h)
      rw [show l2Diam μ F / (2 ^ ((j - 1) - 1) * c) = (l2Diam μ F / 2 ^ (j - 2)) / c by
        rw [show (j - 1) - 1 = j - 2 by omega, div_div]] at hsep
      exact (toNNReal_lt_edist_iff hr0).mpr hsep
    exact hφ_inj.injOn.encard_image.symm.trans_le
      ((Metric.IsSeparated.encard_le_packingNumber hφ_sub hφ_sep).trans
        (le_iSup₂_of_le f hf le_rfl))
/-- Cardinality bound (`Set.ncard`) on level-`(j - 1)` indices in `B_2(f, d / 2 ^ (j - 2))`. -/
theorem prunedTree_level_ball_card_le [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max) {f : B → ℝ} (hf : f ∈ F) :
    (({i : Fin (T.levelCard (j - 1)) |
          l2Norm μ (T.levelNode (j - 1) i - f) ≤ l2Diam μ F / 2 ^ (j - 2)}.ncard : ℕ) : ℕ∞) ≤
      localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) c := by
  rw [Set.Finite.cast_ncard_eq (Set.toFinite _)]
  exact prunedTree_level_ball_encard_le hα hF hc T hj2 hjJ hf
/-- Chained `(2 * c)`-parameter form of `prunedTree_level_ball_card_le`. -/
theorem prunedTree_level_ball_card_le_two_mul [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max) {f : B → ℝ} (hf : f ∈ F) :
    (({i : Fin (T.levelCard (j - 1)) |
          l2Norm μ (T.levelNode (j - 1) i - f) ≤ l2Diam μ F / 2 ^ (j - 2)}.ncard : ℕ) : ℕ∞) ≤
      localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (2 * c) :=
  (prunedTree_level_ball_card_le hα hF hc T hj2 hjJ hf).trans
    (localPackingNumber_mono_c _ (div_nonneg (l2Diam_nonneg _ _) (by positivity)) hc (by linarith))
/-- Set-intersection formulation of `prunedTree_level_ball_encard_le` on `T.levelSet (j - 1)`. -/
theorem prunedTree_levelSet_inter_ball_encard_le [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hc : 0 < c) (T : PrunedSieveTree μ F ν₁ c J_max)
    {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max) {f : B → ℝ} (hf : f ∈ F) :
    (T.levelSet (j - 1) ∩ l2ClosedBall μ f (l2Diam μ F / 2 ^ (j - 2))).encard ≤
      localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) c := by
  set S := {i : Fin (T.levelCard (j - 1)) |
    l2Norm μ (T.levelNode (j - 1) i - f) ≤ l2Diam μ F / 2 ^ (j - 2)}
  have hsub : T.levelSet (j - 1) ∩ l2ClosedBall μ f (l2Diam μ F / 2 ^ (j - 2)) ⊆
      T.levelNode (j - 1) '' S := by rintro g ⟨⟨i, rfl⟩, hball⟩; exact ⟨i, hball, rfl⟩
  exact (Set.encard_mono hsub).trans
    ((Set.encard_image_le _ _).trans (prunedTree_level_ball_encard_le hα hF hc T hj2 hjJ hf))
end TreeProperties
/-! ### 4. Concrete Depth-`3` Non-Vacuity Witness on `[0, 1]` -/
section NonVacuity
/-- Intended-domain witness on `unitIntervalProbMeasure`: a star-shaped positive-diameter density
class `F ⊆ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2)` has a depth-`3` tree. -/
theorem exists_nontrivial_prunedSieveTree_unitInterval :
    ∃ (F : Set (Set.Icc (0 : ℝ) 1 → ℝ)) (ν₀ : Set.Icc (0 : ℝ) 1 → ℝ),
      F ⊆ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2) ∧ ν₀ ∈ F ∧
        StarConvex ℝ ν₀ F ∧ 0 < l2Diam unitIntervalProbMeasure F ∧
        Nonempty (PrunedSieveTree unitIntervalProbMeasure F ν₀ 3 3) := by
  set Fm : Set (Set.Icc (0 : ℝ) 1 → ℝ) :=
    {f | f ∈ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2) ∧ Monotone f}
  obtain ⟨_, hFm_amb, _, _, hcond⟩ := isConditionOptimal_piecewiseOptimal
    (N := 24) (by norm_num) (ε := 1 / 3) (by norm_num) (by norm_num)
  have hd_sq_pos : 0 < l2Diam unitIntervalProbMeasure Fm ^ 2 := lt_of_lt_of_le (by norm_num)
    ((hcond (by norm_num)).trans (xiEpsilon_le_l2Diam_sq hFm_amb 24 (1 / 3)))
  have hd_fm_pos : 0 < l2Diam unitIntervalProbMeasure Fm := by
    by_contra! hle; rw [le_antisymm hle (l2Diam_nonneg _ _)] at hd_sq_pos; norm_num at hd_sq_pos
  have h1_fm : (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) ∈ Fm :=
    ⟨⟨measurable_const, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp [probReal_univ]⟩,
      monotone_const⟩
  have hne_fm :
      {r : ℝ | ∃ f ∈ Fm, ∃ g ∈ Fm, r = l2Norm unitIntervalProbMeasure (f - g)}.Nonempty :=
    ⟨0, _, h1_fm, _, h1_fm, by simp⟩
  rw [l2Diam_def] at hd_fm_pos
  obtain ⟨_, ⟨g₁, hg₁m, ν₀, hν₀m, rfl⟩, hdiff_pos⟩ := exists_lt_of_lt_csSup hne_fm hd_fm_pos
  have hg₁_amb := hFm_amb hg₁m; have hν₀_amb := hFm_amb hν₀m
  let F : Set (Set.Icc (0 : ℝ) 1 → ℝ) := {f | ∃ t ∈ Set.Icc (0 : ℝ) 1, f = (1 - t) • ν₀ + t • g₁}
  have hF_amb : F ⊆ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2) := by
    rintro f ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(hν₀_amb.1.const_mul (1 - t)).add (hg₁_amb.1.const_mul t), fun x ↦ ?_, ?_⟩
    · have h0 := hν₀_amb.2.1 x; have h1 := hg₁_amb.2.1 x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩
    · have hi0 := integrable_of_integral_eq_one hν₀_amb.2.2
      have hi1 := integrable_of_integral_eq_one hg₁_amb.2.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (hi0.const_mul (1 - t)) (hi1.const_mul t), integral_const_mul,
        integral_const_mul, hν₀_amb.2.2, hg₁_amb.2.2]; ring
  have hν₀_mem : ν₀ ∈ F := ⟨0, ⟨le_rfl, zero_le_one⟩, by ext x; simp⟩
  have hg₁_mem : g₁ ∈ F := ⟨1, ⟨zero_le_one, le_rfl⟩, by ext x; simp⟩
  have hstar : StarConvex ℝ ν₀ F := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ a b ha hb hab; refine ⟨b * t, ⟨by positivity, by nlinarith⟩, ?_⟩
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show 1 - b * t = a + b * (1 - t) by linarith]; ring
  have hd_pos : 0 < l2Diam unitIntervalProbMeasure F :=
    lt_of_lt_of_le hdiff_pos (l2Norm_sub_le_l2Diam hF_amb hg₁_mem hν₀_mem)
  refine ⟨F, ν₀, hF_amb, hν₀_mem, hstar, hd_pos, ⟨buildPrunedSieveTree (α := 1 / 2) (β := 3 / 2)
    (by norm_num) hF_amb hν₀_mem (c := 3) (by norm_num) (J_max := 3) (by norm_num)
    fun j _ _ ↦ ?_⟩⟩
  set r := (l2Diam unitIntervalProbMeasure F / 2 ^ (j - 2)) / (2 * (3 : ℝ))
  have hr_pos : 0 < r := div_pos (div_pos hd_pos (by positivity)) (by norm_num)
  let K : ℝ≥0 := ⟨l2Norm unitIntervalProbMeasure (g₁ - ν₀), l2Norm_nonneg _ _⟩
  let emb : Set.Icc (0 : ℝ) 1 → L2Member unitIntervalProbMeasure := fun t ↦
    toL2Member unitIntervalProbMeasure ((1 - (t : ℝ)) • ν₀ + (t : ℝ) • g₁)
      (memLp_two_of_mem_ambientDensityClass (by norm_num) (hF_amb ⟨t.1, t.2, rfl⟩))
  have hemb_lip : LipschitzWith K emb := fun t₁ t₂ ↦ by
    rw [edist_dist, edist_dist, dist_l2Member_eq,
      show (emb t₁).toFun - (emb t₂).toFun = ((t₁ : ℝ) - (t₂ : ℝ)) • (g₁ - ν₀) by
        ext x; simp [emb]; ring,
      l2Norm_smul, ← Real.dist_eq, show dist (t₁ : ℝ) (t₂ : ℝ) = dist t₁ t₂ from rfl,
      ENNReal.ofReal_mul dist_nonneg, ENNReal.ofReal_eq_coe_nnreal (l2Norm_nonneg _ _), mul_comm]
    exact le_rfl
  have htot : TotallyBounded (toL2MemSet unitIntervalProbMeasure F) :=
    TotallyBounded.subset (by rintro u ⟨t, ht, hfun⟩; exact ⟨⟨t, ht⟩,
      by ext x; simpa [emb] using (congrFun hfun x).symm⟩)
      (isCompact_range hemb_lip.continuous).totallyBounded
  obtain ⟨C, -, hCfin, hCcov⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded (ε := (r / 2).toNNReal)
      (fun h0 ↦ by linarith [(Real.toNNReal_eq_zero).mp h0]) htot
  have hpack_all : l2PackingNumber unitIntervalProbMeasure r F < ⊤ := by
    rw [l2PackingNumber_def, ← show 2 * (r / 2).toNNReal = r.toNNReal by
      ext; simp [Real.coe_toNNReal _ hr_pos.le, Real.coe_toNNReal _ (half_pos hr_pos).le]; ring]
    exact ((Metric.packingNumber_two_mul_le_externalCoveringNumber _ _).trans
      hCcov.externalCoveringNumber_le_encard).trans_lt hCfin.encard_lt_top
  refine lt_of_le_of_lt (iSup₂_le fun f _ ↦ ?_) hpack_all
  rw [l2PackingNumber_def, l2PackingNumber_def, Metric.packingNumber]
  exact iSup₂_le fun S hSsub ↦ iSup_le fun hSsep ↦
    Metric.IsSeparated.encard_le_packingNumber (hSsub.trans fun u hu ↦ hu.1) hSsep
end NonVacuity

end Papers.arxiv_2501_10025
