module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Benjamin Moseley, Kirk
   Pruhs, Marc Uetz, "Competitive Online Transportation Simplified", arXiv:2508.08381,
   https://arxiv.org/abs/2508.08381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2508_08381.TreeMetric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concatenated DFS/Eulerian Car Routes and Per-Car Cost Bound

Constructs the concatenated walk route `W_0(i) ++ W_1(i) ++ ... ++ W_{maxLevel}(i)` for a car
arriving at garage `i` in a power-of-two tree `T` (`main.tex`, Section 2.1), and establishes
the per-car cost inequality used in Theorem 3 (`thm:icp_A`, lines 454–460).

## Main definitions

* `Papers.arxiv_2508_08381.carRoute`: list of `(level, vertex)` steps along `W_0(i) ++ ... ++
  W_{maxLevel}(i)`.
* `Papers.arxiv_2508_08381.routeStepCost`, `routePrefixCost`: single-step and cumulative
  tree-metric distance along `carRoute`.

## Main results

* `Papers.arxiv_2508_08381.carRoute_exists_lt_of_level_lt`: reaching level `ℓ` implies every
  garage in `T_j(i)` (`j < ℓ`) was visited at a strictly earlier route index.
* `Papers.arxiv_2508_08381.carRoute_step_eq_or_adj`: consecutive vertices along `carRoute`
  either coincide (at a level transition) or are adjacent in `T.graph`.
* `Papers.arxiv_2508_08381.routePrefixCost_le_two_mul_pred_mul_level`: per-car upper bound
  `routePrefixCost i p ≤ (2m - 2) * (if ℓ = 0 then 0 else 2^(ℓ - 1))`.
-/

public section

namespace Papers.arxiv_2508_08381

variable {m : ℕ} (T : PowerOfTwoTree m) (tours : TourFamily T)

/-- Level-`j` walk segment `W_j(i)` tagged with its walk level `j`. -/
def levelSegment (j : ℕ) (i : Fin m) : List (ℕ × Fin m) :=
  (tours.walk j i).support.map (fun v ↦ (j, v))

/-- Concatenation of segments `levelSegment 0 i ++ ... ++ levelSegment (k - 1) i`. -/
def carRoutePrefix (i : Fin m) : ℕ → List (ℕ × Fin m)
  | 0 => []
  | k + 1 => carRoutePrefix i k ++ levelSegment T tours k i

/-- Complete route `W_0(i) ++ W_1(i) ++ ... ++ W_{maxLevel}(i)` of a car arriving at `i`. -/
def carRoute (i : Fin m) : List (ℕ × Fin m) :=
  carRoutePrefix T tours i (T.maxLevel + 1)

lemma levelSegment_eq (j : ℕ) (i : Fin m) :
    levelSegment T tours j i = (tours.walk j i).support.map (fun v ↦ (j, v)) := by
  rfl

lemma carRoutePrefix_zero (i : Fin m) : carRoutePrefix T tours i 0 = [] := by
  rfl

lemma carRoutePrefix_succ (i : Fin m) (k : ℕ) :
    carRoutePrefix T tours i (k + 1) = carRoutePrefix T tours i k ++ levelSegment T tours k i := by
  rfl

lemma carRoute_eq_prefix_append (i : Fin m) {k : ℕ} (hk : k ≤ T.maxLevel + 1) :
    ∃ rest : List (ℕ × Fin m), carRoute T tours i = carRoutePrefix T tours i k ++ rest := by
  unfold carRoute
  have hgen : ∀ n : ℕ, k ≤ n →
      ∃ rest : List (ℕ × Fin m),
        carRoutePrefix T tours i n = carRoutePrefix T tours i k ++ rest := by
    intro n hkn
    induction n with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨[], by simp⟩
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
      · exact ⟨[], by simp⟩
      · obtain ⟨rest, hrest⟩ := ih (Nat.le_of_lt_succ hlt)
        refine ⟨rest ++ levelSegment T tours n i, ?_⟩
        rw [carRoutePrefix_succ, hrest, List.append_assoc]
  exact hgen (T.maxLevel + 1) hk

private lemma walk_support_head {G : SimpleGraph (Fin m)} {u v : Fin m} (w : G.Walk u v) :
    w.support[0]'(by simp) = u := by
  cases w <;> rfl

private lemma walk_support_last {G : SimpleGraph (Fin m)} {u v : Fin m} (w : G.Walk u v) :
    w.support[w.support.length - 1]'(by
      have hpos : 0 < w.support.length :=
        List.length_pos_of_ne_nil (SimpleGraph.Walk.support_ne_nil w)
      omega) = v := by
  induction w with
  | nil => rfl
  | cons _ rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.length_cons]
    have hpos : 0 < rest.support.length :=
      List.length_pos_of_ne_nil (SimpleGraph.Walk.support_ne_nil rest)
    have hsub : rest.support.length + 1 - 1 = (rest.support.length - 1) + 1 := by omega
    simp only [hsub, List.getElem_cons_succ]
    exact ih

private lemma walk_support_adj {G : SimpleGraph (Fin m)} {u v : Fin m} (w : G.Walk u v)
    (r : ℕ) (hr : r + 1 < w.support.length) :
    G.Adj (w.support[r]'(by omega)) (w.support[r + 1]'hr) := by
  induction w generalizing r with
  | nil => simp at hr
  | cons hadj rest ih =>
    cases r with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      simpa [walk_support_head rest] using hadj
    | succ r' =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih r' (by simpa [SimpleGraph.Walk.support_cons] using hr)

private lemma levelSegment_ne_nil (j : ℕ) (i : Fin m) :
    levelSegment T tours j i ≠ [] := by
  simp [levelSegment, SimpleGraph.Walk.support_ne_nil]

private lemma levelSegment_pos_length (j : ℕ) (i : Fin m) :
    0 < (levelSegment T tours j i).length :=
  List.length_pos_of_ne_nil (levelSegment_ne_nil T tours j i)

private lemma levelSegment_first (j : ℕ) (i : Fin m) :
    (levelSegment T tours j i)[0]'(levelSegment_pos_length T tours j i) = (j, i) := by
  simp only [levelSegment, List.getElem_map]
  exact Prod.ext rfl (walk_support_head (tours.walk j i))

private lemma levelSegment_last (j : ℕ) (i : Fin m) :
    (levelSegment T tours j i)[(levelSegment T tours j i).length - 1]'(by
      have := levelSegment_pos_length T tours j i; omega) = (j, i) := by
  simp only [levelSegment, List.length_map, List.getElem_map]
  exact Prod.ext rfl (walk_support_last (tours.walk j i))

private lemma levelSegment_fst (j : ℕ) (i : Fin m) (r : ℕ)
    (hr : r < (levelSegment T tours j i).length) :
    ((levelSegment T tours j i)[r]'hr).1 = j := by
  simp [levelSegment]

lemma levelSegment_zero (i : Fin m) :
    levelSegment T tours 0 i = [(0, i)] := by
  have hw : tours.walk 0 i = SimpleGraph.Walk.nil := by
    cases hw' : tours.walk 0 i with
    | nil => rfl
    | cons hadj _ =>
      rw [T.levelGraph_zero] at hadj
      cases hadj
  simp [levelSegment, hw]

private lemma carRoutePrefix_length_succ (i : Fin m) (k : ℕ) :
    (carRoutePrefix T tours i (k + 1)).length =
      (carRoutePrefix T tours i k).length + (levelSegment T tours k i).length := by
  rw [carRoutePrefix, List.length_append]

private lemma carRoutePrefix_succ_getElem_left (i : Fin m) (k p : ℕ)
    (hp : p < (carRoutePrefix T tours i k).length)
    (hp' : p < (carRoutePrefix T tours i (k + 1)).length := by
      rw [carRoutePrefix_length_succ]; omega) :
    (carRoutePrefix T tours i (k + 1))[p]'hp' = (carRoutePrefix T tours i k)[p]'hp := by
  change (carRoutePrefix T tours i k ++ levelSegment T tours k i)[p]'hp' = _
  exact List.getElem_append_left hp

private lemma carRoutePrefix_succ_getElem_right (i : Fin m) (k p : ℕ)
    (hge : (carRoutePrefix T tours i k).length ≤ p)
    (hp : p < (carRoutePrefix T tours i (k + 1)).length) :
    (carRoutePrefix T tours i (k + 1))[p]'hp =
      (levelSegment T tours k i)[p - (carRoutePrefix T tours i k).length]'(by
        rw [carRoutePrefix_length_succ] at hp; omega) := by
  change (carRoutePrefix T tours i k ++ levelSegment T tours k i)[p]'hp = _
  exact List.getElem_append_right hge

private lemma carRoutePrefix_length_pos (i : Fin m) {k : ℕ} (hk : 0 < k) :
    0 < (carRoutePrefix T tours i k).length := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [carRoutePrefix_length_succ]
    have := levelSegment_pos_length T tours k' i
    omega

lemma carRoute_length_pos (i : Fin m) : 0 < (carRoute T tours i).length :=
  carRoutePrefix_length_pos T tours i (Nat.succ_pos _)

private lemma carRoutePrefix_getElem_zero (i : Fin m) {k : ℕ} (hk : 0 < k) :
    (carRoutePrefix T tours i k)[0]'(carRoutePrefix_length_pos T tours i hk) = (0, i) := by
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      have hge : (carRoutePrefix T tours i 0).length ≤ 0 := by simp [carRoutePrefix]
      rw [carRoutePrefix_succ_getElem_right T tours i 0 0 hge]
      simpa [carRoutePrefix] using levelSegment_first T tours 0 i
    | succ k'' =>
      have hpos : 0 < (carRoutePrefix T tours i (k'' + 1)).length :=
        carRoutePrefix_length_pos T tours i (Nat.succ_pos k'')
      rw [carRoutePrefix_succ_getElem_left T tours i (k'' + 1) 0 hpos]
      exact ih (Nat.succ_pos k'')

lemma carRoute_getElem_zero (i : Fin m) :
    (carRoute T tours i)[0]'(carRoute_length_pos T tours i) = (0, i) :=
  carRoutePrefix_getElem_zero T tours i (Nat.succ_pos _)

private lemma carRoutePrefix_last (i : Fin m) (k : ℕ) :
    (carRoutePrefix T tours i (k + 1))[(carRoutePrefix T tours i (k + 1)).length - 1]'(by
      have hpos : 0 < (carRoutePrefix T tours i (k + 1)).length :=
        carRoutePrefix_length_pos T tours i (Nat.succ_pos k)
      omega) = (k, i) := by
  have hlen := carRoutePrefix_length_succ T tours i k
  have hpos := levelSegment_pos_length T tours k i
  rw [carRoutePrefix_succ_getElem_right T tours i k _ (by omega)]
  have hidx : (carRoutePrefix T tours i (k + 1)).length - 1 -
      (carRoutePrefix T tours i k).length = (levelSegment T tours k i).length - 1 := by omega
  simp only [hidx]
  exact levelSegment_last T tours k i

private lemma carRoutePrefix_fst_lt (i : Fin m) (k : ℕ) (p : ℕ)
    (hp : p < (carRoutePrefix T tours i k).length) :
    ((carRoutePrefix T tours i k)[p]'hp).1 < k := by
  induction k generalizing p with
  | zero => simp [carRoutePrefix] at hp
  | succ k ih =>
    by_cases hlt : p < (carRoutePrefix T tours i k).length
    · rw [carRoutePrefix_succ_getElem_left T tours i k p hlt hp]
      exact Nat.lt_succ_of_lt (ih p hlt)
    · rw [carRoutePrefix_succ_getElem_right T tours i k p (Nat.le_of_not_lt hlt) hp,
        levelSegment_fst]
      exact Nat.lt_succ_self k

private lemma carRoutePrefix_fst_mono (i : Fin m) (k : ℕ) {p₁ p₂ : ℕ}
    (hle : p₁ ≤ p₂) (hp₂ : p₂ < (carRoutePrefix T tours i k).length) :
    ((carRoutePrefix T tours i k)[p₁]'(lt_of_le_of_lt hle hp₂)).1 ≤
      ((carRoutePrefix T tours i k)[p₂]'hp₂).1 := by
  induction k generalizing p₁ p₂ with
  | zero => simp [carRoutePrefix] at hp₂
  | succ k ih =>
    by_cases h2 : p₂ < (carRoutePrefix T tours i k).length
    · have h1 : p₁ < (carRoutePrefix T tours i k).length := lt_of_le_of_lt hle h2
      rw [carRoutePrefix_succ_getElem_left T tours i k p₁ h1,
        carRoutePrefix_succ_getElem_left T tours i k p₂ h2]
      exact ih hle h2
    · rw [carRoutePrefix_succ_getElem_right T tours i k p₂ (Nat.le_of_not_lt h2) hp₂,
        levelSegment_fst]
      by_cases h1 : p₁ < (carRoutePrefix T tours i k).length
      · rw [carRoutePrefix_succ_getElem_left T tours i k p₁ h1]
        exact Nat.le_of_lt (carRoutePrefix_fst_lt T tours i k p₁ h1)
      · rw [carRoutePrefix_succ_getElem_right T tours i k p₁ (Nat.le_of_not_lt h1),
          levelSegment_fst]

lemma carRoute_fst_mono (i : Fin m) {p₁ p₂ : ℕ} (hle : p₁ ≤ p₂)
    (hp₂ : p₂ < (carRoute T tours i).length) :
    ((carRoute T tours i)[p₁]'(lt_of_le_of_lt hle hp₂)).1 ≤
      ((carRoute T tours i)[p₂]'hp₂).1 :=
  carRoutePrefix_fst_mono T tours i (T.maxLevel + 1) hle hp₂

lemma carRoute_fst_le_maxLevel (i : Fin m) {p : ℕ} (hp : p < (carRoute T tours i).length) :
    ((carRoute T tours i)[p]'hp).1 ≤ T.maxLevel :=
  Nat.lt_succ_iff.mp (carRoutePrefix_fst_lt T tours i (T.maxLevel + 1) p hp)

private lemma carRoutePrefix_reachable (i : Fin m) (k : ℕ) {p : ℕ}
    (hp : p < (carRoutePrefix T tours i k).length) :
    (T.levelGraph ((carRoutePrefix T tours i k)[p]'hp).1).Reachable i
      ((carRoutePrefix T tours i k)[p]'hp).2 := by
  induction k generalizing p with
  | zero => simp [carRoutePrefix] at hp
  | succ k ih =>
    by_cases hlt : p < (carRoutePrefix T tours i k).length
    · rw [carRoutePrefix_succ_getElem_left T tours i k p hlt hp]
      exact ih hlt
    · rw [carRoutePrefix_succ_getElem_right T tours i k p (Nat.le_of_not_lt hlt) hp]
      simp only [levelSegment, List.getElem_map]
      exact ((tours.isEulerian k i).reachable_iff_mem_support _).mpr (List.getElem_mem _)

lemma carRoute_reachable (i : Fin m) {p : ℕ} (hp : p < (carRoute T tours i).length) :
    (T.levelGraph ((carRoute T tours i)[p]'hp).1).Reachable i
      ((carRoute T tours i)[p]'hp).2 :=
  carRoutePrefix_reachable T tours i (T.maxLevel + 1) hp

private lemma carRoutePrefix_exists_mem (i : Fin m) {j k : ℕ} (hjk : j < k)
    {h : Fin m} (hr : (T.levelGraph j).Reachable i h) :
    ∃ q : ℕ, ∃ hq : q < (carRoutePrefix T tours i k).length,
      (carRoutePrefix T tours i k)[q]'hq = (j, h) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hlt : j < k
    · obtain ⟨q, hq, heq⟩ := ih hlt
      have hq' : q < (carRoutePrefix T tours i (k + 1)).length := by
        rw [carRoutePrefix_length_succ]; omega
      exact ⟨q, hq', (carRoutePrefix_succ_getElem_left T tours i k q hq hq').trans heq⟩
    · have hjk_eq : j = k := by omega
      subst hjk_eq
      have hmem : h ∈ (tours.walk j i).support :=
        ((tours.isEulerian j i).reachable_iff_mem_support h).mp hr
      obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
      have hlen_seg : r < (levelSegment T tours j i).length := by
        simpa [levelSegment] using hr_lt
      let q := (carRoutePrefix T tours i j).length + r
      have hq : q < (carRoutePrefix T tours i (j + 1)).length := by
        rw [carRoutePrefix_length_succ]
        omega
      refine ⟨q, hq, ?_⟩
      rw [carRoutePrefix_succ_getElem_right T tours i j q (Nat.le_add_right _ _) hq]
      simp [levelSegment, q, hr_eq]

private lemma carRoutePrefix_eq_of_lt {i : Fin m} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {q : ℕ} (hq : q < (carRoutePrefix T tours i k₁).length) :
    ∃ hq₂ : q < (carRoutePrefix T tours i k₂).length,
      (carRoutePrefix T tours i k₂)[q]'hq₂ = (carRoutePrefix T tours i k₁)[q]'hq := by
  induction hk with
  | refl => exact ⟨hq, rfl⟩
  | @step k' _ ih =>
    obtain ⟨hq', heq⟩ := ih
    have hq'' : q < (carRoutePrefix T tours i (k' + 1)).length := by
      rw [carRoutePrefix_length_succ]; omega
    exact ⟨hq'', (carRoutePrefix_succ_getElem_left T tours i k' q hq' hq'').trans heq⟩

/-- If a car at route position `p` has reached level `ℓ`, then for every level `j < ℓ` and every
garage `h ∈ T_j(i)`, there is a strictly earlier index `q < p` visiting `(j, h)`. -/
lemma carRoute_exists_lt_of_level_lt (i : Fin m) {p : ℕ} (hp : p < (carRoute T tours i).length)
    {j : ℕ} (hj : j < ((carRoute T tours i)[p]'hp).1) {h : Fin m}
    (hr : (T.levelGraph j).Reachable i h) :
    ∃ q : ℕ, q < p ∧ ∃ hq : q < (carRoute T tours i).length,
      (carRoute T tours i)[q]'hq = (j, h) := by
  have hmax : ((carRoute T tours i)[p]'hp).1 ≤ T.maxLevel :=
    carRoute_fst_le_maxLevel T tours i hp
  have hj_le : j < T.maxLevel + 1 := by omega
  obtain ⟨q, hq_pref, heq_pref⟩ := carRoutePrefix_exists_mem T tours i (Nat.lt_succ_self j) hr
  obtain ⟨hq, heq⟩ := carRoutePrefix_eq_of_lt T tours (Nat.succ_le_of_lt hj_le) hq_pref
  have heq_full : (carRoute T tours i)[q]'hq = (j, h) := heq.trans heq_pref
  have hqp : q < p := by
    by_contra hge
    push Not at hge
    have hmono := carRoute_fst_mono T tours i hge hq
    rw [heq_full] at hmono
    omega
  exact ⟨q, hqp, hq, heq_full⟩

/-- Every garage `h : Fin m` appears at some index along `carRoute T tours i`. -/
lemma carRoute_visits_all (i h : Fin m) :
    ∃ q : ℕ, ∃ hq : q < (carRoute T tours i).length,
      (carRoute T tours i)[q]'hq = (T.maxLevel, h) :=
  carRoutePrefix_exists_mem T tours i (Nat.lt_succ_self T.maxLevel)
    (T.levelGraph_reachable_maxLevel i h)

private lemma carRoutePrefix_step_eq_or_adj (i : Fin m) (k : ℕ) {p : ℕ}
    (hp : p + 1 < (carRoutePrefix T tours i k).length) :
    ((carRoutePrefix T tours i k)[p]'(by omega)).2 =
      ((carRoutePrefix T tours i k)[p + 1]'hp).2 ∨
    T.graph.Adj ((carRoutePrefix T tours i k)[p]'(by omega)).2
      ((carRoutePrefix T tours i k)[p + 1]'hp).2 := by
  induction k generalizing p with
  | zero => simp [carRoutePrefix] at hp
  | succ k ih =>
    by_cases hlt1 : p + 1 < (carRoutePrefix T tours i k).length
    · rw [carRoutePrefix_succ_getElem_left T tours i k p (by omega),
        carRoutePrefix_succ_getElem_left T tours i k (p + 1) hlt1 hp]
      exact ih hlt1
    · by_cases hlt0 : p < (carRoutePrefix T tours i k).length
      · have hp_eq : p = (carRoutePrefix T tours i k).length - 1 := by omega
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'
          simp [carRoutePrefix] at hlt0
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
        have hp' : p + 1 < (carRoutePrefix T tours i (k' + 1 + 1)).length := hp
        change ((carRoutePrefix T tours i (k' + 1 + 1))[p]'(by omega)).2 =
            ((carRoutePrefix T tours i (k' + 1 + 1))[p + 1]'hp').2 ∨ _
        have hlt0' : p < (carRoutePrefix T tours i (k' + 1)).length := hlt0
        have hge1 : (carRoutePrefix T tours i (k' + 1)).length ≤ p + 1 := by
          change ¬ p + 1 < (carRoutePrefix T tours i (k' + 1)).length at hlt1
          omega
        rw [carRoutePrefix_succ_getElem_left T tours i (k' + 1) p hlt0',
          carRoutePrefix_succ_getElem_right T tours i (k' + 1) (p + 1) hge1 hp']
        have hp_eq' : p = (carRoutePrefix T tours i (k' + 1)).length - 1 := hp_eq
        have hsub0 : p + 1 - (carRoutePrefix T tours i (k' + 1)).length = 0 := by omega
        have hleft : (carRoutePrefix T tours i (k' + 1))[p]'hlt0' = (k', i) := by
          simp only [hp_eq']
          exact carRoutePrefix_last T tours i k'
        have hright : (levelSegment T tours (k' + 1) i)[p + 1 -
            (carRoutePrefix T tours i (k' + 1)).length]'(by
              have hlen := carRoutePrefix_length_succ T tours i (k' + 1)
              have hlt_tot : p + 1 < (carRoutePrefix T tours i (k' + 1 + 1)).length := hp
              omega) = (k' + 1, i) := by
          simp only [hsub0]
          exact levelSegment_first T tours (k' + 1) i
        rw [hleft, hright]
        left
        rfl
      · rw [carRoutePrefix_succ_getElem_right T tours i k p (Nat.le_of_not_lt hlt0),
          carRoutePrefix_succ_getElem_right T tours i k (p + 1) (by omega) hp]
        have hsub : p + 1 - (carRoutePrefix T tours i k).length =
            (p - (carRoutePrefix T tours i k).length) + 1 := by omega
        simp only [hsub, levelSegment, List.getElem_map]
        right
        have hlen_tot : (carRoutePrefix T tours i (k + 1)).length =
            (carRoutePrefix T tours i k).length + (tours.walk k i).support.length := by
          rw [carRoutePrefix_length_succ, levelSegment, List.length_map]
        exact T.levelGraph_le k (walk_support_adj (tours.walk k i) _ (by omega))

/-- Every consecutive step along `carRoute` either stays at the same garage (at a level
transition) or traverses an edge of `T.graph`. -/
lemma carRoute_step_eq_or_adj (i : Fin m) {p : ℕ} (hp : p + 1 < (carRoute T tours i).length) :
    ((carRoute T tours i)[p]'(by omega)).2 = ((carRoute T tours i)[p + 1]'hp).2 ∨
    T.graph.Adj ((carRoute T tours i)[p]'(by omega)).2 ((carRoute T tours i)[p + 1]'hp).2 :=
  carRoutePrefix_step_eq_or_adj T tours i (T.maxLevel + 1) hp

/-- Tree-metric distance of step `p → p + 1` along `carRoute T tours i`. -/
noncomputable def routeStepCost (i : Fin m) (p : ℕ) : ℝ :=
  if h : p + 1 < (carRoute T tours i).length then
    T.toWeightedTree.treeDist
      ((carRoute T tours i)[p]'(by omega)).2
      ((carRoute T tours i)[p + 1]'h).2
  else 0

lemma routeStepCost_of_lt (i : Fin m) {p : ℕ} (h : p + 1 < (carRoute T tours i).length) :
    routeStepCost T tours i p =
      T.toWeightedTree.treeDist
        ((carRoute T tours i)[p]'(by omega)).2
        ((carRoute T tours i)[p + 1]'h).2 := by
  unfold routeStepCost
  exact dite_eq_left h

lemma routeStepCost_nonneg (i : Fin m) (p : ℕ) : 0 ≤ routeStepCost T tours i p := by
  unfold routeStepCost
  split_ifs
  · exact T.toWeightedTree.treeDist_nonneg _ _
  · exact le_rfl

/-- Cumulative tree-metric distance of the first `p` steps along `carRoute T tours i`. -/
noncomputable def routePrefixCost (i : Fin m) (p : ℕ) : ℝ :=
  ∑ r ∈ Finset.range p, routeStepCost T tours i r

lemma routePrefixCost_zero (i : Fin m) : routePrefixCost T tours i 0 = 0 := by
  simp [routePrefixCost]

lemma routePrefixCost_succ (i : Fin m) (p : ℕ) :
    routePrefixCost T tours i (p + 1) = routePrefixCost T tours i p + routeStepCost T tours i p :=
  Finset.sum_range_succ _ _

lemma routePrefixCost_mono (i : Fin m) {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    routePrefixCost T tours i p₁ ≤ routePrefixCost T tours i p₂ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro r _ _
  exact routeStepCost_nonneg T tours i r

private lemma walk_support_sum_treeDist {j : ℕ} {u v : Fin m} (w : (T.levelGraph j).Walk u v) :
    ∑ r ∈ Finset.range (w.support.length - 1),
      (if hr : r + 1 < w.support.length then
        T.toWeightedTree.treeDist (w.support[r]'(by omega)) (w.support[r + 1]'hr)
      else 0) =
    (w.edges.map T.edgeWeight).sum := by
  induction w with
  | nil => simp
  | @cons a b c hadj rest ih =>
    have hpos : 0 < rest.support.length :=
      List.length_pos_of_ne_nil (SimpleGraph.Walk.support_ne_nil rest)
    have hlen : (SimpleGraph.Walk.cons hadj rest).support.length - 1 =
        (rest.support.length - 1) + 1 := by
      simp only [SimpleGraph.Walk.support_cons, List.length_cons]
      omega
    rw [hlen, Finset.sum_range_succ']
    have h0_lt : 0 + 1 < (SimpleGraph.Walk.cons hadj rest).support.length := by
      simp only [SimpleGraph.Walk.support_cons, List.length_cons]
      omega
    have hfirst :
        (if hr : 0 + 1 < (SimpleGraph.Walk.cons hadj rest).support.length then
          T.toWeightedTree.treeDist
            ((SimpleGraph.Walk.cons hadj rest).support[0]'(by omega))
            ((SimpleGraph.Walk.cons hadj rest).support[0 + 1]'hr)
        else 0) = T.edgeWeight s(a, b) := by
      rw [dite_eq_left h0_lt]
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ,
        walk_support_head rest]
      exact T.toWeightedTree.treeDist_adj (T.levelGraph_le j hadj)
    have hrest :
        ∑ k ∈ Finset.range (rest.support.length - 1),
          (if hr : k + 1 + 1 < (SimpleGraph.Walk.cons hadj rest).support.length then
            T.toWeightedTree.treeDist
              ((SimpleGraph.Walk.cons hadj rest).support[k + 1]'(by omega))
              ((SimpleGraph.Walk.cons hadj rest).support[k + 1 + 1]'hr)
          else 0) =
        (rest.edges.map T.edgeWeight).sum := by
      rw [← ih]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have h1 : k + 1 < rest.support.length := by omega
      have h2 : k + 1 + 1 < (SimpleGraph.Walk.cons hadj rest).support.length := by
        simp only [SimpleGraph.Walk.support_cons, List.length_cons]; omega
      rw [dite_eq_left h2, dite_eq_left h1]
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
    rw [hfirst, hrest]
    simp [SimpleGraph.Walk.edges_cons, add_comm]

private lemma routePrefixCost_prefixLen (i : Fin m) {k : ℕ} (hk : 0 < k)
    (hk_le : k ≤ T.maxLevel + 1) :
    routePrefixCost T tours i ((carRoutePrefix T tours i k).length - 1) =
      ∑ s ∈ Finset.range k, ((tours.walk s i).edges.map T.edgeWeight).sum := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hlen : (carRoutePrefix T tours i 1).length = 1 := by
        simp [carRoutePrefix, levelSegment_zero]
      have hw0 : tours.walk 0 i = SimpleGraph.Walk.nil := by
        cases hw' : tours.walk 0 i with
        | nil => rfl
        | cons hadj _ => rw [T.levelGraph_zero] at hadj; cases hadj
      simp [hlen, routePrefixCost_zero, hw0]
    | succ k' =>
      let L₁ := (carRoutePrefix T tours i (k' + 1)).length
      let L₂ := (levelSegment T tours (k' + 1) i).length
      have hL₁ : 0 < L₁ := carRoutePrefix_length_pos T tours i (Nat.succ_pos k')
      have hL₂ : 0 < L₂ := levelSegment_pos_length T tours (k' + 1) i
      have hL_tot : (carRoutePrefix T tours i (k' + 2)).length = L₁ + L₂ :=
        carRoutePrefix_length_succ T tours i (k' + 1)
      have hih := ih (Nat.succ_pos k') (Nat.le_of_succ_le hk_le)
      rw [Finset.sum_range_succ, ← hih, hL_tot]
      have hsplit : L₁ + L₂ - 1 = (L₁ - 1) + 1 + (L₂ - 1) := by omega
      rw [hsplit, routePrefixCost, Finset.sum_range_add, Finset.sum_range_succ]
      have hbound : routeStepCost T tours i (L₁ - 1) = 0 := by
        have hlt_pref : L₁ - 1 + 1 < (carRoutePrefix T tours i (k' + 2)).length := by omega
        have hlt_pref0 : L₁ - 1 < (carRoutePrefix T tours i (k' + 2)).length := by omega
        obtain ⟨hlt, heq1⟩ := carRoutePrefix_eq_of_lt T tours hk_le hlt_pref
        obtain ⟨_, heq0⟩ := carRoutePrefix_eq_of_lt T tours hk_le hlt_pref0
        rw [routeStepCost_of_lt T tours i hlt]
        simp only [carRoute]
        rw [heq0, heq1]
        have h0 : (carRoutePrefix T tours i (k' + 2))[L₁ - 1]'hlt_pref0 = (k', i) := by
          rw [carRoutePrefix_succ_getElem_left T tours i (k' + 1) (L₁ - 1) (by omega)]
          exact carRoutePrefix_last T tours i k'
        have h1 : (carRoutePrefix T tours i (k' + 2))[L₁ - 1 + 1]'hlt_pref = (k' + 1, i) := by
          rw [carRoutePrefix_succ_getElem_right T tours i (k' + 1) (L₁ - 1 + 1) (by omega) hlt_pref]
          have hidx : L₁ - 1 + 1 - L₁ = 0 := by omega
          simp only [L₁, hidx]
          exact levelSegment_first T tours (k' + 1) i
        rw [h0, h1]
        exact T.toWeightedTree.treeDist_self i
      have hseg : ∑ r ∈ Finset.range (L₂ - 1), routeStepCost T tours i ((L₁ - 1) + 1 + r) =
          ((tours.walk (k' + 1) i).edges.map T.edgeWeight).sum := by
        have hL₂_eq : L₂ = (tours.walk (k' + 1) i).support.length := by
          simp [L₂, levelSegment]
        have hrange : Finset.range (L₂ - 1) =
            Finset.range ((tours.walk (k' + 1) i).support.length - 1) := by rw [hL₂_eq]
        rw [← walk_support_sum_treeDist T (tours.walk (k' + 1) i), hrange]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hr
        have hr_supp : r + 1 < (tours.walk (k' + 1) i).support.length := by omega
        rw [dite_eq_left hr_supp]
        have hidx_eq : (L₁ - 1) + 1 + r = L₁ + r := by omega
        have hlt_pref : L₁ + r + 1 < (carRoutePrefix T tours i (k' + 2)).length := by omega
        have hlt_pref0 : L₁ + r < (carRoutePrefix T tours i (k' + 2)).length := by omega
        obtain ⟨hlt_full, heq1⟩ := carRoutePrefix_eq_of_lt T tours hk_le hlt_pref
        obtain ⟨_, heq0⟩ := carRoutePrefix_eq_of_lt T tours hk_le hlt_pref0
        rw [hidx_eq, routeStepCost_of_lt T tours i hlt_full]
        simp only [carRoute]
        rw [heq0, heq1]
        have hv0 : ((carRoutePrefix T tours i (k' + 2))[L₁ + r]'(by omega)).2 =
            (tours.walk (k' + 1) i).support[r]'(by omega) := by
          rw [carRoutePrefix_succ_getElem_right T tours i (k' + 1) (L₁ + r) (Nat.le_add_right L₁ r)]
          simp [levelSegment, L₁]
        have hv1 : ((carRoutePrefix T tours i (k' + 2))[L₁ + r + 1]'hlt_pref).2 =
            (tours.walk (k' + 1) i).support[r + 1]'hr_supp := by
          rw [carRoutePrefix_succ_getElem_right T tours i (k' + 1) (L₁ + r + 1) (by omega) hlt_pref]
          have hsub : L₁ + r + 1 - L₁ = r + 1 := by omega
          simp [levelSegment, L₁, hsub]
        rw [hv0, hv1]
      rw [hbound, add_zero, hseg]
      rfl

private lemma two_mul_le_two_pow (d : ℕ) (hd : 1 ≤ d) : 2 * d ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k' =>
      have hk := ih (by omega)
      have h2 : 2 ≤ 2 ^ (k' + 1) := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ']
      omega

/-- Per-car route cost upper bound (`main.tex`, Theorem 3 / `thm:icp_A`, lines 454–460):
a car reaching level `ℓ` travels total tree distance at most `(2m - 2) * 2^(ℓ - 1)` if `ℓ ≥ 1`
(and `0` if `ℓ = 0`). -/
theorem routePrefixCost_le_two_mul_pred_mul_level (i : Fin m) {p : ℕ}
    (hp : p < (carRoute T tours i).length) :
    let ℓ := ((carRoute T tours i)[p]'hp).1
    routePrefixCost T tours i p ≤
      (2 * (m : ℝ) - 2) * (if ℓ = 0 then 0 else (2 : ℝ) ^ (ℓ - 1)) := by
  classical
  intro ℓ
  have hℓ_le : ℓ ≤ T.maxLevel := carRoute_fst_le_maxLevel T tours i hp
  have hp_lt_pref : p < (carRoutePrefix T tours i (ℓ + 1)).length := by
    by_contra hge
    push Not at hge
    have hge_lvl : ∀ k : ℕ, ℓ + 1 ≤ k → ∀ q : ℕ, (hq : q < (carRoutePrefix T tours i k).length) →
        (carRoutePrefix T tours i (ℓ + 1)).length ≤ q →
        ℓ + 1 ≤ ((carRoutePrefix T tours i k)[q]'hq).1 := by
      intro k hk
      induction hk with
      | refl => intro q hq hqge; omega
      | @step k' hk' ih =>
        intro q hq hqge
        by_cases hlt : q < (carRoutePrefix T tours i k').length
        · rw [carRoutePrefix_succ_getElem_left T tours i k' q hlt hq]
          exact ih q hlt hqge
        · rw [carRoutePrefix_succ_getElem_right T tours i k' q (Nat.le_of_not_lt hlt) hq,
            levelSegment_fst]
          exact hk'
    have hcontr := hge_lvl (T.maxLevel + 1) (Nat.succ_le_succ hℓ_le) p hp hge
    change ℓ + 1 ≤ ℓ at hcontr
    omega
  have hcost_le : routePrefixCost T tours i p ≤
      ∑ s ∈ Finset.range (ℓ + 1), ((tours.walk s i).edges.map T.edgeWeight).sum := by
    calc
      routePrefixCost T tours i p
          ≤ routePrefixCost T tours i ((carRoutePrefix T tours i (ℓ + 1)).length - 1) :=
        routePrefixCost_mono T tours i (by omega)
      _ = ∑ s ∈ Finset.range (ℓ + 1), ((tours.walk s i).edges.map T.edgeWeight).sum :=
        routePrefixCost_prefixLen T tours i (Nat.succ_pos ℓ) (Nat.succ_le_succ hℓ_le)
  cases hℓ : ℓ with
  | zero =>
    have hw0 : tours.walk 0 i = SimpleGraph.Walk.nil := by
      cases hw' : tours.walk 0 i with
      | nil => rfl
      | cons hadj _ => rw [T.levelGraph_zero] at hadj; cases hadj
    rw [hℓ] at hcost_le
    simpa [hw0] using hcost_le
  | succ r =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hwalk_eq : ∀ s ∈ Finset.range (r + 2),
        ((tours.walk s i).edges.map T.edgeWeight).sum =
          2 * ∑ e ∈ T.levelEdges s i, T.edgeWeight e := fun s _ ↦
      T.walkWeight_eulerianTour s i (tours.walk s i) (tours.isEulerian s i)
    rw [hℓ] at hcost_le
    have h0 : T.levelEdges 0 i = ∅ := by
      ext e
      simp [PowerOfTwoTree.mem_levelEdges, T.levelGraph_zero]
    have hstep1 :
        ∑ s ∈ Finset.range (r + 2), ((tours.walk s i).edges.map T.edgeWeight).sum ≤
        ∑ e ∈ T.levelEdges (r + 1) i,
          2 * ((r + 1 - T.exp e : ℕ) : ℝ) * (2 : ℝ) ^ T.exp e := by
      rw [Finset.sum_congr rfl hwalk_eq, Finset.sum_range_succ', h0, Finset.sum_empty,
        mul_zero, add_zero]
      have hterm_le : ∀ s ∈ Finset.range (r + 1),
          2 * ∑ e ∈ T.levelEdges (s + 1) i, T.edgeWeight e ≤
          ∑ e ∈ T.levelEdges (r + 1) i,
            if T.exp e < s + 1 then 2 * T.edgeWeight e else 0 := by
        intro s hs
        rw [Finset.mem_range] at hs
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          exact Finset.mem_filter.mpr
            ⟨T.levelEdges_mono (by omega) i he, T.exp_lt_of_mem_levelEdges he⟩
        · intro e _ _
          exact mul_nonneg (by norm_num) (le_of_lt (T.edgeWeight_pos e))
      calc
        ∑ s ∈ Finset.range (r + 1), 2 * ∑ e ∈ T.levelEdges (s + 1) i, T.edgeWeight e
            ≤ ∑ s ∈ Finset.range (r + 1), ∑ e ∈ T.levelEdges (r + 1) i,
                if T.exp e < s + 1 then 2 * T.edgeWeight e else 0 :=
              Finset.sum_le_sum hterm_le
        _ = ∑ e ∈ T.levelEdges (r + 1) i, ∑ s ∈ Finset.range (r + 1),
              if T.exp e < s + 1 then 2 * T.edgeWeight e else 0 := Finset.sum_comm
        _ = ∑ e ∈ T.levelEdges (r + 1) i,
              2 * ((r + 1 - T.exp e : ℕ) : ℝ) * (2 : ℝ) ^ T.exp e := by
            apply Finset.sum_congr rfl
            intro e he
            have hexp : T.exp e < r + 1 := T.exp_lt_of_mem_levelEdges he
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard_filt : ((Finset.range (r + 1)).filter (fun s ↦ T.exp e < s + 1)).card =
                r + 1 - T.exp e := by
              have hset : (Finset.range (r + 1)).filter (fun s ↦ T.exp e < s + 1) =
                  Finset.Ico (T.exp e) (r + 1) := by
                ext s
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
                omega
              rw [hset, Nat.card_Ico]
            rw [hcard_filt, T.edgeWeight_eq]
            ring
    have hstep2 :
        ∑ e ∈ T.levelEdges (r + 1) i,
          2 * ((r + 1 - T.exp e : ℕ) : ℝ) * (2 : ℝ) ^ T.exp e ≤
        ∑ _e ∈ T.levelEdges (r + 1) i, (2 : ℝ) ^ (r + 1) := by
      apply Finset.sum_le_sum
      intro e he
      have hexp : T.exp e < r + 1 := T.exp_lt_of_mem_levelEdges he
      have hd : 1 ≤ r + 1 - T.exp e := by omega
      have hpow_nat : 2 * (r + 1 - T.exp e) ≤ 2 ^ (r + 1 - T.exp e) :=
        two_mul_le_two_pow _ hd
      have hpow_real : 2 * ((r + 1 - T.exp e : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1 - T.exp e) := by
        exact_mod_cast hpow_nat
      calc
        2 * ((r + 1 - T.exp e : ℕ) : ℝ) * (2 : ℝ) ^ T.exp e
            ≤ (2 : ℝ) ^ (r + 1 - T.exp e) * (2 : ℝ) ^ T.exp e :=
          mul_le_mul_of_nonneg_right hpow_real (by positivity)
        _ = (2 : ℝ) ^ (r + 1 - T.exp e + T.exp e) := (pow_add (2 : ℝ) _ _).symm
        _ = (2 : ℝ) ^ (r + 1) := by congr 1; omega
    have hcard_le : ((T.levelEdges (r + 1) i).card : ℝ) ≤ (m : ℝ) - 1 := by
      have hsub : (T.levelEdges (r + 1) i).card ≤ T.graph.edgeFinset.card :=
        Finset.card_le_card (T.levelEdges_subset_edgeFinset (r + 1) i)
      have htree_card : T.graph.edgeFinset.card + 1 = m := by
        simpa [Fintype.card_fin] using T.isTree.card_edgeFinset
      have hle_nat : (T.levelEdges (r + 1) i).card + 1 ≤ m := by omega
      have hle_real : ((T.levelEdges (r + 1) i).card : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    calc
      routePrefixCost T tours i p
          ≤ ∑ s ∈ Finset.range (r + 2), ((tours.walk s i).edges.map T.edgeWeight).sum := hcost_le
      _ ≤ ∑ e ∈ T.levelEdges (r + 1) i,
            2 * ((r + 1 - T.exp e : ℕ) : ℝ) * (2 : ℝ) ^ T.exp e := hstep1
      _ ≤ ∑ _e ∈ T.levelEdges (r + 1) i, (2 : ℝ) ^ (r + 1) := hstep2
      _ = ((T.levelEdges (r + 1) i).card : ℝ) * (2 : ℝ) ^ (r + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) - 1) * (2 : ℝ) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 * (m : ℝ) - 2) * (2 : ℝ) ^ r := by rw [pow_succ]; ring

end Papers.arxiv_2508_08381
