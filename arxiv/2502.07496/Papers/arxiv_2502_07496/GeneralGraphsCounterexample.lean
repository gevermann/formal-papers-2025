module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring
   Word-Representable Temporal Graphs", arXiv:2502.07496, https://arxiv.org/abs/2502.07496.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07496.Defs
public import Papers.arxiv_2502_07496.GeneralGraphs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-!
# Section 4 Counterexample Family: Refutation of Corollary 2, Lemma 6, Corollary 3, and Theorem 2

Using the spider word family `spiderWord K r` defined in `Papers.arxiv_2502_07496.GeneralGraphs`
(whose underlying graph is a connected `K`-legged spider tree of exact diameter `4` on `2 * K + 1`
vertices), this module establishes:

- Exact timestep-factor decomposition `timestepFactors_spiderWord` (lifetime `r * (K + 1) + 1`),
- Explorability from every starting vertex for `4 * K + 2 ≤ r` (`spiderWord_explorable`),
- Quadratic exploration lower bound `K ^ 2 + 1 ≤ W.duration` from any starting vertex
  (`spiderWord_exploration_lower_bound`), and
- Unconditional Case-2 disproofs under all standing and local hypotheses of:
  - **Corollary 2**:
    `not_everything_in_first_diam_steps`,
  - **Lemma 6**:
    `not_general_graphs_waiting_time`,
  - **Corollary 3**:
    `not_general_graphs_waiting_time_full`,
  - **Theorem 2**:
    `not_exploration_upper_bounds`,
  together with the non-vacuity witness `general_graphs_standing_hypotheses_nonvacuous`.
-/

public section

namespace Papers.arxiv_2502_07496

section SpiderTemporal

/-- Explicit timestep factor `t` of `spiderWord K r` (for `K ≥ 2`, `r ≥ 1`, `t ≤ r * (K + 1)`). -/
def spiderFactor {K : ℕ} (hK : 2 ≤ K) (r t : ℕ) : List (SpiderVertex K) :=
  if t = r * (K + 1) then
    [.center]
  else
    let q := t / (K + 1)
    let s := t % (K + 1)
    if s = 0 then
      if q = 0 then [.leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩]
      else [.center, .leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩]
    else if hs : s < K then
      [.leaf ⟨s - 1, by omega⟩, .leaf ⟨s, hs⟩, .mid ⟨s, hs⟩]
    else
      [.leaf ⟨K - 1, by omega⟩, .center] ++ spiderMidsRev K

private lemma finRange_succ_eq (m : ℕ) :
    List.finRange (m + 1) =
      (List.finRange m).map (Fin.castLE (Nat.le_succ m)) ++ [⟨m, Nat.lt_succ_self m⟩] := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.length_finRange] at h1
    simp only [List.getElem_finRange]
    by_cases hlt : idx < m
    · rw [List.getElem_append_left (by simp [hlt])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      have hlen : ((List.finRange m).map (Fin.castLE (Nat.le_succ m))).length = m := by simp
      have h0 : idx - ((List.finRange m).map (Fin.castLE (Nat.le_succ m))).length = 0 := by omega
      simp only [h0, List.getElem_singleton]
      exact Fin.ext (by simp only [Fin.val_cast]; omega)

private lemma spiderFactor_ne_nil {K : ℕ} (hK : 2 ≤ K) (r t : ℕ) :
    spiderFactor hK r t ≠ [] := by
  unfold spiderFactor
  dsimp only
  split_ifs <;> simp

private lemma spiderFactor_nodup {K : ℕ} (hK : 2 ≤ K) (r t : ℕ) :
    (spiderFactor hK r t).Nodup := by
  unfold spiderFactor
  dsimp only
  split_ifs with h1 h2 h3 h4
  · simp
  · simp
  · simp
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨?_, fun h ↦ by cases h⟩, fun h ↦ by cases h⟩
    intro heq
    have := congrArg Fin.val (SpiderVertex.leaf.inj heq)
    simp at this
    omega
  · rw [List.nodup_append]
    refine ⟨by simp, nodup_spiderMidsRev K, ?_⟩
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    obtain ⟨j, rfl⟩ := (mem_spiderMidsRev_iff b).mp hb
    rcases ha with rfl | rfl <;> (intro h; cases h)

private lemma spiderPeriod_eq_factors {K : ℕ} (hK : 2 ≤ K) :
    ((List.finRange (K + 1)).map fun s ↦
      if s.val = 0 then [.leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩]
      else if hs : s.val < K then [.leaf ⟨s.val - 1, by omega⟩, .leaf ⟨s.val, hs⟩, .mid ⟨s.val, hs⟩]
      else [.leaf ⟨K - 1, by omega⟩, .center] ++ spiderMidsRev K).flatten ++ [.center] =
    spiderPeriod K := by
  have hprefix : ∀ (m : ℕ) (hm : 1 ≤ m) (hmK : m ≤ K),
      ((List.finRange m).map fun s : Fin m ↦
        if s.val = 0 then
          [SpiderVertex.leaf (⟨0, by omega⟩ : Fin K), SpiderVertex.mid (⟨0, by omega⟩ : Fin K)]
        else [.leaf ⟨s.val - 1, by have := s.isLt; omega⟩,
          .leaf ⟨s.val, by have := s.isLt; omega⟩,
          .mid ⟨s.val, by have := s.isLt; omega⟩]).flatten ++
        [SpiderVertex.leaf ⟨m - 1, by omega⟩] =
      ((List.finRange m).flatMap fun s : Fin m ↦
        [SpiderVertex.leaf ⟨s.val, by have := s.isLt; omega⟩,
          .mid ⟨s.val, by have := s.isLt; omega⟩,
          .leaf ⟨s.val, by have := s.isLt; omega⟩]) := by
    intro m hm hmK
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        have h1 : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := by decide
        rw [h1]; simp
      | succ m' =>
        rw [finRange_succ_eq (m' + 1), List.map_append, List.flatten_append, List.flatMap_append]
        have hmap_eq :
            ((List.finRange (m' + 1)).map (Fin.castLE (Nat.le_succ (m' + 1)))).map
              (fun s : Fin (m' + 2) ↦
                if s.val = 0 then
                  [SpiderVertex.leaf (⟨0, by omega⟩ : Fin K),
                    SpiderVertex.mid (⟨0, by omega⟩ : Fin K)]
                else [.leaf ⟨s.val - 1, by have := s.isLt; omega⟩,
                  .leaf ⟨s.val, by have := s.isLt; omega⟩,
                  .mid ⟨s.val, by have := s.isLt; omega⟩]) =
            (List.finRange (m' + 1)).map (fun s : Fin (m' + 1) ↦
              if s.val = 0 then
                [SpiderVertex.leaf (⟨0, by omega⟩ : Fin K),
                  SpiderVertex.mid (⟨0, by omega⟩ : Fin K)]
              else [.leaf ⟨s.val - 1, by have := s.isLt; omega⟩,
                .leaf ⟨s.val, by have := s.isLt; omega⟩,
                .mid ⟨s.val, by have := s.isLt; omega⟩]) := by
          rw [List.map_map]; rfl
        rw [hmap_eq, List.flatMap_map]
        change ((List.finRange (m' + 1)).map _).flatten ++ _ ++ _ =
          ((List.finRange (m' + 1)).flatMap fun s : Fin (m' + 1) ↦
            [SpiderVertex.leaf ⟨s.val, by have := s.isLt; omega⟩,
              .mid ⟨s.val, by have := s.isLt; omega⟩,
              .leaf ⟨s.val, by have := s.isLt; omega⟩]) ++ _
        rw [← ih (by omega) (by omega)]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.flatMap_cons, List.flatMap_nil, Nat.add_eq_zero_iff,
          Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, List.append_assoc,
          List.cons_append, List.nil_append]
  rw [finRange_succ_eq K, List.map_append, List.flatten_append]
  have hmapK :
      ((List.finRange K).map (Fin.castLE (Nat.le_succ K))).map (fun s : Fin (K + 1) ↦
        if s.val = 0 then [SpiderVertex.leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩]
        else if hs : s.val < K then
          [.leaf ⟨s.val - 1, by omega⟩, .leaf ⟨s.val, hs⟩, .mid ⟨s.val, hs⟩]
        else [.leaf ⟨K - 1, by omega⟩, .center] ++ spiderMidsRev K) =
      (List.finRange K).map (fun s : Fin K ↦
        if s.val = 0 then [SpiderVertex.leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩]
        else [.leaf ⟨s.val - 1, by have := s.isLt; omega⟩,
          .leaf ⟨s.val, s.isLt⟩, .mid ⟨s.val, s.isLt⟩]) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply, Fin.val_castLE, s.isLt, ↓reduceDIte]
  rw [hmapK]
  have hlast :
      ([⟨K, Nat.lt_succ_self K⟩] : List (Fin (K + 1))).map (fun s ↦
        if s.val = 0 then [SpiderVertex.leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩]
        else if hs : s.val < K then
          [.leaf ⟨s.val - 1, by omega⟩, .leaf ⟨s.val, hs⟩, .mid ⟨s.val, hs⟩]
        else [.leaf ⟨K - 1, by omega⟩, .center] ++ spiderMidsRev K) =
      [[.leaf ⟨K - 1, by omega⟩, .center] ++ spiderMidsRev K] := by
    have hK0 : K ≠ 0 := by omega
    simp [hK0]
  rw [hlast, List.flatten_singleton]
  have hleg := hprefix K (by omega) le_rfl
  rw [← spiderLegs_eq] at hleg
  rw [spiderPeriod_eq]
  calc _ = (((List.finRange K).map fun s : Fin K ↦
          if s.val = 0 then [SpiderVertex.leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩]
          else [.leaf ⟨s.val - 1, by have := s.isLt; omega⟩,
            .leaf ⟨s.val, s.isLt⟩, .mid ⟨s.val, s.isLt⟩]).flatten ++
        [.leaf ⟨K - 1, by omega⟩]) ++ [.center] ++ spiderMidsRev K ++ [.center] := by
          simp [List.append_assoc]
    _ = spiderLegs K ++ [.center] ++ spiderMidsRev K ++ [.center] := by rw [hleg]

/-- Exact timestep-factor decomposition of `spiderWord K r` for `K ≥ 2, r ≥ 1`:
lifetime `r * (K + 1) + 1`, with factor `t` equal to `spiderFactor hK r t`. -/
theorem timestepFactors_spiderWord {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) :
    timestepFactors (spiderWord K r) =
      (List.finRange (r * (K + 1) + 1)).map fun t ↦ spiderFactor hK r t.val := by
  symm
  set fs := (List.finRange (r * (K + 1) + 1)).map fun t ↦ spiderFactor hK r t.val
  refine timestepFactors_eq_of_partition ?_ ?_ ?_
  · have hflat : ∀ m : ℕ, 1 ≤ m →
        ((List.finRange (m * (K + 1) + 1)).map fun t ↦ spiderFactor hK m t.val).flatten =
        wordPow (spiderPeriod K) m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          have hN : (0 + 1) * (K + 1) + 1 = K + 1 + 1 := by omega
          have hrew :
              ((List.finRange ((0 + 1) * (K + 1) + 1)).map fun t ↦
                spiderFactor hK (0 + 1) t.val).flatten =
              ((List.finRange (K + 1 + 1)).map fun t ↦ spiderFactor hK 1 t.val).flatten := by
            generalize (0 + 1) * (K + 1) + 1 = N at hN ⊢
            subst hN; rfl
          rw [hrew, finRange_succ_eq (K + 1), List.map_append, List.flatten_append, List.map_map,
            Nat.zero_add, wordPow_one]
          have htail :
              (([⟨K + 1, Nat.lt_succ_self (K + 1)⟩] : List (Fin (K + 1 + 1))).map fun t ↦
                spiderFactor hK 1 t.val).flatten = [.center] := by
            change spiderFactor hK 1 (K + 1) ++ [] = [.center]
            unfold spiderFactor
            simp only [Nat.one_mul, ↓reduceIte, List.append_nil]
          rw [htail]
          have hhead :
              (List.finRange (K + 1)).map
                ((fun t : Fin (K + 1 + 1) ↦ spiderFactor hK 1 t.val) ∘
                  Fin.castLE (Nat.le_succ (K + 1))) =
              (List.finRange (K + 1)).map fun s ↦
                if s.val = 0 then [.leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩]
                else if hs : s.val < K then
                  [.leaf ⟨s.val - 1, by omega⟩, .leaf ⟨s.val, hs⟩, .mid ⟨s.val, hs⟩]
                else [.leaf ⟨K - 1, by omega⟩, .center] ++ spiderMidsRev K := by
            apply List.map_congr_left
            intro s _
            simp only [Function.comp_apply, Fin.val_castLE, spiderFactor, Nat.one_mul,
              Nat.ne_of_lt s.isLt, ↓reduceIte, Nat.div_eq_of_lt s.isLt, Nat.mod_eq_of_lt s.isLt]
          rw [hhead]
          exact spiderPeriod_eq_factors hK
        | succ m' =>
          set q := m' + 1
          have hq1 : 1 ≤ q := by omega
          have hq_mul : (q + 1) * (K + 1) = q * (K + 1) + (K + 1) := Nat.succ_mul q (K + 1)
          have hih := ih hq1
          rw [wordPow_succ, ← hih]
          have hsplit_next : List.finRange ((q + 1) * (K + 1) + 1) =
              (List.finRange (q * (K + 1))).map (Fin.castLE (by omega)) ++
              ((List.finRange (K + 1)).map fun s ↦ ⟨q * (K + 1) + s.val, by omega⟩) ++
              [⟨(q + 1) * (K + 1), Nat.lt_succ_self _⟩] := by
            apply List.ext_getElem
            · simp; omega
            · intro idx h1 h2
              simp only [List.length_finRange] at h1
              simp only [List.getElem_finRange]
              by_cases h2lt : idx < (q + 1) * (K + 1)
              · rw [List.getElem_append_left (by simp; omega)]
                by_cases h1lt : idx < q * (K + 1)
                · rw [List.getElem_append_left (by simp [h1lt])]
                  simp
                · rw [List.getElem_append_right (by simp; omega)]
                  apply Fin.ext
                  simp only [List.length_map, List.length_finRange, List.getElem_map,
                    List.getElem_finRange, Fin.val_cast]
                  omega
              · rw [List.getElem_append_right (by simp; omega)]
                have h0 : idx - ((List.finRange (q * (K + 1))).map (Fin.castLE (by omega)) ++
                    (List.finRange (K + 1)).map fun s : Fin (K + 1) ↦
                      (⟨q * (K + 1) + s.val, by omega⟩ :
                        Fin ((q + 1) * (K + 1) + 1))).length = 0 := by
                  simp only [List.length_append, List.length_map, List.length_finRange]
                  omega
                simp only [h0, List.getElem_singleton]
                exact Fin.ext (by simp only [Fin.val_cast]; omega)
          rw [finRange_succ_eq (q * (K + 1)), hsplit_next]
          simp only [List.map_append, List.flatten_append, List.map_map, List.append_assoc]
          have hpref_eq :
              (List.finRange (q * (K + 1))).map
                ((fun t : Fin ((q + 1) * (K + 1) + 1) ↦ spiderFactor hK (q + 1) t.val) ∘
                  Fin.castLE (by omega)) =
              (List.finRange (q * (K + 1))).map
                ((fun t : Fin (q * (K + 1) + 1) ↦ spiderFactor hK q t.val) ∘
                  Fin.castLE (Nat.le_succ (q * (K + 1)))) := by
            apply List.map_congr_left
            intro t _
            have ht_lt : t.val < q * (K + 1) := t.isLt
            have ht1 : t.val ≠ (q + 1) * (K + 1) := by omega
            have ht2 : t.val ≠ q * (K + 1) := by omega
            simp [Function.comp_apply, spiderFactor, ht1, ht2]
          rw [hpref_eq]
          congr 1
          have hlast_prev :
              (([⟨q * (K + 1), Nat.lt_succ_self _⟩] : List (Fin (q * (K + 1) + 1))).map fun t ↦
                spiderFactor hK q t.val).flatten = [.center] := by
            simp [spiderFactor]
          have hlast_next :
              (([⟨(q + 1) * (K + 1), Nat.lt_succ_self _⟩] :
                List (Fin ((q + 1) * (K + 1) + 1))).map fun t ↦
                spiderFactor hK (q + 1) t.val).flatten = [.center] := by
            simp [spiderFactor]
          rw [hlast_prev, hlast_next]
          have hmid_split :
              List.finRange (K + 1) =
                ⟨0, by omega⟩ :: (List.finRange (K + 1)).tail := by
            cases hfr : List.finRange (K + 1) with
            | nil =>
              have := List.length_finRange (n := K + 1)
              rw [hfr] at this; simp at this
            | cons a as =>
              have ha : a = ⟨0, by omega⟩ := by
                have h0 : (List.finRange (K + 1))[0]'(by simp) = a := by simp [hfr]
                simpa using h0.symm
              subst ha; rfl
          have hperiod := spiderPeriod_eq_factors hK
          have hmid_eq :
              ((List.finRange (K + 1)).map
                ((fun t : Fin ((q + 1) * (K + 1) + 1) ↦ spiderFactor hK (q + 1) t.val) ∘
                  fun s : Fin (K + 1) ↦ ⟨q * (K + 1) + s.val, by omega⟩)).flatten =
              [.center] ++
                ((List.finRange (K + 1)).map fun s ↦
                  if s.val = 0 then [.leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩]
                  else if hs : s.val < K then
                    [.leaf ⟨s.val - 1, by omega⟩, .leaf ⟨s.val, hs⟩, .mid ⟨s.val, hs⟩]
                  else [.leaf ⟨K - 1, by omega⟩, .center] ++ spiderMidsRev K).flatten := by
            conv_lhs => rw [hmid_split]
            conv_rhs => rw [hmid_split]
            simp only [List.map_cons, List.flatten_cons]
            have h0_l :
                spiderFactor hK (q + 1) (q * (K + 1) + 0) =
                [.center, .leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩] := by
              have hne : q * (K + 1) + 0 ≠ (q + 1) * (K + 1) := by omega
              have hdiv : (q * (K + 1) + 0) / (K + 1) = q := by
                rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega)]
              have hmod : (q * (K + 1) + 0) % (K + 1) = 0 := by simp
              have hq0 : q ≠ 0 := by omega
              simp only [spiderFactor, hne, ↓reduceIte, hmod, hdiv, hq0]
            simp only [Function.comp_apply, h0_l, ↓reduceIte, List.cons_append, List.nil_append]
            have htail_eq :
                (List.finRange (K + 1)).tail.map
                  ((fun t : Fin ((q + 1) * (K + 1) + 1) ↦ spiderFactor hK (q + 1) t.val) ∘
                    fun s : Fin (K + 1) ↦ ⟨q * (K + 1) + s.val, by omega⟩) =
                (List.finRange (K + 1)).tail.map fun s ↦
                  if s.val = 0 then [.leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩]
                  else if hs : s.val < K then
                    [.leaf ⟨s.val - 1, by omega⟩, .leaf ⟨s.val, hs⟩, .mid ⟨s.val, hs⟩]
                  else [.leaf ⟨K - 1, by omega⟩, .center] ++ spiderMidsRev K := by
              apply List.map_congr_left
              intro s hs
              have hs_ne : s.val ≠ 0 := by
                intro h0
                have hs0 : s = ⟨0, by omega⟩ := Fin.ext h0
                have hnd := List.nodup_finRange (K + 1)
                rw [hmid_split, List.nodup_cons] at hnd
                exact hnd.1 (hs0 ▸ hs)
              have hne : q * (K + 1) + s.val ≠ (q + 1) * (K + 1) := by
                have := s.isLt; omega
              have hmod : (q * (K + 1) + s.val) % (K + 1) = s.val := by
                rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt s.isLt]
              simp [spiderFactor, hne, hmod, hs_ne]
            rw [htail_eq]
            rfl
          rw [hmid_eq, List.append_assoc, hperiod]
    rw [spiderWord_eq]
    exact hflat r hr
  · intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨spiderFactor_ne_nil hK r t.val, spiderFactor_nodup hK r t.val⟩
  · intro i hi
    have hi' : i + 1 < r * (K + 1) + 1 := by simpa [fs] using hi
    have hget1 : fs[i + 1]'hi = spiderFactor hK r (i + 1) := by simp [fs]
    have hget0 : fs[i]'(Nat.lt_of_succ_lt hi) = spiderFactor hK r i := by simp [fs]
    refine ⟨by rw [hget1]; exact spiderFactor_ne_nil hK r (i + 1), ?_⟩
    have hhead_eq : ∀ (l₁ l₂ : List (SpiderVertex K)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
        l₁ = l₂ → l₁.head h₁ = l₂.head h₂ := fun _ _ _ _ h ↦ by subst h; rfl
    rw [hhead_eq (fs[i + 1]'hi) (spiderFactor hK r (i + 1)) _ (spiderFactor_ne_nil hK r (i + 1))
      hget1, hget0]
    have hi_ne : i ≠ r * (K + 1) := by omega
    by_cases hlast : i + 1 = r * (K + 1)
    · have hhd : (spiderFactor hK r (i + 1)).head (spiderFactor_ne_nil hK r (i + 1)) = .center := by
        have hfac : spiderFactor hK r (i + 1) = [.center] := by simp [spiderFactor, hlast]
        exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
      rw [hhd]
      have hmod_i : i % (K + 1) = K := by
        have hr_mul : (r - 1) * (K + 1) + (K + 1) = r * (K + 1) := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
        have hi_eq : i = (r - 1) * (K + 1) + K := by omega
        rw [hi_eq, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp [spiderFactor, hi_ne, hmod_i, show K ≠ 0 by omega]
    · set s := i % (K + 1)
      have hdiv_mod : i = (i / (K + 1)) * (K + 1) + s := by
        have h := (Nat.div_add_mod i (K + 1)).symm
        rw [Nat.mul_comm] at h
        exact h
      by_cases hsK : s = K
      · have hi1_eq : i + 1 = (i / (K + 1) + 1) * (K + 1) := by
          rw [Nat.succ_mul]; omega
        have hmod1 : (i + 1) % (K + 1) = 0 := by rw [hi1_eq]; exact Nat.mul_mod_left _ _
        have hdiv1 : (i + 1) / (K + 1) ≠ 0 := by
          rw [hi1_eq, Nat.mul_div_cancel _ (Nat.succ_pos K)]
          exact Nat.succ_ne_zero _
        have hhd :
            (spiderFactor hK r (i + 1)).head (spiderFactor_ne_nil hK r (i + 1)) = .center := by
          have hfac : spiderFactor hK r (i + 1) =
              [.center, .leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩] := by
            simp [spiderFactor, hlast, hmod1, hdiv1]
          exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
        rw [hhd]
        simp [spiderFactor, hi_ne, show i % (K + 1) = K from hsK, show K ≠ 0 by omega]
      · have hs_lt : s < K := by have := Nat.mod_lt i (show 0 < K + 1 by omega); omega
        have hmod1 : (i + 1) % (K + 1) = s + 1 := by
          have hi1_eq : i + 1 = (i / (K + 1)) * (K + 1) + (s + 1) := by omega
          rw [hi1_eq, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hhd : (spiderFactor hK r (i + 1)).head (spiderFactor_ne_nil hK r (i + 1)) =
            .leaf ⟨s, hs_lt⟩ := by
          by_cases hs1 : s + 1 < K
          · have hfac : spiderFactor hK r (i + 1) =
                [.leaf ⟨s, hs_lt⟩, .leaf ⟨s + 1, hs1⟩, .mid ⟨s + 1, hs1⟩] := by
              simp [spiderFactor, hlast, hmod1, hs1]
            exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
          · have hs_eq : s = K - 1 := by omega
            have hfac : spiderFactor hK r (i + 1) =
                [.leaf ⟨s, hs_lt⟩, .center] ++ spiderMidsRev K := by
              have hnotlt : ¬ (s + 1) < K := hs1
              have hne0 : s + 1 ≠ 0 := by omega
              simp only [spiderFactor, hlast, ↓reduceIte, hmod1, hne0, hnotlt, ↓reduceDIte]
              congr 3
              exact Fin.ext (by change K - 1 = s; omega)
            exact hhead_eq _ _ _ (by simp) hfac
        rw [hhd]
        by_cases hs0 : s = 0
        · have h0 : (⟨s, hs_lt⟩ : Fin K) = ⟨0, by omega⟩ := Fin.ext hs0
          rw [h0]
          simp only [spiderFactor, hi_ne, ↓reduceIte, show i % (K + 1) = 0 from hs0]
          split_ifs <;> simp
        · simp only [spiderFactor, hi_ne, ↓reduceIte, show i % (K + 1) = s from rfl, hs0,
            hs_lt, ↓reduceDIte]
          simp

private lemma mem_spiderFactor_leaf_iff {K : ℕ} (hK : 2 ≤ K) {r t : ℕ}
    (ht : t < r * (K + 1) + 1) (i : Fin K) :
    SpiderVertex.leaf i ∈ spiderFactor hK r t ↔
      t < r * (K + 1) ∧ (t % (K + 1) = i.val ∨ t % (K + 1) = i.val + 1) := by
  unfold spiderFactor
  dsimp only
  by_cases hlast : t = r * (K + 1)
  · simp [hlast]
  · have ht_lt : t < r * (K + 1) := by omega
    simp only [hlast, ↓reduceIte, ht_lt, true_and]
    by_cases hs0 : t % (K + 1) = 0
    · simp only [hs0, ↓reduceIte]
      by_cases hq0 : t / (K + 1) = 0
      · simp only [hq0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          SpiderVertex.leaf.injEq, reduceCtorEq, Fin.ext_iff]
        omega
      · simp only [hq0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, false_or,
          SpiderVertex.leaf.injEq, reduceCtorEq, Fin.ext_iff]
        omega
    · simp only [hs0, ↓reduceIte]
      by_cases hsK : t % (K + 1) < K
      · simp only [hsK, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false,
          SpiderVertex.leaf.injEq, reduceCtorEq, Fin.ext_iff]
        omega
      · have hmodK : t % (K + 1) = K := by
          have := Nat.mod_lt t (show 0 < K + 1 by omega); omega
        simp only [hsK, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          SpiderVertex.leaf.injEq, reduceCtorEq, mem_spiderMidsRev_iff, exists_false,
          Fin.ext_iff]
        rw [hmodK]
        omega

private lemma mem_spiderFactor_mid_iff {K : ℕ} (hK : 2 ≤ K) {r t : ℕ}
    (ht : t < r * (K + 1) + 1) (i : Fin K) :
    SpiderVertex.mid i ∈ spiderFactor hK r t ↔
      t < r * (K + 1) ∧ (t % (K + 1) = i.val ∨ t % (K + 1) = K) := by
  unfold spiderFactor
  dsimp only
  by_cases hlast : t = r * (K + 1)
  · simp [hlast]
  · have ht_lt : t < r * (K + 1) := by omega
    simp only [hlast, ↓reduceIte, ht_lt, true_and]
    by_cases hs0 : t % (K + 1) = 0
    · simp only [hs0, ↓reduceIte]
      by_cases hq0 : t / (K + 1) = 0
      · simp only [hq0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, false_or,
          SpiderVertex.mid.injEq, reduceCtorEq, Fin.ext_iff]
        omega
      · simp only [hq0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, false_or,
          SpiderVertex.mid.injEq, reduceCtorEq, Fin.ext_iff]
        omega
    · simp only [hs0, ↓reduceIte]
      by_cases hsK : t % (K + 1) < K
      · simp only [hsK, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, false_or,
          SpiderVertex.mid.injEq, reduceCtorEq, Fin.ext_iff]
        omega
      · have hmodK : t % (K + 1) = K := by
          have := Nat.mod_lt t (show 0 < K + 1 by omega); omega
        simp only [hsK, ↓reduceDIte, List.mem_append, mem_spiderMidsRev_iff]
        rw [hmodK]
        simp only [or_true, iff_true]
        exact Or.inr ⟨i, rfl⟩

private lemma mem_spiderFactor_center_iff {K : ℕ} (hK : 2 ≤ K) {r t : ℕ} (hr : 1 ≤ r)
    (ht : t < r * (K + 1) + 1) :
    SpiderVertex.center ∈ spiderFactor hK r t ↔
      (t % (K + 1) = 0 ∧ 0 < t / (K + 1)) ∨ (t < r * (K + 1) ∧ t % (K + 1) = K) := by
  unfold spiderFactor
  dsimp only
  by_cases hlast : t = r * (K + 1)
  · subst hlast
    have hmod : (r * (K + 1)) % (K + 1) = 0 := by simp
    have hdiv : (r * (K + 1)) / (K + 1) = r := Nat.mul_div_cancel _ (Nat.succ_pos K)
    simp only [↓reduceIte, List.mem_singleton, true_iff, hmod, hdiv]
    exact Or.inl ⟨trivial, by omega⟩
  · have ht_lt : t < r * (K + 1) := by omega
    simp only [hlast, ↓reduceIte, ht_lt, true_and]
    by_cases hs0 : t % (K + 1) = 0
    · simp only [hs0, ↓reduceIte]
      by_cases hq0 : t / (K + 1) = 0
      · simp only [hq0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, false_or,
          reduceCtorEq, true_and, Nat.lt_irrefl, false_iff]
        omega
      · have hqpos : 0 < t / (K + 1) := Nat.pos_of_ne_zero hq0
        simp only [hq0, ↓reduceIte, List.mem_cons, true_or, true_and, hqpos]
    · simp only [hs0, ↓reduceIte]
      by_cases hsK : t % (K + 1) < K
      · simp only [hsK, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, false_or,
          reduceCtorEq, false_and, false_iff]
        omega
      · have hmodK : t % (K + 1) = K := by
          have := Nat.mod_lt t (show 0 < K + 1 by omega); omega
        simp only [hsK, ↓reduceDIte, List.mem_append, List.mem_cons]
        rw [hmodK]
        simp only [or_true, true_or]

private lemma spiderWord_snapshot_leaf_mid_iff {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r)
    (t : Fin (wordTemporalGraph (spiderWord K r)).lifetime) (i : Fin K) :
    ((wordTemporalGraph (spiderWord K r)).snapshot t).Adj (.leaf i) (.mid i) ↔
      t.val < r * (K + 1) ∧
        (t.val % (K + 1) = i.val ∨ t.val % (K + 1) = i.val + 1 ∨ t.val % (K + 1) = K) := by
  have hfac := timestepFactors_spiderWord hK hr
  have hlife : (wordTemporalGraph (spiderWord K r)).lifetime = r * (K + 1) + 1 := by
    rw [lifetime_wordTemporalGraph, hfac]; simp
  have ht_lt : t.val < r * (K + 1) + 1 := hlife ▸ t.isLt
  have hget : (timestepFactors (spiderWord K r))[t.val]'(by
      rw [← lifetime_wordTemporalGraph]; exact t.isLt) = spiderFactor hK r t.val := by
    simp [hfac]
  rw [wordTemporalGraph_snapshot_adj_iff, hget, mem_spiderFactor_leaf_iff hK ht_lt,
    mem_spiderFactor_mid_iff hK ht_lt]
  have hadj : (wordGraph (spiderWord K r)).Adj (.leaf i) (.mid i) :=
    (spiderWord_adj_iff hr _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  simp only [hadj, true_and]
  tauto

private lemma spiderWord_snapshot_mid_center_iff {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r)
    (t : Fin (wordTemporalGraph (spiderWord K r)).lifetime) (i : Fin K) :
    ((wordTemporalGraph (spiderWord K r)).snapshot t).Adj (.mid i) .center ↔
      (t.val < r * (K + 1) ∧ (t.val % (K + 1) = i.val ∨ t.val % (K + 1) = K)) ∨
        (t.val % (K + 1) = 0 ∧ 0 < t.val / (K + 1)) := by
  have hfac := timestepFactors_spiderWord hK hr
  have hlife : (wordTemporalGraph (spiderWord K r)).lifetime = r * (K + 1) + 1 := by
    rw [lifetime_wordTemporalGraph, hfac]; simp
  have ht_lt : t.val < r * (K + 1) + 1 := hlife ▸ t.isLt
  have hget : (timestepFactors (spiderWord K r))[t.val]'(by
      rw [← lifetime_wordTemporalGraph]; exact t.isLt) = spiderFactor hK r t.val := by
    simp [hfac]
  rw [wordTemporalGraph_snapshot_adj_iff, hget, mem_spiderFactor_mid_iff hK ht_lt,
    mem_spiderFactor_center_iff hK hr ht_lt]
  have hadj : (wordGraph (spiderWord K r)).Adj (.mid i) .center :=
    (spiderWord_adj_iff hr _ _).mpr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  simp only [hadj, true_and]
  tauto

/-- `wordTemporalGraph (spiderWord K r)` is explorable from every starting vertex whenever
`4 * K + 2 ≤ r`. -/
theorem spiderWord_explorable {K r : ℕ} (hK : 2 ≤ K) (hr : 4 * K + 2 ≤ r)
    (u : SpiderVertex K) :
    (wordTemporalGraph (spiderWord K r)).Explorable u := by
  have hr1 : 1 ≤ r := by omega
  have hlife : (wordTemporalGraph (spiderWord K r)).lifetime = r * (K + 1) + 1 := by
    rw [lifetime_wordTemporalGraph, timestepFactors_spiderWord hK hr1]; simp
  set G := wordGraph (spiderWord K r)
  have hto_center : ∃ p : G.Walk u .center, p.length ≤ 2 := by
    cases u with
    | leaf i =>
      have h1 : G.Adj (.leaf i) (.mid i) := (spiderWord_adj_iff hr1 _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      have h2 : G.Adj (.mid i) .center :=
        (spiderWord_adj_iff hr1 _ _).mpr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      exact ⟨.cons h1 (.cons h2 .nil), by simp⟩
    | mid i =>
      have h2 : G.Adj (.mid i) .center :=
        (spiderWord_adj_iff hr1 _ _).mpr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      exact ⟨.cons h2 .nil, by simp⟩
    | center => exact ⟨.nil, by simp⟩
  have hvisit_legs : ∀ (m : ℕ) (hm : m ≤ K),
      ∃ p : G.Walk .center .center,
        p.length ≤ 4 * m ∧
        (∀ i : Fin K, i.val < m →
          SpiderVertex.leaf i ∈ p.support ∧ SpiderVertex.mid i ∈ p.support) := by
    intro m hm
    induction m with
    | zero => exact ⟨.nil, by simp, fun _ hi ↦ by omega⟩
    | succ m ih =>
      obtain ⟨p, hp_len, hp_sup⟩ := ih (by omega)
      let ik : Fin K := ⟨m, hm⟩
      have h1 : G.Adj .center (.mid ik) :=
        (spiderWord_adj_iff hr1 _ _).mpr ⟨ik, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      have h2 : G.Adj (.mid ik) (.leaf ik) :=
        (spiderWord_adj_iff hr1 _ _).mpr ⟨ik, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      let loop : G.Walk .center .center :=
        .cons h1 (.cons h2 (.cons h2.symm (.cons h1.symm .nil)))
      refine ⟨p.append loop, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_append, loop, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil]
        omega
      · intro i hi
        by_cases hlt : i.val < m
        · exact ⟨(SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl (hp_sup i hlt).1),
            (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl (hp_sup i hlt).2)⟩
        · have heq : i = ik := Fin.ext (by change i.val = m; omega)
          subst heq
          exact ⟨(SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr (by simp [loop])),
            (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr (by simp [loop]))⟩
  obtain ⟨p0, hp0_len⟩ := hto_center
  obtain ⟨p1, hp1_len, hp1_sup⟩ := hvisit_legs K le_rfl
  let hom : G →g (wordTemporalGraph (spiderWord K r)).underlyingGraph :=
    SimpleGraph.Hom.ofLE (le_of_eq (underlyingGraph_wordTemporalGraph _).symm)
  let pFull : (wordTemporalGraph (spiderWord K r)).underlyingGraph.Walk u .center :=
    (p0.append p1).map hom
  have hpFull_len : pFull.length ≤ 4 * K + 2 := by
    simp only [pFull, SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_append]
    omega
  have hpFull_sup : ∀ v : SpiderVertex K, v ∈ pFull.support := by
    intro v
    have hv_orig : v ∈ (p0.append p1).support := by
      rw [SimpleGraph.Walk.mem_support_append_iff]
      cases v with
      | leaf i => exact Or.inr (hp1_sup i i.isLt).1
      | mid i => exact Or.inr (hp1_sup i i.isLt).2
      | center => exact Or.inr (SimpleGraph.Walk.start_mem_support p1)
    simpa [pFull, hom, SimpleGraph.Walk.support_map] using hv_orig
  obtain ⟨W, hstart, _, hvis, _⟩ :=
    TemporalWalk.ofStaticWalk_blocks pFull (P := K + 1) (fun k hk {a b} hadj ↦ by
      have hk_lt : k < r := by omega
      have hlt : k * (K + 1) + K < (wordTemporalGraph (spiderWord K r)).lifetime := by
        rw [hlife]
        have hmul : (k + 1) * (K + 1) ≤ r * (K + 1) := Nat.mul_le_mul_right _ hk_lt
        rw [Nat.succ_mul] at hmul
        omega
      refine ⟨⟨k * (K + 1) + K, hlt⟩,
        by change k * (K + 1) ≤ k * (K + 1) + K; omega,
        by change k * (K + 1) + K < (k + 1) * (K + 1); rw [Nat.succ_mul]; omega, ?_⟩
      rw [underlyingGraph_wordTemporalGraph] at hadj
      have hmodK : (k * (K + 1) + K) % (K + 1) = K := by
        rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hlt_rK : k * (K + 1) + K < r * (K + 1) := by
        have hmul : (k + 1) * (K + 1) ≤ r * (K + 1) := Nat.mul_le_mul_right _ hk_lt
        rw [Nat.succ_mul] at hmul
        omega
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
        (spiderWord_adj_iff hr1 a b).mp hadj
      · exact (spiderWord_snapshot_leaf_mid_iff hK hr1 _ i).mpr
          ⟨hlt_rK, Or.inr (Or.inr hmodK)⟩
      · exact ((spiderWord_snapshot_leaf_mid_iff hK hr1 _ i).mpr
          ⟨hlt_rK, Or.inr (Or.inr hmodK)⟩).symm
      · exact (spiderWord_snapshot_mid_center_iff hK hr1 _ i).mpr
          (Or.inl ⟨hlt_rK, Or.inr hmodK⟩)
      · exact ((spiderWord_snapshot_mid_center_iff hK hr1 _ i).mpr
          (Or.inl ⟨hlt_rK, Or.inr hmodK⟩)).symm)
  exact (TemporalGraph.explorable_iff _ _).mpr
    ⟨W, hstart, (TemporalWalk.explores_iff W).mpr fun v ↦ hvis v (hpFull_sup v)⟩

private lemma spider_step_exit_leaf {K r : ℕ} (hr : 1 ≤ r)
    (W : TemporalWalk (wordTemporalGraph (spiderWord K r)))
    {k₁ k₂ : Fin (W.stepCount + 1)} (hk : k₁ < k₂) {i : Fin K}
    (h1 : W.vertex k₁ = .leaf i) (h2 : W.vertex k₂ ≠ .leaf i ∧ W.vertex k₂ ≠ .mid i) :
    ∃ a b : Fin W.stepCount,
      k₁.val ≤ a.val ∧ a < b ∧ b.val < k₂.val ∧
      W.vertex a.castSucc = .leaf i ∧ W.vertex a.succ = .mid i ∧
      W.vertex b.castSucc = .mid i ∧ W.vertex b.succ = .center := by
  have hex_exit : ∀ (n : ℕ) (k : Fin (W.stepCount + 1)), k.val ≤ k₂.val → k₂.val - k.val = n →
      (W.vertex k = .leaf i ∨ W.vertex k = .mid i) →
      ∃ b : Fin W.stepCount, k.val ≤ b.val ∧ b.val < k₂.val ∧
        W.vertex b.castSucc = .mid i ∧ W.vertex b.succ = .center ∧
        (W.vertex k = .leaf i → ∃ a : Fin W.stepCount, k.val ≤ a.val ∧ a < b ∧
          W.vertex a.castSucc = .leaf i ∧ W.vertex a.succ = .mid i) := by
    intro n
    induction n with
    | zero =>
      intro k hk_le hdiff hin
      have hkeq : k = k₂ := Fin.ext (by omega)
      subst hkeq
      rcases hin with h | h
      · exact absurd h h2.1
      · exact absurd h h2.2
    | succ n ih =>
      intro k hk_le hdiff hin
      have hk_lt : k.val < W.stepCount := by omega
      let s : Fin W.stepCount := ⟨k.val, hk_lt⟩
      have hs_cast : s.castSucc = k := Fin.ext rfl
      have hadj : (wordGraph (spiderWord K r)).Adj (W.vertex s.castSucc) (W.vertex s.succ) :=
        ((wordTemporalGraph_snapshot_adj_iff _ _ _ _).mp (W.adj_step s)).1
      rw [hs_cast] at hadj
      rcases hin with hleaf | hmid
      · rw [hleaf] at hadj
        have hnext : W.vertex s.succ = .mid i := by
          obtain ⟨j, ⟨hj1, hj2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ := (spiderWord_adj_iff hr _ _).mp hadj
          · have hij := SpiderVertex.leaf.inj hj1; subst hij; exact hj2
          · cases h
          · cases h
          · cases h
        obtain ⟨b, hb_ge, hb_lt, hb1, hb2, _⟩ :=
          ih s.succ (by change k.val + 1 ≤ k₂.val; omega)
            (by change k₂.val - (k.val + 1) = n; omega) (Or.inr hnext)
        refine ⟨b, by change k.val + 1 ≤ b.val at hb_ge; omega,
          hb_lt, hb1, hb2, fun _ ↦ ⟨s, le_rfl, ?_, hs_cast ▸ hleaf, hnext⟩⟩
        change k.val < b.val
        change k.val + 1 ≤ b.val at hb_ge
        omega
      · rw [hmid] at hadj
        obtain ⟨j, ⟨h, _⟩ | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ | ⟨h, _⟩⟩ := (spiderWord_adj_iff hr _ _).mp hadj
        · cases h
        · have hij := SpiderVertex.mid.inj hj1; subst hij
          obtain ⟨b, hb_ge, hb_lt, hb1, hb2, _⟩ :=
            ih s.succ (by change k.val + 1 ≤ k₂.val; omega)
              (by change k₂.val - (k.val + 1) = n; omega) (Or.inl hj2)
          exact ⟨b, by change k.val + 1 ≤ b.val at hb_ge; omega, hb_lt, hb1, hb2,
            fun hl ↦ by cases (hmid.symm.trans hl)⟩
        · have hij := SpiderVertex.mid.inj hj1; subst hij
          exact ⟨s, le_rfl, by change k.val < k₂.val; omega, hs_cast ▸ hmid, hj2,
            fun hl ↦ by cases (hmid.symm.trans hl)⟩
        · cases h
  obtain ⟨b, _, hb_lt, hb1, hb2, hex_a⟩ :=
    hex_exit (k₂.val - k₁.val) k₁ (Nat.le_of_lt hk) rfl (Or.inl h1)
  obtain ⟨a, ha_ge, hab, ha1, ha2⟩ := hex_a h1
  exact ⟨a, b, ha_ge, hab, hb_lt, ha1, ha2, hb1, hb2⟩

private lemma spider_step_enter_leaf {K r : ℕ} (hr : 1 ≤ r)
    (W : TemporalWalk (wordTemporalGraph (spiderWord K r)))
    {k₁ k₂ : Fin (W.stepCount + 1)} (hk : k₁ < k₂) {j : Fin K}
    (h1 : W.vertex k₁ = .center) (h2 : W.vertex k₂ = .leaf j) :
    ∃ b c : Fin W.stepCount,
      k₁.val ≤ b.val ∧ b < c ∧ c.val < k₂.val ∧
      W.vertex b.castSucc = .center ∧ W.vertex b.succ = .mid j ∧
      W.vertex c.castSucc = .mid j ∧ W.vertex c.succ = .leaf j := by
  have hex_enter : ∀ (n : ℕ) (k : Fin (W.stepCount + 1)), k₁.val ≤ k.val → k.val - k₁.val = n →
      (W.vertex k = .leaf j ∨ W.vertex k = .mid j) →
      ∃ b : Fin W.stepCount, k₁.val ≤ b.val ∧ b.val < k.val ∧
        W.vertex b.castSucc = .center ∧ W.vertex b.succ = .mid j ∧
        (W.vertex k = .leaf j → ∃ c : Fin W.stepCount, b < c ∧ c.val < k.val ∧
          W.vertex c.castSucc = .mid j ∧ W.vertex c.succ = .leaf j) := by
    intro n
    induction n with
    | zero =>
      intro k hk_ge hdiff hin
      have hkeq : k = k₁ := Fin.ext (by omega)
      subst hkeq
      rcases hin with h | h <;> cases (h1.symm.trans h)
    | succ n ih =>
      intro k hk_ge hdiff hin
      have hk_pos : 0 < k.val := by omega
      let s : Fin W.stepCount := ⟨k.val - 1, by omega⟩
      have hs_succ : s.succ = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hadj : (wordGraph (spiderWord K r)).Adj (W.vertex s.castSucc) (W.vertex s.succ) :=
        ((wordTemporalGraph_snapshot_adj_iff _ _ _ _).mp (W.adj_step s)).1
      rw [hs_succ] at hadj
      rcases hin with hleaf | hmid
      · rw [hleaf] at hadj
        have hprev : W.vertex s.castSucc = .mid j := by
          obtain ⟨i, ⟨_, h⟩ | ⟨hi1, hi2⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩ := (spiderWord_adj_iff hr _ _).mp hadj
          · cases h
          · have hij := SpiderVertex.leaf.inj hi2; subst hij; exact hi1
          · cases h
          · cases h
        obtain ⟨b, hb_ge, hb_lt, hb1, hb2, _⟩ :=
          ih s.castSucc (by change k₁.val ≤ k.val - 1; omega)
            (by change (k.val - 1) - k₁.val = n; omega) (Or.inr hprev)
        refine ⟨b, hb_ge, by change b.val < k.val - 1 at hb_lt; omega, hb1, hb2,
          fun _ ↦ ⟨s, ?_, by change k.val - 1 < k.val; omega, hprev, hs_succ ▸ hleaf⟩⟩
        change b.val < k.val - 1
        exact hb_lt
      · rw [hmid] at hadj
        obtain ⟨i, ⟨hi1, hi2⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hi1, hi2⟩⟩ := (spiderWord_adj_iff hr _ _).mp hadj
        · have hij := SpiderVertex.mid.inj hi2; subst hij
          obtain ⟨b, hb_ge, hb_lt, hb1, hb2, _⟩ :=
            ih s.castSucc (by change k₁.val ≤ k.val - 1; omega)
              (by change (k.val - 1) - k₁.val = n; omega) (Or.inl hi1)
          exact ⟨b, hb_ge, by change b.val < k.val - 1 at hb_lt; omega, hb1, hb2,
            fun hl ↦ by cases (hmid.symm.trans hl)⟩
        · cases h
        · cases h
        · have hij := SpiderVertex.mid.inj hi2; subst hij
          exact ⟨s, by change k₁.val ≤ k.val - 1; omega, by change k.val - 1 < k.val; omega,
            hi1, hs_succ ▸ hmid, fun hl ↦ by cases (hmid.symm.trans hl)⟩
  obtain ⟨b, hb_ge, _, hb1, hb2, hex_c⟩ :=
    hex_enter (k₂.val - k₁.val) k₂ (Nat.le_of_lt hk) rfl (Or.inl h2)
  obtain ⟨c, hbc, hc_lt, hc1, hc2⟩ := hex_c h2
  exact ⟨b, c, hb_ge, hbc, hc_lt, hb1, hb2, hc1, hc2⟩

private lemma spider_first_exit_ge {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) {i : Fin K}
    {t₁ t₂ : Fin (wordTemporalGraph (spiderWord K r)).lifetime} (h12 : t₁ < t₂)
    (hact1 : ((wordTemporalGraph (spiderWord K r)).snapshot t₁).Adj (.leaf i) (.mid i))
    (hact2 : ((wordTemporalGraph (spiderWord K r)).snapshot t₂).Adj (.mid i) .center) :
    K ≤ t₂.val := by
  have h1 := (spiderWord_snapshot_leaf_mid_iff hK hr t₁ i).mp hact1
  have h2 := (spiderWord_snapshot_mid_center_iff hK hr t₂ i).mp hact2
  by_contra hlt
  have ht2_lt : t₂.val < K := by omega
  have ht1_lt : t₁.val < K := by have : t₁.val < t₂.val := h12; omega
  have hdiv2 : t₂.val / (K + 1) = 0 := Nat.div_eq_of_lt (by omega)
  have hmod2 : t₂.val % (K + 1) = t₂.val := Nat.mod_eq_of_lt (by omega)
  have hmod1 : t₁.val % (K + 1) = t₁.val := Nat.mod_eq_of_lt (by omega)
  rw [hdiv2, hmod2] at h2
  rw [hmod1] at h1
  have : t₁.val < t₂.val := h12
  omega

private lemma spider_leg_roundtrip_ge {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) {j : Fin K} {q : ℕ}
    {t₃ t₄ t₁' t₂' : Fin (wordTemporalGraph (spiderWord K r)).lifetime}
    (hq : q * (K + 1) ≤ t₃.val)
    (h34 : t₃ < t₄) (h41 : t₄ < t₁') (h12 : t₁' < t₂')
    (hact3 : ((wordTemporalGraph (spiderWord K r)).snapshot t₃).Adj .center (.mid j))
    (hact4 : ((wordTemporalGraph (spiderWord K r)).snapshot t₄).Adj (.mid j) (.leaf j))
    (hact1 : ((wordTemporalGraph (spiderWord K r)).snapshot t₁').Adj (.leaf j) (.mid j))
    (hact2 : ((wordTemporalGraph (spiderWord K r)).snapshot t₂').Adj (.mid j) .center) :
    q * (K + 1) + K ≤ t₂'.val := by
  have h3 := (spiderWord_snapshot_mid_center_iff hK hr t₃ j).mp hact3.symm
  have h4 := (spiderWord_snapshot_leaf_mid_iff hK hr t₄ j).mp hact4.symm
  have h1 := (spiderWord_snapshot_leaf_mid_iff hK hr t₁' j).mp hact1
  have h2 := (spiderWord_snapshot_mid_center_iff hK hr t₂' j).mp hact2
  by_contra hlt
  have hlt_all : t₂'.val < q * (K + 1) + K := by omega
  have hlt34 : t₃.val < t₄.val := h34
  have hlt41 : t₄.val < t₁'.val := h41
  have hlt12 : t₁'.val < t₂'.val := h12
  have hmod_eq : ∀ x : ℕ, q * (K + 1) ≤ x → x < q * (K + 1) + K →
      x % (K + 1) = x - q * (K + 1) := by
    intro x hx1 hx2
    have hsub : x = (K + 1) * q + (x - q * (K + 1)) := by rw [Nat.mul_comm]; omega
    conv_lhs => rw [hsub]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hm3 := hmod_eq t₃.val hq (by omega)
  have hm4 := hmod_eq t₄.val (by omega) (by omega)
  have hm1 := hmod_eq t₁'.val (by omega) (by omega)
  have hm2 := hmod_eq t₂'.val (by omega) (by omega)
  rw [hm3] at h3
  rw [hm4] at h4
  rw [hm1] at h1
  rw [hm2] at h2
  omega

/-- **Quadratic exploration lower bound** on `wordTemporalGraph (spiderWord K r)`:
for every `K ≥ 2` and `r ≥ 1`, every exploring temporal walk requires at least `K ^ 2 + 1`
timesteps, regardless of the starting vertex or lifetime `r * (K + 1) + 1`. -/
theorem spiderWord_exploration_lower_bound {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r)
    (W : TemporalWalk (wordTemporalGraph (spiderWord K r))) (hexp : W.Explores) :
    K ^ 2 + 1 ≤ W.duration := by
  classical
  have hvis_leaf : ∀ i : Fin K, ∃ k : Fin (W.stepCount + 1), W.vertex k = .leaf i :=
    fun i ↦ (TemporalWalk.visits_iff W _).mp ((TemporalWalk.explores_iff W).mp hexp (.leaf i))
  let pos : Fin K → Fin (W.stepCount + 1) := fun i ↦ Classical.choose (hvis_leaf i)
  have hpos_spec : ∀ i : Fin K, W.vertex (pos i) = .leaf i :=
    fun i ↦ Classical.choose_spec (hvis_leaf i)
  have hpos_inj : Function.Injective pos := by
    intro i j hij
    have h := (hpos_spec i).symm.trans (hij ▸ hpos_spec j)
    exact SpiderVertex.leaf.inj h
  let S : Finset (Fin (W.stepCount + 1)) := Finset.univ.image pos
  have hScard : S.card = K := by
    rw [Finset.card_image_of_injective _ hpos_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin K ↪o Fin (W.stepCount + 1) := S.orderEmbOfFin hScard
  have hemb_leaf : ∀ m : Fin K, ∃ i : Fin K, W.vertex (emb m) = .leaf i := by
    intro m
    have hmem : emb m ∈ S := Finset.orderEmbOfFin_mem S hScard m
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, hi ▸ hpos_spec i⟩
  let leafIdx : Fin K → Fin K := fun m ↦ Classical.choose (hemb_leaf m)
  have hleaf_eq : ∀ m : Fin K, W.vertex (emb m) = .leaf (leafIdx m) :=
    fun m ↦ Classical.choose_spec (hemb_leaf m)
  have hleaf_inj : Function.Injective leafIdx := by
    intro m₁ m₂ heq
    have hpos1 : emb m₁ = pos (leafIdx m₁) := by
      have hmem := Finset.orderEmbOfFin_mem S hScard m₁
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have hi_eq : i = leafIdx m₁ :=
        SpiderVertex.leaf.inj ((hi ▸ hpos_spec i).symm.trans (hleaf_eq m₁))
      exact hi.symm.trans (congrArg pos hi_eq)
    have hpos2 : emb m₂ = pos (leafIdx m₂) := by
      have hmem := Finset.orderEmbOfFin_mem S hScard m₂
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have hi_eq : i = leafIdx m₂ :=
        SpiderVertex.leaf.inj ((hi ▸ hpos_spec i).symm.trans (hleaf_eq m₂))
      exact hi.symm.trans (congrArg pos hi_eq)
    exact emb.injective (hpos1.trans (congrArg pos heq |>.trans hpos2.symm))
  have hind : ∀ (m : ℕ) (hm : m + 1 < K),
      ∃ b : Fin W.stepCount,
        b.val < (emb ⟨m + 1, hm⟩).val ∧
        W.vertex b.succ = .center ∧
        m * (K + 1) + K ≤ (W.time b).val := by
    intro m
    induction m with
    | zero =>
      intro hm
      let m0 : Fin K := ⟨0, by omega⟩
      let m1 : Fin K := ⟨1, hm⟩
      have hlt : emb m0 < emb m1 := emb.strictMono (by change (0 : ℕ) < 1; omega)
      have hne : leafIdx m0 ≠ leafIdx m1 := fun h ↦ by
        have := hleaf_inj h; simp [m0, m1] at this
      obtain ⟨a, b, _, hab, hb_lt, ha1, ha2, hb1, hb2⟩ :=
        spider_step_exit_leaf hr W hlt (hleaf_eq m0)
          ⟨by rw [hleaf_eq m1]; intro h; exact hne (SpiderVertex.leaf.inj h.symm),
           by rw [hleaf_eq m1]; intro h; cases h⟩
      have hact1 := W.adj_step a
      rw [ha1, ha2] at hact1
      have hact2 := W.adj_step b
      rw [hb1, hb2] at hact2
      have hge := spider_first_exit_ge hK hr (W.strictMono_time hab) hact1 hact2
      exact ⟨b, hb_lt, hb2, by simpa using hge⟩
    | succ m ih =>
      intro hm
      obtain ⟨b_prev, hb_prev_lt, hb_prev_c, hb_prev_time⟩ := ih (by omega)
      let mm : Fin K := ⟨m + 1, by omega⟩
      let mm' : Fin K := ⟨m + 2, hm⟩
      have hlt_enter : b_prev.succ < emb mm := by
        change b_prev.val + 1 < (emb mm).val
        have hne : b_prev.succ ≠ emb mm := by
          intro heq
          have := hb_prev_c.symm.trans (heq ▸ hleaf_eq mm)
          cases this
        have hle : b_prev.val + 1 ≤ (emb mm).val := hb_prev_lt
        have hne' : b_prev.val + 1 ≠ (emb mm).val := fun h ↦ hne (Fin.ext h)
        omega
      obtain ⟨b₂, c, hb₂_ge, hb₂c, hc_lt, hb₂1, hb₂2, hc1, hc2⟩ :=
        spider_step_enter_leaf hr W hlt_enter hb_prev_c (hleaf_eq mm)
      have hlt_exit : emb mm < emb mm' := emb.strictMono (by change m + 1 < m + 2; omega)
      have hne : leafIdx mm ≠ leafIdx mm' := fun h ↦ by
        have := hleaf_inj h
        have : m + 1 = m + 2 := congrArg Fin.val this
        omega
      obtain ⟨a, b₁, ha_ge, hab₁, hb₁_lt, ha1, ha2, hb₁1, hb₁2⟩ :=
        spider_step_exit_leaf hr W hlt_exit (hleaf_eq mm)
          ⟨by rw [hleaf_eq mm']; intro h; exact hne (SpiderVertex.leaf.inj h.symm),
           by rw [hleaf_eq mm']; intro h; cases h⟩
      have hprev_b₂ : b_prev < b₂ := by
        change b_prev.val < b₂.val
        change b_prev.val + 1 ≤ b₂.val at hb₂_ge
        omega
      have hc_a : c < a := by
        change c.val < a.val
        omega
      have hact3 := W.adj_step b₂; rw [hb₂1, hb₂2] at hact3
      have hact4 := W.adj_step c; rw [hc1, hc2] at hact4
      have hact1 := W.adj_step a; rw [ha1, ha2] at hact1
      have hact2 := W.adj_step b₁; rw [hb₁1, hb₁2] at hact2
      have ht₃_ge : (m + 1) * (K + 1) ≤ (W.time b₂).val := by
        have hlt_t : (W.time b_prev).val < (W.time b₂).val := W.strictMono_time hprev_b₂
        rw [Nat.succ_mul]
        omega
      have hge := spider_leg_roundtrip_ge hK hr ht₃_ge
        (W.strictMono_time hb₂c) (W.strictMono_time hc_a) (W.strictMono_time hab₁)
        hact3 hact4 hact1 hact2
      exact ⟨b₁, hb₁_lt, hb₁2, hge⟩
  obtain ⟨b_last, hb_last_lt, hb_last_c, hb_last_time⟩ := hind (K - 2) (by omega)
  let mLast : Fin K := ⟨K - 1, by omega⟩
  have hidx_eq : (⟨K - 2 + 1, by omega⟩ : Fin K) = mLast :=
    Fin.ext (by change K - 2 + 1 = K - 1; omega)
  rw [hidx_eq] at hb_last_lt
  have hlt_last : b_last.succ < emb mLast := by
    have hne : b_last.succ ≠ emb mLast := by
      intro heq
      have := hb_last_c.symm.trans (heq ▸ hleaf_eq mLast)
      cases this
    have hne' : b_last.val + 1 ≠ (emb mLast).val := fun h ↦ hne (Fin.ext h)
    change b_last.val + 1 < (emb mLast).val
    omega
  obtain ⟨b₂, c, hb₂_ge, hb₂c, _, _, _, _, _⟩ :=
    spider_step_enter_leaf hr W hlt_last hb_last_c (hleaf_eq mLast)
  have hprev_b₂ : b_last < b₂ := by
    change b_last.val < b₂.val
    change b_last.val + 1 ≤ b₂.val at hb₂_ge
    omega
  have hpos : 0 < W.stepCount := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdur : (W.time c).val + 1 ≤ W.duration := by
    rw [W.duration_of_pos hpos]
    have hle : c ≤ ⟨W.stepCount - 1, by omega⟩ := by
      change c.val ≤ W.stepCount - 1; omega
    have hmono : W.time c ≤ W.time ⟨W.stepCount - 1, by omega⟩ :=
      W.strictMono_time.monotone hle
    exact Nat.succ_le_succ hmono
  have ht1 : (W.time b_last).val < (W.time b₂).val := W.strictMono_time hprev_b₂
  have ht2 : (W.time b₂).val < (W.time c).val := W.strictMono_time hb₂c
  have hcalc : (K - 2) * (K + 1) + K + 2 = K ^ 2 := by
    have hK2 : K = (K - 2) + 2 := (Nat.sub_add_cancel hK).symm
    set t := K - 2
    rw [hK2, pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- **Disproof of Corollary 2**:
There exists a connected word-representable temporal graph of diameter `d = 4` (represented by
`spiderWord 5 1` on `11` vertices with lifetime `7`) containing an edge `(leaf 4, mid 4)` of
$U(TG(w))$ that is inactive across all of the first `d = 4` timesteps `0, 1, 2, 3`. -/
theorem not_everything_in_first_diam_steps :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (w : List V)
      (_ : (wordGraph w).diam ≤ (wordTemporalGraph w).lifetime),
      (wordGraph w).Represents w ∧
      (wordGraph w).Connected ∧
      ∃ (x y : V), (wordTemporalGraph w).underlyingGraph.Adj x y ∧
        ∀ t : Fin (wordGraph w).diam,
          ¬ ((wordTemporalGraph w).snapshot
              ⟨t.val, Nat.lt_of_lt_of_le t.isLt ‹_›⟩).Adj x y := by
  have hdiam : (wordGraph (spiderWord 5 1)).diam = 4 := spiderWord_diam (by omega) (by omega)
  have hlife : (wordTemporalGraph (spiderWord 5 1)).lifetime = 7 := by
    rw [lifetime_wordTemporalGraph, timestepFactors_spiderWord (by omega) (by omega)]; simp
  refine ⟨SpiderVertex 5, inferInstance, inferInstance, spiderWord 5 1, by omega,
    spiderWord_represents (by omega), spiderWord_connected (by omega),
    .leaf ⟨4, by omega⟩, .mid ⟨4, by omega⟩, ?_, ?_⟩
  · rw [underlyingGraph_wordTemporalGraph]
    exact (spiderWord_adj_iff (by omega) _ _).mpr ⟨⟨4, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
  · intro t hadj
    rw [spiderWord_snapshot_leaf_mid_iff (by omega) (by omega)] at hadj
    have ht4 : t.val < 4 := hdiam ▸ t.isLt
    have hmod : t.val % 6 = t.val := Nat.mod_eq_of_lt (by omega)
    simp only [hmod] at hadj
    omega

/-- **Disproof of Lemma 6**:
There exists a connected word-representable temporal graph of diameter `d = 4` (represented by
`spiderWord 7 2` on `15` vertices with lifetime `17`) with an edge `(leaf 0, mid 0)` active at
timestep `t = 1` (with `t + d + 2 ≤ T`) that is inactive across all `d + 1 = 5` subsequent
timesteps `t + 1, ..., t + d + 1` (`2, 3, 4, 5, 6`). -/
theorem not_general_graphs_waiting_time :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (w : List V)
      (x y : V) (t : ℕ)
      (ht : t + (wordGraph w).diam + 2 ≤ (wordTemporalGraph w).lifetime),
      (wordGraph w).Represents w ∧
      (wordGraph w).Connected ∧
      ((wordTemporalGraph w).snapshot ⟨t, by omega⟩).Adj x y ∧
      ∀ j : Fin ((wordGraph w).diam + 1),
        ¬ ((wordTemporalGraph w).snapshot ⟨t + 1 + j.val, by omega⟩).Adj x y := by
  have hdiam : (wordGraph (spiderWord 7 2)).diam = 4 := spiderWord_diam (by omega) (by omega)
  have hlife : (wordTemporalGraph (spiderWord 7 2)).lifetime = 17 := by
    rw [lifetime_wordTemporalGraph, timestepFactors_spiderWord (by omega) (by omega)]; simp
  refine ⟨SpiderVertex 7, inferInstance, inferInstance, spiderWord 7 2,
    .leaf ⟨0, by omega⟩, .mid ⟨0, by omega⟩, 1, by omega,
    spiderWord_represents (by omega), spiderWord_connected (by omega), ?_, ?_⟩
  · rw [spiderWord_snapshot_leaf_mid_iff (by omega) (by omega)]
    exact ⟨by change 1 < 2 * (7 + 1); omega, Or.inr (Or.inl (by change 1 % 8 = 0 + 1; decide))⟩
  · intro j hadj
    rw [spiderWord_snapshot_leaf_mid_iff (by omega) (by omega)] at hadj
    have hj : j.val < 5 := by omega
    have hmod : (1 + 1 + j.val) % 8 = 1 + 1 + j.val := Nat.mod_eq_of_lt (by omega)
    simp only [hmod] at hadj
    omega

/-- **Disproof of Corollary 3**:
There exists a connected word-representable temporal graph of diameter `d = 4` (represented by
`spiderWord 6 2` on `13` vertices with lifetime `15`) and a timestep `t = 0` (`t + d + 1 ≤ T`)
with an edge `(leaf 5, mid 5)` of $U(TG(w))$ inactive across all `d + 1 = 5` consecutive timesteps
`t, ..., t + d` (`0, 1, 2, 3, 4`). -/
theorem not_general_graphs_waiting_time_full :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (w : List V)
      (t : ℕ) (ht : t + (wordGraph w).diam + 1 ≤ (wordTemporalGraph w).lifetime),
      (wordGraph w).Represents w ∧
      (wordGraph w).Connected ∧
      ∃ (x y : V), (wordTemporalGraph w).underlyingGraph.Adj x y ∧
        ∀ j : Fin ((wordGraph w).diam + 1),
          ¬ ((wordTemporalGraph w).snapshot ⟨t + j.val, by omega⟩).Adj x y := by
  have hdiam : (wordGraph (spiderWord 6 2)).diam = 4 := spiderWord_diam (by omega) (by omega)
  have hlife : (wordTemporalGraph (spiderWord 6 2)).lifetime = 15 := by
    rw [lifetime_wordTemporalGraph, timestepFactors_spiderWord (by omega) (by omega)]; simp
  refine ⟨SpiderVertex 6, inferInstance, inferInstance, spiderWord 6 2, 0, by omega,
    spiderWord_represents (by omega), spiderWord_connected (by omega),
    .leaf ⟨5, by omega⟩, .mid ⟨5, by omega⟩, ?_, ?_⟩
  · rw [underlyingGraph_wordTemporalGraph]
    exact (spiderWord_adj_iff (by omega) _ _).mpr ⟨⟨5, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
  · intro j hadj
    rw [spiderWord_snapshot_leaf_mid_iff (by omega) (by omega)] at hadj
    have hj : j.val < 5 := by omega
    have hmod : (0 + j.val) % 7 = j.val := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hmod] at hadj
    omega

/-- **Disproof of Theorem 2**:
There exists a uniform periodic word `w = spiderWord 17 143` over `V = SpiderVertex 17`
(`n = 35` vertices, connected underlying spider tree of diameter `d = 4`, length
`|w| = 10010 ≥ 9940 = n * (2 * d * n + d)`) such that:
1. `w` represents `wordGraph w` (every vertex occurs `286` times),
2. `wordGraph w` is connected with exact diameter `d = 4`,
3. `|w| ≥ n * (2 * d * n + d)`,
4. `wordTemporalGraph w` IS explorable from every starting vertex `u : V`, and
5. NO starting vertex `u : V` admits an exploration walk within `2 * d * n` (= `280`) timesteps
   (every exploration walk requires at least `290` timesteps). -/
theorem not_exploration_upper_bounds :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (w : List V),
      (wordGraph w).Represents w ∧
      (wordGraph w).Connected ∧
      (wordGraph w).diam = 4 ∧
      Fintype.card V * (2 * (wordGraph w).diam * Fintype.card V + (wordGraph w).diam) ≤ w.length ∧
      (∀ u : V, (wordTemporalGraph w).Explorable u) ∧
      ∀ u : V, ¬ (wordTemporalGraph w).ExplorableWithin u
        (2 * (wordGraph w).diam * Fintype.card V) := by
  have hdiam : (wordGraph (spiderWord 17 143)).diam = 4 := spiderWord_diam (by omega) (by omega)
  have hcard : Fintype.card (SpiderVertex 17) = 35 := card_spiderVertex 17
  have hlen : (spiderWord 17 143).length = 10010 := by
    rw [length_spiderWord]
  refine ⟨SpiderVertex 17, inferInstance, inferInstance, spiderWord 17 143,
    spiderWord_represents (by omega), spiderWord_connected (by omega), hdiam,
    by rw [hcard, hdiam, hlen]; omega,
    spiderWord_explorable (by omega) (by omega), ?_⟩
  intro u hwithin
  obtain ⟨W, _, hexp, hdur⟩ := (TemporalGraph.explorableWithin_iff _ _ _).mp hwithin
  rw [hdiam, hcard] at hdur
  have hlb := spiderWord_exploration_lower_bound (K := 17) (r := 143) (by omega) (by omega) W hexp
  omega

/-- Public standing-hypothesis non-vacuity witness for Section 4: `spiderWord 2 25` over `5`
vertices is connected with exact diameter `4`, length `250 ≥ 5 * (2 * 4 * 5 + 4)`, and explorable
from every starting vertex. -/
theorem general_graphs_standing_hypotheses_nonvacuous :
    ∃ (w : List (SpiderVertex 2)),
      (wordGraph w).Represents w ∧
      (wordGraph w).Connected ∧
      (wordGraph w).diam = 4 ∧
      Fintype.card (SpiderVertex 2) *
        (2 * (wordGraph w).diam * Fintype.card (SpiderVertex 2) + (wordGraph w).diam) ≤ w.length ∧
      ∀ u, (wordTemporalGraph w).Explorable u := by
  have hdiam : (wordGraph (spiderWord 2 25)).diam = 4 := spiderWord_diam (by omega) (by omega)
  have hcard : Fintype.card (SpiderVertex 2) = 5 := card_spiderVertex 2
  have hlen : (spiderWord 2 25).length = 250 := by
    rw [length_spiderWord]
  exact ⟨spiderWord 2 25, spiderWord_represents (by omega), spiderWord_connected (by omega),
    hdiam, by rw [hcard, hdiam, hlen]; omega, spiderWord_explorable (by omega) (by omega)⟩

end SpiderTemporal

end Papers.arxiv_2502_07496
