module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Shunsuke Inenaga, "On the
   sensitivity of CDAWG-grammars", arXiv:2503.02415, https://arxiv.org/abs/2503.02415. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02415.N3B
public import Papers.arxiv_2503_02415.InDegreeOneCase2c
public import Papers.arxiv_2503_02415.CDAWGGrammar
public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sections 2.4 and 3.2: Edge Sensitivity, CDAWG-Grammar Sensitivity, and Main Theorem

This module completes the formalization of Fujimaru and Inenaga (*On the sensitivity of
CDAWG-grammars*, `arXiv:2503.02415`):

* **Section 2.4**:
  - `SingleEdit.lem_arb_edges_refined` and `SingleEdit.lem_arb_edges`: repaired Theorem 1
    (`e(T') + |Nmid| + 2|Nless| ≤ 2 e(T) + 5 |MR(T)| + |N₂| + 3`), including the deleted-edge
    term needed for Section 3.2.
  - `literal_theorem1_counterexample`: public counterexample showing that the literal bound in
    `main.tex` line 708 (which omits one copy of `e(T)`) fails already at `|T| = 40`.
* **Section 3.2**:
  - `SingleEdit.eqn_arb`: Equation (2) (`eqn:arb`),
    `g(T') - g(T) ≤ e(T) + 6 |MR(T)| + X_y - 2 |Vy| + 4`.
  - `SingleEdit.lem_value_MT`: Lemma 16 (`lem:value_MT`),
    `2 |MR(T)| ≤ min (e(T)) (e(T) - ω)` where `ω = X_y - 2 |Vy|`.
  - `cdawgGrammar_sensitivity_le` and `cdawgGrammar_sensitivity_of_editDist_eq_one`: the Main
    Theorem, establishing `g(T') - g(T) ≤ 4 e(T) + 4` for every single-character edit operation
    (both in `SingleEdit` form and via `Cslib.Algorithms.Lean.EditDistance.editDist`).
  - `main_theorem_nondegenerate_witness`: unconditional non-degenerate joint witness verifying
    that all main-theorem hypotheses are jointly realized on an intended-domain input.
-/

namespace Papers.arxiv_2503_02415

public section

variable {α : Type*}

/-! ## Section 2.4: Putting All Edge Bounds Together (Theorem 1) -/

theorem card_maximalSet_eq_succ [DecidableEq α] (T : List α) :
    (maximalSet T).card = (maximalRepeatSet T).card + 1 := by
  have hmem : T ∈ maximalSet T := mem_maximalSet.mpr (maximal_self T)
  have herase : maximalRepeatSet T = (maximalSet T).erase T := by
    ext x
    simp only [mem_maximalRepeatSet, Finset.mem_erase, mem_maximalSet, maximalRepeat_iff, and_comm]
  rw [herase, Finset.card_erase_add_one hmem]

namespace SingleEdit

/-- **Refined Theorem 1 (`lem:arb_edges`)**: for any canonical single edit `e`, retaining the
deleted-node out-degree sum `∑_{u ∈ MR(T) \ Q} D_T(u)` for cancellation in Section 3.2. -/
theorem lem_arb_edges_refined [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical) :
    cdawgSize e.edited + e.Nmid.card + 2 * e.Nless.card +
        (∑ u ∈ maximalRepeatSet e.orig \ e.Q, outDeg e.orig u) ≤
      2 * cdawgSize e.orig + 5 * (maximalRepeatSet e.orig).card + e.N2.card + 3 := by
  have hsplit := e.cdawgSize_edited_eq_sum_parts
  have h1 := e.lem_dt1
  have h2 := e.lem_dt2_refined
  have h3 := lem_dt3 hcan
  have hM := card_maximalSet_eq_succ e.orig
  omega

/-- **Repaired Theorem 1 (`lem:arb_edges`)**: for any canonical single edit `e`,
`e(T') + |Nmid| + 2|Nless| ≤ 2 e(T) + 5 |MR(T)| + |N₂| + 3`
(repairing the omitted copy of `e(T)` in `main.tex` line 708, matching `main.tex` line 1054). -/
theorem lem_arb_edges [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical) :
    cdawgSize e.edited + e.Nmid.card + 2 * e.Nless.card ≤
      2 * cdawgSize e.orig + 5 * (maximalRepeatSet e.orig).card + e.N2.card + 3 := by
  have := lem_arb_edges_refined hcan
  omega

/-! ## Section 3.2: Equation (2), Lemma 16 (`lem:value_MT`), and the Main Theorem -/

/-- **Equation (2) (`eqn:arb`)**: for any canonical single edit `e`,
`g(T') - g(T) ≤ e(T) + 6 |MR(T)| + X_y - 2 |Vy| + 4`. -/
theorem eqn_arb [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical) :
    (grammarSize (cdawgGrammar e.edited) : ℤ) - (grammarSize (cdawgGrammar e.orig) : ℤ) ≤
      (cdawgSize e.orig : ℤ) + 6 * ((maximalRepeatSet e.orig).card : ℤ) +
        (e.Xy : ℤ) - 2 * (e.Vy.card : ℤ) + 4 := by
  have hgram := grammarSize_sub_eq e.orig_hasUniqueEndMarker e.edited_hasUniqueEndMarker
  have hedges := lem_arb_edges_refined hcan
  have hvone := e.lem_arb_vone
  have hVY := e.lem_size_VY
  have hN2 := e.lem_size_N2
  have hM := card_maximalSet_eq_succ e.orig
  omega

theorem Vy_subset_maximalRepeatSet [DecidableEq α] (e : SingleEdit α) :
    e.Vy ⊆ maximalRepeatSet e.orig := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  exact (e.zLast_V2c_II_props hx).1

/-- **Lemma 16 (`lem:value_MT`)**: letting `ω = X_y - 2 |Vy|`,
`2 |MR(T)| ≤ min (e(T)) (e(T) - ω)` (equivalently `|MR(T)| ≤ (1/2) min(e(T), e(T) - ω)`). -/
theorem lem_value_MT [DecidableEq α] (e : SingleEdit α) :
    2 * ((maximalRepeatSet e.orig).card : ℤ) ≤
      min (cdawgSize e.orig : ℤ)
        ((cdawgSize e.orig : ℤ) - ((e.Xy : ℤ) - 2 * (e.Vy.card : ℤ))) := by
  rw [le_min_iff]
  constructor
  · have h2 := two_mul_card_maximalRepeat_le_cdawgSize e.orig_hasUniqueEndMarker
    omega
  · have hVy_sub := e.Vy_subset_maximalRepeatSet
    have hsplit : ∑ u ∈ maximalRepeatSet e.orig \ e.Vy, outDeg e.orig u + e.Sy =
        cdawgSize e.orig := by
      rw [cdawgSize_eq_sum_outDeg, Sy_eq_sum]
      exact Finset.sum_sdiff hVy_sub
    have hnoty : 2 * (maximalRepeatSet e.orig \ e.Vy).card ≤
        ∑ u ∈ maximalRepeatSet e.orig \ e.Vy, outDeg e.orig u := by
      calc
        2 * (maximalRepeatSet e.orig \ e.Vy).card
          = ∑ _u ∈ maximalRepeatSet e.orig \ e.Vy, 2 := by
            rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
        _ ≤ ∑ u ∈ maximalRepeatSet e.orig \ e.Vy, outDeg e.orig u :=
            Finset.sum_le_sum fun u hu =>
              fact_outdegree e.orig_hasUniqueEndMarker (Finset.mem_sdiff.mp hu).1
    have hcard := Finset.card_sdiff_add_card_eq_card hVy_sub
    have hxy := e.Xy_le_Sy
    omega

/-! ## Bridge to `Cslib.Algorithms.Lean.EditDistance` -/

private theorem editScript_eq_of_cost_zero [DecidableEq α]
    (s : Cslib.Algorithms.Lean.EditDistance.EditScript α)
    (h0 : Cslib.Algorithms.Lean.EditDistance.EditScript.cost
      Cslib.Algorithms.Lean.EditDistance.Costs.unit s = 0) :
    Cslib.Algorithms.Lean.EditDistance.EditScript.src s =
      Cslib.Algorithms.Lean.EditDistance.EditScript.tgt s := by
  induction s with
  | nil =>
    rw [Cslib.Algorithms.Lean.EditDistance.EditScript.src_nil,
      Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_nil]
  | cons o s ih =>
    rw [Cslib.Algorithms.Lean.EditDistance.EditScript.cost_cons] at h0
    rcases o with a | b | ⟨a, b⟩
    · simp [Cslib.Algorithms.Lean.EditDistance.EditOp.cost] at h0
    · simp [Cslib.Algorithms.Lean.EditDistance.EditOp.cost] at h0
    · simp only [Cslib.Algorithms.Lean.EditDistance.EditOp.cost,
        Cslib.Algorithms.Lean.EditDistance.Costs.unit_sub] at h0
      have h1 : (if a = b then 0 else 1) = 0 := by omega
      have h2 : Cslib.Algorithms.Lean.EditDistance.EditScript.cost
          Cslib.Algorithms.Lean.EditDistance.Costs.unit s = 0 := by omega
      have hab : a = b := by by_contra hne; simp [hne] at h1
      subst hab
      simp [Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
        Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
        Cslib.Algorithms.Lean.EditDistance.EditOp.src,
        Cslib.Algorithms.Lean.EditDistance.EditOp.tgt, ih h2]

private def diagScript (l : List α) : Cslib.Algorithms.Lean.EditDistance.EditScript α :=
  l.map fun a => Cslib.Algorithms.Lean.EditDistance.EditOp.sub a a

private theorem diagScript_cons (a : α) (l : List α) :
    diagScript (a :: l) = Cslib.Algorithms.Lean.EditDistance.EditOp.sub a a :: diagScript l :=
  rfl

private theorem diagScript_spec [DecidableEq α] (l : List α) :
    (diagScript l).src = l ∧ (diagScript l).tgt = l ∧
      (diagScript l).cost Cslib.Algorithms.Lean.EditDistance.Costs.unit = 0 := by
  induction l with
  | nil =>
    simp [diagScript]
  | cons a l ih =>
    simp only [diagScript_cons, Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
      Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
      Cslib.Algorithms.Lean.EditDistance.EditScript.cost_cons,
      Cslib.Algorithms.Lean.EditDistance.EditOp.src,
      Cslib.Algorithms.Lean.EditDistance.EditOp.tgt,
      Cslib.Algorithms.Lean.EditDistance.EditOp.cost,
      Cslib.Algorithms.Lean.EditDistance.Costs.unit_sub, ↓reduceIte, zero_add,
      List.singleton_append, ih.1, ih.2.1, ih.2.2, and_self]

private theorem editScript_append_src (s₁ s₂ : Cslib.Algorithms.Lean.EditDistance.EditScript α) :
    Cslib.Algorithms.Lean.EditDistance.EditScript.src (s₁ ++ s₂) = s₁.src ++ s₂.src := by
  induction s₁ with
  | nil => simp
  | cons o s ih =>
    simp [Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons, ih, List.append_assoc]

private theorem editScript_append_tgt (s₁ s₂ : Cslib.Algorithms.Lean.EditDistance.EditScript α) :
    Cslib.Algorithms.Lean.EditDistance.EditScript.tgt (s₁ ++ s₂) = s₁.tgt ++ s₂.tgt := by
  induction s₁ with
  | nil => simp
  | cons o s ih =>
    simp [Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons, ih, List.append_assoc]

private theorem editScript_append_cost (C : Cslib.Algorithms.Lean.EditDistance.Costs α)
    (s₁ s₂ : Cslib.Algorithms.Lean.EditDistance.EditScript α) :
    Cslib.Algorithms.Lean.EditDistance.EditScript.cost C (s₁ ++ s₂) =
      s₁.cost C + s₂.cost C := by
  induction s₁ with
  | nil => simp
  | cons o s ih =>
    simp [Cslib.Algorithms.Lean.EditDistance.EditScript.cost_cons, ih, Nat.add_assoc]

/-- Every `SingleEdit` has unit Levenshtein edit distance `1` in CSLib's `editDist`. -/
theorem editDist_unit_eq_one [DecidableEq α] (e : SingleEdit α) :
    Cslib.Algorithms.Lean.EditDistance.editDist
      Cslib.Algorithms.Lean.EditDistance.Costs.unit e.orig e.edited = 1 := by
  have hge1 : 1 ≤ Cslib.Algorithms.Lean.EditDistance.editDist
      Cslib.Algorithms.Lean.EditDistance.Costs.unit e.orig e.edited := by
    by_contra h0
    have hz : Cslib.Algorithms.Lean.EditDistance.editDist
        Cslib.Algorithms.Lean.EditDistance.Costs.unit e.orig e.edited = 0 := by omega
    have hopt := Cslib.Algorithms.Lean.EditDistance.optScript_spec
      Cslib.Algorithms.Lean.EditDistance.Costs.unit e.orig e.edited
    have heq := editScript_eq_of_cost_zero _ (hopt.2.2.trans hz)
    rw [hopt.1, hopt.2.1] at heq
    exact e.orig_ne_edited heq
  have hle1 : Cslib.Algorithms.Lean.EditDistance.editDist
      Cslib.Algorithms.Lean.EditDistance.Costs.unit e.orig e.edited ≤ 1 := by
    have hL := diagScript_spec e.left
    have hR := diagScript_spec e.right
    cases hk : e.kind with
    | ins c =>
      let s := diagScript e.left ++
        [Cslib.Algorithms.Lean.EditDistance.EditOp.ins c] ++ diagScript e.right
      have hsrc : s.src = e.orig := by
        rw [e.orig_ins hk]
        simp [s, editScript_append_src, hL.1, hR.1,
          Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
          Cslib.Algorithms.Lean.EditDistance.EditOp.src]
      have htgt : s.tgt = e.edited := by
        rw [e.edited_ins hk]
        simp [s, editScript_append_tgt, hL.2.1, hR.2.1,
          Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
          Cslib.Algorithms.Lean.EditDistance.EditOp.tgt]
      have hcost : s.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit = 1 := by
        simp [s, editScript_append_cost, hL.2.2, hR.2.2,
          Cslib.Algorithms.Lean.EditDistance.EditScript.cost_cons,
          Cslib.Algorithms.Lean.EditDistance.EditOp.cost]
      calc _ = Cslib.Algorithms.Lean.EditDistance.editDist
              Cslib.Algorithms.Lean.EditDistance.Costs.unit s.src s.tgt := by rw [hsrc, htgt]
        _ ≤ s.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit :=
            Cslib.Algorithms.Lean.EditDistance.editDist_le_cost _ s
        _ = 1 := hcost
    | del a =>
      let s := diagScript e.left ++
        [Cslib.Algorithms.Lean.EditDistance.EditOp.del a] ++ diagScript e.right
      have hsrc : s.src = e.orig := by
        rw [e.orig_del hk]
        simp [s, editScript_append_src, hL.1, hR.1,
          Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
          Cslib.Algorithms.Lean.EditDistance.EditOp.src]
      have htgt : s.tgt = e.edited := by
        rw [e.edited_del hk]
        simp [s, editScript_append_tgt, hL.2.1, hR.2.1,
          Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
          Cslib.Algorithms.Lean.EditDistance.EditOp.tgt]
      have hcost : s.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit = 1 := by
        simp [s, editScript_append_cost, hL.2.2, hR.2.2,
          Cslib.Algorithms.Lean.EditDistance.EditScript.cost_cons,
          Cslib.Algorithms.Lean.EditDistance.EditOp.cost]
      calc _ = Cslib.Algorithms.Lean.EditDistance.editDist
              Cslib.Algorithms.Lean.EditDistance.Costs.unit s.src s.tgt := by rw [hsrc, htgt]
        _ ≤ s.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit :=
            Cslib.Algorithms.Lean.EditDistance.editDist_le_cost _ s
        _ = 1 := hcost
    | sub a c =>
      have hvalid := e.kind_valid
      rw [hk] at hvalid
      let s := diagScript e.left ++
        [Cslib.Algorithms.Lean.EditDistance.EditOp.sub a c] ++ diagScript e.right
      have hsrc : s.src = e.orig := by
        rw [e.orig_sub hk]
        simp [s, editScript_append_src, hL.1, hR.1,
          Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
          Cslib.Algorithms.Lean.EditDistance.EditOp.src]
      have htgt : s.tgt = e.edited := by
        rw [e.edited_sub hk]
        simp [s, editScript_append_tgt, hL.2.1, hR.2.1,
          Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
          Cslib.Algorithms.Lean.EditDistance.EditOp.tgt]
      have hcost : s.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit = 1 := by
        simp [s, editScript_append_cost, hL.2.2, hR.2.2, hvalid.1,
          Cslib.Algorithms.Lean.EditDistance.EditScript.cost_cons,
          Cslib.Algorithms.Lean.EditDistance.EditOp.cost]
      calc _ = Cslib.Algorithms.Lean.EditDistance.editDist
              Cslib.Algorithms.Lean.EditDistance.Costs.unit s.src s.tgt := by rw [hsrc, htgt]
        _ ≤ s.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit :=
            Cslib.Algorithms.Lean.EditDistance.editDist_le_cost _ s
        _ = 1 := hcost
  omega

/-- Conversely, any two strings `T, T'` terminated by the same unique end-marker `$` (with
`|T|, |T'| ≥ 2`) at unit edit distance `1` arise from a `SingleEdit`. -/
theorem exists_of_editDist_eq_one [DecidableEq α] {T T' : List α} {d : α}
    (hT : HasUniqueEndMarker T d) (hT' : HasUniqueEndMarker T' d)
    (hdist : Cslib.Algorithms.Lean.EditDistance.editDist
      Cslib.Algorithms.Lean.EditDistance.Costs.unit T T' = 1) :
    ∃ e : SingleEdit α, e.orig = T ∧ e.edited = T' ∧ e.endMarker = d := by
  have hopt := Cslib.Algorithms.Lean.EditDistance.optScript_spec
    Cslib.Algorithms.Lean.EditDistance.Costs.unit T T'
  set s := Cslib.Algorithms.Lean.EditDistance.optScript
    Cslib.Algorithms.Lean.EditDistance.Costs.unit T T'
  have hs_cost : s.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit = 1 :=
    hopt.2.2.trans hdist
  have hsplit : ∀ (t : Cslib.Algorithms.Lean.EditDistance.EditScript α),
      t.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit = 1 →
      ∃ L R : List α, ∃ k : EditKind α,
        (match k with | .sub a c => a ≠ c | _ => True) ∧
        t.src = (match k with
          | .ins _ => L ++ R | .del a => L ++ a :: R | .sub a _ => L ++ a :: R) ∧
        t.tgt = (match k with
          | .ins c => L ++ c :: R | .del _ => L ++ R | .sub _ c => L ++ c :: R) := by
    intro t
    induction t with
    | nil =>
      intro h; simp at h
    | cons o rest ih =>
      intro h
      rw [Cslib.Algorithms.Lean.EditDistance.EditScript.cost_cons] at h
      rcases o with a | c | ⟨a, c⟩
      · have hrest : Cslib.Algorithms.Lean.EditDistance.EditScript.cost
            Cslib.Algorithms.Lean.EditDistance.Costs.unit rest = 0 := by
          simp only [Cslib.Algorithms.Lean.EditDistance.EditOp.cost,
            Cslib.Algorithms.Lean.EditDistance.Costs.unit_del] at h; omega
        have heq := editScript_eq_of_cost_zero rest hrest
        refine ⟨[], Cslib.Algorithms.Lean.EditDistance.EditScript.src rest, .del a, trivial, ?_, ?_⟩
        · simp [Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
            Cslib.Algorithms.Lean.EditDistance.EditOp.src]
        · simp [Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
            Cslib.Algorithms.Lean.EditDistance.EditOp.tgt, ← heq]
      · have hrest : Cslib.Algorithms.Lean.EditDistance.EditScript.cost
            Cslib.Algorithms.Lean.EditDistance.Costs.unit rest = 0 := by
          simp only [Cslib.Algorithms.Lean.EditDistance.EditOp.cost,
            Cslib.Algorithms.Lean.EditDistance.Costs.unit_ins] at h; omega
        have heq := editScript_eq_of_cost_zero rest hrest
        refine ⟨[], Cslib.Algorithms.Lean.EditDistance.EditScript.src rest, .ins c, trivial, ?_, ?_⟩
        · simp [Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
            Cslib.Algorithms.Lean.EditDistance.EditOp.src]
        · simp [Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
            Cslib.Algorithms.Lean.EditDistance.EditOp.tgt, ← heq]
      · by_cases hac : a = c
        · subst hac
          have hrest : Cslib.Algorithms.Lean.EditDistance.EditScript.cost
              Cslib.Algorithms.Lean.EditDistance.Costs.unit rest = 1 := by
            simp only [Cslib.Algorithms.Lean.EditDistance.EditOp.cost,
              Cslib.Algorithms.Lean.EditDistance.Costs.unit_sub, ↓reduceIte, zero_add] at h
            exact h
          rcases ih hrest with ⟨L, R, k, hk, hsrc, htgt⟩
          refine ⟨a :: L, R, k, hk, ?_, ?_⟩
          · cases k <;> simp [Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
              Cslib.Algorithms.Lean.EditDistance.EditOp.src, hsrc]
          · cases k <;> simp [Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
              Cslib.Algorithms.Lean.EditDistance.EditOp.tgt, htgt]
        · have hrest : Cslib.Algorithms.Lean.EditDistance.EditScript.cost
              Cslib.Algorithms.Lean.EditDistance.Costs.unit rest = 0 := by
            simp only [Cslib.Algorithms.Lean.EditDistance.EditOp.cost,
              Cslib.Algorithms.Lean.EditDistance.Costs.unit_sub, hac, ↓reduceIte] at h
            omega
          have heq := editScript_eq_of_cost_zero rest hrest
          refine ⟨[], Cslib.Algorithms.Lean.EditDistance.EditScript.src rest, .sub a c, hac, ?_, ?_⟩
          · simp [Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
              Cslib.Algorithms.Lean.EditDistance.EditOp.src]
          · simp [Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
              Cslib.Algorithms.Lean.EditDistance.EditOp.tgt, ← heq]
  rcases hsplit s hs_cost with ⟨L, R, k, hk, hsrc, htgt⟩
  rw [hopt.1] at hsrc
  rw [hopt.2.1] at htgt
  rcases hT with ⟨w, hwne, hdw, hTw⟩
  rcases hT' with ⟨w', hw'ne, hdw', hT'w⟩
  have hR_ne : R ≠ [] := by
    intro hR0
    subst hR0
    cases k with
    | ins c =>
      have h1 : T = L := by simpa using hsrc
      have h2 : T' = L ++ [c] := by simpa using htgt
      have hcd : c = d := by
        have := congrArg List.getLast? (h2.symm.trans hT'w)
        simpa [List.getLast?_append_of_ne_nil] using this
      subst hcd
      have hd_mem : c ∈ L := by rw [← h1, hTw]; simp
      have hL_eq : L = w' := List.append_inj_left' (h2.symm.trans hT'w) rfl
      exact hdw' (hL_eq ▸ hd_mem)
    | del a =>
      have h1 : T = L ++ [a] := by simpa using hsrc
      have h2 : T' = L := by simpa using htgt
      have had : a = d := by
        have := congrArg List.getLast? (h1.symm.trans hTw)
        simpa [List.getLast?_append_of_ne_nil] using this
      subst had
      have hd_mem : a ∈ L := by rw [← h2, hT'w]; simp
      have hL_eq : L = w := List.append_inj_left' (h1.symm.trans hTw) rfl
      exact hdw (hL_eq ▸ hd_mem)
    | sub a c =>
      have h1 : T = L ++ [a] := by simpa using hsrc
      have h2 : T' = L ++ [c] := by simpa using htgt
      have had : a = d := by
        have := congrArg List.getLast? (h1.symm.trans hTw)
        simpa [List.getLast?_append_of_ne_nil] using this
      have hcd : c = d := by
        have := congrArg List.getLast? (h2.symm.trans hT'w)
        simpa [List.getLast?_append_of_ne_nil] using this
      exact hk (had.trans hcd.symm)
  have hR_last : R.getLast hR_ne = d := by
    have hopt_last : R.getLast? = some d := by
      cases k with
      | ins c =>
        dsimp only at hsrc
        have := congrArg List.getLast? (hsrc.symm.trans hTw)
        simpa [List.getLast?_append_of_ne_nil _ hR_ne] using this
      | del a =>
        dsimp only at htgt
        have := congrArg List.getLast? (htgt.symm.trans hT'w)
        simpa [List.getLast?_append_of_ne_nil _ hR_ne] using this
      | sub a c =>
        dsimp only at hsrc
        have hne' : a :: R ≠ [] := List.cons_ne_nil _ _
        have := congrArg List.getLast? (hsrc.symm.trans hTw)
        simpa [List.getLast?_append_of_ne_nil _ hne', List.getLast?_cons_of_ne_nil hR_ne] using this
    rw [List.getLast?_eq_some_getLast hR_ne] at hopt_last
    exact Option.some.inj hopt_last
  have hR_split : R = R.dropLast ++ [d] := by
    rw [← hR_last]; exact (List.dropLast_append_getLast hR_ne).symm
  cases k with
  | ins c =>
    dsimp only at hk hsrc htgt
    have hw_eq : L ++ R.dropLast = w := by
      have h1 : (L ++ R.dropLast) ++ [d] = w ++ [d] := by
        rw [List.append_assoc, ← hR_split, ← hsrc, hTw]
      exact List.append_inj_left' h1 rfl
    have hw'_eq : L ++ c :: R.dropLast = w' := by
      have h1 : (L ++ c :: R.dropLast) ++ [d] = w' ++ [d] := by
        rw [List.append_assoc, List.cons_append, ← hR_split, ← htgt, hT'w]
      exact List.append_inj_left' h1 rfl
    have hdl : d ∉ L := fun h => hdw (hw_eq ▸ List.mem_append_left _ h)
    have hdr : d ∉ R.dropLast := fun h => hdw (hw_eq ▸ List.mem_append_right _ h)
    have hcd : c ≠ d := fun h => hdw' (hw'_eq ▸ by simp [h])
    have hne_d : L ++ R ≠ [d] := by
      intro h
      rw [hR_split, ← List.append_assoc] at h
      have h0 : L ++ R.dropLast = [] := List.append_inj_left' h rfl
      exact hwne (hw_eq.symm.trans h0)
    exact ⟨⟨L, R, .ins c, d, hR_ne, hR_last, hdl, hdr, ⟨hcd, hne_d⟩⟩, hsrc.symm, htgt.symm, rfl⟩
  | del a =>
    dsimp only at hk hsrc htgt
    have hw_eq : L ++ a :: R.dropLast = w := by
      have h1 : (L ++ a :: R.dropLast) ++ [d] = w ++ [d] := by
        rw [List.append_assoc, List.cons_append, ← hR_split, ← hsrc, hTw]
      exact List.append_inj_left' h1 rfl
    have hw'_eq : L ++ R.dropLast = w' := by
      have h1 : (L ++ R.dropLast) ++ [d] = w' ++ [d] := by
        rw [List.append_assoc, ← hR_split, ← htgt, hT'w]
      exact List.append_inj_left' h1 rfl
    have hdl : d ∉ L := fun h => hdw' (hw'_eq ▸ List.mem_append_left _ h)
    have hdr : d ∉ R.dropLast := fun h => hdw' (hw'_eq ▸ List.mem_append_right _ h)
    have had : a ≠ d := fun h => hdw (hw_eq ▸ by simp [h])
    have hne_d : L ++ R ≠ [d] := by
      intro h
      rw [hR_split, ← List.append_assoc] at h
      have h0 : L ++ R.dropLast = [] := List.append_inj_left' h rfl
      exact hw'ne (hw'_eq.symm.trans h0)
    exact ⟨⟨L, R, .del a, d, hR_ne, hR_last, hdl, hdr, ⟨had, hne_d⟩⟩, hsrc.symm, htgt.symm, rfl⟩
  | sub a c =>
    dsimp only at hk hsrc htgt
    have hw_eq : L ++ a :: R.dropLast = w := by
      have h1 : (L ++ a :: R.dropLast) ++ [d] = w ++ [d] := by
        rw [List.append_assoc, List.cons_append, ← hR_split, ← hsrc, hTw]
      exact List.append_inj_left' h1 rfl
    have hw'_eq : L ++ c :: R.dropLast = w' := by
      have h1 : (L ++ c :: R.dropLast) ++ [d] = w' ++ [d] := by
        rw [List.append_assoc, List.cons_append, ← hR_split, ← htgt, hT'w]
      exact List.append_inj_left' h1 rfl
    have hdl : d ∉ L := fun h => hdw (hw_eq ▸ List.mem_append_left _ h)
    have hdr : d ∉ R.dropLast := fun h => hdw (hw_eq ▸ List.mem_append_right _ (by simp [h]))
    have had : a ≠ d := fun h => hdw (hw_eq ▸ by simp [h])
    have hcd : c ≠ d := fun h => hdw' (hw'_eq ▸ by simp [h])
    exact ⟨⟨L, R, .sub a c, d, hR_ne, hR_last, hdl, hdr, ⟨hk, had, hcd⟩⟩, hsrc.symm, htgt.symm, rfl⟩

end SingleEdit

/-- **Main Theorem (SingleEdit form)**: for any single-character edit `e` (insertion, deletion, or
substitution preserving the unique end-marker `$`), the CDAWG-grammar size increases by at most
`4 e(T) + 4`. -/
theorem cdawgGrammar_sensitivity_le [DecidableEq α] (e : SingleEdit α) :
    (grammarSize (cdawgGrammar e.edited) : ℤ) - (grammarSize (cdawgGrammar e.orig) : ℤ) ≤
      4 * (cdawgSize e.orig : ℤ) + 4 := by
  obtain ⟨e', ho, hed, _, hcan⟩ := e.exists_canonical
  rw [← ho, ← hed]
  have heq := SingleEdit.eqn_arb hcan
  have hmt := e'.lem_value_MT
  rw [le_min_iff] at hmt
  omega

/-- **Main Theorem (`editDist = 1` form)**: for any two strings `T, T'` terminating with a unique
end-marker `d` at unit Levenshtein edit distance `1` (as defined in
`Cslib.Algorithms.Lean.EditDistance`), the CDAWG-grammar size increases by at most `4 e(T) + 4`. -/
theorem cdawgGrammar_sensitivity_of_editDist_eq_one [DecidableEq α] {T T' : List α} {d : α}
    (hT : HasUniqueEndMarker T d) (hT' : HasUniqueEndMarker T' d)
    (hdist : Cslib.Algorithms.Lean.EditDistance.editDist
      Cslib.Algorithms.Lean.EditDistance.Costs.unit T T' = 1) :
    (grammarSize (cdawgGrammar T') : ℤ) - (grammarSize (cdawgGrammar T) : ℤ) ≤
      4 * (cdawgSize T : ℤ) + 4 := by
  obtain ⟨e, ho, hed, _⟩ := SingleEdit.exists_of_editDist_eq_one hT hT' hdist
  rw [← ho, ← hed]
  exact cdawgGrammar_sensitivity_le e

/-! ## Public Counterexample for Discrepancy #2 (Literal Theorem 1, `main.tex` line 708) -/

private def thm1Body (k : ℕ) : List ℕ :=
  (List.range k).flatMap fun i => [0, 1, i + 2]

private def thm1Orig (k : ℕ) : List ℕ :=
  thm1Body k ++ [k + 2]

private def thm1Edited (k : ℕ) : List ℕ :=
  1 :: thm1Orig k

private theorem thm1Body_succ (k : ℕ) :
    thm1Body (k + 1) = thm1Body k ++ [0, 1, k + 2] := by
  simp [thm1Body, List.range_succ, List.flatMap_append]

private theorem thm1Body_length (k : ℕ) : (thm1Body k).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [thm1Body_succ, List.length_append, ih]; simp; omega

private theorem thm1Orig_length (k : ℕ) : (thm1Orig k).length = 3 * k + 1 := by
  rw [thm1Orig, List.length_append, thm1Body_length]; rfl

private theorem thm1Edited_length (k : ℕ) : (thm1Edited k).length = 3 * k + 2 := by
  rw [thm1Edited, List.length_cons, thm1Orig_length]

private theorem thm1Body_getElem (k t : ℕ) (ht : t < (thm1Body k).length) :
    (thm1Body k)[t]'ht =
      if t % 3 = 0 then 0 else if t % 3 = 1 then 1 else t / 3 + 2 := by
  induction k with
  | zero => simp [thm1Body] at ht
  | succ k ih =>
    have ht' : t < 3 * (k + 1) := by rwa [thm1Body_length] at ht
    by_cases hlt : t < 3 * k
    · have hlen : t < (thm1Body k).length := by rw [thm1Body_length]; exact hlt
      have hget : (thm1Body (k + 1))[t]'ht = (thm1Body k)[t]'hlen := by
        simp only [thm1Body_succ]
        exact List.getElem_append_left hlen
      rw [hget, ih hlen]
    · have hge : (thm1Body k).length ≤ t := by rw [thm1Body_length]; omega
      have hget : (thm1Body (k + 1))[t]'ht =
          ([0, 1, k + 2] : List ℕ)[t - (thm1Body k).length]'(by
            rw [thm1Body_length]; simp; omega) := by
        simp only [thm1Body_succ]
        exact List.getElem_append_right hge
      rw [hget]
      have hidx : t - (thm1Body k).length = t - 3 * k := by rw [thm1Body_length]
      have hr : t - 3 * k = 0 ∨ t - 3 * k = 1 ∨ t - 3 * k = 2 := by omega
      rcases hr with h0 | h1 | h2
      · have hm : t % 3 = 0 := by omega
        simp [hidx, h0, hm]
      · have hm : t % 3 = 1 := by omega
        simp [hidx, h1, hm]
      · have hm0 : t % 3 ≠ 0 := by omega
        have hm1 : t % 3 ≠ 1 := by omega
        have hd : t / 3 = k := by omega
        simp [hidx, h2, hm0, hm1, hd]

private theorem thm1Orig_getElem (k t : ℕ) (ht : t < (thm1Orig k).length) :
    (thm1Orig k)[t]'ht =
      if t = 3 * k then k + 2
      else if t % 3 = 0 then 0 else if t % 3 = 1 then 1 else t / 3 + 2 := by
  have ht' : t < 3 * k + 1 := by rwa [thm1Orig_length] at ht
  by_cases hlast : t = 3 * k
  · subst hlast
    have hge : (thm1Body k).length ≤ 3 * k := by rw [thm1Body_length]
    have hget : (thm1Orig k)[3 * k]'ht = ([k + 2] : List ℕ)[3 * k - (thm1Body k).length]'(by
        rw [thm1Body_length]; simp) := List.getElem_append_right hge
    rw [hget]
    simp [thm1Body_length]
  · have hlt : t < (thm1Body k).length := by rw [thm1Body_length]; omega
    have hget : (thm1Orig k)[t]'ht = (thm1Body k)[t]'hlt := List.getElem_append_left hlt
    rw [hget, thm1Body_getElem k t hlt]
    simp only [hlast, ↓reduceIte]

private theorem thm1Orig_ge_two_unique (k t₁ t₂ : ℕ)
    (h1 : t₁ < (thm1Orig k).length) (h2 : t₂ < (thm1Orig k).length)
    (hge : 2 ≤ (thm1Orig k)[t₁]'h1) (heq : (thm1Orig k)[t₁]'h1 = (thm1Orig k)[t₂]'h2) :
    t₁ = t₂ := by
  have hl1 : t₁ < 3 * k + 1 := by rwa [thm1Orig_length] at h1
  have hl2 : t₂ < 3 * k + 1 := by rwa [thm1Orig_length] at h2
  rw [thm1Orig_getElem k t₁ h1] at hge heq
  rw [thm1Orig_getElem k t₂ h2] at heq
  split_ifs at hge heq <;> omega

private theorem thm1Edited_ge_two_unique (k t₁ t₂ : ℕ)
    (h1 : t₁ < (thm1Edited k).length) (h2 : t₂ < (thm1Edited k).length)
    (hge : 2 ≤ (thm1Edited k)[t₁]'h1) (heq : (thm1Edited k)[t₁]'h1 = (thm1Edited k)[t₂]'h2) :
    t₁ = t₂ := by
  cases t₁ with
  | zero => simp [thm1Edited] at hge
  | succ t₁ =>
    cases t₂ with
    | zero => rw [heq] at hge; simp [thm1Edited] at hge
    | succ t₂ =>
      simp only [thm1Edited, List.getElem_cons_succ] at hge heq
      have := thm1Orig_ge_two_unique k t₁ t₂ (Nat.lt_of_succ_lt_succ h1)
        (Nat.lt_of_succ_lt_succ h2) hge heq
      omega

private theorem thm1_repeat_lt_two {T x : List ℕ}
    (huniq : ∀ t₁ t₂ (h1 : t₁ < T.length) (h2 : t₂ < T.length),
      2 ≤ T[t₁]'h1 → T[t₁]'h1 = T[t₂]'h2 → t₁ = t₂)
    {j₁ j₂ : ℕ} (h1 : OccursAt T x j₁) (h2 : OccursAt T x j₂) (hne : j₁ ≠ j₂)
    {r : ℕ} (hr : r < x.length) : x[r]'hr < 2 := by
  by_contra hge
  have hge2 : 2 ≤ x[r]'hr := by omega
  have he1 := SingleEdit.occursAt_getElem h1 r hr
  have he2 := SingleEdit.occursAt_getElem h2 r hr
  have := huniq (j₁ + r) (j₂ + r) (by have := h1.1; omega) (by have := h2.1; omega)
    (he1.symm ▸ hge2) (he1.trans he2.symm)
  omega

private theorem two_occursAt_of_maximalRepeat {T x : List ℕ} {d : ℕ}
    (hd : HasUniqueEndMarker T d) (hx : x ∈ maximalRepeatSet T) :
    ∃ j₁ j₂ : ℕ, j₁ ≠ j₂ ∧ OccursAt T x j₁ ∧ OccursAt T x j₂ := by
  have h2 := fact_outdegree hd hx
  rcases two_le_card_rightExts_iff.mp h2 with ⟨a, b, hab, ha, hb⟩
  rcases infix_iff_exists_occursAt.mp ha with ⟨j₁, h1⟩
  rcases infix_iff_exists_occursAt.mp hb with ⟨j₂, h2'⟩
  have hjne : j₁ ≠ j₂ := by
    intro heq; subst heq
    have h1' := occursAt_append_singleton_iff.mp h1
    have h2'' := occursAt_append_singleton_iff.mp h2'
    exact hab (h1'.2.2.symm.trans h2''.2.2)
  exact ⟨j₁, j₂, hjne, (occursAt_append_singleton_iff.mp h1).1,
    (occursAt_append_singleton_iff.mp h2').1⟩

private theorem thm1Orig_maximalRepeatSet {k : ℕ} (hk : 2 ≤ k) :
    maximalRepeatSet (thm1Orig k) = {[], [0, 1]} := by
  have hT_end : HasUniqueEndMarker (thm1Orig k) (k + 2) := by
    refine ⟨thm1Body k, ?_, ?_, rfl⟩
    · intro h0; have := thm1Body_length k; rw [h0] at this; simp at this; omega
    · intro hmem
      rcases List.getElem_of_mem hmem with ⟨t, ht, hval⟩
      rw [thm1Body_getElem k t ht] at hval
      have hlen : t < 3 * k := by rwa [thm1Body_length] at ht
      split_ifs at hval <;> omega
  have hocc_01 : ∀ i < k, OccursAt (thm1Orig k) [0, 1] (3 * i) := by
    intro i hi
    refine ⟨by rw [thm1Orig_length]; simp; omega, ?_⟩
    apply List.ext_getElem (by simp [thm1Orig_length]; omega)
    intro r hr1 hr2
    rw [List.getElem_take, List.getElem_drop, thm1Orig_getElem]
    have hr' : r = 0 ∨ r = 1 := by simp at hr2; omega
    rcases hr' with rfl | rfl <;> simp <;> omega
  have h01_mr : [0, 1] ∈ maximalRepeatSet (thm1Orig k) := by
    rw [mem_maximalRepeatSet]
    refine ⟨⟨⟨infix_iff_exists_occursAt.mpr ⟨0, hocc_01 0 (by omega)⟩, Or.inr ?_⟩,
      ⟨infix_iff_exists_occursAt.mpr ⟨0, hocc_01 0 (by omega)⟩,
        Or.inl (two_le_card_rightExts_iff.mpr ⟨2, 3, by decide, ?_, ?_⟩)⟩⟩, ?_⟩
    · have h0 : (thm1Orig k).take 2 = [0, 1] := by simpa using (hocc_01 0 (by omega)).2
      exact ⟨(thm1Orig k).drop 2, by rw [← h0]; exact List.take_append_drop 2 _⟩
    · refine infix_iff_exists_occursAt.mpr ⟨0, occursAt_append_singleton_iff.mpr
        ⟨hocc_01 0 (by omega), by rw [thm1Orig_length]; simp; omega, ?_⟩⟩
      rw [thm1Orig_getElem]; simp; omega
    · refine infix_iff_exists_occursAt.mpr ⟨3, occursAt_append_singleton_iff.mpr
        ⟨hocc_01 1 (by omega), by rw [thm1Orig_length]; simp; omega, ?_⟩⟩
      rw [thm1Orig_getElem]; simp; omega
    · intro h; have := congrArg List.length h; rw [thm1Orig_length] at this; simp at this
  have hnil_mr : [] ∈ maximalRepeatSet (thm1Orig k) := by
    rw [mem_maximalRepeatSet]
    refine ⟨⟨⟨List.nil_infix, Or.inr (List.nil_prefix)⟩,
      ⟨List.nil_infix, Or.inl (two_le_card_rightExts_iff.mpr ⟨0, 1, by decide, ?_, ?_⟩)⟩⟩, ?_⟩
    · exact (List.prefix_append [0] [1]).isInfix.trans
        (infix_iff_exists_occursAt.mpr ⟨0, hocc_01 0 (by omega)⟩)
    · exact (List.suffix_cons 0 [1]).isInfix.trans
        (infix_iff_exists_occursAt.mpr ⟨0, hocc_01 0 (by omega)⟩)
    · intro h; have := congrArg List.length h; rw [thm1Orig_length] at this; simp at this
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨j₁, j₂, hjne, h1, h2⟩ := two_occursAt_of_maximalRepeat hT_end hx
    have hlt2 : ∀ r (hr : r < x.length), x[r]'hr < 2 :=
      fun r hr => thm1_repeat_lt_two (thm1Orig_ge_two_unique k) h1 h2 hjne hr
    have hx_le2 : x.length ≤ 2 := by
      by_contra hgt
      have hlen1 : j₁ + 2 < 3 * k + 1 := by have := h1.1; rw [thm1Orig_length] at this; omega
      have h0 := hlt2 0 (by omega); have h1' := hlt2 1 (by omega); have h2' := hlt2 2 (by omega)
      rw [← SingleEdit.occursAt_getElem h1 0 (by omega), thm1Orig_getElem] at h0
      rw [← SingleEdit.occursAt_getElem h1 1 (by omega), thm1Orig_getElem] at h1'
      rw [← SingleEdit.occursAt_getElem h1 2 (by omega), thm1Orig_getElem] at h2'
      split_ifs at h0 <;> split_ifs at h1' <;> split_ifs at h2' <;> omega
    match hx_eq : x with
    | [] => exact Or.inl rfl
    | [a] =>
      subst hx_eq
      have ha : a = 0 ∨ a = 1 := by have := hlt2 0 (by simp); simp at this; omega
      rcases ha with rfl | rfl
      · exfalso
        have hrm := (mem_maximalRepeatSet.mp hx).1.2
        rcases hrm.2 with h2re | hsuf
        · rcases two_le_card_rightExts_iff.mp h2re with ⟨c, d, hcd, hc, hd⟩
          have hall : ∀ b : ℕ, ([0] ++ [b]) <:+: thm1Orig k → b = 1 := by
            intro b hb
            rcases infix_iff_exists_occursAt.mp hb with ⟨j, hj⟩
            have h0 := SingleEdit.occursAt_getElem hj 0 (by simp)
            have h1' := SingleEdit.occursAt_getElem hj 1 (by simp)
            have hjlen : j + 2 ≤ 3 * k + 1 := by
              have := hj.1; rw [thm1Orig_length] at this; simp at this; omega
            rw [thm1Orig_getElem] at h0 h1'
            split_ifs at h0 <;> split_ifs at h1' <;> simp at h0 h1' <;> omega
          exact hcd ((hall c hc).trans (hall d hd).symm)
        · rcases hsuf with ⟨p, hp⟩
          have hlast := congrArg List.getLast? hp
          rw [List.getLast?_append_of_ne_nil _ (by decide)] at hlast
          have hlastT : (thm1Orig k).getLast? = some (k + 2) := by
            simp [thm1Orig]
          rw [hlastT] at hlast; simp at hlast
      · exfalso
        have hlm := (mem_maximalRepeatSet.mp hx).1.1
        rcases hlm.2 with h2le | hpre
        · rcases two_le_card_leftExts_iff.mp h2le with ⟨c, d, hcd, hc, hd⟩
          have hall : ∀ b : ℕ, (b :: [1]) <:+: thm1Orig k → b = 0 := by
            intro b hb
            rcases infix_iff_exists_occursAt.mp hb with ⟨j, hj⟩
            have h0 := SingleEdit.occursAt_getElem hj 0 (by simp)
            have h1' := SingleEdit.occursAt_getElem hj 1 (by simp)
            have hjlen : j + 2 ≤ 3 * k + 1 := by
              have := hj.1; rw [thm1Orig_length] at this; simp at this; omega
            rw [thm1Orig_getElem] at h0 h1'
            split_ifs at h0 <;> split_ifs at h1' <;> simp at h0 h1' <;> omega
          exact hcd ((hall c hc).trans (hall d hd).symm)
        · rcases hpre with ⟨s, hs⟩
          have h0 := congrArg (fun l => l[0]?) hs
          have hlen0 : 0 < (thm1Orig k).length := by rw [thm1Orig_length]; omega
          rw [List.getElem?_eq_getElem hlen0, thm1Orig_getElem] at h0
          simp at h0; split_ifs at h0; omega
    | [a, b] =>
      subst hx_eq
      have h0 := SingleEdit.occursAt_getElem h1 0 (by simp)
      have h1' := SingleEdit.occursAt_getElem h1 1 (by simp)
      have ha : a < 2 := by have := hlt2 0 (by simp); simpa using this
      have hb : b < 2 := by have := hlt2 1 (by simp); simpa using this
      have hjlen : j₁ + 2 ≤ 3 * k + 1 := by
        have := h1.1; rw [thm1Orig_length] at this; simp at this; omega
      rw [thm1Orig_getElem] at h0 h1'
      have hab : a = 0 ∧ b = 1 := by
        split_ifs at h0 <;> split_ifs at h1' <;> simp at h0 h1' <;> omega
      rcases hab with ⟨rfl, rfl⟩
      exact Or.inr rfl
    | a :: b :: c :: rest =>
      subst hx_eq; simp at hx_le2
  · rintro (rfl | rfl)
    · exact hnil_mr
    · exact h01_mr

private theorem thm1Edited_maximalRepeatSet {k : ℕ} (hk : 2 ≤ k) :
    maximalRepeatSet (thm1Edited k) = {[], [1], [0, 1]} := by
  have hT'_end : HasUniqueEndMarker (thm1Edited k) (k + 2) := by
    refine ⟨1 :: thm1Body k, List.cons_ne_nil _ _, ?_, rfl⟩
    intro hmem
    rcases List.mem_cons.mp hmem with h0 | hmem'
    · omega
    · rcases List.getElem_of_mem hmem' with ⟨t, ht, hval⟩
      rw [thm1Body_getElem k t ht] at hval
      have hlen : t < 3 * k := by rwa [thm1Body_length] at ht
      split_ifs at hval <;> omega
  have hocc_01 : ∀ i < k, OccursAt (thm1Edited k) [0, 1] (3 * i + 1) := by
    intro i hi
    refine ⟨by rw [thm1Edited_length]; simp; omega, ?_⟩
    apply List.ext_getElem (by simp [thm1Edited_length]; omega)
    intro r hr1 hr2
    rw [List.getElem_take, List.getElem_drop]
    have hget : (thm1Edited k)[3 * i + 1 + r]'(by rw [thm1Edited_length]; simp at hr2; omega) =
        (thm1Orig k)[3 * i + r]'(by rw [thm1Orig_length]; simp at hr2; omega) := by
      simp only [thm1Edited, show 3 * i + 1 + r = (3 * i + r) + 1 by omega,
        List.getElem_cons_succ]
    rw [hget, thm1Orig_getElem]
    have hr' : r = 0 ∨ r = 1 := by simp at hr2; omega
    rcases hr' with rfl | rfl <;> simp <;> omega
  have h01_mr : [0, 1] ∈ maximalRepeatSet (thm1Edited k) := by
    rw [mem_maximalRepeatSet]
    refine ⟨⟨⟨infix_iff_exists_occursAt.mpr ⟨1, hocc_01 0 (by omega)⟩,
        Or.inl (two_le_card_leftExts_iff.mpr ⟨1, 2, by decide, ?_, ?_⟩)⟩,
      ⟨infix_iff_exists_occursAt.mpr ⟨1, hocc_01 0 (by omega)⟩,
        Or.inl (two_le_card_rightExts_iff.mpr ⟨2, 3, by decide, ?_, ?_⟩)⟩⟩, ?_⟩
    · refine infix_iff_exists_occursAt.mpr ⟨0, occursAt_cons_iff.mpr
        ⟨hocc_01 0 (by omega), by rw [thm1Edited_length]; omega, rfl⟩⟩
    · refine infix_iff_exists_occursAt.mpr ⟨3, occursAt_cons_iff.mpr
        ⟨hocc_01 1 (by omega), by rw [thm1Edited_length]; omega, ?_⟩⟩
      simp only [thm1Edited, List.getElem_cons_succ, thm1Orig_getElem]
      simp; omega
    · refine infix_iff_exists_occursAt.mpr ⟨1, occursAt_append_singleton_iff.mpr
        ⟨hocc_01 0 (by omega), by rw [thm1Edited_length]; simp; omega, ?_⟩⟩
      have hget : (thm1Edited k)[1 + [0, 1].length]'(by rw [thm1Edited_length]; simp; omega) =
          (thm1Orig k)[2]'(by rw [thm1Orig_length]; omega) := rfl
      rw [hget, thm1Orig_getElem]; split_ifs <;> omega
    · refine infix_iff_exists_occursAt.mpr ⟨4, occursAt_append_singleton_iff.mpr
        ⟨hocc_01 1 (by omega), by rw [thm1Edited_length]; simp; omega, ?_⟩⟩
      have hget : (thm1Edited k)[4 + [0, 1].length]'(by rw [thm1Edited_length]; simp; omega) =
          (thm1Orig k)[5]'(by rw [thm1Orig_length]; omega) := rfl
      rw [hget, thm1Orig_getElem]; split_ifs <;> omega
    · intro h; have := congrArg List.length h; rw [thm1Edited_length] at this; simp at this; omega
  have h1_mr : [1] ∈ maximalRepeatSet (thm1Edited k) := by
    rw [mem_maximalRepeatSet]
    refine ⟨⟨⟨⟨[], thm1Orig k, rfl⟩, Or.inr ⟨thm1Orig k, rfl⟩⟩,
      ⟨⟨[], thm1Orig k, rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr ⟨0, 2, by decide, ?_, ?_⟩)⟩⟩,
      ?_⟩
    · refine infix_iff_exists_occursAt.mpr ⟨0, ?_⟩
      have h0 := (hocc_01 0 (by omega))
      have h0_at1 : OccursAt (thm1Edited k) [0] 1 :=
        ⟨by rw [thm1Edited_length]; simp, by
          have := congrArg (List.take 1) h0.2
          simpa [List.take_take] using this⟩
      exact occursAt_cons_iff.mpr ⟨h0_at1, by rw [thm1Edited_length]; omega, rfl⟩
    · refine infix_iff_exists_occursAt.mpr ⟨2, ?_⟩
      refine ⟨by rw [thm1Edited_length]; simp; omega, ?_⟩
      apply List.ext_getElem (by simp [thm1Edited_length]; omega)
      intro r hr1 hr2
      rw [List.getElem_take, List.getElem_drop]
      have hr' : r = 0 ∨ r = 1 := by simp at hr2; omega
      rcases hr' with rfl | rfl
      · simp [thm1Edited, thm1Orig_getElem]; omega
      · have hget : (thm1Edited k)[2 + 1]'(by rw [thm1Edited_length]; omega) =
            (thm1Orig k)[2]'(by rw [thm1Orig_length]; omega) := rfl
        rw [hget, thm1Orig_getElem]; simp; omega
    · intro h; have := congrArg List.length h; rw [thm1Edited_length] at this; simp at this
  have hnil_mr : [] ∈ maximalRepeatSet (thm1Edited k) := by
    rw [mem_maximalRepeatSet]
    refine ⟨⟨⟨List.nil_infix, Or.inr List.nil_prefix⟩,
      ⟨List.nil_infix, Or.inl (two_le_card_rightExts_iff.mpr ⟨0, 1, by decide, ?_, ?_⟩)⟩⟩, ?_⟩
    · exact (List.prefix_append [0] [1]).isInfix.trans
        (infix_iff_exists_occursAt.mpr ⟨1, hocc_01 0 (by omega)⟩)
    · exact (List.suffix_cons 0 [1]).isInfix.trans
        (infix_iff_exists_occursAt.mpr ⟨1, hocc_01 0 (by omega)⟩)
    · intro h; have := congrArg List.length h; rw [thm1Edited_length] at this; simp at this
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨j₁, j₂, hjne, h1, h2⟩ := two_occursAt_of_maximalRepeat hT'_end hx
    have hlt2 : ∀ r (hr : r < x.length), x[r]'hr < 2 :=
      fun r hr => thm1_repeat_lt_two (thm1Edited_ge_two_unique k) h1 h2 hjne hr
    have hpos : ∀ {j : ℕ} (hj : OccursAt (thm1Edited k) x j) (hj1 : 1 ≤ j),
        ∀ r (hr : r < x.length),
          (thm1Orig k)[j - 1 + r]'(by have := hj.1; rw [thm1Edited_length] at this
                                      rw [thm1Orig_length]; omega) = x[r]'hr := by
      intro j hj hj1 r hr
      have hg := SingleEdit.occursAt_getElem hj r hr
      have hidx : j + r = (j - 1 + r) + 1 := by omega
      simp only [thm1Edited, hidx, List.getElem_cons_succ] at hg
      exact hg
    -- At least one of `j₁, j₂` is `≥ 1`.
    have hge1 : ∃ j ≥ 1, OccursAt (thm1Edited k) x j := by
      by_cases h0 : j₁ = 0
      · exact ⟨j₂, by omega, h2⟩
      · exact ⟨j₁, by omega, h1⟩
    rcases hge1 with ⟨j, hj1, hj⟩
    have hx_le2 : x.length ≤ 2 := by
      by_contra hgt
      have hlen : j - 1 + 2 < 3 * k + 1 := by
        have := hj.1; rw [thm1Edited_length] at this; omega
      have h0 := hlt2 0 (by omega); have h1' := hlt2 1 (by omega); have h2' := hlt2 2 (by omega)
      rw [← hpos hj hj1 0 (by omega), thm1Orig_getElem] at h0
      rw [← hpos hj hj1 1 (by omega), thm1Orig_getElem] at h1'
      rw [← hpos hj hj1 2 (by omega), thm1Orig_getElem] at h2'
      split_ifs at h0 <;> split_ifs at h1' <;> split_ifs at h2' <;> omega
    match hx_eq : x with
    | [] => exact Or.inl rfl
    | [a] =>
      subst hx_eq
      have ha : a = 0 ∨ a = 1 := by have := hlt2 0 (by simp); simp at this; omega
      rcases ha with rfl | rfl
      · exfalso
        have hrm := (mem_maximalRepeatSet.mp hx).1.2
        rcases hrm.2 with h2re | hsuf
        · rcases two_le_card_rightExts_iff.mp h2re with ⟨c, d, hcd, hc, hd⟩
          have hall : ∀ b : ℕ, ([0] ++ [b]) <:+: thm1Edited k → b = 1 := by
            intro b hb
            rcases infix_iff_exists_occursAt.mp hb with ⟨m, hm⟩
            have hm1 : 1 ≤ m := by
              by_contra hm0
              have hm0' : m = 0 := by omega
              have := SingleEdit.occursAt_getElem hm 0 (by simp)
              simp [hm0', thm1Edited] at this
            have h0 := SingleEdit.occursAt_getElem hm 0 (by simp)
            have h1' := SingleEdit.occursAt_getElem hm 1 (by simp)
            have hmlen : m - 1 + 2 ≤ 3 * k + 1 := by
              have := hm.1; rw [thm1Edited_length] at this; simp at this; omega
            have hidx0 : m + 0 = (m - 1) + 1 := by omega
            have hidx1 : m + 1 = (m - 1 + 1) + 1 := by omega
            simp only [thm1Edited, hidx0, hidx1, List.getElem_cons_succ] at h0 h1'
            rw [thm1Orig_getElem] at h0 h1'
            split_ifs at h0 <;> split_ifs at h1' <;> simp at h0 h1' <;> omega
          exact hcd ((hall c hc).trans (hall d hd).symm)
        · rcases hsuf with ⟨p, hp⟩
          have hlast := congrArg List.getLast? hp
          rw [List.getLast?_append_of_ne_nil _ (by decide)] at hlast
          have hlastT : (thm1Edited k).getLast? = some (k + 2) := by
            have hsplit : thm1Edited k = (1 :: thm1Body k) ++ [k + 2] := rfl
            rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
          rw [hlastT] at hlast; simp at hlast
      · exact Or.inr (Or.inl rfl)
    | [a, b] =>
      subst hx_eq
      have h0 := hpos hj hj1 0 (by simp)
      have h1' := hpos hj hj1 1 (by simp)
      have ha : a < 2 := by have := hlt2 0 (by simp); simpa using this
      have hb : b < 2 := by have := hlt2 1 (by simp); simpa using this
      have hjlen : j - 1 + 2 ≤ 3 * k + 1 := by
        have := hj.1; rw [thm1Edited_length] at this; simp at this; omega
      rw [thm1Orig_getElem] at h0 h1'
      have hab : a = 0 ∧ b = 1 := by
        split_ifs at h0 <;> split_ifs at h1' <;> simp at h0 h1' <;> omega
      rcases hab with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr rfl)
    | a :: b :: c :: rest =>
      subst hx_eq; simp at hx_le2
  · rintro (rfl | rfl | rfl)
    · exact hnil_mr
    · exact h1_mr
    · exact h01_mr

private theorem thm1Orig_cdawgSize {k : ℕ} (hk : 2 ≤ k) :
    cdawgSize (thm1Orig k) = 2 * k + 3 := by
  rw [cdawgSize_eq_sum_outDeg, thm1Orig_maximalRepeatSet hk,
    Finset.sum_pair (by decide)]
  have hre_nil : rightExts (thm1Orig k) [] = Finset.range (k + 3) := by
    ext c
    simp only [mem_rightExts, List.nil_append, Finset.mem_range]
    constructor
    · intro hc
      rcases infix_iff_exists_occursAt.mp hc with ⟨j, hj⟩
      have h0 := SingleEdit.occursAt_getElem hj 0 (by simp)
      have hjlen : j < 3 * k + 1 := by
        have := hj.1; rw [thm1Orig_length] at this; simp at this; omega
      rw [thm1Orig_getElem] at h0
      split_ifs at h0 <;> simp at h0 <;> omega
    · intro hc
      by_cases h0 : c = 0
      · subst h0
        refine infix_iff_exists_occursAt.mpr ⟨0, ⟨by rw [thm1Orig_length]; simp, ?_⟩⟩
        apply List.ext_getElem (by simp [thm1Orig_length])
        intro r _ hr2
        have hr0 : r = 0 := by simp at hr2; omega
        subst hr0; simp [thm1Orig_getElem]; omega
      · by_cases h1 : c = 1
        · subst h1
          refine infix_iff_exists_occursAt.mpr ⟨1, ⟨by rw [thm1Orig_length]; simp; omega, ?_⟩⟩
          apply List.ext_getElem (by simp [thm1Orig_length]; omega)
          intro r _ hr2
          have hr0 : r = 0 := by simp at hr2; omega
          subst hr0; simp [thm1Orig_getElem]; omega
        · by_cases hlast : c = k + 2
          · subst hlast
            exact ⟨thm1Body k, [], by simp [thm1Orig]⟩
          · refine infix_iff_exists_occursAt.mpr
              ⟨3 * (c - 2) + 2, ⟨by rw [thm1Orig_length]; simp; omega, ?_⟩⟩
            apply List.ext_getElem (by simp [thm1Orig_length]; omega)
            intro r _ hr2
            have hr0 : r = 0 := by simp at hr2; omega
            subst hr0
            rw [List.getElem_take, List.getElem_drop, thm1Orig_getElem]
            simp; split_ifs <;> omega
  have hre_01 : rightExts (thm1Orig k) [0, 1] = (Finset.range k).image (· + 2) := by
    ext c
    simp only [mem_rightExts, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hc
      rcases infix_iff_exists_occursAt.mp hc with ⟨j, hj⟩
      have h0 := SingleEdit.occursAt_getElem hj 0 (by simp)
      have h1 := SingleEdit.occursAt_getElem hj 1 (by simp)
      have h2 := SingleEdit.occursAt_getElem hj 2 (by simp)
      have hjlen : j + 3 ≤ 3 * k + 1 := by
        have := hj.1; rw [thm1Orig_length] at this; simp at this; omega
      rw [thm1Orig_getElem] at h0 h1 h2
      split_ifs at h0 <;> split_ifs at h1 <;> split_ifs at h2 <;> simp at h0 h1 h2 <;> try omega
      exact ⟨j / 3, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      refine infix_iff_exists_occursAt.mpr ⟨3 * i, ⟨by rw [thm1Orig_length]; simp; omega, ?_⟩⟩
      apply List.ext_getElem (by simp [thm1Orig_length]; omega)
      intro r _ hr2
      rw [List.getElem_take, List.getElem_drop, thm1Orig_getElem]
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr2; omega
      rcases hr' with rfl | rfl | rfl
      · simp; omega
      · simp; omega
      · simp; split_ifs <;> omega
  have hcard_nil : outDeg (thm1Orig k) [] = k + 3 := by
    rw [outDeg_eq_card, hre_nil, Finset.card_range]
  have hcard_01 : outDeg (thm1Orig k) [0, 1] = k := by
    rw [outDeg_eq_card, hre_01, Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_range]
  omega

private theorem thm1Edited_cdawgSize {k : ℕ} (hk : 2 ≤ k) :
    cdawgSize (thm1Edited k) = 3 * k + 4 := by
  rw [cdawgSize_eq_sum_outDeg, thm1Edited_maximalRepeatSet hk,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hre_nil : rightExts (thm1Edited k) [] = Finset.range (k + 3) := by
    ext c
    simp only [mem_rightExts, List.nil_append, Finset.mem_range]
    constructor
    · intro hc
      rcases infix_iff_exists_occursAt.mp hc with ⟨j, hj⟩
      have h0 := SingleEdit.occursAt_getElem hj 0 (by simp)
      cases j with
      | zero => simp [thm1Edited] at h0; omega
      | succ j =>
        have hjlen : j < 3 * k + 1 := by
          have := hj.1; rw [thm1Edited_length] at this; simp at this; omega
        simp only [thm1Edited, Nat.add_zero, List.getElem_cons_succ] at h0
        rw [thm1Orig_getElem] at h0
        split_ifs at h0 <;> simp at h0 <;> omega
    · intro hc
      have h1 : [c] <:+: thm1Orig k := by
        have hnil_orig : c ∈ rightExts (thm1Orig k) [] := by
          by_cases h0 : c = 0
          · subst h0
            rw [mem_rightExts, List.nil_append]
            refine infix_iff_exists_occursAt.mpr ⟨0, ⟨by rw [thm1Orig_length]; simp, ?_⟩⟩
            apply List.ext_getElem (by simp [thm1Orig_length])
            intro r _ hr2
            have hr0 : r = 0 := by simp at hr2; omega
            subst hr0; simp [thm1Orig_getElem]; omega
          · by_cases h1' : c = 1
            · subst h1'
              rw [mem_rightExts, List.nil_append]
              refine infix_iff_exists_occursAt.mpr ⟨1, ⟨by rw [thm1Orig_length]; simp; omega, ?_⟩⟩
              apply List.ext_getElem (by simp [thm1Orig_length]; omega)
              intro r _ hr2
              have hr0 : r = 0 := by simp at hr2; omega
              subst hr0; simp [thm1Orig_getElem]; omega
            · by_cases hlast : c = k + 2
              · subst hlast
                rw [mem_rightExts, List.nil_append]; exact ⟨thm1Body k, [], by simp [thm1Orig]⟩
              · rw [mem_rightExts, List.nil_append]
                refine infix_iff_exists_occursAt.mpr
                  ⟨3 * (c - 2) + 2, ⟨by rw [thm1Orig_length]; simp; omega, ?_⟩⟩
                apply List.ext_getElem (by simp [thm1Orig_length]; omega)
                intro r _ hr2
                have hr0 : r = 0 := by simp at hr2; omega
                subst hr0
                rw [List.getElem_take, List.getElem_drop, thm1Orig_getElem]
                simp; split_ifs <;> omega
        simpa [mem_rightExts] using hnil_orig
      exact h1.trans (List.suffix_cons 1 (thm1Orig k)).isInfix
  have hre_1 : rightExts (thm1Edited k) [1] = insert 0 ((Finset.range k).image (· + 2)) := by
    ext c
    simp only [mem_rightExts, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hc
      rcases infix_iff_exists_occursAt.mp hc with ⟨j, hj⟩
      have h0 := SingleEdit.occursAt_getElem hj 0 (by simp)
      have h1 := SingleEdit.occursAt_getElem hj 1 (by simp)
      cases j with
      | zero =>
        simp only [thm1Edited, Nat.zero_add, List.getElem_cons_succ, thm1Orig_getElem,
          List.cons_append, List.nil_append, List.getElem_cons_zero] at h1
        left; split_ifs at h1 <;> omega
      | succ j =>
        have hjlen : j + 2 ≤ 3 * k + 1 := by
          have := hj.1; rw [thm1Edited_length] at this; simp at this; omega
        simp only [thm1Edited, Nat.add_zero, List.getElem_cons_succ] at h0 h1
        rw [thm1Orig_getElem] at h0 h1
        split_ifs at h0 <;> split_ifs at h1 <;> simp at h0 h1 <;> try omega
        exact Or.inr ⟨j / 3, by omega, by omega⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · refine infix_iff_exists_occursAt.mpr ⟨0, ⟨by rw [thm1Edited_length]; simp, ?_⟩⟩
        apply List.ext_getElem (by simp [thm1Edited_length])
        intro r _ hr2
        have hr' : r = 0 ∨ r = 1 := by simp at hr2; omega
        rcases hr' with rfl | rfl <;> simp [thm1Edited, thm1Orig_getElem]; omega
      · refine infix_iff_exists_occursAt.mpr
          ⟨3 * i + 2, ⟨by rw [thm1Edited_length]; simp; omega, ?_⟩⟩
        apply List.ext_getElem (by simp [thm1Edited_length]; omega)
        intro r _ hr2
        rw [List.getElem_take, List.getElem_drop]
        have hr' : r = 0 ∨ r = 1 := by simp at hr2; omega
        rcases hr' with rfl | rfl
        · simp [thm1Edited, thm1Orig_getElem]; omega
        · simp only [thm1Edited, List.getElem_cons_succ, thm1Orig_getElem]
          simp; split_ifs <;> omega
  have hre_01 : rightExts (thm1Edited k) [0, 1] = (Finset.range k).image (· + 2) := by
    ext c
    simp only [mem_rightExts, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hc
      rcases infix_iff_exists_occursAt.mp hc with ⟨j, hj⟩
      have h0 := SingleEdit.occursAt_getElem hj 0 (by simp)
      cases j with
      | zero => simp [thm1Edited] at h0
      | succ j =>
        have h1 := SingleEdit.occursAt_getElem hj 1 (by simp)
        have h2 := SingleEdit.occursAt_getElem hj 2 (by simp)
        have hjlen : j + 3 ≤ 3 * k + 1 := by
          have := hj.1; rw [thm1Edited_length] at this; simp at this; omega
        simp only [thm1Edited, Nat.add_zero, show j + 1 + 1 = (j + 1) + 1 by omega,
          show j + 1 + 2 = (j + 2) + 1 by omega, List.getElem_cons_succ] at h0 h1 h2
        rw [thm1Orig_getElem] at h0 h1 h2
        split_ifs at h0 <;> split_ifs at h1 <;> split_ifs at h2 <;> simp at h0 h1 h2 <;> try omega
        exact ⟨j / 3, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      refine infix_iff_exists_occursAt.mpr ⟨3 * i + 1, ⟨by rw [thm1Edited_length]; simp; omega, ?_⟩⟩
      apply List.ext_getElem (by simp [thm1Edited_length]; omega)
      intro r _ hr2
      rw [List.getElem_take, List.getElem_drop]
      have hidx : 3 * i + 1 + r = (3 * i + r) + 1 := by omega
      simp only [thm1Edited, hidx, List.getElem_cons_succ, thm1Orig_getElem]
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr2; omega
      rcases hr' with rfl | rfl | rfl
      · simp; omega
      · simp; omega
      · simp; split_ifs <;> omega
  have hcard_nil : outDeg (thm1Edited k) [] = k + 3 := by
    rw [outDeg_eq_card, hre_nil, Finset.card_range]
  have hcard_1 : outDeg (thm1Edited k) [1] = k + 1 := by
    rw [outDeg_eq_card, hre_1, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  have hcard_01 : outDeg (thm1Edited k) [0, 1] = k := by
    rw [outDeg_eq_card, hre_01, Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_range]
  omega

/-- **Discrepancy #2 witness (`main.tex` line 708)**: for the canonical insertion of `1` at the
beginning of `T = (∏_{i=0}^{12} [0, 1, i + 2]) ++ [15]` (`|T| = 40`, `|MR(T)| = 2`, `e(T) = 29`,
`e(T') = 43`, `N₂ = ∅`), the literal bound of Theorem 1 in `main.tex` line 708 fails strictly:
`e(T) + 5 |MR(T)| + |N₂| + 3 = 42 < 43 = e(T') ≤ e(T') + |Nmid| + 2 |Nless|`.
Adding the missing copy of `e(T)` (as used in `main.tex` line 1054 and proved in
`SingleEdit.lem_arb_edges`) repairs the bound. -/
theorem literal_theorem1_counterexample :
    ∃ e : SingleEdit ℕ,
      e.IsCanonical ∧
      cdawgSize e.orig = 29 ∧
      cdawgSize e.edited = 43 ∧
      (maximalRepeatSet e.orig).card = 2 ∧
      e.N2.card = 0 ∧
      cdawgSize e.orig + 5 * (maximalRepeatSet e.orig).card + e.N2.card + 3 <
        cdawgSize e.edited + e.Nmid.card + 2 * e.Nless.card := by
  let k : ℕ := 13
  have hk : 2 ≤ k := by decide
  have hne : thm1Orig k ≠ [] := by
    intro h0; have := thm1Orig_length k; rw [h0] at this; simp at this
  have hlast : (thm1Orig k).getLast hne = k + 2 := by
    simp [thm1Orig]
  have hdrop : k + 2 ∉ (thm1Orig k).dropLast := by
    simp only [thm1Orig, List.dropLast_concat]
    intro hmem
    rcases List.getElem_of_mem hmem with ⟨t, ht, hval⟩
    rw [thm1Body_getElem k t ht] at hval
    have hlen : t < 3 * k := by rwa [thm1Body_length] at ht
    split_ifs at hval <;> omega
  have hne_d : [] ++ thm1Orig k ≠ [k + 2] := by
    intro h; have := congrArg List.length h; simp [thm1Orig_length] at this
  let e : SingleEdit ℕ :=
    ⟨[], thm1Orig k, .ins 1, k + 2, hne, hlast, by simp, hdrop, ⟨by omega, hne_d⟩⟩
  have hcan : e.IsCanonical := by
    change (thm1Orig k).head hne ≠ 1
    have hlen0 : 0 < (thm1Orig k).length := by rw [thm1Orig_length]; omega
    rw [← List.getElem_zero hlen0, thm1Orig_getElem]
    simp [k]
  have heT : cdawgSize e.orig = 29 := by
    change cdawgSize (thm1Orig k) = 29
    rw [thm1Orig_cdawgSize hk]
    rfl
  have heT' : cdawgSize e.edited = 43 := by
    change cdawgSize (thm1Edited k) = 43
    rw [thm1Edited_cdawgSize hk]
    rfl
  have hMR : (maximalRepeatSet e.orig).card = 2 := by
    change (maximalRepeatSet (thm1Orig k)).card = 2
    rw [thm1Orig_maximalRepeatSet hk]
    decide
  have hN2_zero : e.N2.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [SingleEdit.mem_N2, SingleEdit.mem_N] at hx
    have hx' : x ∈ maximalRepeatSet (thm1Edited k) := hx.1.1
    rw [thm1Edited_maximalRepeatSet hk, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl
    · have h0 : [] ∈ maximalRepeatSet (thm1Orig k) := by rw [thm1Orig_maximalRepeatSet hk]; simp
      exact hx.1.2 (mem_maximalSet.mpr (mem_maximalRepeatSet.mp h0).1)
    · have hlm : LeftMax (thm1Orig k) [1] := hx.2
      rcases hlm.2 with h2le | hpre
      · rcases two_le_card_leftExts_iff.mp h2le with ⟨c, d, hcd, hc, hd⟩
        have hall : ∀ b : ℕ, (b :: [1]) <:+: thm1Orig k → b = 0 := by
          intro b hb
          rcases infix_iff_exists_occursAt.mp hb with ⟨j, hj⟩
          have h0 := SingleEdit.occursAt_getElem hj 0 (by simp)
          have h1' := SingleEdit.occursAt_getElem hj 1 (by simp)
          have hjlen : j + 2 ≤ 3 * k + 1 := by
            have := hj.1; rw [thm1Orig_length] at this; simp at this; omega
          rw [thm1Orig_getElem] at h0 h1'
          split_ifs at h0 <;> split_ifs at h1' <;> simp at h0 h1' <;> omega
        exact hcd ((hall c hc).trans (hall d hd).symm)
      · rcases hpre with ⟨s, hs⟩
        have h0 := congrArg (fun l => l[0]?) hs
        have hlen0 : 0 < (thm1Orig k).length := by rw [thm1Orig_length]; omega
        rw [List.getElem?_eq_getElem hlen0, thm1Orig_getElem] at h0
        simp [k] at h0
    · have h01 : [0, 1] ∈ maximalRepeatSet (thm1Orig k) := by
        rw [thm1Orig_maximalRepeatSet hk]; simp
      exact hx.1.2 (mem_maximalSet.mpr (mem_maximalRepeatSet.mp h01).1)
  refine ⟨e, hcan, heT, heT', hMR, hN2_zero, ?_⟩
  omega

/-! ## Unconditional Non-Degenerate Joint Witness for the Main Theorems -/

/-- Unconditional non-degenerate joint witness showing that the hypotheses of
`cdawgGrammar_sensitivity_of_editDist_eq_one`, `cdawgGrammar_sensitivity_le`,
`SingleEdit.lem_arb_edges`, `SingleEdit.eqn_arb`, `SingleEdit.lem_value_MT`, and
`SingleEdit.lem_dt3` are jointly realized on Example 1 (`T = abcabab$`, `T' = babcabab$`), with
strictly positive grammar-size increase `g(T') - g(T) = 2 ≤ 32 = 4 e(T) + 4`. -/
theorem main_theorem_nondegenerate_witness :
    ∃ (e : SingleEdit (Fin 4)),
      e.IsCanonical ∧
      e.orig = [0, 1, 2, 0, 1, 0, 1, 3] ∧
      e.edited = [1, 0, 1, 2, 0, 1, 0, 1, 3] ∧
      Cslib.Algorithms.Lean.EditDistance.editDist
        Cslib.Algorithms.Lean.EditDistance.Costs.unit e.orig e.edited = 1 ∧
      (grammarSize (cdawgGrammar e.edited) : ℤ) - (grammarSize (cdawgGrammar e.orig) : ℤ) = 2 ∧
      (grammarSize (cdawgGrammar e.edited) : ℤ) - (grammarSize (cdawgGrammar e.orig) : ℤ) ≤
        4 * (cdawgSize e.orig : ℤ) + 4 := by
  let e : SingleEdit (Fin 4) :=
    ⟨[], [0, 1, 2, 0, 1, 0, 1, 3], .ins 1, 3,
      by decide, by decide, by decide, by decide, by decide⟩
  have hcan : e.IsCanonical := (e.isCanonical_ins_iff rfl).mpr (by decide)
  have hdist := e.editDist_unit_eq_one
  have hex := example_size_diff
  have hgT : grammarSize (cdawgGrammar e.orig) = 7 := hex.2.2.2.2.2.2.1
  have hgT' : grammarSize (cdawgGrammar e.edited) = 9 := hex.2.2.2.2.2.2.2.1
  have hbound := cdawgGrammar_sensitivity_of_editDist_eq_one
    e.orig_hasUniqueEndMarker e.edited_hasUniqueEndMarker hdist
  refine ⟨e, hcan, rfl, rfl, hdist, by omega, hbound⟩

end

end Papers.arxiv_2503_02415
