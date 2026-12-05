module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2505_17314.CSPWrap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Zero-Pinning Degree Reduction (`Lemma 4.5`, `article.tex:505–514`)

Proves `maxCSPVal_degRedInstance` under standard Lean axioms: for `2 ≤ k` and `2 * k ≤ n`, the
zero-pinning reduction `degRedInstance` from a ternary predicate `φ'` obtained by pinning a
minimal non-zero monomial of `φ ∈ F` (`3 ≤ charDeg φ`) preserves `maxCSPVal k` up to the explicit
additive offset `degRedOffset`.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

/-! ### 2. Combinatorial Zero-Pinning Degree Reduction for `2 ≤ k` (`2 * k ≤ n`) -/

/-- Any Boolean predicate `φ` of positive multilinear degree differs from `φ(0, ..., 0)` on at
least one indicator vector. -/
theorem exists_finset_pred_ne_zero {r₀ : ℕ} {φ : (Fin r₀ → Bool) → Bool}
    (hpos : 1 ≤ charDeg φ) :
    ∃ A : Finset (Fin r₀), φ (fun j ↦ decide (j ∈ A)) ≠ φ (fun _ ↦ false) := by
  by_contra hall
  push Not at hall
  have hconst : ∀ x : Fin r₀ → Bool, φ x = φ (fun _ ↦ false) := fun x ↦ by
    let A := Finset.univ.filter fun j : Fin r₀ ↦ x j = true
    have hx : (fun j : Fin r₀ ↦ decide (j ∈ A)) = x := by
      funext j; cases hxj : x j <;> simp [A, hxj]
    rw [← hx]; exact hall A
  have hp_eq : MvPolynomial.C (boolToInt (φ (fun _ ↦ false))) = charPoly φ :=
    charPoly_eq_of_isMultilinearIntPoly_of_eval_eq
      (IsMultilinearIntPoly.C (boolToInt (φ (fun _ ↦ false))))
      (fun x ↦ by simp [hconst x])
  have hdeg0 : charDeg φ = 0 := by
    rw [charDeg_eq_totalDegree, ← hp_eq, MvPolynomial.totalDegree_C]
  omega

/-- Score offset added by Block 2 of `degRedInstance` on honest (`0`-pinned) weight-`k` assignments.
-/
@[expose] def degRedOffset {r₀ : ℕ} (φ : (Fin r₀ → Bool) → Bool) (k n m' : ℕ) : ℕ :=
  let W := 8 * (m' / n + 1)
  if φ (fun _ ↦ false) then k * n * W else 3 * k * W

/-- Branch formula for `degRedOffset`. -/
theorem degRedOffset_eq {r₀ : ℕ} (φ : (Fin r₀ → Bool) → Bool) (k n m' : ℕ) :
    degRedOffset φ k n m' =
      if φ (fun _ ↦ false) then k * n * (8 * (m' / n + 1)) else 3 * k * (8 * (m' / n + 1)) := rfl

/-- Pair `(u_A, v_{Aᶜ})` of variable indices in `[0, N)` for outer index `t < C_out * n` of Block 2.
-/
@[expose] def degRedUV (isZeroTrue : Bool) (k n t : ℕ) : ℕ × ℕ :=
  if isZeroTrue then (n + t / k, n + (t / k + t % k + 1) % n)
  else (t / 3, 2 * n + t)

/-- Branch formula for `degRedUV`. -/
theorem degRedUV_eq (isZeroTrue : Bool) (k n t : ℕ) :
    degRedUV isZeroTrue k n t =
      if isZeroTrue then (n + t / k, n + (t / k + t % k + 1) % n)
      else (t / 3, 2 * n + t) := rfl

/-- Coordinate bounds for `degRedUV` in `[0, (if zt then 2 else 5) * n)`. -/
theorem degRedUV_lt {k n t : ℕ} (zt : Bool) (hn_pos : 0 < n)
    (ht : t < (if zt then k else 3) * n) :
    (degRedUV zt k n t).1 < (if zt then 2 else 5) * n ∧
    (degRedUV zt k n t).2 < (if zt then 2 else 5) * n := by
  dsimp only [degRedUV]
  cases zt with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
    have ht_div : t / 3 < n := Nat.div_lt_of_lt_mul ht
    omega
  | true =>
    simp only [↓reduceIte] at ht ⊢
    have ht_div : t / k < n := Nat.div_lt_of_lt_mul ht
    have hmod : (t / k + t % k + 1) % n < n := Nat.mod_lt _ hn_pos
    omega

/-- Second constraint block of `degRedInstance`, penalizing assignments outside the original
`n` variables. -/
@[expose] def degRedBlock2 {F : ConstraintFamily} (idx₀ : Fin F.length)
    (A : Finset (Fin (F[idx₀]).arity)) (k n m' : ℕ) (hn_pos : 0 < n) :
    List (CSPConstraint F ((if (F[idx₀]).pred (fun _ ↦ false) then 2 else 5) * n)) :=
  let φ := (F[idx₀]).pred
  let zt := φ (fun _ ↦ false)
  let N := (if zt then 2 else 5) * n
  let W := 8 * (m' / n + 1)
  let C_out := if zt then k else 3
  (List.finRange (C_out * n)).flatMap fun t ↦
    let uv := degRedUV zt k n t.val
    have huv_lt : uv.1 < N ∧ uv.2 < N := degRedUV_lt zt hn_pos t.isLt
    List.replicate W
      { predIdx := idx₀
        vars := fun j ↦ if j ∈ A then ⟨uv.1, huv_lt.1⟩ else ⟨uv.2, huv_lt.2⟩ }

/-- Reduced `CSPInstance F` on `N = (if φ(0) then 2 else 5) * n` variables for `2 ≤ k` and
`2 * k ≤ n`. -/
@[expose] def degRedInstance {F : ConstraintFamily} (idx₀ : Fin F.length)
    (S₀ : Finset (Fin (F[idx₀]).arity)) (σ : S₀ → Fin 3)
    (A : Finset (Fin (F[idx₀]).arity)) (k : ℕ)
    (Φ' : CSPInstance [ConstraintPred.mk 3
      (fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false))])
    (hk : 2 ≤ k) (hn : 2 * k ≤ Φ'.n) : CSPInstance F :=
  let n := Φ'.n
  let m' := Φ'.constraints.length
  let φ := (F[idx₀]).pred
  let zt := φ (fun _ ↦ false)
  let N := (if zt then 2 else 5) * n
  have hn_pos : 0 < n := by omega
  have h2n_le : 2 * n ≤ N := by dsimp [N]; split_ifs <;> omega
  let block1 : List (CSPConstraint F N) :=
    (List.finRange m').map fun q ↦
      let c := Φ'.constraints[q.val]'q.isLt
      { predIdx := idx₀
        vars := fun j ↦
          if hj : j ∈ S₀ then
            ⟨(small_cVar _ c (σ ⟨j, hj⟩)).val,
              lt_of_lt_of_le (small_cVar _ c _).isLt (by omega)⟩
          else
            ⟨n + q.val % n, lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ hn_pos) n)
              (by omega)⟩ }
  { n := N, constraints := block1 ++ degRedBlock2 idx₀ A k n m' hn_pos }

/-- Variable count `(degRedInstance ...).n = (if φ(0) then 2 else 5) * Φ'.n`. -/
theorem degRedInstance_n {F : ConstraintFamily} (idx₀ : Fin F.length)
    (S₀ : Finset (Fin (F[idx₀]).arity)) (σ : S₀ → Fin 3)
    (A : Finset (Fin (F[idx₀]).arity)) (k : ℕ)
    (Φ' : CSPInstance [ConstraintPred.mk 3
      (fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false))])
    (hk : 2 ≤ k) (hn : 2 * k ≤ Φ'.n) :
    (degRedInstance idx₀ S₀ σ A k Φ' hk hn).n =
      (if (F[idx₀]).pred (fun _ ↦ false) then 2 else 5) * Φ'.n := rfl

/-- Exact constraint count of `degRedInstance`. -/
theorem length_degRedInstance_constraints {F : ConstraintFamily} (idx₀ : Fin F.length)
    (S₀ : Finset (Fin (F[idx₀]).arity)) (σ : S₀ → Fin 3)
    (A : Finset (Fin (F[idx₀]).arity)) (k : ℕ)
    (Φ' : CSPInstance [ConstraintPred.mk 3
      (fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false))])
    (hk : 2 ≤ k) (hn : 2 * k ≤ Φ'.n) :
    (degRedInstance idx₀ S₀ σ A k Φ' hk hn).constraints.length =
      Φ'.constraints.length +
        (if (F[idx₀]).pred (fun _ ↦ false) then k else 3) * Φ'.n *
          (8 * (Φ'.constraints.length / Φ'.n + 1)) := by
  dsimp only [degRedInstance, degRedBlock2]
  simp [List.length_append, List.length_flatMap]

/-- Every constraint in `degRedInstance` uses predicate index `idx₀`. -/
theorem mem_degRedInstance_predIdx {F : ConstraintFamily} (idx₀ : Fin F.length)
    (S₀ : Finset (Fin (F[idx₀]).arity)) (σ : S₀ → Fin 3)
    (A : Finset (Fin (F[idx₀]).arity)) (k : ℕ)
    (Φ' : CSPInstance [ConstraintPred.mk 3
      (fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false))])
    (hk : 2 ≤ k) (hn : 2 * k ≤ Φ'.n)
    {c : CSPConstraint F (degRedInstance idx₀ S₀ σ A k Φ' hk hn).n}
    (hc : c ∈ (degRedInstance idx₀ S₀ σ A k Φ' hk hn).constraints) :
    c.predIdx = idx₀ := by
  dsimp only [degRedInstance, degRedBlock2] at hc
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
  · obtain ⟨_, _, ht⟩ := List.mem_flatMap.mp h2; rw [(List.mem_replicate.mp ht).2]

private lemma eval_list_append {F : ConstraintFamily} {N : ℕ}
    (cs₁ cs₂ : List (CSPConstraint F N)) (a : Fin N → Bool) :
    (CSPInstance.mk N (cs₁ ++ cs₂)).eval a =
      (CSPInstance.mk N cs₁).eval a + (CSPInstance.mk N cs₂).eval a := by
  simp [CSPInstance.eval_eq_length_filter, List.filter_append]

private lemma eval_finRange_map_eq_card {F : ConstraintFamily} {N m : ℕ}
    (f : Fin m → CSPConstraint F N) (a : Fin N → Bool) :
    (CSPInstance.mk N ((List.finRange m).map f)).eval a =
      #(Finset.univ.filter fun q : Fin m ↦ (F[(f q).predIdx]).pred (a ∘ (f q).vars) = true) := by
  rw [CSPInstance.eval_eq_length_filter]
  rw [List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1; ext q; simp

private lemma eval_small_cVar_eq {n : ℕ} (φ' : (Fin 3 → Bool) → Bool)
    (c : CSPConstraint [ConstraintPred.mk 3 φ'] n) (a₀ : Fin n → Bool) :
    (([ConstraintPred.mk 3 φ'])[c.predIdx]).pred (a₀ ∘ c.vars) =
      φ' (a₀ ∘ small_cVar φ' c) := by
  rcases c with ⟨⟨idx, hidx⟩, _⟩
  have h0 : idx = 0 := Nat.lt_one_iff.mp hidx
  subst h0; rfl

private lemma degRed_block2_eval {F : ConstraintFamily} (idx₀ : Fin F.length)
    (A : Finset (Fin (F[idx₀]).arity)) {k n m' : ℕ} (hn_pos : 0 < n)
    (a : Fin ((if (F[idx₀]).pred (fun _ ↦ false) then 2 else 5) * n) → Bool) :
    let φ := (F[idx₀]).pred
    let zt := φ (fun _ ↦ false)
    let N := (if zt then 2 else 5) * n
    let W := 8 * (m' / n + 1)
    let C_out := if zt then k else 3
    let block2 : List (CSPConstraint F N) := degRedBlock2 idx₀ A k n m' hn_pos
    (CSPInstance.mk N block2).eval a =
      W * #(Finset.univ.filter fun t : Fin (C_out * n) ↦
        let uv := degRedUV zt k n t.val
        have huv_lt : uv.1 < N ∧ uv.2 < N := degRedUV_lt zt hn_pos t.isLt
        φ (fun j ↦ if j ∈ A then a ⟨uv.1, huv_lt.1⟩ else a ⟨uv.2, huv_lt.2⟩) = true) := by
  extract_lets φ zt N W C_out block2
  dsimp only [block2, degRedBlock2]; rw [CSPInstance.eval_eq_length_filter]
  have haux : ∀ (ts : List (Fin (C_out * n))),
      ((ts.flatMap fun t ↦
        let uv := degRedUV zt k n t.val
        have huv_lt : uv.1 < N ∧ uv.2 < N := degRedUV_lt zt hn_pos t.isLt
        List.replicate W
          ({ predIdx := idx₀
             vars := fun j ↦ if j ∈ A then ⟨uv.1, huv_lt.1⟩ else ⟨uv.2, huv_lt.2⟩ } :
            CSPConstraint F N)).filter
          fun c ↦ (F[c.predIdx]).pred (a ∘ c.vars)).length =
      W * (ts.filter fun t ↦
        let uv := degRedUV zt k n t.val
        have huv_lt : uv.1 < N ∧ uv.2 < N := degRedUV_lt zt hn_pos t.isLt
        φ (fun j ↦ if j ∈ A then a ⟨uv.1, huv_lt.1⟩ else a ⟨uv.2, huv_lt.2⟩) = true).length := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_replicate]
      have hp_eq :
          (F[({ predIdx := idx₀
                vars := fun j ↦
                  if j ∈ A then ⟨(degRedUV zt k n t.val).1, (degRedUV_lt zt hn_pos t.isLt).1⟩
                  else ⟨(degRedUV zt k n t.val).2, (degRedUV_lt zt hn_pos t.isLt).2⟩ } :
              CSPConstraint F N).predIdx]).pred
            (a ∘ ({ predIdx := idx₀
                    vars := fun j ↦
                      if j ∈ A then ⟨(degRedUV zt k n t.val).1, (degRedUV_lt zt hn_pos t.isLt).1⟩
                      else ⟨(degRedUV zt k n t.val).2, (degRedUV_lt zt hn_pos t.isLt).2⟩ } :
                  CSPConstraint F N).vars) =
          φ (fun j ↦
              if j ∈ A then a ⟨(degRedUV zt k n t.val).1, (degRedUV_lt zt hn_pos t.isLt).1⟩
              else a ⟨(degRedUV zt k n t.val).2, (degRedUV_lt zt hn_pos t.isLt).2⟩) :=
        congrArg φ (funext fun j ↦ by dsimp only [Function.comp_apply]; split_ifs <;> rfl)
      rw [hp_eq]
      by_cases htr :
          φ (fun j ↦
              if j ∈ A then a ⟨(degRedUV zt k n t.val).1, (degRedUV_lt zt hn_pos t.isLt).1⟩
              else a ⟨(degRedUV zt k n t.val).2, (degRedUV_lt zt hn_pos t.isLt).2⟩) = true
      · rw [List.filter_cons_of_pos (by dsimp only; exact decide_eq_true htr)]
        simp only [htr, ↓reduceIte, List.length_replicate, List.length_cons]
        ring
      · have hfa : φ (fun j ↦
            if j ∈ A then a ⟨(degRedUV zt k n t.val).1, (degRedUV_lt zt hn_pos t.isLt).1⟩
            else a ⟨(degRedUV zt k n t.val).2, (degRedUV_lt zt hn_pos t.isLt).2⟩) = false :=
          Bool.eq_false_iff.mpr htr
        rw [List.filter_cons_of_neg (by dsimp only; rw [hfa]; decide)]
        simp only [hfa, Bool.false_eq_true, ↓reduceIte, List.length_nil]
        ring
  rw [haux, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; congr 1; ext t
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, Finset.mem_filter,
    Finset.mem_univ, true_and, decide_eq_true_eq]

private lemma degRed_block2_loss {F : ConstraintFamily} (idx₀ : Fin F.length)
    (A : Finset (Fin (F[idx₀]).arity)) {k n m' : ℕ}
    (hA : (F[idx₀].pred (fun j ↦ decide (j ∈ A))) ≠ (F[idx₀]).pred (fun _ ↦ false))
    (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (a : Fin ((if (F[idx₀]).pred (fun _ ↦ false) then 2 else 5) * n) → Bool)
    (ha_wt : IsWeightK k a) :
    let φ := (F[idx₀]).pred
    let zt := φ (fun _ ↦ false)
    let N := (if zt then 2 else 5) * n
    have hn_pos : 0 < n := by omega
    have hn_le_N : n ≤ N := by dsimp [N]; split_ifs <;> omega
    let S_orig : Finset (Fin n) :=
      Finset.univ.filter fun u : Fin n ↦ a ⟨u.val, lt_of_lt_of_le u.isLt hn_le_N⟩ = true
    let d := k - S_orig.card
    let B := m' / n + 1
    let block2 : List (CSPConstraint F N) := degRedBlock2 idx₀ A k n m' hn_pos
    (CSPInstance.mk N block2).eval a + 8 * d * B ≤ degRedOffset φ k n m' := by
  classical
  extract_lets φ zt N hn_pos hn_le_N S_orig d B block2
  let W := 8 * B
  let C_out := if zt then k else 3
  have hk_pos : 0 < k := by omega
  have h2n_le : 2 * n ≤ N := by
    dsimp only [N]
    by_cases hzt : zt = true <;> simp only [hzt, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hnn_le_N : n + n ≤ N := by omega
  let S_dum : Finset (Fin n) :=
    Finset.univ.filter fun b : Fin n ↦
      a ⟨n + b.val, lt_of_lt_of_le (Nat.add_lt_add_left b.isLt n) hnn_le_N⟩ = true
  let S_aux : Finset (Fin (N - 2 * n)) :=
    Finset.univ.filter fun t : Fin (N - 2 * n) ↦
      a ⟨2 * n + t.val, by
        change 2 * n + t.val < N
        have ht : t.val < N - 2 * n := t.isLt
        omega⟩ = true
  have hpart_k : S_orig.card + S_dum.card + S_aux.card = k := by
    have htot : #(Finset.univ.filter fun w : Fin N ↦ a w = true) = k := ha_wt
    rw [← htot]
    let e1 : Fin n ↪ Fin N := ⟨fun u ↦ ⟨u.val, lt_of_lt_of_le u.isLt hn_le_N⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let e2 : Fin n ↪ Fin N :=
      ⟨fun b ↦ ⟨n + b.val, lt_of_lt_of_le (Nat.add_lt_add_left b.isLt n) hnn_le_N⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let e3 : Fin (N - 2 * n) ↪ Fin N := ⟨fun t ↦ ⟨2 * n + t.val, by have := t.isLt; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hd12 : Disjoint (S_orig.map e1) (S_dum.map e2) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw1
        obtain ⟨b, _, hEq⟩ := Finset.mem_map.mp hw2
        have hv : n + b.val = u.val := congrArg Fin.val hEq
        have hu := u.isLt; omega
    have hd12_3 : Disjoint (S_orig.map e1 ∪ S_dum.map e2) (S_aux.map e3) :=
      Finset.disjoint_left.mpr fun w hw12 hw3 ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hw3
        rcases Finset.mem_union.mp hw12 with hw1 | hw2
        · obtain ⟨u, _, hEq⟩ := Finset.mem_map.mp hw1
          have hv : u.val = 2 * n + t.val := congrArg Fin.val hEq
          have hu := u.isLt; omega
        · obtain ⟨b, _, hEq⟩ := Finset.mem_map.mp hw2
          have hv : n + b.val = 2 * n + t.val := congrArg Fin.val hEq
          have hb := b.isLt; omega
    have hunion : (S_orig.map e1 ∪ S_dum.map e2) ∪ S_aux.map e3 =
        Finset.univ.filter (fun w : Fin N ↦ a w = true) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_map, S_orig, S_dum, S_aux, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ((⟨u, hu, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨t, ht, rfl⟩) <;> assumption
      · intro haw
        have hw_lt : w.val < N := w.isLt
        by_cases h1 : w.val < n
        · exact Or.inl (Or.inl ⟨⟨w.val, h1⟩, haw, Fin.ext rfl⟩)
        · by_cases h2 : w.val < 2 * n
          · refine Or.inl (Or.inr ⟨⟨w.val - n, by omega⟩, ?_,
              Fin.ext (show n + (w.val - n) = w.val from by omega)⟩)
            exact (congrArg a (Fin.ext (by dsimp; omega))).trans haw
          · refine Or.inr ⟨⟨w.val - 2 * n, by omega⟩, ?_,
              Fin.ext (show 2 * n + (w.val - 2 * n) = w.val from by omega)⟩
            exact (congrArg a (Fin.ext (by dsimp; omega))).trans haw
    rw [← hunion, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      Finset.card_map, Finset.card_map, Finset.card_map]
  rw [degRed_block2_eval idx₀ A (m' := m') hn_pos a]
  dsimp only [degRedOffset]
  by_cases hzt : φ (fun _ ↦ false) = true
  · have hzt' : zt = true := hzt
    have hA_false : φ (fun j ↦ decide (j ∈ A)) = false := by
      cases h1 : φ (fun j ↦ decide (j ∈ A))
      · rfl
      · exact absurd (h1.trans hzt.symm) hA
    have hN_2n : N = 2 * n := by simp [N, hzt']
    have hka0 : S_aux.card = 0 := by
      have hlen0 : N - 2 * n = 0 := by omega
      have : S_aux = ∅ := Finset.eq_empty_of_forall_notMem fun t _ ↦ Fin.elim0 (t.cast hlen0)
      simp [this]
    have hkd_eq : S_dum.card = d := by omega
    let Bad : Finset (Fin (C_out * n)) := Finset.univ.filter fun t : Fin (C_out * n) ↦
      let uv := degRedUV zt k n t.val
      have huv_lt : uv.1 < N ∧ uv.2 < N := degRedUV_lt zt hn_pos t.isLt
      φ (fun j ↦ if j ∈ A then a ⟨uv.1, huv_lt.1⟩ else a ⟨uv.2, huv_lt.2⟩) = false
    have hBad_ge_d : d ≤ Bad.card := by
      rw [← hkd_eq]
      have hex_s : ∀ b ∈ S_dum, ∃ s : Fin k,
          (⟨(b.val + s.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) ∉ S_dum := by
        intro b hb
        let nbhd : Fin k ↪ Fin n :=
          ⟨fun s ↦ ⟨(b.val + s.val + 1) % n, Nat.mod_lt _ hn_pos⟩,
           fun s₁ s₂ hEq ↦ Fin.ext (by
             have hval := congrArg Fin.val hEq; dsimp only at hval
             have hs1 := s₁.isLt; have hs2 := s₂.isLt
             by_cases hlt1 : b.val + s₁.val + 1 < n
             · rw [Nat.mod_eq_of_lt hlt1] at hval
               by_cases hlt2 : b.val + s₂.val + 1 < n
               · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
               · have h2 : (b.val + s₂.val + 1) % n = b.val + s₂.val + 1 - n := by
                   rw [Nat.mod_eq_sub_mod (by omega)]
                   exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
                 rw [h2] at hval; omega
             · have h1 : (b.val + s₁.val + 1) % n = b.val + s₁.val + 1 - n := by
                 rw [Nat.mod_eq_sub_mod (by omega)]
                 exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
               rw [h1] at hval
               by_cases hlt2 : b.val + s₂.val + 1 < n
               · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
               · have h2 : (b.val + s₂.val + 1) % n = b.val + s₂.val + 1 - n := by
                   rw [Nat.mod_eq_sub_mod (by omega)]
                   exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
                 rw [h2] at hval; omega)⟩
        have hne_b : ∀ s : Fin k, nbhd s ≠ b := fun s e ↦ by
          have hval : (b.val + s.val + 1) % n = b.val := congrArg Fin.val e
          have hs := s.isLt; have hb_lt := b.isLt
          by_cases hlt : b.val + s.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · have h1 : (b.val + s.val + 1) % n = b.val + s.val + 1 - n := by
              rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
            rw [h1] at hval; omega
        by_contra hall_in
        push Not at hall_in
        have hsub : (Finset.univ : Finset (Fin k)).map nbhd ⊆ S_dum.erase b := fun u hu ↦ by
          obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hu
          exact Finset.mem_erase.mpr ⟨hne_b s, hall_in s⟩
        have hle_c := Finset.card_le_card hsub
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem hb] at hle_c
        omega
      let pickT : {b // b ∈ S_dum} → Fin (C_out * n) := fun ⟨b, hb⟩ ↦
        let s := Classical.choose (hex_s b hb)
        ⟨b.val * k + s.val, by
          dsimp [C_out]; simp only [hzt', ↓reduceIte]
          calc b.val * k + s.val < b.val * k + k := Nat.add_lt_add_left s.isLt _
            _ = (b.val + 1) * k := by ring
            _ ≤ n * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt b.isLt)
            _ = k * n := Nat.mul_comm n k⟩
      have hpick_in : ∀ x : {b // b ∈ S_dum}, pickT x ∈ Bad := fun ⟨b, hb⟩ ↦ by
        let s := Classical.choose (hex_s b hb)
        have hs_not : (⟨(b.val + s.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) ∉ S_dum :=
          Classical.choose_spec (hex_s b hb)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [pickT, degRedUV]; simp only [hzt', ↓reduceIte]
        have hdiv : (b.val * k + s.val) / k = b.val := by
          rw [Nat.mul_comm b.val k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
        have hmod : (b.val * k + s.val) % k = s.val := by
          rw [Nat.mul_comm b.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
        have hu_in : n + (b.val * k + s.val) / k < N := by have := b.isLt; omega
        have hv_in : n + ((b.val * k + s.val) / k + (b.val * k + s.val) % k + 1) % n < N := by
          have := Nat.mod_lt ((b.val * k + s.val) / k + (b.val * k + s.val) % k + 1) hn_pos
          omega
        have hab_tr : a ⟨n + (b.val * k + s.val) / k, hu_in⟩ = true := by
          have hb_tr := (Finset.mem_filter.mp hb).2
          exact (congrArg a (Fin.ext (by dsimp; rw [hdiv]))).trans hb_tr
        have hav_fa : a ⟨n + ((b.val * k + s.val) / k + (b.val * k + s.val) % k + 1) % n,
            hv_in⟩ = false := by
          cases hval : a ⟨n + _, hv_in⟩
          · rfl
          · exfalso; refine hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            exact (congrArg a (Fin.ext (by dsimp; rw [hdiv, hmod]))).trans hval
        dsimp only [s] at hab_tr hav_fa
        exact (congrArg φ (funext fun j ↦ by
          by_cases hj : j ∈ A
          · rw [ite_eq_left hj, decide_eq_true hj]; exact hab_tr
          · rw [ite_eq_right hj, decide_eq_false hj]; exact hav_fa)).trans hA_false
      have hpick_inj : Function.Injective pickT := fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ hEq ↦ by
        have hval := congrArg Fin.val hEq; dsimp only [pickT] at hval
        have hd1 : (b₁.val * k + (Classical.choose (hex_s b₁ hb₁)).val) / k = b₁.val := by
          rw [Nat.mul_comm b₁.val k, Nat.mul_add_div hk_pos,
            Nat.div_eq_of_lt (Classical.choose (hex_s b₁ hb₁)).isLt, Nat.add_zero]
        have hd2 : (b₂.val * k + (Classical.choose (hex_s b₂ hb₂)).val) / k = b₂.val := by
          rw [Nat.mul_comm b₂.val k, Nat.mul_add_div hk_pos,
            Nat.div_eq_of_lt (Classical.choose (hex_s b₂ hb₂)).isLt, Nat.add_zero]
        exact Subtype.ext (Fin.ext (by rw [← hd1, hval, hd2]))
      calc S_dum.card = (S_dum.attach.image pickT).card := by
            rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach]
        _ ≤ Bad.card := Finset.card_le_card fun _ hx ↦ by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact hpick_in y
    let Good := Finset.univ.filter fun t : Fin (C_out * n) ↦
      let uv := degRedUV zt k n t.val
      have huv_lt : uv.1 < N ∧ uv.2 < N := degRedUV_lt zt hn_pos t.isLt
      φ (fun j ↦ if j ∈ A then a ⟨uv.1, huv_lt.1⟩ else a ⟨uv.2, huv_lt.2⟩) = true
    have hsum_gb : Good.card + Bad.card = k * n := by
      have hdisj : Disjoint Good Bad := Finset.disjoint_left.mpr fun t hg hb ↦ by
        have h1 := (Finset.mem_filter.mp hg).2
        have h2 := (Finset.mem_filter.mp hb).2
        dsimp only at h1 h2; rw [h1] at h2; cases h2
      rw [← Finset.card_union_of_disjoint hdisj]
      have huniv : Good ∪ Bad = Finset.univ := by
        ext t; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases φ _ <;> simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]; simp [C_out, hzt']
    have hGood_le : Good.card + d ≤ k * n := by omega
    have hmul := Nat.mul_le_mul_left W hGood_le
    simp only [hzt, ↓reduceIte]
    change W * Good.card + 8 * d * B ≤ k * n * W
    dsimp only [W] at hmul ⊢
    nlinarith
  · have hzt' : zt = false := Bool.eq_false_iff.mpr hzt
    have ht_3n : ∀ t : Fin (C_out * n), t.val < 3 * n := fun t ↦ by
      have ht := t.isLt; dsimp only [C_out] at ht
      simp only [hzt', Bool.false_eq_true, ↓reduceIte] at ht; exact ht
    have hN5 : N = 5 * n := by simp [N, hzt']
    have ht_aux : ∀ t : Fin (C_out * n), t.val < N - 2 * n := fun t ↦ by
      have := ht_3n t; omega
    let Good := Finset.univ.filter fun t : Fin (C_out * n) ↦
      let uv := degRedUV zt k n t.val
      have huv_lt : uv.1 < N ∧ uv.2 < N := degRedUV_lt zt hn_pos t.isLt
      φ (fun j ↦ if j ∈ A then a ⟨uv.1, huv_lt.1⟩ else a ⟨uv.2, huv_lt.2⟩) = true
    let G1 := Finset.univ.filter fun t : Fin (C_out * n) ↦
      (⟨t.val / 3, Nat.div_lt_of_lt_mul (ht_3n t)⟩ : Fin n) ∈ S_orig
    let G2 := Finset.univ.filter fun t : Fin (C_out * n) ↦
      (⟨t.val, ht_aux t⟩ : Fin (N - 2 * n)) ∈ S_aux
    have hGood_sub : Good ⊆ G1 ∪ G2 := fun t ht ↦ by
      by_cases h1 : t ∈ G1
      · exact Finset.mem_union_left _ h1
      · by_cases h2 : t ∈ G2
        · exact Finset.mem_union_right _ h2
        · exfalso
          have htr := (Finset.mem_filter.mp ht).2
          dsimp only [degRedUV] at htr
          simp only [hzt', Bool.false_eq_true, ↓reduceIte] at htr
          have hu_in : t.val / 3 < N := lt_of_lt_of_le (Nat.div_lt_of_lt_mul (ht_3n t)) hn_le_N
          have hv_in : 2 * n + t.val < N := by have := ht_3n t; omega
          have hu_fa : a ⟨t.val / 3, hu_in⟩ = false := by
            cases hv : a ⟨t.val / 3, hu_in⟩
            · rfl
            · exfalso; exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ t,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
          have hv_fa : a ⟨2 * n + t.val, hv_in⟩ = false := by
            cases hv : a ⟨2 * n + t.val, hv_in⟩
            · rfl
            · exfalso; exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ t,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
          have hfn_eq :
              φ (fun j ↦ if j ∈ A then a ⟨t.val / 3, hu_in⟩ else a ⟨2 * n + t.val, hv_in⟩) =
              φ (fun _ ↦ false) :=
            congrArg φ (funext fun j ↦ by by_cases hj : j ∈ A <;> simp [hj, hu_fa, hv_fa])
          exact hzt (hfn_eq.symm.trans htr)
    have hG1_le : G1.card ≤ 3 * S_orig.card := by
      let emb1 : {t // t ∈ G1} ↪ S_orig × Fin 3 :=
        ⟨fun ⟨t, ht⟩ ↦ (⟨⟨t.val / 3, Nat.div_lt_of_lt_mul (ht_3n t)⟩,
            (Finset.mem_filter.mp ht).2⟩,
          ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩),
         fun ⟨t₁, _⟩ ⟨t₂, _⟩ hEq ↦ Subtype.ext (Fin.ext (by
           have h1 : t₁.val / 3 = t₂.val / 3 := congrArg (fun p ↦ p.1.1.val) hEq
           have h2 : t₁.val % 3 = t₂.val % 3 := congrArg (fun p ↦ p.2.val) hEq
           rw [← Nat.div_add_mod t₁.val 3, ← Nat.div_add_mod t₂.val 3, h1, h2]))⟩
      calc G1.card = Fintype.card {t // t ∈ G1} := (Fintype.card_coe _).symm
        _ ≤ Fintype.card (S_orig × Fin 3) := Fintype.card_le_of_injective _ emb1.injective
        _ = 3 * S_orig.card := by
            simp [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm]
    have hG2_le : G2.card ≤ S_aux.card := by
      let emb2 : {t // t ∈ G2} ↪ S_aux :=
        ⟨fun ⟨t, ht⟩ ↦ ⟨⟨t.val, ht_aux t⟩, (Finset.mem_filter.mp ht).2⟩,
         fun ⟨t₁, _⟩ ⟨t₂, _⟩ hEq ↦ Subtype.ext (Fin.ext (congrArg (fun x ↦ x.1.val) hEq))⟩
      calc G2.card = Fintype.card {t // t ∈ G2} := (Fintype.card_coe _).symm
        _ ≤ Fintype.card S_aux := Fintype.card_le_of_injective _ emb2.injective
        _ = S_aux.card := Fintype.card_coe _
    have hGood_le : Good.card + 2 * d ≤ 3 * k := by
      have h1 : Good.card ≤ 3 * S_orig.card + S_aux.card :=
        (Finset.card_le_card hGood_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add hG1_le hG2_le))
      omega
    simp only [hzt, Bool.false_eq_true, ↓reduceIte]
    change W * Good.card + 8 * d * B ≤ 3 * k * W
    have hmul := Nat.mul_le_mul_left W hGood_le
    dsimp only [W] at hmul ⊢
    nlinarith

/-- Exact value preservation for `degRedInstance`: for `2 ≤ k` and `2 * k ≤ Φ'.n`,
`maxCSPVal k (degRedInstance ...) = maxCSPVal k Φ' + degRedOffset φ k Φ'.n Φ'.constraints.length`.
-/
theorem maxCSPVal_degRedInstance {F : ConstraintFamily} (idx₀ : Fin F.length)
    (S₀ : Finset (Fin (F[idx₀]).arity)) (σ : S₀ → Fin 3)
    (A : Finset (Fin (F[idx₀]).arity)) {k : ℕ}
    (hA : (F[idx₀].pred (fun j ↦ decide (j ∈ A))) ≠ (F[idx₀]).pred (fun _ ↦ false))
    (Φ' : CSPInstance [ConstraintPred.mk 3
      (fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false))])
    (hk : 2 ≤ k) (hn : 2 * k ≤ Φ'.n) :
    maxCSPVal k (degRedInstance idx₀ S₀ σ A k Φ' hk hn) =
      maxCSPVal k Φ' + degRedOffset (F[idx₀]).pred k Φ'.n Φ'.constraints.length := by
  classical
  set n := Φ'.n
  set m' := Φ'.constraints.length
  let φ := (F[idx₀]).pred
  let φ' : (Fin 3 → Bool) → Bool :=
    fun y ↦ φ (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false)
  let zt := φ (fun _ ↦ false)
  let N := (if zt then 2 else 5) * n
  have hn_pos : 0 < n := by omega
  have hk_pos : 0 < k := by omega
  have h2n_le : 2 * n ≤ N := by
    dsimp only [N]
    by_cases hzt : zt = true <;> simp only [hzt, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hnn_le_N : n + n ≤ N := by omega
  have hn_le_N : n ≤ N := by omega
  let B := m' / n + 1
  have hB_pos : 1 ≤ B := Nat.le_add_left 1 _
  have hm'_lt : m' < n * B := by
    dsimp only [B]; rw [Nat.mul_add, Nat.mul_one]
    have h1 := Nat.div_add_mod m' n
    have h2 := Nat.mod_lt m' hn_pos
    omega
  let W := 8 * B
  let C_out := if zt then k else 3
  let f1 (q : Fin m') : CSPConstraint F N :=
    let c := Φ'.constraints[q.val]'q.isLt
    { predIdx := idx₀
      vars := fun j ↦
        if hj : j ∈ S₀ then
          ⟨(small_cVar φ' c (σ ⟨j, hj⟩)).val,
            lt_of_lt_of_le (small_cVar φ' c _).isLt (by omega)⟩
        else
          ⟨n + q.val % n, lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ hn_pos) n)
            (by omega)⟩ }
  let block1 : List (CSPConstraint F N) := (List.finRange m').map f1
  let block2 : List (CSPConstraint F N) := degRedBlock2 idx₀ A k n m' hn_pos
  let honest (a₀ : Fin n → Bool) : Fin N → Bool :=
    fun w ↦ if hw : w.val < n then a₀ ⟨w.val, hw⟩ else false
  have hhonest_wt : ∀ {a₀ : Fin n → Bool}, IsWeightK k a₀ → IsWeightK k (honest a₀) := by
    intro a₀ ha₀
    rw [isWeightK_iff] at ha₀ ⊢
    rw [← ha₀]
    refine Finset.card_bij (fun w hw ↦ ⟨w.val, by
        have htr := (Finset.mem_filter.mp hw).2
        by_contra hge; simp [honest, hge] at htr⟩)
      (fun w hw ↦ by
        have htr := (Finset.mem_filter.mp hw).2
        have hlt : w.val < n := by by_contra hge; simp [honest, hge] at htr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [honest, hlt] using htr⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun u hu ↦ ⟨⟨u.val, lt_of_lt_of_le u.isLt hn_le_N⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [honest, u.isLt] using (Finset.mem_filter.mp hu).2⟩, Fin.ext rfl⟩)
  have hPhi'_eval_card : ∀ a₀ : Fin n → Bool,
      Φ'.eval a₀ =
        #(Finset.univ.filter fun q : Fin m' ↦
          φ' (a₀ ∘ small_cVar φ' (Φ'.constraints[q.val]'q.isLt)) = true) := fun a₀ ↦ by
    have hmap : Φ'.constraints = (List.finRange m').map (fun q : Fin m' ↦
        Φ'.constraints[q.val]'q.isLt) :=
      List.ext_getElem (by simp [m']) fun i _ _ ↦ by simp
    rw [CSPInstance.eval_eq_length_filter]
    conv_lhs => rw [hmap]
    rw [List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange m').filter _)]
    congr 1; ext q
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ]
    change (([ConstraintPred.mk 3 φ'])[(Φ'.constraints[q.val]'q.isLt).predIdx]).pred
      (a₀ ∘ (Φ'.constraints[q.val]'q.isLt).vars) = true ↔
      φ' (a₀ ∘ small_cVar φ' (Φ'.constraints[q.val]'q.isLt)) = true
    rw [eval_small_cVar_eq]
  have hhonest_b1 : ∀ a₀ : Fin n → Bool,
      (CSPInstance.mk N block1).eval (honest a₀) = Φ'.eval a₀ := fun a₀ ↦ by
    rw [eval_finRange_map_eq_card, hPhi'_eval_card]
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f1]
    have hfn : honest a₀ ∘ (f1 q).vars =
        fun j ↦ if hj : j ∈ S₀ then
                  a₀ (small_cVar φ' (Φ'.constraints[q.val]'q.isLt) (σ ⟨j, hj⟩))
                else false := by
      funext j; dsimp only [Function.comp_apply, f1, honest]
      by_cases hj : j ∈ S₀
      · simp only [hj, ↓reduceDIte]
        rw [dite_eq_left (small_cVar φ' (Φ'.constraints[q.val]'q.isLt) (σ ⟨j, hj⟩)).isLt]
      · simp only [hj, ↓reduceDIte]
        rw [dite_eq_right (by omega)]
    rw [hfn]; rfl
  have hhonest_b2 : ∀ {a₀ : Fin n → Bool}, IsWeightK k a₀ →
      (CSPInstance.mk N block2).eval (honest a₀) = degRedOffset φ k n m' := by
    intro a₀ ha₀
    rw [degRed_block2_eval idx₀ A (m' := m') hn_pos (honest a₀)]
    dsimp only [degRedOffset]
    by_cases hzt : φ (fun _ ↦ false) = true
    · have hzt' : zt = true := hzt
      have heq_univ : (Finset.univ.filter fun t : Fin (C_out * n) ↦
          let uv := degRedUV zt k n t.val
          have huv_lt : uv.1 < N ∧ uv.2 < N := degRedUV_lt zt hn_pos t.isLt
          φ (fun j ↦ if j ∈ A then honest a₀ ⟨uv.1, huv_lt.1⟩
                     else honest a₀ ⟨uv.2, huv_lt.2⟩) = true) = Finset.univ := by
        refine Finset.eq_univ_of_forall fun t ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
        have hu_ge : ¬(degRedUV zt k n t.val).1 < n := by simp [degRedUV, hzt']
        have hv_ge : ¬(degRedUV zt k n t.val).2 < n := by simp [degRedUV, hzt']
        exact (congrArg φ (funext fun j ↦ by
          split_ifs <;> simp [honest, hu_ge, hv_ge])).trans hzt
      rw [heq_univ, Finset.card_univ, Fintype.card_fin]
      have hzt0 : (F[idx₀]).pred (fun _ ↦ false) = true := hzt
      simp only [hzt, hzt0, ↓reduceIte]
      ring
    · have hzt' : zt = false := Bool.eq_false_iff.mpr hzt
      have hA_true : φ (fun j ↦ decide (j ∈ A)) = true := by
        cases h1 : φ (fun j ↦ decide (j ∈ A))
        · exact absurd (h1.trans hzt'.symm) hA
        · rfl
      let S_true := Finset.univ.filter fun u : Fin n ↦ a₀ u = true
      have hS_card : S_true.card = k := ha₀
      have ht_3n : ∀ t : Fin (C_out * n), t.val < 3 * n := fun t ↦ by
        have ht := t.isLt; dsimp only [C_out] at ht
        simp only [hzt', Bool.false_eq_true, ↓reduceIte] at ht; exact ht
      have h3k_eq : 3 * k = (S_true ×ˢ Finset.range 3).card := by
        rw [Finset.card_product, Finset.card_range, hS_card, Nat.mul_comm]
      have hcard_3k : #(Finset.univ.filter fun t : Fin (C_out * n) ↦
          let uv := degRedUV zt k n t.val
          have huv_lt : uv.1 < N ∧ uv.2 < N := degRedUV_lt zt hn_pos t.isLt
          φ (fun j ↦ if j ∈ A then honest a₀ ⟨uv.1, huv_lt.1⟩
                     else honest a₀ ⟨uv.2, huv_lt.2⟩) = true) = 3 * k := by
        rw [h3k_eq]
        refine Finset.card_bij
          (fun t _ ↦ (⟨t.val / 3, Nat.div_lt_of_lt_mul (ht_3n t)⟩, t.val % 3))
          (fun t ht ↦ by
            have htr := (Finset.mem_filter.mp ht).2
            dsimp only [degRedUV] at htr
            simp only [hzt', Bool.false_eq_true, ↓reduceIte] at htr
            have hu_lt : t.val / 3 < n := Nat.div_lt_of_lt_mul (ht_3n t)
            have hv_ge : ¬(2 * n + t.val < n) := by omega
            refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
            cases hau : a₀ ⟨t.val / 3, hu_lt⟩
            · have hu_lt_N : t.val / 3 < N := lt_of_lt_of_le hu_lt hn_le_N
              have hv_lt_N : 2 * n + t.val < N := by
                have := ht_3n t
                dsimp [N]; simp only [hzt', Bool.false_eq_true, ↓reduceIte]; omega
              have hfn_eq : φ (fun j ↦ if j ∈ A then honest a₀ ⟨t.val / 3, hu_lt_N⟩
                  else honest a₀ ⟨2 * n + t.val, hv_lt_N⟩) = φ (fun _ ↦ false) :=
                congrArg φ (funext fun j ↦ by split_ifs <;> simp [honest, hu_lt, hau, hv_ge])
              exact absurd (hfn_eq.symm.trans htr) hzt
            · rfl)
          (fun t₁ _ t₂ _ hEq ↦ Fin.ext (by
            have h1 : t₁.val / 3 = t₂.val / 3 := congrArg (fun p ↦ p.1.val) hEq
            have h2 : t₁.val % 3 = t₂.val % 3 := congrArg Prod.snd hEq
            rw [← Nat.div_add_mod t₁.val 3, ← Nat.div_add_mod t₂.val 3, h1, h2]))
          (fun ⟨u, r⟩ hur ↦ by
            have huS : a₀ u = true :=
              (Finset.mem_filter.mp (Finset.mem_product.mp hur).1).2
            have hr3 : r < 3 := Finset.mem_range.mp (Finset.mem_product.mp hur).2
            have ht_lt : 3 * u.val + r < C_out * n := by
              dsimp [C_out]; simp only [hzt', Bool.false_eq_true, ↓reduceIte]
              have := u.isLt; omega
            refine ⟨⟨3 * u.val + r, ht_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only [degRedUV]; simp only [hzt', Bool.false_eq_true, ↓reduceIte]
              have hdiv : (3 * u.val + r) / 3 = u.val := by
                rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr3, Nat.add_zero]
              have hu_lt : (3 * u.val + r) / 3 < n := by have := u.isLt; omega
              have hv_ge : ¬(2 * n + (3 * u.val + r) < n) := by omega
              exact (congrArg φ (funext fun j ↦ by
                by_cases hj : j ∈ A
                · simp only [hj, ↓reduceIte, decide_true, honest, hu_lt, ↓reduceDIte]
                  exact (congrArg a₀ (Fin.ext hdiv)).trans huS
                · simp [hj, honest, hv_ge])).trans hA_true
            · ext
              · dsimp only; rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr3, Nat.add_zero]
              · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr3])
      rw [hcard_3k]; simp only [hzt, Bool.false_eq_true, ↓reduceIte]; ring
  change maxCSPVal k (CSPInstance.mk N (block1 ++ block2)) =
    maxCSPVal k Φ' + degRedOffset φ k n m'
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun (a : Fin N → Bool) ha_mem ↦ ?_
    have ha_wt : IsWeightK k a := mem_weightKAssignments.mp ha_mem
    let S_orig : Finset (Fin n) :=
      Finset.univ.filter fun u : Fin n ↦ a ⟨u.val, lt_of_lt_of_le u.isLt hn_le_N⟩ = true
    let S_dum : Finset (Fin n) :=
      Finset.univ.filter fun b : Fin n ↦
        a ⟨n + b.val, lt_of_lt_of_le (Nat.add_lt_add_left b.isLt n) hnn_le_N⟩ = true
    let S_aux : Finset (Fin (N - 2 * n)) :=
      Finset.univ.filter fun t : Fin (N - 2 * n) ↦
        a ⟨2 * n + t.val, by have := t.isLt; omega⟩ = true
    have hpart_k : S_orig.card + S_dum.card + S_aux.card = k := by
      have htot : #(Finset.univ.filter fun w : Fin N ↦ a w = true) = k := ha_wt
      rw [← htot]
      let e1 : Fin n ↪ Fin N := ⟨fun u ↦ ⟨u.val, lt_of_lt_of_le u.isLt hn_le_N⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      let e2 : Fin n ↪ Fin N :=
        ⟨fun b ↦ ⟨n + b.val, lt_of_lt_of_le (Nat.add_lt_add_left b.isLt n) hnn_le_N⟩,
        fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      let e3 : Fin (N - 2 * n) ↪ Fin N := ⟨fun t ↦ ⟨2 * n + t.val, by have := t.isLt; omega⟩,
        fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hd12 : Disjoint (S_orig.map e1) (S_dum.map e2) :=
        Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw1
          obtain ⟨b, _, hEq⟩ := Finset.mem_map.mp hw2
          have hv : n + b.val = u.val := congrArg Fin.val hEq
          have hu := u.isLt; omega
      have hd12_3 : Disjoint (S_orig.map e1 ∪ S_dum.map e2) (S_aux.map e3) :=
        Finset.disjoint_left.mpr fun w hw12 hw3 ↦ by
          obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hw3
          rcases Finset.mem_union.mp hw12 with hw1 | hw2
          · obtain ⟨u, _, hEq⟩ := Finset.mem_map.mp hw1
            have hv : u.val = 2 * n + t.val := congrArg Fin.val hEq
            have hu := u.isLt; omega
          · obtain ⟨b, _, hEq⟩ := Finset.mem_map.mp hw2
            have hv : n + b.val = 2 * n + t.val := congrArg Fin.val hEq
            have hb := b.isLt; omega
      have hunion : (S_orig.map e1 ∪ S_dum.map e2) ∪ S_aux.map e3 =
          Finset.univ.filter (fun w : Fin N ↦ a w = true) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_map, S_orig, S_dum, S_aux, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ((⟨u, hu, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨t, ht, rfl⟩) <;> assumption
        · intro haw
          have hw_lt : w.val < N := w.isLt
          by_cases h1 : w.val < n
          · exact Or.inl (Or.inl ⟨⟨w.val, h1⟩, haw, Fin.ext rfl⟩)
          · by_cases h2 : w.val < 2 * n
            · refine Or.inl (Or.inr ⟨⟨w.val - n, by omega⟩, ?_,
                Fin.ext (show n + (w.val - n) = w.val from by omega)⟩)
              exact (congrArg a (Fin.ext (by dsimp; omega))).trans haw
            · refine Or.inr ⟨⟨w.val - 2 * n, by omega⟩, ?_,
                Fin.ext (show 2 * n + (w.val - 2 * n) = w.val from by omega)⟩
              exact (congrArg a (Fin.ext (by dsimp; omega))).trans haw
      rw [← hunion, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
        Finset.card_map, Finset.card_map, Finset.card_map]
    let d := k - S_orig.card
    by_cases hd0 : d = 0
    · have hko : S_orig.card = k := by omega
      have hkd : S_dum.card = 0 := by omega
      have hka : S_aux.card = 0 := by omega
      let a₀ : Fin n → Bool := fun u ↦ a ⟨u.val, lt_of_lt_of_le u.isLt hn_le_N⟩
      have ha_eq : a = honest a₀ := by
        funext w
        have hw_lt : w.val < N := w.isLt
        dsimp only [honest, a₀]
        by_cases h1 : w.val < n
        · simp [h1]
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : w.val < 2 * n
          · by_contra htr
            have htr' : a w = true := Bool.eq_true_of_not_eq_false htr
            have hmem : (⟨w.val - n, by omega⟩ : Fin n) ∈ S_dum :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (congrArg a (Fin.ext (by dsimp; omega))).trans htr'⟩
            have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
          · by_contra htr
            have htr' : a w = true := Bool.eq_true_of_not_eq_false htr
            have hmem : (⟨w.val - 2 * n, by omega⟩ : Fin (N - 2 * n)) ∈ S_aux :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (congrArg a (Fin.ext (by dsimp; omega))).trans htr'⟩
            have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
      have ha₀_wt : IsWeightK k a₀ := hko
      rw [ha_eq, eval_list_append, hhonest_b1, hhonest_b2 ha₀_wt]
      exact Nat.add_le_add_right ((minCSPVal_le_eval_and_eval_le_maxCSPVal Φ' ha₀_wt).2) _
    · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hd_eq : S_dum.card + S_aux.card = d := by omega
      let a₀ : Fin n → Bool := fun u ↦ a ⟨u.val, lt_of_lt_of_le u.isLt hn_le_N⟩
      have hstepA : (CSPInstance.mk N block1).eval a ≤
          (CSPInstance.mk N block1).eval (honest a₀) + d * B := by
        dsimp only [block1]
        rw [eval_finRange_map_eq_card, eval_finRange_map_eq_card]
        let Sat_a := Finset.univ.filter fun q : Fin m' ↦
          (F[(f1 q).predIdx]).pred (a ∘ (f1 q).vars) = true
        let Sat_0 := Finset.univ.filter fun q : Fin m' ↦
          (F[(f1 q).predIdx]).pred (honest a₀ ∘ (f1 q).vars) = true
        let Hit_dum := Finset.univ.filter fun q : Fin m' ↦
          (⟨q.val % n, Nat.mod_lt _ hn_pos⟩ : Fin n) ∈ S_dum
        have hsub' : Sat_a ⊆ Sat_0 ∪ Hit_dum := fun q hq ↦ by
          by_cases hqd : q ∈ Hit_dum
          · exact Finset.mem_union_right _ hqd
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩)
            have hnot_dum : a ⟨n + q.val % n,
                lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ hn_pos) n) hnn_le_N⟩ =
                  false := by
              cases hval : a ⟨n + q.val % n, _⟩
              · rfl
              · exfalso; exact hqd (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩⟩)
            have hfn : a ∘ (f1 q).vars = honest a₀ ∘ (f1 q).vars := by
              funext j; dsimp only [Function.comp_apply, f1, honest, a₀]
              by_cases hj : j ∈ S₀
              · simp only [hj, ↓reduceDIte]
                rw [dite_eq_left (small_cVar φ' (Φ'.constraints[q.val]'q.isLt) (σ ⟨j, hj⟩)).isLt]
              · have hge : ¬(n + q.val % n < n) := by omega
                simp [hj, hge, hnot_dum]
            rw [← hfn]; exact (Finset.mem_filter.mp hq).2
        have hcard_hit : Hit_dum.card ≤ S_dum.card * B := by
          let embQ : {q // q ∈ Hit_dum} ↪ S_dum × Fin B :=
            ⟨fun ⟨q, hq⟩ ↦ (⟨⟨q.val % n, Nat.mod_lt _ hn_pos⟩, (Finset.mem_filter.mp hq).2⟩,
              ⟨q.val / n, Nat.div_lt_of_lt_mul (lt_trans q.isLt hm'_lt)⟩),
             fun ⟨q₁, _⟩ ⟨q₂, _⟩ hEq ↦ Subtype.ext (Fin.ext (by
               have h1 : q₁.val % n = q₂.val % n := congrArg (fun p ↦ p.1.1.val) hEq
               have h2 : q₁.val / n = q₂.val / n := congrArg (fun p ↦ p.2.val) hEq
               rw [← Nat.div_add_mod q₁.val n, ← Nat.div_add_mod q₂.val n, h1, h2]))⟩
          calc Hit_dum.card = Fintype.card {q // q ∈ Hit_dum} := (Fintype.card_coe _).symm
            _ ≤ Fintype.card (S_dum × Fin B) := Fintype.card_le_of_injective _ embQ.injective
            _ = S_dum.card * B := by simp [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
        calc Sat_a.card ≤ (Sat_0 ∪ Hit_dum).card := Finset.card_le_card hsub'
          _ ≤ Sat_0.card + Hit_dum.card := Finset.card_union_le _ _
          _ ≤ Sat_0.card + S_dum.card * B := Nat.add_le_add_left hcard_hit _
          _ ≤ Sat_0.card + d * B := Nat.add_le_add_left (Nat.mul_le_mul_right B (by omega)) _
      let cVarQ (q : Fin m') : Fin 3 → Fin n := small_cVar φ' (Φ'.constraints[q.val]'q.isLt)
      let occ (u : Fin n) : ℕ :=
        #(Finset.univ.filter fun q : Fin m' ↦
          u ∈ ({cVarQ q 0, cVarQ q 1, cVarQ q 2} : Finset (Fin n)))
      have hsum_occ : (∑ u : Fin n, occ u) ≤ 3 * m' := by
        have hocc_eq : ∀ u : Fin n, occ u =
            ∑ q : Fin m', if u ∈ ({cVarQ q 0, cVarQ q 1, cVarQ q 2} : Finset (Fin n))
              then 1 else 0 := fun u ↦ by
          dsimp only [occ]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        simp only [hocc_eq]; rw [Finset.sum_comm]
        calc (∑ q : Fin m', ∑ u : Fin n,
              if u ∈ ({cVarQ q 0, cVarQ q 1, cVarQ q 2} : Finset (Fin n)) then 1 else 0)
            = ∑ q : Fin m', #(Finset.univ.filter fun u : Fin n ↦
                u ∈ ({cVarQ q 0, cVarQ q 1, cVarQ q 2} : Finset (Fin n))) := by
              congr 1; ext q; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          _ ≤ ∑ _q : Fin m', 3 := Finset.sum_le_sum fun q _ ↦ by
              have hsub : (Finset.univ.filter fun u : Fin n ↦
                  u ∈ ({cVarQ q 0, cVarQ q 1, cVarQ q 2} : Finset (Fin n))) ⊆
                  {cVarQ q 0, cVarQ q 1, cVarQ q 2} := fun _ hu ↦ (Finset.mem_filter.mp hu).2
              exact (Finset.card_le_card hsub).trans
                ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_le_two) 1))
          _ = 3 * m' := by simp [Nat.mul_comm]
      have hgreedy : ∀ (t : ℕ) (ht : t ≤ d),
          ∃ U : Finset (Fin n), U.card = S_orig.card + t ∧
            Φ'.eval a₀ ≤ Φ'.eval (fun u ↦ decide (u ∈ U)) + t * (6 * B - 1) := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨S_orig, by omega, ?_⟩
          have heq : (fun u : Fin n ↦ decide (u ∈ S_orig)) = a₀ := by
            funext u; cases hu : a ⟨u.val, lt_of_lt_of_le u.isLt hn_le_N⟩ <;> simp [S_orig, a₀, hu]
          rw [heq]; omega
        | succ t ih =>
          intro ht
          obtain ⟨U, hU_card, hU_ev⟩ := ih (Nat.le_of_succ_le ht)
          have hU_lt_k : U.card < k := by omega
          let T := (Finset.univ : Finset (Fin n)) \ U
          have hT_card : T.card = n - U.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
              Fintype.card_fin]
          have h2T : n + 2 ≤ 2 * T.card := by dsimp [n] at hT_card hn ⊢; omega
          have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨u_star, hu_mem, hu_min⟩ := T.exists_min_image occ hT_ne
          have hu_not_U : u_star ∉ U := (Finset.mem_sdiff.mp hu_mem).2
          have hu_occ_lt : occ u_star < 6 * B := by
            have hmul_le : T.card * occ u_star ≤ 3 * m' := by
              calc T.card * occ u_star = ∑ _u ∈ T, occ u_star := by simp
                _ ≤ ∑ u ∈ T, occ u := Finset.sum_le_sum fun u hu ↦ hu_min u hu
                _ ≤ ∑ u : Fin n, occ u :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
                _ ≤ 3 * m' := hsum_occ
            have h2mul : (n + 2) * occ u_star ≤ 6 * m' := by
              calc (n + 2) * occ u_star ≤ (2 * T.card) * occ u_star :=
                    Nat.mul_le_mul_right _ h2T
                _ = 2 * (T.card * occ u_star) := by ring
                _ ≤ 2 * (3 * m') := Nat.mul_le_mul_left 2 hmul_le
                _ = 6 * m' := by ring
            have hlt_nB : n * occ u_star < n * (6 * B) := by
              calc n * occ u_star ≤ (n + 2) * occ u_star :=
                    Nat.mul_le_mul_right _ (by omega)
                _ ≤ 6 * m' := h2mul
                _ < 6 * (n * B) := Nat.mul_lt_mul_of_pos_left hm'_lt (by decide)
                _ = n * (6 * B) := by ring
            exact (Nat.mul_lt_mul_left hn_pos).mp hlt_nB
          have hflip : Φ'.eval (fun u ↦ decide (u ∈ U)) ≤
              Φ'.eval (fun u ↦ decide (u ∈ insert u_star U)) + occ u_star := by
            rw [hPhi'_eval_card, hPhi'_eval_card]
            let S1 := Finset.univ.filter fun q : Fin m' ↦
              φ' ((fun u ↦ decide (u ∈ U)) ∘ cVarQ q) = true
            let S2 := Finset.univ.filter fun q : Fin m' ↦
              φ' ((fun u ↦ decide (u ∈ insert u_star U)) ∘ cVarQ q) = true
            let Occ_u := Finset.univ.filter fun q : Fin m' ↦
              u_star ∈ ({cVarQ q 0, cVarQ q 1, cVarQ q 2} : Finset (Fin n))
            have hsub : S1 ⊆ S2 ∪ Occ_u := fun q hq ↦ by
              by_cases hqo : q ∈ Occ_u
              · exact Finset.mem_union_right _ hqo
              · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩)
                have hfn : ((fun u ↦ decide (u ∈ U)) ∘ cVarQ q) =
                    ((fun u ↦ decide (u ∈ insert u_star U)) ∘ cVarQ q) := by
                  funext j
                  have hne_j : cVarQ q j ≠ u_star := fun e ↦ by
                    refine hqo (Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩)
                    fin_cases j <;> simp [← e]
                  simp [Function.comp_apply, Finset.mem_insert, hne_j]
                rw [← hfn]; exact (Finset.mem_filter.mp hq).2
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          refine ⟨insert u_star U, by rw [Finset.card_insert_of_notMem hu_not_U]; omega, ?_⟩
          have hocc_le : occ u_star ≤ 6 * B - 1 := by omega
          rw [Nat.add_mul, Nat.one_mul]; omega
      obtain ⟨U_star, hU_card, hU_ev⟩ := hgreedy d le_rfl
      let a_star : Fin n → Bool := fun u ↦ decide (u ∈ U_star)
      have ha_star_wt : IsWeightK k a_star := by
        rw [isWeightK_iff]; dsimp only [a_star]
        have heq : (Finset.univ.filter fun u : Fin n ↦ decide (u ∈ U_star) = true) = U_star := by
          ext u; simp
        rw [heq]; omega
      have hb1_tot : (CSPInstance.mk N block1).eval a < Φ'.eval a_star + 8 * d * B := by
        rw [hhonest_b1 a₀] at hstepA
        have hU_ev' : Φ'.eval a₀ ≤ Φ'.eval a_star + d * (6 * B - 1) := hU_ev
        have h1 : (CSPInstance.mk N block1).eval a ≤
            Φ'.eval a_star + d * (6 * B - 1) + d * B := by omega
        have h2 : d * (6 * B - 1) + d * B < 8 * d * B := by
          have : 6 * B - 1 + B < 8 * B := by omega
          calc d * (6 * B - 1) + d * B = d * (6 * B - 1 + B) := by ring
            _ < d * (8 * B) := Nat.mul_lt_mul_of_pos_left this hd_pos
            _ = 8 * d * B := by ring
        omega
      have hb2_loss : (CSPInstance.mk N block2).eval a + 8 * d * B ≤ degRedOffset φ k n m' :=
        degRed_block2_loss idx₀ A (m' := m') hA hk hn a ha_wt
      rw [eval_list_append]
      have ha_star_le := (minCSPVal_le_eval_and_eval_le_maxCSPVal Φ' ha_star_wt).2
      omega
  · obtain ⟨⟨a₀, ha₀_wt, ha₀_eq⟩, _⟩ :=
      exists_attains_maxCSPVal_and_minCSPVal (k := k) Φ' (by omega)
    rw [← ha₀_eq, ← hhonest_b1 a₀, ← hhonest_b2 ha₀_wt, ← eval_list_append]
    exact (minCSPVal_le_eval_and_eval_le_maxCSPVal
      (CSPInstance.mk N (block1 ++ block2)) (hhonest_wt ha₀_wt)).2


end Papers.arxiv_2505_17314

end
