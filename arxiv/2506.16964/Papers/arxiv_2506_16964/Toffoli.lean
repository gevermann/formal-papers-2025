module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.Prelims
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic-Depth Toffoli Circuits (`Lemma 3`, Part 1)

This module proves the one-ancilla half of **Lemma 3** (`lemma:toffoli`, `main.tex:253-255`) of
Luo–Li–Li (`arXiv:2506.16964`), together with zero-ancilla `O(log n)`-depth, `O(n)`-size
`C^n(-i X)` and `C^n(+i X)` circuits used in `ToffoliZeroAncilla.lean`:

* `toffoliOneAncillaOn`: wire-parametric elementary `n`-controlled Toffoli with 1 clean ancilla,
  size `≤ 5000 * cs.length + 2430` and depth `≤ 5400 * Nat.clog 2 (cs.length + 1) + 2798`.
* `toffoli_oneAncilla_exists`: standalone `O(log n)`-depth, `O(n)`-size 1-ancilla Toffoli
  statement matching the first part of **Lemma 3**.
* `mcNegIXOn` and `mcPosIXOn`: zero-ancilla elementary `C^n(-i X)` and `C^n(+i X)` gates of
  size `≤ 10000 * cs.length + 9732` and depth `≤ 10800 * Nat.clog 2 (cs.length + 1) + 10468`.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

/-! ### Helper: clean-ancilla pair compression gadget -/

private theorem nodup_ne01 {α : Type*} {a b c : α} (h : [a, b, c].Nodup) : a ≠ b := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h; exact h.1.1

private theorem nodup_ne02 {α : Type*} {a b c : α} (h : [a, b, c].Nodup) : a ≠ c := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h; exact h.1.2.1

/-- `CCX(c0, c1; a)` followed by `CNOT(a → c0)` and `CNOT(a → c1)`. When `x a = false`, this
stores `c0 ∧ c1` in `a` and zeroes both `c0` and `c1` whenever `c0 = c1 = true`. -/
private noncomputable def cleanPairStep {N : ℕ} (c0 c1 a : Fin N)
    (hnd : [a, c0, c1].Nodup) : Circuit N :=
  ccxCircuit c0 c1 a hnd ++
    [cnotGate a c0 (nodup_ne01 hnd), cnotGate a c1 (nodup_ne02 hnd)]

private def cleanPairFn {N : ℕ} (c0 c1 a : Fin N) (x : Fin N → Bool) : Fin N → Bool :=
  let a' := x a ^^ (x c0 && x c1)
  Function.update (Function.update (Function.update x a a') c0 (x c0 ^^ a')) c1 (x c1 ^^ a')

private theorem cleanPairStep_props {N : ℕ} (c0 c1 a : Fin N) (hnd : [a, c0, c1].Nodup) :
    IsElementary (cleanPairStep c0 c1 a hnd) ∧
    (∀ w, CircuitTouches (cleanPairStep c0 c1 a hnd) w → w ∈ [a, c0, c1]) ∧
    circuitSize (cleanPairStep c0 c1 a hnd) ≤ 92 ∧
    circuitDepth (cleanPairStep c0 c1 a hnd) ≤ 92 ∧
    ActsClassically (cleanPairStep c0 c1 a hnd) (cleanPairFn c0 c1 a) := by
  have ha0 : a ≠ c0 := nodup_ne01 hnd
  have ha1 : a ≠ c1 := nodup_ne02 hnd
  have h01 : c0 ≠ c1 := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.1
  have hsz : circuitSize (cleanPairStep c0 c1 a hnd) ≤ 92 := by
    simp only [cleanPairStep, circuitSize_append, circuitSize_cons, circuitSize_nil]
    have := circuitSize_ccxCircuit_le c0 c1 a hnd
    omega
  refine ⟨?_, ?_, hsz, le_trans (circuitDepth_le_circuitSize _) hsz, ?_⟩
  · exact isElementary_append.mpr ⟨isElementary_ccxCircuit c0 c1 a hnd,
      isElementary_cons.mpr ⟨(isElementary_cons.mp (isElementary_cnotGate a c0 ha0)).1,
        isElementary_cnotGate a c1 ha1⟩⟩
  · intro w hw
    rcases (circuitTouches_append _ _ w).mp hw with h1 | h2
    · rcases circuitTouches_ccxCircuit c0 c1 a hnd w h1 with rfl | rfl | rfl <;> simp
    · rcases (circuitTouches_cons _ _ w).mp h2 with h2a | h2b
      · have : CircuitTouches [cnotGate a c0 ha0] w := (circuitTouches_cons _ _ w).mpr (Or.inl h2a)
        rcases (circuitTouches_cnotGate_iff a c0 ha0 w).mp this with rfl | rfl <;> simp
      · rcases (circuitTouches_cnotGate_iff a c1 ha1 w).mp h2b with rfl | rfl <;> simp
  · rw [actsClassically_iff]
    intro x
    have hsplit : [cnotGate a c0 ha0, cnotGate a c1 ha1] =
        [cnotGate a c0 ha0] ++ [cnotGate a c1 ha1] := rfl
    rw [cleanPairStep, hsplit, Circuit.eval_append, Circuit.eval_append,
      actsClassically_apply (actsClassically_ccxCircuit c0 c1 a hnd),
      actsClassically_apply (actsClassically_cnotGate a c0 ha0),
      actsClassically_apply (actsClassically_cnotGate a c1 ha1)]
    congr 1; funext w
    simp only [cleanPairFn, Function.update_self, Function.update_of_ne ha0.symm,
      Function.update_of_ne ha1.symm, Function.update_of_ne h01.symm,
      Function.update_of_ne ha0]

private theorem cleanPairFn_other {N : ℕ} {c0 c1 a w : Fin N} (x : Fin N → Bool)
    (hw : w ∉ [a, c0, c1]) : cleanPairFn c0 c1 a x w = x w := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
  simp [cleanPairFn, Function.update_of_ne hw.1, Function.update_of_ne hw.2.1,
    Function.update_of_ne hw.2.2]

private theorem cleanPairFn_a {N : ℕ} {c0 c1 a : Fin N} (hnd : [a, c0, c1].Nodup)
    (x : Fin N → Bool) : cleanPairFn c0 c1 a x a = (x a ^^ (x c0 && x c1)) := by
  have ha0 : a ≠ c0 := nodup_ne01 hnd
  have ha1 : a ≠ c1 := nodup_ne02 hnd
  simp [cleanPairFn, Function.update_of_ne ha1, Function.update_of_ne ha0]

private theorem cleanPairFn_c0 {N : ℕ} {c0 c1 a : Fin N} (hnd : [a, c0, c1].Nodup)
    (x : Fin N → Bool) : cleanPairFn c0 c1 a x c0 = (x c0 ^^ (x a ^^ (x c0 && x c1))) := by
  have h01 : c0 ≠ c1 := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.1
  simp [cleanPairFn, Function.update_of_ne h01]

private theorem cleanPairFn_c1 {N : ℕ} {c0 c1 a : Fin N} (x : Fin N → Bool) :
    cleanPairFn c0 c1 a x c1 = (x c1 ^^ (x a ^^ (x c0 && x c1))) := by
  simp [cleanPairFn]

/-! ### List decomposition helpers -/

private theorem list_all_eq_of_mem {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ w ∈ l, p w = q w) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih fun w hw => h w (by simp [hw])]

private theorem list_eq_six_cons {α : Type*} {l : List α} (h : 6 ≤ l.length) :
    l = l[0] :: l[1] :: l[2] :: l[3] :: l[4] :: l[5] :: l.drop 6 := by
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl

private theorem nodup_prefix_6 {α : Type*} {a c0 c1 c2 c3 c4 c5 : α} {rest : List α}
    (hnd : (a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).Nodup) :
    [a, c0, c1].Nodup ∧ [c0, c2, c3].Nodup ∧ [c1, c4, c5].Nodup ∧
    (c3 :: c2 :: rest.take (rest.length / 2)).Nodup ∧
    (c5 :: c4 :: rest.drop (rest.length / 2)).Nodup := by
  have h1 : [a, c0, c1].Nodup := hnd.sublist
    (List.Sublist.cons_cons a (List.Sublist.cons_cons c0 (List.Sublist.cons_cons c1
      (List.nil_sublist _))))
  have h2 : [c0, c2, c3].Nodup := hnd.sublist
    (List.Sublist.cons a (List.Sublist.cons_cons c0 (List.Sublist.cons c1
      (List.Sublist.cons_cons c2 (List.Sublist.cons_cons c3 (List.nil_sublist _))))))
  have h3 : [c1, c4, c5].Nodup := hnd.sublist
    (List.Sublist.cons a (List.Sublist.cons c0 (List.Sublist.cons_cons c1 (List.Sublist.cons c2
      (List.Sublist.cons c3 (List.Sublist.cons_cons c4 (List.Sublist.cons_cons c5
        (List.nil_sublist _))))))))
  have hrest_sub : (c2 :: c3 :: c4 :: c5 :: rest).Nodup :=
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2
  have hL_nd : (c2 :: c3 :: rest.take (rest.length / 2)).Nodup :=
    hrest_sub.sublist (List.Sublist.cons_cons c2 (List.Sublist.cons_cons c3
      (List.Sublist.cons c4 (List.Sublist.cons c5 (List.take_sublist _ _)))))
  have hR_nd : (c4 :: c5 :: rest.drop (rest.length / 2)).Nodup :=
    hrest_sub.sublist (List.Sublist.cons c2 (List.Sublist.cons c3
      (List.Sublist.cons_cons c4 (List.Sublist.cons_cons c5 (List.drop_sublist _ _)))))
  have hswap : ∀ {x y : α} {l : List α}, (x :: y :: l).Nodup → (y :: x :: l).Nodup := by
    intro x y l h
    simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢
    exact ⟨⟨Ne.symm h.1.1, h.2.1⟩, h.1.2, h.2.2⟩
  exact ⟨h1, h2, h3, hswap hL_nd, hswap hR_nd⟩

private theorem disjointWires_prefix6_mid {N : ℕ}
    {a c0 c1 c2 c3 c4 c5 : Fin N} {rest : List (Fin N)}
    (hnd : (a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).Nodup)
    {C₁ C₂ : Circuit N}
    (h₁ : ∀ w, CircuitTouches C₁ w → w ∈ [c0, c2, c3])
    (h₂ : ∀ w, CircuitTouches C₂ w → w ∈ [c1, c4, c5]) :
    DisjointWires C₁ C₂ := by
  rw [disjointWires_iff]
  intro w ⟨ht1, ht2⟩
  have hm1 := h₁ w ht1
  have hm2 := h₂ w ht2
  have hsub : [c0, c1, c2, c3, c4, c5].Nodup := hnd.sublist (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsub hm1 hm2
  obtain ⟨⟨hc01, _, _, hc04, hc05⟩, ⟨hc12, hc13, _, _⟩, ⟨_, hc24, hc25⟩,
    ⟨hc34, hc35⟩, _⟩ := hsub
  rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with hEq | hEq | hEq
  · exact hc01 hEq
  · exact hc04 hEq
  · exact hc05 hEq
  · exact hc12 hEq.symm
  · exact hc24 hEq
  · exact hc25 hEq
  · exact hc13 hEq.symm
  · exact hc34 hEq
  · exact hc35 hEq

private theorem disjointWires_prefix6_trees {N : ℕ}
    {a c0 c1 c2 c3 c4 c5 : Fin N} {rest : List (Fin N)}
    (hnd : (a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).Nodup)
    {C₁ C₂ : Circuit N}
    (h₁ : ∀ w, CircuitTouches C₁ w → w ∈ c3 :: c2 :: rest.take (rest.length / 2))
    (h₂ : ∀ w, CircuitTouches C₂ w → w ∈ c5 :: c4 :: rest.drop (rest.length / 2)) :
    DisjointWires C₁ C₂ := by
  have hLR_app : rest.take (rest.length / 2) ++ rest.drop (rest.length / 2) = rest :=
    List.take_append_drop _ _
  have hL_sub : ∀ w ∈ rest.take (rest.length / 2), w ∈ rest := fun _ hw => List.mem_of_mem_take hw
  have hR_sub : ∀ w ∈ rest.drop (rest.length / 2), w ∈ rest := fun _ hw => List.mem_of_mem_drop hw
  have htail : (c2 :: c3 :: c4 :: c5 :: rest).Nodup :=
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2
  simp only [List.nodup_cons, List.mem_cons, not_or] at htail
  obtain ⟨⟨_, hc24, hc25, hc2r⟩, ⟨hc34, hc35, hc3r⟩, ⟨_, hc4r⟩, ⟨hc5r, hrest_nd⟩⟩ := htail
  rw [← hLR_app, List.nodup_append] at hrest_nd
  rw [disjointWires_iff]
  intro w ⟨ht1, ht2⟩
  have hm1 := h₁ w ht1
  have hm2 := h₂ w ht2
  simp only [List.mem_cons] at hm1 hm2
  rcases hm1 with rfl | rfl | hwL <;> rcases hm2 with hEq | hEq | hwR
  · exact hc35 hEq
  · exact hc34 hEq
  · exact hc3r (hR_sub _ hwR)
  · exact hc25 hEq
  · exact hc24 hEq
  · exact hc2r (hR_sub _ hwR)
  · exact hc5r (hL_sub _ (hEq ▸ hwL))
  · exact hc4r (hL_sub _ (hEq ▸ hwL))
  · exact hrest_nd.2.2 w hwL w hwR rfl

private theorem nodup_final_6 {α : Type*} {out a c0 c1 c2 c3 c4 c5 : α} {rest : List α}
    (hnd : (out :: a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).Nodup) :
    [out, a, c0, c1, c3, c5].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false,
    not_false_eq_true, List.nodup_nil, and_true] at hnd ⊢
  obtain ⟨⟨hoa, hoc0, hoc1, _, hoc3, _, hoc5, _⟩,
    ⟨hac0, hac1, _, hac3, _, hac5, _⟩,
    ⟨hc01, _, hc03, _, hc05, _⟩,
    ⟨_, hc13, _, hc15, _⟩, _, ⟨_, hc35, _⟩, _, _⟩ := hnd
  exact ⟨⟨hoa, hoc0, hoc1, hoc3, hoc5⟩, ⟨hac0, hac1, hac3, hac5⟩, ⟨hc01, hc03, hc05⟩,
    ⟨hc13, hc15⟩, hc35⟩

private theorem nodup_remove_a {α : Type*} {out a : α} {cs : List α}
    (hnd : (out :: a :: cs).Nodup) : (out :: cs).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
  exact ⟨hnd.1.2, hnd.2.2⟩

/-! ### Recursive AND-computation tree (1 clean ancilla, no internal uncomputation) -/

/-- Recursive logarithmic-depth AND-tree computing `out ↦ out ⊕ ∧(cs)` when `a = false`
(modifying `a :: cs` arbitrarily without uncomputing). -/
private noncomputable def computeAndTree {N : ℕ}
    (cs : List (Fin N)) (a out : Fin N) (hnd : (out :: a :: cs).Nodup) : Circuit N :=
  if h6 : 6 ≤ cs.length then
    let c0 := cs[0]
    let c1 := cs[1]
    let c2 := cs[2]
    let c3 := cs[3]
    let c4 := cs[4]
    let c5 := cs[5]
    let rest := cs.drop 6
    let hnd' : (out :: a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).Nodup :=
      list_eq_six_cons h6 ▸ hnd
    let L := rest.take (rest.length / 2)
    let R := rest.drop (rest.length / 2)
    let hp := nodup_prefix_6 (List.nodup_cons.mp hnd').2
    cleanPairStep c0 c1 a hp.1 ++
      cleanPairStep c2 c3 c0 hp.2.1 ++
      cleanPairStep c4 c5 c1 hp.2.2.1 ++
      computeAndTree L c2 c3 hp.2.2.2.1 ++
      computeAndTree R c4 c5 hp.2.2.2.2 ++
      mcxSmall [a, c0, c1, c3, c5] out (nodup_final_6 hnd')
  else mcxSmall cs out (nodup_remove_a hnd)
termination_by cs.length
decreasing_by
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.length_drop]; omega

private theorem nat_clog_two_add_one_le {m n : ℕ} (hm : 1 ≤ m) (h : 2 * m ≤ n) :
    Nat.clog 2 m + 1 ≤ Nat.clog 2 n := by
  have h1 : 1 ≤ Nat.clog 2 n := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hle : n ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by omega)).mp (by omega)
    omega
  have hle : Nat.clog 2 m ≤ Nat.clog 2 n - 1 := by
    rw [Nat.clog_le_iff_le_pow (by omega)]
    have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_succ']
    omega
  omega

private theorem mcxSmall_size_le_2430 {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) (hlen : cs.length ≤ 5) :
    circuitSize (mcxSmall cs t hnd) ≤ 2430 := by
  have h1 := circuitSize_mcxSmall_le cs t hnd
  have h2 : 3 ^ cs.length ≤ 3 ^ 5 := Nat.pow_le_pow_right (by omega) hlen
  omega

/-- Shared algebraic verification of the 5-step prefix `cleanPairStep` + two recursive
`computeAndTree` calls. -/
private theorem prefix_step_eval {N : ℕ}
    {c0 c1 c2 c3 c4 c5 a : Fin N} {rest : List (Fin N)}
    (hnd : (a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).Nodup)
    {f3L f3R : (Fin N → Bool) → (Fin N → Bool)}
    (hf3L_out : ∀ x w, w ∉ c3 :: c2 :: rest.take (rest.length / 2) → f3L x w = x w)
    (hf3L_val : ∀ x, x c2 = false → f3L x c3 = (x c3 ^^ (rest.take (rest.length / 2)).all x))
    (hf3R_out : ∀ x w, w ∉ c5 :: c4 :: rest.drop (rest.length / 2) → f3R x w = x w)
    (hf3R_val : ∀ x, x c4 = false → f3R x c5 = (x c5 ^^ (rest.drop (rest.length / 2)).all x))
    (x : Fin N → Bool) (hxa : x a = false) :
    let x1 := cleanPairFn c0 c1 a x
    let x2L := cleanPairFn c2 c3 c0 x1
    let x2 := cleanPairFn c4 c5 c1 x2L
    let x3 := f3R (f3L x2)
    [a, c0, c1, c3, c5].all x3 = (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).all x := by
  set L := rest.take (rest.length / 2)
  set R := rest.drop (rest.length / 2)
  have hLR_app : L ++ R = rest := List.take_append_drop _ _
  have hL_sub : ∀ w ∈ L, w ∈ rest := fun _ hw => List.mem_of_mem_take hw
  have hR_sub : ∀ w ∈ R, w ∈ rest := fun _ hw => List.mem_of_mem_drop hw
  have hp := nodup_prefix_6 hnd
  have hnd_unp := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd_unp
  obtain ⟨⟨hac0, hac1, hac2, hac3, hac4, hac5, harest⟩,
    ⟨hc01, hc02, hc03, hc04, hc05, hc0rest⟩,
    ⟨hc12, hc13, hc14, hc15, hc1rest⟩,
    ⟨hc23, hc24, hc25, hc2rest⟩,
    ⟨hc34, hc35, hc3rest⟩,
    ⟨hc45, hc4rest⟩,
    ⟨hc5rest, hrest_nd⟩⟩ := hnd_unp
  have hLR_disj : ∀ w, w ∈ L → w ∉ R := fun w hwL hwR => by
    have hnd' := hrest_nd
    rw [← hLR_app, List.nodup_append] at hnd'
    exact hnd'.2.2 w hwL w hwR rfl
  intro x1 x2L x2 x3
  set x3L := f3L x2
  have hx3_a : x3 a = (x c0 && x c1) := by
    dsimp only [x3, x3L, x2, x2L, x1]
    rw [hf3R_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hac5, hac4,
      fun h => harest (hR_sub _ h)⟩),
      hf3L_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hac3, hac2,
        fun h => harest (hL_sub _ h)⟩),
      cleanPairFn_other _ (by simp [hac1, hac4, hac5]),
      cleanPairFn_other _ (by simp [hac0, hac2, hac3]),
      cleanPairFn_a hp.1, hxa, Bool.false_xor]
  have hcs_all : (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).all x =
      ((x c0 && x c1) && (x c2 && x c3) && (x c4 && x c5) && L.all x && R.all x) := by
    rw [← hLR_app]; simp only [List.all_cons, List.all_append, Bool.and_assoc]
  rw [hcs_all]
  simp only [List.all_cons, List.all_nil, Bool.and_true, hx3_a]
  cases h0 : x c0 <;> cases h1' : x c1
  · simp
  · simp
  · simp
  · simp only [Bool.and_self, Bool.true_and]
    have hx1_c0 : x1 c0 = false := by
      dsimp only [x1]; rw [cleanPairFn_c0 hp.1, h0, h1', hxa]; rfl
    have hx1_c1 : x1 c1 = false := by
      dsimp only [x1]; rw [cleanPairFn_c1, h0, h1', hxa]; rfl
    have hx1_c2 : x1 c2 = x c2 :=
      cleanPairFn_other x (by simp [Ne.symm hac2, Ne.symm hc02, Ne.symm hc12])
    have hx1_c3 : x1 c3 = x c3 :=
      cleanPairFn_other x (by simp [Ne.symm hac3, Ne.symm hc03, Ne.symm hc13])
    have hx1_c4 : x1 c4 = x c4 :=
      cleanPairFn_other x (by simp [Ne.symm hac4, Ne.symm hc04, Ne.symm hc14])
    have hx1_c5 : x1 c5 = x c5 :=
      cleanPairFn_other x (by simp [Ne.symm hac5, Ne.symm hc05, Ne.symm hc15])
    have hx3_c0 : x3 c0 = (x c2 && x c3) := by
      dsimp only [x3, x3L, x2, x2L]
      rw [hf3R_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hc05, hc04,
        fun h => hc0rest (hR_sub _ h)⟩),
        hf3L_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hc03, hc02,
          fun h => hc0rest (hL_sub _ h)⟩),
        cleanPairFn_other _ (by simp [hc01, hc04, hc05]),
        cleanPairFn_a hp.2.1, hx1_c0, hx1_c2, hx1_c3, Bool.false_xor]
    have hx2L_c1 : x2L c1 = false := by
      dsimp only [x2L]; rw [cleanPairFn_other _ (by simp [Ne.symm hc01, hc12, hc13]), hx1_c1]
    have hx2L_c4 : x2L c4 = x c4 := by
      dsimp only [x2L]; rw [cleanPairFn_other _ (by simp [Ne.symm hc04, Ne.symm hc24,
        Ne.symm hc34]), hx1_c4]
    have hx2L_c5 : x2L c5 = x c5 := by
      dsimp only [x2L]; rw [cleanPairFn_other _ (by simp [Ne.symm hc05, Ne.symm hc25,
        Ne.symm hc35]), hx1_c5]
    have hx3_c1 : x3 c1 = (x c4 && x c5) := by
      dsimp only [x3, x3L, x2]
      rw [hf3R_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hc15, hc14,
        fun h => hc1rest (hR_sub _ h)⟩),
        hf3L_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hc13, hc12,
          fun h => hc1rest (hL_sub _ h)⟩),
        cleanPairFn_a hp.2.2.1, hx2L_c1, hx2L_c4, hx2L_c5, Bool.false_xor]
    rw [hx3_c0, hx3_c1]
    cases h2 : x c2 <;> cases h3 : x c3
    · simp
    · simp
    · simp
    · cases h4 : x c4 <;> cases h5 : x c5
      · simp
      · simp
      · simp
      · simp only [Bool.and_self, Bool.true_and]
        have hx2_c2 : x2 c2 = false := by
          dsimp only [x2, x2L]
          rw [cleanPairFn_other _ (by simp [Ne.symm hc12, hc24, hc25]),
            cleanPairFn_c0 hp.2.1, hx1_c0, hx1_c2, hx1_c3, h2, h3]; rfl
        have hx2_c3 : x2 c3 = false := by
          dsimp only [x2, x2L]
          rw [cleanPairFn_other _ (by simp [Ne.symm hc13, hc34, hc35]),
            cleanPairFn_c1, hx1_c0, hx1_c2, hx1_c3, h2, h3]; rfl
        have hx2_c4 : x2 c4 = false := by
          dsimp only [x2]
          rw [cleanPairFn_c0 hp.2.2.1, hx2L_c1, hx2L_c4, hx2L_c5, h4, h5]; rfl
        have hx2_c5 : x2 c5 = false := by
          dsimp only [x2]
          rw [cleanPairFn_c1, hx2L_c1, hx2L_c4, hx2L_c5, h4, h5]; rfl
        have hx2_rest : ∀ w ∈ rest, x2 w = x w := fun w hw => by
          have hwa : w ≠ a := fun heq => harest (heq ▸ hw)
          have hwc0 : w ≠ c0 := fun heq => hc0rest (heq ▸ hw)
          have hwc1 : w ≠ c1 := fun heq => hc1rest (heq ▸ hw)
          have hwc2 : w ≠ c2 := fun heq => hc2rest (heq ▸ hw)
          have hwc3 : w ≠ c3 := fun heq => hc3rest (heq ▸ hw)
          have hwc4 : w ≠ c4 := fun heq => hc4rest (heq ▸ hw)
          have hwc5 : w ≠ c5 := fun heq => hc5rest (heq ▸ hw)
          dsimp only [x2, x2L, x1]
          rw [cleanPairFn_other _ (by simp [hwc1, hwc4, hwc5]),
            cleanPairFn_other _ (by simp [hwc0, hwc2, hwc3]),
            cleanPairFn_other _ (by simp [hwa, hwc0, hwc1])]
        have hx3_c3 : x3 c3 = L.all x := by
          dsimp only [x3, x3L]
          rw [hf3R_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hc35, hc34,
            fun h => hc3rest (hR_sub _ h)⟩),
            hf3L_val x2 hx2_c2, hx2_c3, Bool.false_xor]
          exact list_all_eq_of_mem L fun w hw => hx2_rest w (hL_sub w hw)
        have hx3L_c4 : x3L c4 = false := by
          dsimp only [x3L]
          rw [hf3L_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hc34, Ne.symm hc24,
            fun h => hc4rest (hL_sub _ h)⟩),
            hx2_c4]
        have hx3L_c5 : x3L c5 = false := by
          dsimp only [x3L]
          rw [hf3L_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hc35, Ne.symm hc25,
            fun h => hc5rest (hL_sub _ h)⟩),
            hx2_c5]
        have hx3_c5 : x3 c5 = R.all x := by
          dsimp only [x3]
          rw [hf3R_val x3L hx3L_c4, hx3L_c5, Bool.false_xor]
          refine list_all_eq_of_mem R fun w hw => ?_
          dsimp only [x3L]
          rw [hf3L_out _ _ (by
            simp only [List.mem_cons, not_or]
            exact ⟨fun heq => hc3rest (heq ▸ hR_sub w hw),
              fun heq => hc2rest (heq ▸ hR_sub w hw), fun h => hLR_disj w h hw⟩),
            hx2_rest w (hR_sub w hw)]
        rw [hx3_c3, hx3_c5]

private theorem computeAndTree_props {N : ℕ}
    (cs : List (Fin N)) (a out : Fin N) (hnd : (out :: a :: cs).Nodup) :
    IsElementary (computeAndTree cs a out hnd) ∧
    (∀ w, CircuitTouches (computeAndTree cs a out hnd) w → w ∈ out :: a :: cs) ∧
    circuitSize (computeAndTree cs a out hnd) ≤ 2500 * cs.length + 2430 ∧
    circuitDepth (computeAndTree cs a out hnd) ≤ 2700 * (Nat.clog 2 (cs.length + 1) + 1) ∧
    ∃ f : (Fin N → Bool) → (Fin N → Bool),
      ActsClassically (computeAndTree cs a out hnd) f ∧
      (∀ x w, w ∉ out :: a :: cs → f x w = x w) ∧
      (∀ x, x a = false → f x out = (x out ^^ cs.all x)) := by
  induction hn : cs.length using Nat.strong_induction_on generalizing cs a out with
  | ind k ih =>
    subst hn
    by_cases h6 : 6 ≤ cs.length
    · set c0 := cs[0]
      set c1 := cs[1]
      set c2 := cs[2]
      set c3 := cs[3]
      set c4 := cs[4]
      set c5 := cs[5]
      set rest := cs.drop 6
      have hcs_eq : cs = c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest := list_eq_six_cons h6
      have hnd' : (out :: a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).Nodup := hcs_eq ▸ hnd
      set L := rest.take (rest.length / 2)
      set R := rest.drop (rest.length / 2)
      have hL_len : L.length < cs.length := by
        simp only [L, rest, List.length_take, List.length_drop]; omega
      have hR_len : R.length < cs.length := by
        simp only [R, rest, List.length_drop]; omega
      have hLR_sum : L.length + R.length = rest.length := by
        simp only [L, R, List.length_take, List.length_drop]; omega
      have hcs_len : cs.length = rest.length + 6 := by simp only [rest, List.length_drop]; omega
      have hp := nodup_prefix_6 (List.nodup_cons.mp hnd').2
      have h1 := cleanPairStep_props c0 c1 a hp.1
      have h2L := cleanPairStep_props c2 c3 c0 hp.2.1
      have h2R := cleanPairStep_props c4 c5 c1 hp.2.2.1
      have h3L := ih L.length hL_len L c2 c3 hp.2.2.2.1 rfl
      have h3R := ih R.length hR_len R c4 c5 hp.2.2.2.2 rfl
      have h4_el := isElementary_mcxSmall [a, c0, c1, c3, c5] out (nodup_final_6 hnd')
      have h4_sz : circuitSize (mcxSmall [a, c0, c1, c3, c5] out (nodup_final_6 hnd')) ≤ 2430 :=
        mcxSmall_size_le_2430 _ _ _ (by simp)
      have h4_dp : circuitDepth (mcxSmall [a, c0, c1, c3, c5] out (nodup_final_6 hnd')) ≤ 2430 :=
        le_trans (circuitDepth_le_circuitSize _) h4_sz
      have hunf : computeAndTree cs a out hnd =
          cleanPairStep c0 c1 a hp.1 ++
            cleanPairStep c2 c3 c0 hp.2.1 ++
            cleanPairStep c4 c5 c1 hp.2.2.1 ++
            computeAndTree L c2 c3 hp.2.2.2.1 ++
            computeAndTree R c4 c5 hp.2.2.2.2 ++
            mcxSmall [a, c0, c1, c3, c5] out (nodup_final_6 hnd') := by
        rw [computeAndTree]; simp only [h6, ↓reduceDIte]; rfl
      have hL_sub : ∀ w ∈ L, w ∈ rest := fun _ hw => List.mem_of_mem_take hw
      have hR_sub : ∀ w ∈ R, w ∈ rest := fun _ hw => List.mem_of_mem_drop hw
      have hout_not := (List.nodup_cons.mp hnd').1
      simp only [List.mem_cons, not_or] at hout_not
      obtain ⟨hoa, hoc0, hoc1, hoc2, hoc3, hoc4, hoc5, horest⟩ := hout_not
      have hdisj2 : DisjointWires (cleanPairStep c2 c3 c0 hp.2.1)
          (cleanPairStep c4 c5 c1 hp.2.2.1) :=
        disjointWires_prefix6_mid (List.nodup_cons.mp hnd').2 h2L.2.1 h2R.2.1
      have hdisj3 : DisjointWires (computeAndTree L c2 c3 hp.2.2.2.1)
          (computeAndTree R c4 c5 hp.2.2.2.2) :=
        disjointWires_prefix6_trees (List.nodup_cons.mp hnd').2 h3L.2.1 h3R.2.1
      rw [hunf]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
          ⟨isElementary_append.mpr ⟨isElementary_append.mpr ⟨h1.1, h2L.1⟩, h2R.1⟩, h3L.1⟩,
          h3R.1⟩, h4_el⟩
      · intro w hw
        rw [hcs_eq]
        rcases (circuitTouches_append _ _ w).mp hw with h15 | h6'
        · rcases (circuitTouches_append _ _ w).mp h15 with h14 | h5
          · rcases (circuitTouches_append _ _ w).mp h14 with h13 | h4
            · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
              · rcases (circuitTouches_append _ _ w).mp h12 with h1' | h2'
                · have hm := h1.2.1 w h1'
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                  rcases hm with rfl | rfl | rfl <;> simp
                · have hm := h2L.2.1 w h2'
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                  rcases hm with rfl | rfl | rfl <;> simp
              · have hm := h2R.2.1 w h3
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                rcases hm with rfl | rfl | rfl <;> simp
            · have hm := h3L.2.1 w h4; simp only [List.mem_cons] at hm ⊢
              rcases hm with rfl | rfl | hL
              · simp
              · simp
              · simp [hL_sub w hL]
          · have hm := h3R.2.1 w h5; simp only [List.mem_cons] at hm ⊢
            rcases hm with rfl | rfl | hR
            · simp
            · simp
            · simp [hR_sub w hR]
        · have hm := circuitTouches_mcxSmall [a, c0, c1, c3, c5] out (nodup_final_6 hnd') w h6'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simp only [circuitSize_append]
        have := h1.2.2.1; have := h2L.2.2.1; have := h2R.2.2.1
        have := h3L.2.2.1; have := h3R.2.2.1
        omega
      · have h2_dp : circuitDepth (cleanPairStep c2 c3 c0 hp.2.1 ++
            cleanPairStep c4 c5 c1 hp.2.2.1) ≤ 92 :=
          le_trans (circuitDepth_append_of_disjointWires hdisj2)
            (max_le h2L.2.2.2.1 h2R.2.2.2.1)
        have hclogL : Nat.clog 2 (L.length + 1) + 1 ≤ Nat.clog 2 (cs.length + 1) := by
          refine nat_clog_two_add_one_le (by omega) ?_
          simp only [L, rest, List.length_take, List.length_drop]; omega
        have hclogR : Nat.clog 2 (R.length + 1) + 1 ≤ Nat.clog 2 (cs.length + 1) := by
          refine nat_clog_two_add_one_le (by omega) ?_
          simp only [R, rest, List.length_drop]; omega
        have h3_dp : circuitDepth (computeAndTree L c2 c3 hp.2.2.2.1 ++
            computeAndTree R c4 c5 hp.2.2.2.2) ≤ 2700 * Nat.clog 2 (cs.length + 1) :=
          le_trans (circuitDepth_append_of_disjointWires hdisj3)
            (max_le (le_trans h3L.2.2.2.1 (Nat.mul_le_mul_left 2700 hclogL))
              (le_trans h3R.2.2.2.1 (Nat.mul_le_mul_left 2700 hclogR)))
        have hreassoc : cleanPairStep c0 c1 a hp.1 ++
              cleanPairStep c2 c3 c0 hp.2.1 ++
              cleanPairStep c4 c5 c1 hp.2.2.1 ++
              computeAndTree L c2 c3 hp.2.2.2.1 ++
              computeAndTree R c4 c5 hp.2.2.2.2 ++
              mcxSmall [a, c0, c1, c3, c5] out (nodup_final_6 hnd') =
            cleanPairStep c0 c1 a hp.1 ++
              (cleanPairStep c2 c3 c0 hp.2.1 ++ cleanPairStep c4 c5 c1 hp.2.2.1) ++
              (computeAndTree L c2 c3 hp.2.2.2.1 ++ computeAndTree R c4 c5 hp.2.2.2.2) ++
              mcxSmall [a, c0, c1, c3, c5] out (nodup_final_6 hnd') := by
          simp [List.append_assoc]
        rw [hreassoc]
        have hd1 := circuitDepth_append_le
          (cleanPairStep c0 c1 a hp.1 ++
            (cleanPairStep c2 c3 c0 hp.2.1 ++ cleanPairStep c4 c5 c1 hp.2.2.1) ++
            (computeAndTree L c2 c3 hp.2.2.2.1 ++ computeAndTree R c4 c5 hp.2.2.2.2))
          (mcxSmall [a, c0, c1, c3, c5] out (nodup_final_6 hnd'))
        have hd2 := circuitDepth_append_le
          (cleanPairStep c0 c1 a hp.1 ++
            (cleanPairStep c2 c3 c0 hp.2.1 ++ cleanPairStep c4 c5 c1 hp.2.2.1))
          (computeAndTree L c2 c3 hp.2.2.2.1 ++ computeAndTree R c4 c5 hp.2.2.2.2)
        have hd3 := circuitDepth_append_le (cleanPairStep c0 c1 a hp.1)
          (cleanPairStep c2 c3 c0 hp.2.1 ++ cleanPairStep c4 c5 c1 hp.2.2.1)
        have := h1.2.2.2.1
        omega
      · obtain ⟨f3L, hf3L_cl, hf3L_out, hf3L_val⟩ := h3L.2.2.2.2
        obtain ⟨f3R, hf3R_cl, hf3R_out, hf3R_val⟩ := h3R.2.2.2.2
        let fP := fun x => f3R (f3L (cleanPairFn c4 c5 c1 (cleanPairFn c2 c3 c0
          (cleanPairFn c0 c1 a x))))
        let f := fun x => Function.update (fP x) out ((fP x) out ^^ [a, c0, c1, c3, c5].all (fP x))
        refine ⟨f, ?_, ?_, ?_⟩
        · exact actsClassically_append
            (actsClassically_append
              (actsClassically_append
                (actsClassically_append
                  (actsClassically_append h1.2.2.2.2 h2L.2.2.2.2)
                  h2R.2.2.2.2)
                hf3L_cl)
              hf3R_cl)
            (actsClassically_mcxSmall [a, c0, c1, c3, c5] out (nodup_final_6 hnd'))
        · intro x w hw
          rw [hcs_eq] at hw
          simp only [List.mem_cons, not_or] at hw
          obtain ⟨hwo, hwa, hwc0, hwc1, hwc2, hwc3, hwc4, hwc5, hwrest⟩ := hw
          dsimp only [f, fP]
          rw [Function.update_of_ne hwo,
            hf3R_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hwc5, hwc4,
              fun h => hwrest (hR_sub w h)⟩),
            hf3L_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hwc3, hwc2,
              fun h => hwrest (hL_sub w h)⟩),
            cleanPairFn_other _ (by simp [hwc1, hwc4, hwc5]),
            cleanPairFn_other _ (by simp [hwc0, hwc2, hwc3]),
            cleanPairFn_other _ (by simp [hwa, hwc0, hwc1])]
        · intro x hxa
          have hfP_out : fP x out = x out := by
            dsimp only [fP]
            rw [hf3R_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hoc5, hoc4,
              fun h => horest (hR_sub _ h)⟩),
              hf3L_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hoc3, hoc2,
                fun h => horest (hL_sub _ h)⟩),
              cleanPairFn_other _ (by simp [hoc1, hoc4, hoc5]),
              cleanPairFn_other _ (by simp [hoc0, hoc2, hoc3]),
              cleanPairFn_other _ (by simp [hoa, hoc0, hoc1])]
          have hall := prefix_step_eval (List.nodup_cons.mp hnd').2 hf3L_out hf3L_val
            hf3R_out hf3R_val x hxa
          dsimp only [f]
          rw [Function.update_self, hfP_out, hcs_eq]
          congr 1
    · have hunf : computeAndTree cs a out hnd = mcxSmall cs out (nodup_remove_a hnd) := by
        rw [computeAndTree]; simp only [h6, ↓reduceDIte]
      rw [hunf]
      have hsz : circuitSize (mcxSmall cs out (nodup_remove_a hnd)) ≤ 2430 :=
        mcxSmall_size_le_2430 cs out (nodup_remove_a hnd) (by omega)
      refine ⟨isElementary_mcxSmall cs out (nodup_remove_a hnd), ?_, by omega,
        le_trans (circuitDepth_le_circuitSize _) (by omega), ?_⟩
      · intro w hw
        have hm := circuitTouches_mcxSmall cs out (nodup_remove_a hnd) w hw
        simp only [List.mem_cons] at hm ⊢
        rcases hm with rfl | hcs
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hcs)
      · refine ⟨fun x => Function.update x out (x out ^^ cs.all x),
          actsClassically_mcxSmall cs out (nodup_remove_a hnd), ?_, ?_⟩
        · intro x w hw
          simp only [List.mem_cons, not_or] at hw
          exact Function.update_of_ne hw.1 _ _
        · intro x _
          simp

/-! ### Top-level prefix for `cs.length ≥
  6` (shared by 1-ancilla Toffoli and 0-ancilla `C^n(±iX)`) -/

private noncomputable def toffoliPrefix {N : ℕ}
    (c0 c1 c2 c3 c4 c5 : Fin N) (rest : List (Fin N)) (a : Fin N)
    (hnd : (a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).Nodup) : Circuit N :=
  let L := rest.take (rest.length / 2)
  let R := rest.drop (rest.length / 2)
  let hp := nodup_prefix_6 hnd
  cleanPairStep c0 c1 a hp.1 ++
    cleanPairStep c2 c3 c0 hp.2.1 ++
    cleanPairStep c4 c5 c1 hp.2.2.1 ++
    computeAndTree L c2 c3 hp.2.2.2.1 ++
    computeAndTree R c4 c5 hp.2.2.2.2

private theorem toffoliPrefix_props {N : ℕ}
    (c0 c1 c2 c3 c4 c5 : Fin N) (rest : List (Fin N)) (a : Fin N)
    (hnd : (a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).Nodup) :
    IsElementary (toffoliPrefix c0 c1 c2 c3 c4 c5 rest a hnd) ∧
    (∀ w, CircuitTouches (toffoliPrefix c0 c1 c2 c3 c4 c5 rest a hnd) w →
      w ∈ a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest) ∧
    circuitSize (toffoliPrefix c0 c1 c2 c3 c4 c5 rest a hnd) ≤
      2500 * (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).length ∧
    circuitDepth (toffoliPrefix c0 c1 c2 c3 c4 c5 rest a hnd) ≤
      2700 * Nat.clog 2 ((c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).length + 1) + 184 ∧
    ∃ f : (Fin N → Bool) → (Fin N → Bool),
      ActsClassically (toffoliPrefix c0 c1 c2 c3 c4 c5 rest a hnd) f ∧
      (∀ x w, w ∉ a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest → f x w = x w) ∧
      (∀ x, x a = false →
        [a, c0, c1, c3, c5].all (f x) = (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).all x) := by
  set L := rest.take (rest.length / 2)
  set R := rest.drop (rest.length / 2)
  have hLR_sum : L.length + R.length = rest.length := by
    simp only [L, R, List.length_take, List.length_drop]; omega
  have hL_sub : ∀ w ∈ L, w ∈ rest := fun _ hw => List.mem_of_mem_take hw
  have hR_sub : ∀ w ∈ R, w ∈ rest := fun _ hw => List.mem_of_mem_drop hw
  have hp := nodup_prefix_6 hnd
  have h1 := cleanPairStep_props c0 c1 a hp.1
  have h2L := cleanPairStep_props c2 c3 c0 hp.2.1
  have h2R := cleanPairStep_props c4 c5 c1 hp.2.2.1
  have h3L := computeAndTree_props L c2 c3 hp.2.2.2.1
  have h3R := computeAndTree_props R c4 c5 hp.2.2.2.2
  have hdisj2 : DisjointWires (cleanPairStep c2 c3 c0 hp.2.1)
      (cleanPairStep c4 c5 c1 hp.2.2.1) :=
    disjointWires_prefix6_mid hnd h2L.2.1 h2R.2.1
  have hdisj3 : DisjointWires (computeAndTree L c2 c3 hp.2.2.2.1)
      (computeAndTree R c4 c5 hp.2.2.2.2) :=
    disjointWires_prefix6_trees hnd h3L.2.1 h3R.2.1
  have hunf : toffoliPrefix c0 c1 c2 c3 c4 c5 rest a hnd =
      cleanPairStep c0 c1 a hp.1 ++
        cleanPairStep c2 c3 c0 hp.2.1 ++
        cleanPairStep c4 c5 c1 hp.2.2.1 ++
        computeAndTree L c2 c3 hp.2.2.2.1 ++
        computeAndTree R c4 c5 hp.2.2.2.2 := rfl
  rw [hunf]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
      ⟨isElementary_append.mpr ⟨h1.1, h2L.1⟩, h2R.1⟩, h3L.1⟩, h3R.1⟩
  · intro w hw
    rcases (circuitTouches_append _ _ w).mp hw with h14 | h5
    · rcases (circuitTouches_append _ _ w).mp h14 with h13 | h4
      · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
        · rcases (circuitTouches_append _ _ w).mp h12 with h1' | h2'
          · have hm := h1.2.1 w h1'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl <;> simp
          · have hm := h2L.2.1 w h2'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl <;> simp
        · have hm := h2R.2.1 w h3; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with rfl | rfl | rfl <;> simp
      · have hm := h3L.2.1 w h4; simp only [List.mem_cons] at hm ⊢
        rcases hm with rfl | rfl | hL
        · simp
        · simp
        · simp [hL_sub w hL]
    · have hm := h3R.2.1 w h5; simp only [List.mem_cons] at hm ⊢
      rcases hm with rfl | rfl | hR
      · simp
      · simp
      · simp [hR_sub w hR]
  · simp only [circuitSize_append, List.length_cons]
    have := h1.2.2.1; have := h2L.2.2.1; have := h2R.2.2.1
    have := h3L.2.2.1; have := h3R.2.2.1
    omega
  · have h2_dp : circuitDepth (cleanPairStep c2 c3 c0 hp.2.1 ++
        cleanPairStep c4 c5 c1 hp.2.2.1) ≤ 92 :=
      le_trans (circuitDepth_append_of_disjointWires hdisj2)
        (max_le h2L.2.2.2.1 h2R.2.2.2.1)
    have hclogL : Nat.clog 2 (L.length + 1) + 1 ≤
        Nat.clog 2 ((c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).length + 1) := by
      refine nat_clog_two_add_one_le (by omega) ?_
      simp only [L, List.length_cons, List.length_take]; omega
    have hclogR : Nat.clog 2 (R.length + 1) + 1 ≤
        Nat.clog 2 ((c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).length + 1) := by
      refine nat_clog_two_add_one_le (by omega) ?_
      simp only [R, List.length_cons, List.length_drop]; omega
    have h3_dp : circuitDepth (computeAndTree L c2 c3 hp.2.2.2.1 ++
        computeAndTree R c4 c5 hp.2.2.2.2) ≤
        2700 * Nat.clog 2 ((c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).length + 1) :=
      le_trans (circuitDepth_append_of_disjointWires hdisj3)
        (max_le (le_trans h3L.2.2.2.1 (Nat.mul_le_mul_left 2700 hclogL))
          (le_trans h3R.2.2.2.1 (Nat.mul_le_mul_left 2700 hclogR)))
    have hreassoc : cleanPairStep c0 c1 a hp.1 ++ cleanPairStep c2 c3 c0 hp.2.1 ++
          cleanPairStep c4 c5 c1 hp.2.2.1 ++ computeAndTree L c2 c3 hp.2.2.2.1 ++
          computeAndTree R c4 c5 hp.2.2.2.2 =
        cleanPairStep c0 c1 a hp.1 ++
          (cleanPairStep c2 c3 c0 hp.2.1 ++ cleanPairStep c4 c5 c1 hp.2.2.1) ++
          (computeAndTree L c2 c3 hp.2.2.2.1 ++ computeAndTree R c4 c5 hp.2.2.2.2) := by
      simp [List.append_assoc]
    rw [hreassoc]
    have hd1 := circuitDepth_append_le
      (cleanPairStep c0 c1 a hp.1 ++
        (cleanPairStep c2 c3 c0 hp.2.1 ++ cleanPairStep c4 c5 c1 hp.2.2.1))
      (computeAndTree L c2 c3 hp.2.2.2.1 ++ computeAndTree R c4 c5 hp.2.2.2.2)
    have hd2 := circuitDepth_append_le (cleanPairStep c0 c1 a hp.1)
      (cleanPairStep c2 c3 c0 hp.2.1 ++ cleanPairStep c4 c5 c1 hp.2.2.1)
    have := h1.2.2.2.1
    omega
  · obtain ⟨f3L, hf3L_cl, hf3L_out, hf3L_val⟩ := h3L.2.2.2.2
    obtain ⟨f3R, hf3R_cl, hf3R_out, hf3R_val⟩ := h3R.2.2.2.2
    let f := fun x => f3R (f3L (cleanPairFn c4 c5 c1 (cleanPairFn c2 c3 c0
      (cleanPairFn c0 c1 a x))))
    refine ⟨f, ?_, ?_, fun x hxa => prefix_step_eval hnd hf3L_out hf3L_val hf3R_out hf3R_val x hxa⟩
    · exact actsClassically_append
        (actsClassically_append
          (actsClassically_append
            (actsClassically_append h1.2.2.2.2 h2L.2.2.2.2)
            h2R.2.2.2.2)
          hf3L_cl)
        hf3R_cl
    · intro x w hw
      simp only [List.mem_cons, not_or] at hw
      obtain ⟨hwa, hwc0, hwc1, hwc2, hwc3, hwc4, hwc5, hwrest⟩ := hw
      dsimp only [f]
      rw [hf3R_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hwc5, hwc4,
        fun h => hwrest (hR_sub w h)⟩),
        hf3L_out _ _ (by simp only [List.mem_cons, not_or]; exact ⟨hwc3, hwc2,
          fun h => hwrest (hL_sub w h)⟩),
        cleanPairFn_other _ (by simp [hwc1, hwc4, hwc5]),
        cleanPairFn_other _ (by simp [hwc0, hwc2, hwc3]),
        cleanPairFn_other _ (by simp [hwa, hwc0, hwc1])]

/-! ### Part (a): Wire-parametric 1-ancilla `O(log n)`-depth Toffoli (`Lemma 3`, part 1) -/

/-- Wire-parametric elementary multi-controlled Toffoli gate on controls `cs`, 1 clean ancilla `a`,
and target `t`, with size `≤ 5000 * cs.length + 2430` and depth
`≤ 5400 * Nat.clog 2 (cs.length + 1) + 2798`. -/
noncomputable def toffoliOneAncillaOn {N : ℕ}
    (cs : List (Fin N)) (a t : Fin N) (hnd : (t :: a :: cs).Nodup) : Circuit N :=
  if h6 : 6 ≤ cs.length then
    let c0 := cs[0]
    let c1 := cs[1]
    let c2 := cs[2]
    let c3 := cs[3]
    let c4 := cs[4]
    let c5 := cs[5]
    let rest := cs.drop 6
    let hnd' : (t :: a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).Nodup :=
      list_eq_six_cons h6 ▸ hnd
    let P := toffoliPrefix c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd').2
    P ++ mcxSmall [a, c0, c1, c3, c5] t (nodup_final_6 hnd') ++ dagger P
  else mcxSmall cs t (nodup_remove_a hnd)

theorem toffoliOneAncillaOn_props {N : ℕ}
    (cs : List (Fin N)) (a t : Fin N) (hnd : (t :: a :: cs).Nodup) :
    IsElementary (toffoliOneAncillaOn cs a t hnd) ∧
    (∀ w, CircuitTouches (toffoliOneAncillaOn cs a t hnd) w → w ∈ t :: a :: cs) ∧
    circuitSize (toffoliOneAncillaOn cs a t hnd) ≤ 5000 * cs.length + 2430 ∧
    circuitDepth (toffoliOneAncillaOn cs a t hnd) ≤
      5400 * Nat.clog 2 (cs.length + 1) + 2798 := by
  by_cases h6 : 6 ≤ cs.length
  · match cs, h6, hnd with
    | c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest, h6, hnd =>
      have hunf : toffoliOneAncillaOn (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest) a t hnd =
          toffoliPrefix c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2 ++
            mcxSmall [a, c0, c1, c3, c5] t (nodup_final_6 hnd) ++
            dagger (toffoliPrefix c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2) := by
        rw [toffoliOneAncillaOn]; simp only [h6, ↓reduceDIte]; rfl
      rw [hunf]
      set P := toffoliPrefix c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2
      have hP0 := toffoliPrefix_props c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2
      have hm_sz : circuitSize (mcxSmall [a, c0, c1, c3, c5] t (nodup_final_6 hnd)) ≤ 2430 :=
        mcxSmall_size_le_2430 _ _ _ (by simp)
      have hm_dp : circuitDepth (mcxSmall [a, c0, c1, c3, c5] t (nodup_final_6 hnd)) ≤ 2430 :=
        le_trans (circuitDepth_le_circuitSize _) hm_sz
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact isElementary_append.mpr ⟨isElementary_append.mpr
          ⟨hP0.1, isElementary_mcxSmall _ _ _⟩, isElementary_dagger hP0.1⟩
      · intro w hw
        rcases (circuitTouches_append _ _ w).mp hw with h12 | h3
        · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
          · exact List.mem_cons_of_mem t (hP0.2.1 w h1)
          · have hm := circuitTouches_mcxSmall [a, c0, c1, c3, c5] t (nodup_final_6 hnd) w h2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · rw [circuitTouches_dagger] at h3
          exact List.mem_cons_of_mem t (hP0.2.1 w h3)
      · simp only [circuitSize_append, circuitSize_dagger]
        have hP_sz : circuitSize P ≤ 2500 * (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).length :=
          hP0.2.2.1
        omega
      · have hd1 := circuitDepth_append_le
          (P ++ mcxSmall [a, c0, c1, c3, c5] t (nodup_final_6 hnd)) (dagger P)
        have hd2 := circuitDepth_append_le P (mcxSmall [a, c0, c1, c3, c5] t (nodup_final_6 hnd))
        rw [circuitDepth_dagger] at hd1
        have hP_dp : circuitDepth P ≤
            2700 * Nat.clog 2 ((c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).length + 1) + 184 :=
          hP0.2.2.2.1
        omega
  · have hunf : toffoliOneAncillaOn cs a t hnd = mcxSmall cs t (nodup_remove_a hnd) := by
      rw [toffoliOneAncillaOn]; simp only [h6, ↓reduceDIte]
    rw [hunf]
    have hsz := mcxSmall_size_le_2430 cs t (nodup_remove_a hnd) (by omega)
    refine ⟨isElementary_mcxSmall _ _ _, ?_, by omega,
      le_trans (circuitDepth_le_circuitSize _) (by omega)⟩
    intro w hw
    have hm := circuitTouches_mcxSmall cs t (nodup_remove_a hnd) w hw
    simp only [List.mem_cons] at hm ⊢
    rcases hm with rfl | hcs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hcs)

theorem eval_toffoliOneAncillaOn {N : ℕ}
    (cs : List (Fin N)) (a t : Fin N) (hnd : (t :: a :: cs).Nodup)
    (x : Fin N → Bool) (ha : x a = false) :
    Circuit.eval (toffoliOneAncillaOn cs a t hnd) (ket x) =
      ket (Function.update x t (x t ^^ cs.all x)) := by
  by_cases h6 : 6 ≤ cs.length
  · match cs, h6, hnd with
    | c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest, h6, hnd =>
      have hunf : toffoliOneAncillaOn (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest) a t hnd =
          toffoliPrefix c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2 ++
            mcxSmall [a, c0, c1, c3, c5] t (nodup_final_6 hnd) ++
            dagger (toffoliPrefix c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2) := by
        rw [toffoliOneAncillaOn]; simp only [h6, ↓reduceDIte]; rfl
      rw [hunf, Circuit.eval_append, Circuit.eval_append]
      set P := toffoliPrefix c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2
      have hP := toffoliPrefix_props c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2
      obtain ⟨fP, hfP_cl, hfP_out, hfP_all⟩ := hP.2.2.2.2
      have ht_not : t ∉ a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest := (List.nodup_cons.mp hnd).1
      have hfP_t : fP x t = x t := hfP_out x t ht_not
      set S : Finset (Fin N) := (a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).toFinset
      have hS : ∀ w, CircuitTouches P w → w ∈ S :=
        fun w hw => List.mem_toFinset.mpr (hP.2.1 w hw)
      have hagree : ∀ w ∈ S,
          Function.update (fP x) t (fP x t ^^ [a, c0, c1, c3, c5].all (fP x)) w = fP x w := by
        intro w hw
        have hne : w ≠ t := fun heq => ht_not (heq ▸ List.mem_toFinset.mp hw)
        exact Function.update_of_ne hne _ _
      have hdag := eval_dagger_of_agree_on_set hS (actsClassically_apply hfP_cl x) hagree
      rw [actsClassically_apply hfP_cl x,
        actsClassically_apply (actsClassically_mcxSmall _ _ _), hdag]
      congr 1; funext w
      by_cases hwt : w = t
      · rw [hwt]
        have hnt : t ∉ S := by simpa [S] using ht_not
        simp only [hnt, ↓reduceIte, Function.update_self, hfP_t, hfP_all x ha]
      · by_cases hwS : w ∈ S
        · simp only [hwS, ↓reduceIte, Function.update_of_ne hwt]
        · have hnot : w ∉ a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest := by
            simpa [S] using hwS
          simp only [hwS, ↓reduceIte, Function.update_of_ne hwt, hfP_out x w hnot]
  · have hunf : toffoliOneAncillaOn cs a t hnd = mcxSmall cs t (nodup_remove_a hnd) := by
      rw [toffoliOneAncillaOn]; simp only [h6, ↓reduceDIte]
    rw [hunf]
    exact actsClassically_apply (actsClassically_mcxSmall cs t (nodup_remove_a hnd)) x

/-- **Lemma 3** (part 1, `lemma:toffoli`, `main.tex:253-255`): an `(n + 1)`-qubit Toffoli gate
(`n` controls, 1 target) can be implemented by an elementary circuit of size `≤ 5000 * n + 2430`
and depth `≤ 5400 * Nat.clog 2 (n + 1) + 2798` using 1 clean ancillary qubit. -/
theorem toffoli_oneAncilla_exists (n : ℕ) :
    ∃ C : Circuit (n + 2),
      IsElementary C ∧
      circuitSize C ≤ 5000 * n + 2430 ∧
      circuitDepth C ≤ 5400 * Nat.clog 2 (n + 1) + 2798 ∧
      ∀ (x : Fin (n + 2) → Bool), x ⟨n + 1, by omega⟩ = false →
        Circuit.eval C (ket x) =
          ket (Function.update x ⟨n, by omega⟩
            (x ⟨n, by omega⟩ ^^ (List.finRange n).all fun i => x ⟨i.val, by omega⟩)) := by
  let cs : List (Fin (n + 2)) := (List.finRange n).map fun i => ⟨i.val, by omega⟩
  let a : Fin (n + 2) := ⟨n + 1, by omega⟩
  let t : Fin (n + 2) := ⟨n, by omega⟩
  have hnd : (t :: a :: cs).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_⟩
    · simp only [cs, List.mem_cons, List.mem_map, not_or]
      refine ⟨by intro h; have := congrArg Fin.val h; simp [t, a] at this, ?_⟩
      rintro ⟨i, _, hi⟩; have := congrArg Fin.val hi; simp [t] at this; omega
    · simp only [cs, List.mem_map]
      rintro ⟨i, _, hi⟩; have := congrArg Fin.val hi; simp [a] at this; omega
    · rw [List.nodup_map_iff_inj_on (List.nodup_finRange n)]
      intro i _ j _ hij
      exact Fin.ext (by simpa using congrArg Fin.val hij)
  have hprops := toffoliOneAncillaOn_props cs a t hnd
  have hlen : cs.length = n := by simp [cs]
  refine ⟨toffoliOneAncillaOn cs a t hnd, hprops.1, by simpa [hlen] using hprops.2.2.1,
    by simpa [hlen] using hprops.2.2.2, ?_⟩
  intro x ha
  rw [eval_toffoliOneAncillaOn cs a t hnd x ha]
  simp only [t, cs, List.all_map, Function.comp_def]

/-! ### Zero-ancilla `O(log n)`-depth, `O(n)`-size `C^n(-i X)` and `C^n(+i X)` -/

/-- One-ancilla `C^n(R_x(θ))` circuit whose action on EVERY basis state `x` (even `x a = true`!)
is `gateRx θ` on wire `t` controlled by a Boolean function `g(x)` independent of `x t` that equals
`cs.all x` whenever `x a = false`. -/
private noncomputable def mcRxOneAncillaOn {N : ℕ}
    (cs : List (Fin N)) (a t : Fin N) (θ : ℝ) (hnd : (t :: a :: cs).Nodup) : Circuit N :=
  if h6 : 6 ≤ cs.length then
    let c0 := cs[0]
    let c1 := cs[1]
    let c2 := cs[2]
    let c3 := cs[3]
    let c4 := cs[4]
    let c5 := cs[5]
    let rest := cs.drop 6
    let hnd' : (t :: a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).Nodup :=
      list_eq_six_cons h6 ▸ hnd
    let P := toffoliPrefix c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd').2
    P ++ mcRx [a, c0, c1, c3, c5] t (nodup_final_6 hnd') θ ++ dagger P
  else mcRx cs t (nodup_remove_a hnd) θ

private theorem mcRx_size_le_4862 {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) (θ : ℝ) (hlen : cs.length ≤ 5) :
    circuitSize (mcRx cs t hnd θ) ≤ 4862 := by
  have h1 := circuitSize_mcRx_le cs t hnd θ
  have h2 : 3 ^ cs.length ≤ 3 ^ 5 := Nat.pow_le_pow_right (by omega) hlen
  omega

private theorem mcRxOneAncillaOn_props {N : ℕ}
    (cs : List (Fin N)) (a t : Fin N) (θ : ℝ) (hnd : (t :: a :: cs).Nodup) :
    IsElementary (mcRxOneAncillaOn cs a t θ hnd) ∧
    (∀ w, CircuitTouches (mcRxOneAncillaOn cs a t θ hnd) w → w ∈ t :: a :: cs) ∧
    circuitSize (mcRxOneAncillaOn cs a t θ hnd) ≤ 5000 * cs.length + 4862 ∧
    circuitDepth (mcRxOneAncillaOn cs a t θ hnd) ≤
      5400 * Nat.clog 2 (cs.length + 1) + 5230 ∧
    ∃ g : (Fin N → Bool) → Bool,
      (∀ x b, g (Function.update x t b) = g x) ∧
      (∀ x, x a = false → g x = cs.all x) ∧
      (∀ x, Circuit.eval (mcRxOneAncillaOn cs a t θ hnd) (ket x) =
        if g x then Circuit.eval [singleGate (gateRx θ) t] (ket x) else ket x) := by
  by_cases h6 : 6 ≤ cs.length
  · match cs, h6, hnd with
    | c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest, h6, hnd =>
      have hunf : mcRxOneAncillaOn (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest) a t θ hnd =
          toffoliPrefix c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2 ++
            mcRx [a, c0, c1, c3, c5] t (nodup_final_6 hnd) θ ++
            dagger (toffoliPrefix c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2) := by
        rw [mcRxOneAncillaOn]; simp only [h6, ↓reduceDIte]; rfl
      rw [hunf]
      set P := toffoliPrefix c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2
      have hP0 := toffoliPrefix_props c0 c1 c2 c3 c4 c5 rest a (List.nodup_cons.mp hnd).2
      have hP_sz : circuitSize P ≤ 2500 * (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).length :=
        hP0.2.2.1
      have hP_dp : circuitDepth P ≤
          2700 * Nat.clog 2 ((c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest).length + 1) + 184 :=
        hP0.2.2.2.1
      have hm_sz : circuitSize (mcRx [a, c0, c1, c3, c5] t (nodup_final_6 hnd) θ) ≤ 4862 :=
        mcRx_size_le_4862 _ _ _ _ (by simp)
      have hm_dp : circuitDepth (mcRx [a, c0, c1, c3, c5] t (nodup_final_6 hnd) θ) ≤ 4862 :=
        le_trans (circuitDepth_le_circuitSize _) hm_sz
      obtain ⟨fP, hfP_cl, hfP_out, hfP_all⟩ := hP0.2.2.2.2
      have ht_not : t ∉ a :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: rest := (List.nodup_cons.mp hnd).1
      have hP_not_t : ¬CircuitTouches P t := fun h => ht_not (hP0.2.1 t h)
      have hdisj_dag : DisjointWires (dagger P) [singleGate (gateRx θ) t] := by
        rw [disjointWires_iff]
        intro w ⟨h1, h2⟩
        rw [circuitTouches_dagger] at h1
        rw [circuitTouches_singleGate_iff] at h2
        subst h2; exact hP_not_t h1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact isElementary_append.mpr ⟨isElementary_append.mpr
          ⟨hP0.1, isElementary_mcRx _ _ _ _⟩, isElementary_dagger hP0.1⟩
      · intro w hw
        rcases (circuitTouches_append _ _ w).mp hw with h12 | h3
        · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
          · exact List.mem_cons_of_mem t (hP0.2.1 w h1)
          · have hm := circuitTouches_mcRx [a, c0, c1, c3, c5] t (nodup_final_6 hnd) θ w h2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · rw [circuitTouches_dagger] at h3
          exact List.mem_cons_of_mem t (hP0.2.1 w h3)
      · simp only [circuitSize_append, circuitSize_dagger]
        omega
      · have hd1 := circuitDepth_append_le
          (P ++ mcRx [a, c0, c1, c3, c5] t (nodup_final_6 hnd) θ) (dagger P)
        have hd2 := circuitDepth_append_le P (mcRx [a, c0, c1, c3, c5] t (nodup_final_6 hnd) θ)
        rw [circuitDepth_dagger] at hd1
        omega
      · refine ⟨fun x => [a, c0, c1, c3, c5].all (fP x), ?_, fun x hxa => hfP_all x hxa, ?_⟩
        · intro x b
          have hupd := eval_ket_update_of_not_touches hP_not_t (actsClassically_apply hfP_cl x) b
          rw [actsClassically_apply hfP_cl (Function.update x t b)] at hupd
          have hfeq : fP (Function.update x t b) = Function.update (fP x) t b := by
            by_contra hne
            have hval := congrArg (fun v : Qubits N => v.ofLp (fP (Function.update x t b))) hupd
            simp [ket_apply, hne] at hval
          dsimp only
          rw [hfeq]
          refine list_all_eq_of_mem [a, c0, c1, c3, c5] fun w hw => ?_
          have hwt : w ≠ t := fun heq => by
            subst heq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ht_not
            rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp at ht_not
          exact Function.update_of_ne hwt _ _
        · intro x
          rw [Circuit.eval_append, Circuit.eval_append, actsClassically_apply hfP_cl x,
            eval_mcRx_ket _ _ _ _]
          split_ifs with hg
          · rw [eval_comm_of_disjointWires hdisj_dag, ← actsClassically_apply hfP_cl x,
              eval_dagger_eval]
          · rw [← actsClassically_apply hfP_cl x, eval_dagger_eval]
  · have hunf : mcRxOneAncillaOn cs a t θ hnd = mcRx cs t (nodup_remove_a hnd) θ := by
      rw [mcRxOneAncillaOn]; simp only [h6, ↓reduceDIte]
    rw [hunf]
    have hsz := mcRx_size_le_4862 cs t (nodup_remove_a hnd) θ (by omega)
    have ht_not : t ∉ cs := (List.nodup_cons.mp (nodup_remove_a hnd)).1
    refine ⟨isElementary_mcRx _ _ _ _, ?_, by omega,
      le_trans (circuitDepth_le_circuitSize _) (by omega),
      fun x => cs.all x, ?_, fun _ _ => rfl, fun x => eval_mcRx_ket cs t (nodup_remove_a hnd) θ x⟩
    · intro w hw
      have hm := circuitTouches_mcRx cs t (nodup_remove_a hnd) θ w hw
      simp only [List.mem_cons] at hm ⊢
      rcases hm with rfl | hcs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hcs)
    · intro x b
      refine list_all_eq_of_mem cs fun w hw => Function.update_of_ne (fun heq => by
        subst heq; exact ht_not hw) _ _

private theorem eval_czCircuit_on_singleGate {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (G : Gate 1) (x : Fin N → Bool) :
    Circuit.eval (czCircuit c t hct) (Circuit.eval [singleGate G t] (ket x)) =
      if x c then Circuit.eval [singleGate (Gate.pauliZ * G) t] (ket x)
      else Circuit.eval [singleGate G t] (ket x) := by
  have hZ : ∀ b : Bool, Circuit.eval [singleGate Gate.pauliZ t]
      (ket (Function.update x t b)) =
        (if b then (-1 : ℂ) else 1) • ket (Function.update x t b) := by
    intro b
    rw [eval_singleGate_ket]
    cases b <;> simp [Gate.pauliZ_apply, Function.update_idem]
  cases hxc : x c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_singleGate_ket, map_add, map_smul, map_smul,
      actsDiagonally_apply (actsDiagonally_czCircuit c t hct),
      actsDiagonally_apply (actsDiagonally_czCircuit c t hct),
      Function.update_of_ne hct, Function.update_of_ne hct, hxc]
    simp
  · simp only [↓reduceIte]
    have hmul : Circuit.eval [singleGate (Gate.pauliZ * G) t] (ket x) =
        Circuit.eval [singleGate Gate.pauliZ t] (Circuit.eval [singleGate G t] (ket x)) := by
      simpa [Circuit.eval_append] using (eval_singleGate_two G Gate.pauliZ t (ket x)).symm
    rw [hmul, eval_singleGate_ket, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      actsDiagonally_apply (actsDiagonally_czCircuit c t hct),
      actsDiagonally_apply (actsDiagonally_czCircuit c t hct),
      Function.update_of_ne hct, Function.update_of_ne hct, hxc, hZ false, hZ true]
    simp

/-- Zero-ancilla elementary `C^n(-i X)` gate on controls `cs` and target `t`, with size
`≤ 10000 * cs.length + 9732` and depth `≤ 10800 * Nat.clog 2 (cs.length + 1) + 10468`. -/
noncomputable def mcNegIXOn {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) : Circuit N :=
  match cs, hnd with
  | [], _ => [singleGate (gateRx Real.pi) t]
  | a :: cs', hnd =>
    have hat : a ≠ t := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    let U := mcRxOneAncillaOn cs' a t (Real.pi / 2) hnd
    [notGate a] ++ U ++ czCircuit a t hat ++ U ++ czCircuit a t hat ++ [notGate a]

theorem mcNegIXOn_props {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) :
    IsElementary (mcNegIXOn cs t hnd) ∧
    (∀ w, CircuitTouches (mcNegIXOn cs t hnd) w → w ∈ t :: cs) ∧
    circuitSize (mcNegIXOn cs t hnd) ≤ 10000 * cs.length + 9732 ∧
    circuitDepth (mcNegIXOn cs t hnd) ≤ 10800 * Nat.clog 2 (cs.length + 1) + 10468 := by
  match cs, hnd with
  | [], _ =>
    refine ⟨isElementary_singleGate _ _, ?_, by simp [mcNegIXOn],
      le_trans (circuitDepth_le_circuitSize _) (by simp [mcNegIXOn])⟩
    intro w hw
    rw [mcNegIXOn, circuitTouches_singleGate_iff] at hw
    simp [hw]
  | a :: cs', hnd =>
    simp only [mcNegIXOn]
    have hat : a ≠ t := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    have hU := mcRxOneAncillaOn_props cs' a t (Real.pi / 2) hnd
    have hcz_sz : circuitSize (czCircuit a t hat) = 3 := circuitSize_czCircuit a t hat
    have hcz_dp : circuitDepth (czCircuit a t hat) ≤ 3 :=
      le_trans (circuitDepth_le_circuitSize _) (by omega)
    have hclog : Nat.clog 2 (cs'.length + 1) ≤ Nat.clog 2 ((a :: cs').length + 1) :=
      Nat.clog_mono_right 2 (by simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
        ⟨isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_notGate a, hU.1⟩,
          isElementary_czCircuit a t hat⟩, hU.1⟩, isElementary_czCircuit a t hat⟩,
        isElementary_notGate a⟩
    · intro w hw
      rcases (circuitTouches_append _ _ w).mp hw with h15 | h6
      · rcases (circuitTouches_append _ _ w).mp h15 with h14 | h5
        · rcases (circuitTouches_append _ _ w).mp h14 with h13 | h4
          · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
            · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
              · rw [circuitTouches_notGate_iff] at h1; simp [h1]
              · exact hU.2.1 w h2
            · rcases circuitTouches_czCircuit a t hat w h3 with rfl | rfl <;> simp
          · exact hU.2.1 w h4
        · rcases circuitTouches_czCircuit a t hat w h5 with rfl | rfl <;> simp
      · rw [circuitTouches_notGate_iff] at h6; simp [h6]
    · simp only [circuitSize_append, circuitSize_cons, circuitSize_nil, hcz_sz, List.length_cons]
      have := hU.2.2.1
      omega
    · have hd1 := circuitDepth_append_le
        ([notGate a] ++ mcRxOneAncillaOn cs' a t (Real.pi / 2) hnd ++ czCircuit a t hat ++
          mcRxOneAncillaOn cs' a t (Real.pi / 2) hnd ++ czCircuit a t hat) [notGate a]
      have hd2 := circuitDepth_append_le
        ([notGate a] ++ mcRxOneAncillaOn cs' a t (Real.pi / 2) hnd ++ czCircuit a t hat ++
          mcRxOneAncillaOn cs' a t (Real.pi / 2) hnd) (czCircuit a t hat)
      have hd3 := circuitDepth_append_le
        ([notGate a] ++ mcRxOneAncillaOn cs' a t (Real.pi / 2) hnd ++ czCircuit a t hat)
        (mcRxOneAncillaOn cs' a t (Real.pi / 2) hnd)
      have hd4 := circuitDepth_append_le
        ([notGate a] ++ mcRxOneAncillaOn cs' a t (Real.pi / 2) hnd) (czCircuit a t hat)
      have hd5 := circuitDepth_append_le [notGate a] (mcRxOneAncillaOn cs' a t (Real.pi / 2) hnd)
      have hn1 := circuitDepth_singleton_le (notGate a)
      have := hU.2.2.2.1
      omega

theorem eval_mcNegIXOn {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (x : Fin N → Bool) :
    Circuit.eval (mcNegIXOn cs t hnd) (ket x) =
      if cs.all x then (-Complex.I) • ket (Function.update x t (!x t)) else ket x := by
  match cs, hnd with
  | [], _ =>
    simp only [mcNegIXOn, List.all_nil, ↓reduceIte]
    exact eval_singleGate_gateRx_pi t x
  | a :: cs', hnd =>
    simp only [mcNegIXOn, Circuit.eval_append]
    have hat : a ≠ t := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    have hU := mcRxOneAncillaOn_props cs' a t (Real.pi / 2) hnd
    obtain ⟨g, hg_t, hg_false, hg_eval⟩ := hU.2.2.2.2
    set U := mcRxOneAncillaOn cs' a t (Real.pi / 2) hnd
    have hU_on_G : ∀ (G : Gate 1) (y : Fin N → Bool),
        Circuit.eval U (Circuit.eval [singleGate G t] (ket y)) =
          if g y then Circuit.eval [singleGate (gateRx (Real.pi / 2) * G) t] (ket y)
          else Circuit.eval [singleGate G t] (ket y) := by
      intro G y
      cases hgy : g y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval_singleGate_ket, map_add, map_smul, map_smul, hg_eval, hg_eval, hg_t, hg_t]
        simp only [hgy, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        have hmul : Circuit.eval [singleGate (gateRx (Real.pi / 2) * G) t] (ket y) =
            Circuit.eval [singleGate (gateRx (Real.pi / 2)) t]
              (Circuit.eval [singleGate G t] (ket y)) := by
          simpa [Circuit.eval_append] using
            (eval_singleGate_two G (gateRx (Real.pi / 2)) t (ket y)).symm
        rw [hmul, eval_singleGate_ket, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          hg_eval, hg_eval, hg_t, hg_t]
        simp only [hgy, ↓reduceIte]
    have hnot_on_G : ∀ (G : Gate 1) (y : Fin N → Bool),
        Circuit.eval [notGate a] (Circuit.eval [singleGate G t] (ket y)) =
          Circuit.eval [singleGate G t] (ket (Function.update y a (!y a))) := by
      intro G y
      have hdisj : DisjointWires [notGate a] [singleGate G t] := by
        rw [disjointWires_iff]
        intro w ⟨h1, h2⟩
        rw [circuitTouches_notGate_iff] at h1
        rw [circuitTouches_singleGate_iff] at h2
        exact hat (h1.symm.trans h2)
      rw [eval_comm_of_disjointWires hdisj, actsClassically_apply (actsClassically_notGate a)]
    set x' := Function.update x a (!x a)
    have hx'_flip : Function.update x' a (!x' a) = x := by
      funext w
      by_cases hwa : w = a
      · subst hwa; simp [x']
      · simp [x', Function.update_of_ne hwa]
    rw [actsClassically_apply (actsClassically_notGate a) x]
    change Circuit.eval [notGate a] (Circuit.eval (czCircuit a t hat)
      (Circuit.eval U (Circuit.eval (czCircuit a t hat) (Circuit.eval U (ket x'))))) = _
    cases hxa : x a
    · have hx'a : x' a = true := by simp [x', hxa]
      simp only [List.all_cons, hxa, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hg_eval x']
      cases hgx : g x'
      · simp only [Bool.false_eq_true, ↓reduceIte,
          actsDiagonally_apply (actsDiagonally_czCircuit a t hat), hx'a, Bool.true_and]
        rw [map_smul, hg_eval x']
        simp only [hgx, Bool.false_eq_true, ↓reduceIte, map_smul,
          actsDiagonally_apply (actsDiagonally_czCircuit a t hat), hx'a, Bool.true_and,
          actsClassically_apply (actsClassically_notGate a), smul_smul]
        rw [← hx'a, hx'_flip]
        cases x' t <;> simp [hx'a]
      · simp only [↓reduceIte]
        rw [eval_czCircuit_on_singleGate a t hat _ x']
        simp only [hx'a, ↓reduceIte]
        rw [hU_on_G _ x']
        simp only [hgx, ↓reduceIte]
        rw [eval_czCircuit_on_singleGate a t hat _ x']
        simp only [hx'a, ↓reduceIte]
        rw [hnot_on_G _ x', hx'_flip]
        have hprod : Gate.pauliZ * (gateRx (Real.pi / 2) *
            (Gate.pauliZ * gateRx (Real.pi / 2))) = 1 := by
          have h1 : Gate.pauliZ * gateRx (Real.pi / 2) * Gate.pauliZ = gateRx (-(Real.pi / 2)) :=
            pauliZ_mul_gateRx_mul_pauliZ (Real.pi / 2)
          calc Gate.pauliZ * (gateRx (Real.pi / 2) * (Gate.pauliZ * gateRx (Real.pi / 2)))
              = (Gate.pauliZ * gateRx (Real.pi / 2) * Gate.pauliZ) * gateRx (Real.pi / 2) := by
                  simp [mul_assoc]
            _ = gateRx (-(Real.pi / 2)) * gateRx (Real.pi / 2) := by rw [h1]
            _ = gateRx (-(Real.pi / 2) + Real.pi / 2) := gateRx_add _ _
            _ = gateRx 0 := by ring_nf
            _ = 1 := gateRx_zero
        rw [hprod, eval_singleGate_one]
    · have hx'a : x' a = false := by simp [x', hxa]
      have hcs'_eq : cs'.all x' = cs'.all x := by
        refine list_all_eq_of_mem cs' fun w hw => ?_
        have hwa : w ≠ a := fun heq => by
          have ha_not : a ∉ cs' := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
          rw [heq] at hw
          exact ha_not hw
        exact Function.update_of_ne hwa _ _
      have hgx : g x' = cs'.all x := by rw [hg_false x' hx'a, hcs'_eq]
      simp only [List.all_cons, hxa, Bool.true_and]
      rw [hg_eval x', hgx]
      cases hcs' : cs'.all x
      · simp only [Bool.false_eq_true, ↓reduceIte,
          actsDiagonally_apply (actsDiagonally_czCircuit a t hat), hx'a, Bool.false_and, one_smul]
        rw [hg_eval x', hgx]
        simp only [hcs', Bool.false_eq_true, ↓reduceIte,
          actsDiagonally_apply (actsDiagonally_czCircuit a t hat), hx'a,
          Bool.false_and, one_smul, actsClassically_apply (actsClassically_notGate a)]
        rw [← hx'a, hx'_flip]
      · simp only [↓reduceIte]
        rw [eval_czCircuit_on_singleGate a t hat _ x']
        simp only [hx'a, Bool.false_eq_true, ↓reduceIte]
        rw [hU_on_G _ x', hgx]
        simp only [hcs', ↓reduceIte]
        rw [eval_czCircuit_on_singleGate a t hat _ x']
        simp only [hx'a, Bool.false_eq_true, ↓reduceIte]
        rw [hnot_on_G _ x', hx'_flip]
        have hprod : gateRx (Real.pi / 2) * gateRx (Real.pi / 2) = gateRx Real.pi := by
          rw [gateRx_add]; congr 1; ring
        rw [hprod, eval_singleGate_gateRx_pi]

/-- Zero-ancilla elementary `C^n(+i X)` gate, defined as the dagger of `mcNegIXOn`. -/
noncomputable def mcPosIXOn {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) : Circuit N :=
  dagger (mcNegIXOn cs t hnd)

theorem mcPosIXOn_props {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) :
    IsElementary (mcPosIXOn cs t hnd) ∧
    (∀ w, CircuitTouches (mcPosIXOn cs t hnd) w → w ∈ t :: cs) ∧
    circuitSize (mcPosIXOn cs t hnd) ≤ 10000 * cs.length + 9732 ∧
    circuitDepth (mcPosIXOn cs t hnd) ≤ 10800 * Nat.clog 2 (cs.length + 1) + 10468 := by
  have h := mcNegIXOn_props cs t hnd
  refine ⟨isElementary_dagger h.1, ?_, by rw [mcPosIXOn, circuitSize_dagger]; exact h.2.2.1,
    by rw [mcPosIXOn, circuitDepth_dagger]; exact h.2.2.2⟩
  intro w hw; rw [mcPosIXOn, circuitTouches_dagger] at hw; exact h.2.1 w hw

theorem eval_mcPosIXOn {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (x : Fin N → Bool) :
    Circuit.eval (mcPosIXOn cs t hnd) (ket x) =
      if cs.all x then Complex.I • ket (Function.update x t (!x t)) else ket x := by
  rw [mcPosIXOn]
  have ht_not : t ∉ cs := (List.nodup_cons.mp hnd).1
  cases hcs : cs.all x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hfwd := eval_mcNegIXOn cs t hnd x
    simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hfwd
    calc Circuit.eval (dagger (mcNegIXOn cs t hnd)) (ket x)
        = Circuit.eval (dagger (mcNegIXOn cs t hnd))
            (Circuit.eval (mcNegIXOn cs t hnd) (ket x)) := by rw [hfwd]
      _ = ket x := eval_dagger_eval _ _
  · simp only [↓reduceIte]
    set y := Function.update x t (!x t)
    have hcs_y : cs.all y = true := by
      rw [← hcs]
      refine list_all_eq_of_mem cs fun w hw => Function.update_of_ne (fun heq => by
        subst heq; exact ht_not hw) _ _
    have hy_flip : Function.update y t (!y t) = x := by
      funext w
      by_cases hwt : w = t
      · subst hwt; simp [y]
      · simp [y, Function.update_of_ne hwt]
    have hfwd := eval_mcNegIXOn cs t hnd y
    simp only [hcs_y, ↓reduceIte, hy_flip] at hfwd
    have hinv : Circuit.eval (dagger (mcNegIXOn cs t hnd))
        (Circuit.eval (mcNegIXOn cs t hnd) (ket y)) = ket y := eval_dagger_eval _ _
    rw [hfwd, map_smul] at hinv
    have hscale := congrArg (Complex.I • ·) hinv
    rw [smul_smul] at hscale
    have hI : Complex.I * (-Complex.I) = 1 := by simp
    rw [hI, one_smul] at hscale
    exact hscale

end Papers.arxiv_2506_16964
