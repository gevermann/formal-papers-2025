module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liz Blum, Lily Brustkern, Rosetta Hawkins,
   Neil R. Nicholson, Ranjan Rohatgi, "Sign games on graphs", arXiv:2511.05451,
   https://arxiv.org/abs/2511.05451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2511_05451.Game
public import Papers.arxiv_2511_05451.Strategy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2.5: Sign Game Classification on Cycle Graphs

Formalizes Section 2.5 (Cycles) of `arXiv:2511.05451`: cut-path SG-equivalence, the period-4
fixed-endpoint path theorem, and the mod-4 cycle classification.

## Main declarations

- `Papers.arxiv_2511_05451.totalScore_cycleGraph`: cycle graph score formula.
- `Papers.arxiv_2511_05451.cycleGraphRotate`, `cycleGraphRotate_apply`,
  `cycleGraph_cut_sgEquiv`, `cycleGraph_move_sgEquiv`: cycle symmetry and `\label{cycleSG}`.
- `Papers.arxiv_2511_05451.fixedEndsPos`, `segBase`, `segHot`, `fixedEndsTarget`,
  `fixedEndsPath_P_lower`, `fixedEndsPath_N_upper`, `fixedEndsPath_outcome`: fixed-end paths.
- `Papers.arxiv_2511_05451.cycleGraph_outcome_mod0`, `_mod1`, `_mod2`, `_mod3`,
  `cycleGraph_outcome`: mod-4 outcome classification on `C_n` (`n ≥ 3`).

## Source correspondence

- `Sign_games_on_graphs_Nicholson_et_al.tex` L411-508: Section 2.5, `\label{cycleSG}` (L415, L463).
- `Sign_games_on_graphs_Nicholson_et_al.tex` L566-624: Theorem `\label{cycletheorem}` (L566-568).

## Formalization Notes

None. `\label{cycletheorem}` holds uniformly for all `n ≥ 3`.
-/

public section

namespace Papers.arxiv_2511_05451

/-! ### 1. Score Formulas and Cycle-to-Path Cut Equivalence -/

section CycleCut

private lemma fin_add_sub_cancel {n : ℕ} (a b : Fin n) : a + b - b = a := Fin.ext <| by
  have ha := a.isLt; have hb := b.isLt; rw [Fin.val_sub, Fin.val_add, Nat.add_mod_mod,
    show n - b.1 + (a.1 + b.1) = a.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
private lemma fin_sub_add_cancel {n : ℕ} (a b : Fin n) : a - b + b = a := Fin.ext <| by
  have ha := a.isLt; have hb := b.isLt; rw [Fin.val_add, Fin.val_sub, Nat.mod_add_mod,
    show n - b.1 + a.1 + b.1 = a.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
private lemma fin_add_sub_add_right {n : ℕ} (a b v : Fin n) : (a + v) - (b + v) = a - b := by
  apply Fin.ext; have ha := a.isLt; have hb := b.isLt; have hv := v.isLt
  rw [Fin.val_sub, Fin.val_sub, Fin.val_add, Fin.val_add, Nat.add_mod_mod]
  by_cases hbv : b.1 + v.1 < n
  · rw [Nat.mod_eq_of_lt hbv, show n - (b.1 + v.1) + (a.1 + v.1) = n - b.1 + a.1 by omega]
  · have hmod : (b.1 + v.1) % n = b.1 + v.1 - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show n - (b.1 + v.1 - n) + (a.1 + v.1) = n - b.1 + a.1 + n by omega,
      Nat.add_mod_right]
private lemma fin_zero_add {n : ℕ} (h0 : 0 < n) (v : Fin n) : (⟨0, h0⟩ : Fin n) + v = v :=
  Fin.ext (by change (0 + v.1) % n = v.1; simp [Nat.mod_eq_of_lt v.isLt])
private lemma fin_sub_self {n : ℕ} (h0 : 0 < n) (v : Fin n) : v - v = ⟨0, h0⟩ := Fin.ext <| by
  rw [Fin.val_sub]; change (n - v.1 + v.1) % n = 0
  rw [Nat.sub_add_cancel (Nat.le_of_lt v.isLt), Nat.mod_self]

private theorem totalScore_cycleGraph_succ3 (m : ℕ) (val : Fin (m + 3) → Sign) :
    totalScore (SimpleGraph.cycleGraph (m + 3)) val =
      ∑ i : Fin (m + 3), (val i).toInt * (val (i + 1)).toInt := by
  have h2 : 2 * totalScore (SimpleGraph.cycleGraph (m + 3)) val =
      2 * ∑ i : Fin (m + 3), (val i).toInt * (val (i + 1)).toInt := by
    rw [two_mul_totalScore]
    have hsplit : ∀ u : Fin (m + 3), (∑ v : Fin (m + 3),
        if (SimpleGraph.cycleGraph (m + 3)).Adj u v then (val u).toInt * (val v).toInt else 0) =
        (val u).toInt * (val (u - 1)).toInt + (val u).toInt * (val (u + 1)).toInt := fun u ↦ by
      have hne : u - 1 ≠ u + 1 := fun h ↦ by
        have hc : ({u - 1, u + 1} : Finset (Fin (m + 3))).card = 2 := by
          rw [← SimpleGraph.cycleGraph_degree_two_le, SimpleGraph.cycleGraph_degree_three_le]
        rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
      have hadj : ∀ v, (SimpleGraph.cycleGraph (m + 3)).Adj u v ↔ v = u - 1 ∨ v = u + 1 :=
        fun v ↦ by rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet]; simp
      have heq : ∀ v, (if (SimpleGraph.cycleGraph (m + 3)).Adj u v then
          (val u).toInt * (val v).toInt else 0) = (if v = u - 1 then
          (val u).toInt * (val v).toInt else 0) + (if v = u + 1 then
          (val u).toInt * (val v).toInt else 0) := fun v ↦ by
        by_cases h1 : v = u - 1
        · subst h1; simp [(hadj _).mpr (.inl rfl), hne]
        · by_cases h2 : v = u + 1
          · subst h2; simp [(hadj _).mpr (.inr rfl), hne.symm]
          · simp [hadj v, h1, h2]
      simp_rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hsplit, Finset.sum_add_distrib]
    let rot : Fin (m + 3) ≃ Fin (m + 3) :=
      ⟨(· + 1), (· - 1), fun x ↦ fin_add_sub_cancel x 1, fun x ↦ fin_sub_add_cancel x 1⟩
    have hshift : (∑ u : Fin (m + 3), (val u).toInt * (val (u - 1)).toInt) =
        ∑ u : Fin (m + 3), (val u).toInt * (val (u + 1)).toInt := by
      rw [← Equiv.sum_comp rot]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      change (val (u + 1)).toInt * (val (u + 1 - 1)).toInt = _
      rw [fin_add_sub_cancel u 1, mul_comm]
    rw [hshift]; ring
  linarith

/-- Total Sign Game score on `SimpleGraph.cycleGraph n` (`n ≥ 3`). -/
theorem totalScore_cycleGraph {n : ℕ} (hn : 3 ≤ n) (val : Fin n → Sign) :
    totalScore (SimpleGraph.cycleGraph n) val =
      ∑ i : Fin n, (val i).toInt * (val (i + ⟨1, by omega⟩)).toInt := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : (⟨1, by omega⟩ : Fin (m + 3)) = 1 := Fin.ext rfl
  simp_rw [h1]; exact totalScore_cycleGraph_succ3 m val

private lemma totalScore_pathGraph_succ (m : ℕ) (val : Fin (m + 1) → Sign) :
    totalScore (SimpleGraph.pathGraph (m + 1)) val =
      ∑ i : Fin m, (val i.castSucc).toInt * (val i.succ).toInt := by
  have h2 : 2 * totalScore (SimpleGraph.pathGraph (m + 1)) val =
      2 * ∑ i : Fin m, (val i.castSucc).toInt * (val i.succ).toInt := by
    rw [two_mul_totalScore]
    have heq : ∀ u v : Fin (m + 1), (if (SimpleGraph.pathGraph (m + 1)).Adj u v then
        (val u).toInt * (val v).toInt else 0) = (if u.1 + 1 = v.1 then
        (val u).toInt * (val v).toInt else 0) + (if v.1 + 1 = u.1 then
        (val u).toInt * (val v).toInt else 0) := fun u v ↦ by
      by_cases hadj : (SimpleGraph.pathGraph (m + 1)).Adj u v
      · rcases SimpleGraph.pathGraph_adj.mp hadj with h1 | h2
        · simp [hadj, h1, show ¬ (v.1 + 1 = u.1) by omega]
        · simp [hadj, h2, show ¬ (u.1 + 1 = v.1) by omega]
      · have h := mt SimpleGraph.pathGraph_adj.mpr hadj; push Not at h; simp [hadj, h.1, h.2]
    simp_rw [heq, Finset.sum_add_distrib]
    have hswap : (∑ u : Fin (m + 1), ∑ v : Fin (m + 1), if v.1 + 1 = u.1 then
        (val u).toInt * (val v).toInt else 0) = ∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
        if u.1 + 1 = v.1 then (val u).toInt * (val v).toInt else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
    rw [hswap, ← two_mul]; congr 1; rw [Fin.sum_univ_castSucc]
    have hlast : (∑ v : Fin (m + 1), if (Fin.last m).1 + 1 = v.1 then
        (val (Fin.last m)).toInt * (val v).toInt else 0) = 0 := Finset.sum_eq_zero fun v _ ↦
      ite_eq_right_iff.mpr fun hv ↦ by have := v.isLt; simp only [Fin.val_last] at hv; omega
    rw [hlast, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i.succ (fun v _ hv ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (Fin.ext (by simpa using h.symm)) hv) (fun hi ↦ absurd (Finset.mem_univ _) hi)]
    simp
  linarith

/-- Rotation isomorphism `i ↦ i + v` on `SimpleGraph.cycleGraph n`. -/
def cycleGraphRotate (n : ℕ) (v : Fin n) : SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n
    where
  toFun := (· + v); invFun := (· - v)
  left_inv x := fin_add_sub_cancel x v; right_inv x := fin_sub_add_cancel x v
  map_rel_iff' {a b} := by
    match n with
    | 0 => exact a.elim0 | 1 => simp [SimpleGraph.cycleGraph_one_eq_bot]
    | m + 2 =>
      change (SimpleGraph.cycleGraph (m + 2)).Adj (a + v) (b + v) ↔ _
      simp only [SimpleGraph.cycleGraph_adj, fin_add_sub_add_right]

@[simp] theorem cycleGraphRotate_apply (n : ℕ) (v i : Fin n) :
    cycleGraphRotate n v i = i + v := by rw [cycleGraphRotate]; rfl

/-- Any single-vertex opening move `(v, s)` on `C_n` (`n ≥ 3`) is SG-equivalent to `P_{n+1}` with
endpoints fixed to `s`. -/
theorem cycleGraph_move_sgEquiv {n : ℕ} (hn : 3 ≤ n) (v : Fin n) (s : Sign) :
    SGEquivalent (SimpleGraph.cycleGraph n) (updatePos (emptyPos (Fin n)) v s)
      (SimpleGraph.pathGraph (n + 1))
      (updatePos (updatePos (emptyPos (Fin (n + 1))) 0 s) ⟨n, Nat.lt_succ_self n⟩ s) := by
  let pos₁ := updatePos (emptyPos (Fin n)) v s
  let pos₂ := updatePos (updatePos (emptyPos (Fin (n + 1))) 0 s) ⟨n, Nat.lt_succ_self n⟩ s
  have hsub0 : ∀ x : Fin n, x - v = ⟨0, by omega⟩ ↔ x = v := fun x ↦
    ⟨fun h ↦ by rw [← fin_sub_add_cancel x v, h, fin_zero_add], fun h ↦ h ▸ fin_sub_self _ x⟩
  have haddv : ∀ y : Fin n, y + v = v ↔ y = ⟨0, by omega⟩ := fun y ↦
    ⟨fun h ↦ by rw [← fin_add_sub_cancel y v, h, fin_sub_self], fun h ↦ h ▸ fin_zero_add _ v⟩
  have hpos₁ : ∀ x : Fin n, pos₁ x = none ↔ x ≠ v := fun x ↦ by
    by_cases hx : x = v <;> simp [pos₁, hx]
  have hpos₂ : ∀ w : Fin (n + 1), pos₂ w = none ↔ w.1 ≠ 0 ∧ w.1 < n := fun w ↦ by
    by_cases hwn : w = ⟨n, Nat.lt_succ_self n⟩
    · subst hwn; simp [pos₂]
    · by_cases hw0 : w = 0
      · subst hw0; simp [pos₂, hwn]
      · have h2 : w.1 < n := by have := w.isLt; have : w.1 ≠ n := fun h ↦ hwn (Fin.ext h); omega
        simp [pos₂, hwn, hw0, show w.1 ≠ 0 from fun h ↦ hw0 (Fin.ext h), h2]
  let e : {x : Fin n // pos₁ x = none} ≃ {w : Fin (n + 1) // pos₂ w = none} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨(x - v).1, by omega⟩, (hpos₂ _).mpr
        ⟨fun h0 ↦ ((hpos₁ x).mp hx) ((hsub0 x).mp (Fin.ext h0)), (x - v).isLt⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨⟨w.1, ((hpos₂ w).mp hw).2⟩ + v, (hpos₁ _).mpr fun h ↦
        ((hpos₂ w).mp hw).1 (congrArg Fin.val ((haddv _).mp h))⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by
        change (⟨(x - v).1, (x - v).isLt⟩ : Fin n) + v = x
        rw [show (⟨(x - v).1, (x - v).isLt⟩ : Fin n) = x - v from Fin.ext rfl, fin_sub_add_cancel])
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (Fin.ext (by
        change ((⟨w.1, ((hpos₂ w).mp hw).2⟩ : Fin n) + v - v).1 = w.1; rw [fin_add_sub_cancel])) }
  refine sgEquivalent_of_completionEquiv e fun val₁ val₂ h1 h2 hAgree ↦ ?_
  have hv₁ : val₁ v = s := h1 v s (updatePos_self _ _ _)
  have hv₂0 : val₂ 0 = s := h2 0 s (by
    rw [updatePos_of_ne _ (fun h ↦ by have := congrArg Fin.val h; simp at this; omega),
      updatePos_self])
  have hv₂n : val₂ ⟨n, Nat.lt_succ_self n⟩ = s := h2 _ s (updatePos_self _ _ _)
  have hmid : ∀ y : Fin n, val₁ (y + v) = val₂ y.castSucc := fun y ↦ by
    by_cases hy : y = ⟨0, by omega⟩
    · subst hy; rw [fin_zero_add _ v, hv₁, show (⟨0, by omega⟩ : Fin n).castSucc = 0 from rfl,
        hv₂0]
    · have hyn : pos₁ (y + v) = none := (hpos₁ _).mpr ((haddv y).not.mpr hy)
      have hEq := hAgree ⟨y + v, hyn⟩
      rwa [show (e ⟨y + v, hyn⟩).1 = y.castSucc from
        Fin.ext (by change (y + v - v).1 = y.1; rw [fin_add_sub_cancel])] at hEq
  have hsucc : ∀ y : Fin n, val₁ (y + ⟨1, by omega⟩ + v) = val₂ y.succ := fun y ↦ by
    by_cases hyl : y.1 + 1 < n
    · rw [hmid (y + ⟨1, by omega⟩), show (y + ⟨1, by omega⟩).castSucc = y.succ from
        Fin.ext (Nat.mod_eq_of_lt hyl)]
    · have hy1 : y.1 + 1 = n := by omega
      rw [show y + ⟨1, by omega⟩ = ⟨0, by omega⟩ from
          Fin.ext (by change (y.1 + 1) % n = 0; rw [hy1, Nat.mod_self]),
        fin_zero_add _ v, hv₁, show y.succ = ⟨n, Nat.lt_succ_self n⟩ from Fin.ext hy1, hv₂n]
  rw [totalScore_iso (cycleGraphRotate n v) val₁, totalScore_cycleGraph hn,
    totalScore_pathGraph_succ n]
  exact Finset.sum_congr rfl fun y _ ↦ by
    simp only [Function.comp_apply, cycleGraphRotate_apply, hmid y, hsucc y]

/-- Figure `\label{cycleSG}` (`L415`, `L463`): `C_n` (`n ≥ 3`) with vertex `0` assigned sign `s`
is SG-equivalent to `P_{n+1}` with endpoints `0` and `n` both assigned `s`. -/
theorem cycleGraph_cut_sgEquiv {n : ℕ} (hn : 3 ≤ n) (s : Sign) :
    SGEquivalent (SimpleGraph.cycleGraph n) (updatePos (emptyPos (Fin n)) ⟨0, by omega⟩ s)
      (SimpleGraph.pathGraph (n + 1))
      (updatePos (updatePos (emptyPos (Fin (n + 1))) 0 s) ⟨n, Nat.lt_succ_self n⟩ s) :=
  cycleGraph_move_sgEquiv hn ⟨0, by omega⟩ s

end CycleCut

/-! ### 2. Period-4 Fixed-Endpoint Path Theorem -/

section FixedEndsPath

/-- Path `P_k` with endpoint `0` fixed to `a` and endpoint `k - 1` fixed to `b`. -/
noncomputable def fixedEndsPos (k : ℕ) (hk : 1 ≤ k) (a b : Sign) : Fin k → Option Sign :=
  updatePos (updatePos (emptyPos (Fin k)) ⟨0, hk⟩ a) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ b
theorem fixedEndsPos_def (k : ℕ) (hk : 1 ≤ k) (a b : Sign) : fixedEndsPos k hk a b =
    updatePos (updatePos (emptyPos (Fin k)) ⟨0, hk⟩ a)
      ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ b := by rw [fixedEndsPos]
private lemma fixedEndsPos_succ (n : ℕ) (a b : Sign) : fixedEndsPos (n + 1) (Nat.succ_pos n)
    a b = updatePos (updatePos (emptyPos (Fin (n + 1))) 0 a) ⟨n, Nat.lt_succ_self n⟩ b := rfl
@[simp] theorem fixedEndsPos_zero {k : ℕ} (hk : 2 ≤ k) (a b : Sign) :
    fixedEndsPos k (by omega) a b ⟨0, by omega⟩ = some a := by
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  rw [fixedEndsPos_def, updatePos_of_ne _ hne, updatePos_self]
@[simp] theorem fixedEndsPos_last {k : ℕ} (hk : 1 ≤ k) (a b : Sign) :
    fixedEndsPos k hk a b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = some b := by
  rw [fixedEndsPos_def, updatePos_self]
@[simp] theorem fixedEndsPos_interior {k : ℕ} (hk : 1 ≤ k) (a b : Sign) {i : Fin k}
    (h0 : 0 < i.1) (hl : i.1 < k - 1) : fixedEndsPos k hk a b i = none := by
  have h1 : i ≠ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have h2 : i ≠ ⟨0, hk⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  rw [fixedEndsPos_def, updatePos_of_ne _ h1, updatePos_of_ne _ h2, emptyPos_apply]

/-- Base score contribution of a fixed-endpoint path segment on `k` vertices (`a`, `b`). -/
def segBase (k : ℕ) (a b : Sign) : ℤ :=
  if k % 2 = 1 then 0 else if k % 4 = 0 then (if a = b then -1 else 1) else if a = b then 1 else -1
theorem segBase_def (k : ℕ) (a b : Sign) : segBase k a b = if k % 2 = 1 then 0
    else if k % 4 = 0 then (if a = b then -1 else 1) else if a = b then 1 else -1 := by rw [segBase]

/-- Whether a fixed-endpoint path segment on `k` vertices (`a`, `b`) has a `±2` swing. -/
def segHot (k : ℕ) (a b : Sign) : Bool :=
  decide (3 ≤ k ∧ ((k % 4 = 3 ∧ a = b) ∨ (k % 4 = 1 ∧ a ≠ b)))
theorem segHot_def (k : ℕ) (a b : Sign) : segHot k a b =
    decide (3 ≤ k ∧ ((k % 4 = 3 ∧ a = b) ∨ (k % 4 = 1 ∧ a ≠ b))) := by rw [segHot]

/-- Target Sign Game score for `P_k` (`k ≥ 3`) with endpoints `a` and `b` and `turn` to move. -/
def fixedEndsTarget (k : ℕ) (a b : Sign) (turn : SignPlayer) : ℤ :=
  segBase k a b + if segHot k a b then (if turn = .P then 2 else -2) else 0
theorem fixedEndsTarget_def (k : ℕ) (a b : Sign) (turn : SignPlayer) : fixedEndsTarget k a b turn =
    segBase k a b + if segHot k a b then (if turn = .P then 2 else -2) else 0 := by
  rw [fixedEndsTarget]

private def segBaseMod (r : Fin 4) (a b : Sign) : ℤ :=
  match r with | 0 => if a = b then -1 else 1 | 2 => if a = b then 1 else -1 | _ => 0
private def segHotMod (r : Fin 4) (a b : Sign) : Bool :=
  (r = 3 && decide (a = b)) || (r = 1 && decide (a ≠ b))
private lemma segBase_eq_mod (k : ℕ) (a b : Sign) :
    segBase k a b = segBaseMod ⟨k % 4, Nat.mod_lt k (by omega)⟩ a b := by
  rcases show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega with h | h | h | h <;>
    simp [segBase_def, segBaseMod, h, show k % 2 = (k % 4) % 2 by omega]
private lemma segHot_eq_mod {k : ℕ} (hk : 2 ≤ k) (a b : Sign) :
    segHot k a b = segHotMod ⟨k % 4, Nat.mod_lt k (by omega)⟩ a b := by
  rcases show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega with h | h | h | h <;>
    simp [segHot_def, segHotMod, h] <;> omega

private lemma seg_split_turnN {len d : ℕ} (hlen : 3 ≤ len) (hd1 : 1 ≤ d) (hd2 : d + 2 ≤ len)
    (a b s : Sign) (x : Bool) : segBase (d + 1) a s + segBase (len - d) s b +
      (if xor x (xor (segHot len a b) (xor (segHot (d + 1) a s) (segHot (len - d) s b)))
        then 2 else 0) ≥ segBase len a b + (if x then -2 else 0) := by
  rw [segBase_eq_mod (d + 1), segBase_eq_mod (len - d), segBase_eq_mod len,
    segHot_eq_mod (by omega : 2 ≤ len), segHot_eq_mod (by omega : 2 ≤ d + 1),
    segHot_eq_mod (by omega : 2 ≤ len - d),
    show (⟨(d + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
      ⟨d % 4, Nat.mod_lt _ (by omega)⟩ + 1 from Fin.ext (by simp [Fin.val_add, Nat.add_mod]),
    show (⟨(len - d) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
      ⟨len % 4, Nat.mod_lt _ (by omega)⟩ - ⟨d % 4, Nat.mod_lt _ (by omega)⟩ from
      Fin.ext (by rw [Fin.val_sub]; dsimp; omega)]
  exact (by decide : ∀ (rL rD : Fin 4) (a b s : Sign) (x : Bool), segBaseMod (rD + 1) a s +
    segBaseMod (rL - rD) s b + (if xor x (xor (segHotMod rL a b) (xor (segHotMod (rD + 1) a s)
    (segHotMod (rL - rD) s b))) then 2 else 0) ≥ segBaseMod rL a b + (if x then -2 else 0))
    ⟨len % 4, Nat.mod_lt _ (by omega)⟩ ⟨d % 4, Nat.mod_lt _ (by omega)⟩ a b s x

private lemma seg_split_turnP {len : ℕ} (hlen : 3 ≤ len) (a b : Sign) (x : Bool)
    (hx : x = false ∨ segHot len a b = true) : segBase 2 a a + segBase (len - 1) a b +
      (if xor x (xor (segHot len a b) (xor (segHot 2 a a) (segHot (len - 1) a b)))
        then -2 else 0) ≥ segBase len a b + (if x then 2 else 0) := by
  rw [segHot_eq_mod (by omega : 2 ≤ len) a b] at hx ⊢
  rw [segBase_eq_mod 2, segBase_eq_mod (len - 1), segBase_eq_mod len,
    segHot_eq_mod (by omega : 2 ≤ 2), segHot_eq_mod (by omega : 2 ≤ len - 1),
    show (⟨2 % 4, by omega⟩ : Fin 4) = 2 from rfl,
    show (⟨(len - 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
      ⟨len % 4, Nat.mod_lt _ (by omega)⟩ - 1 from Fin.ext (by rw [Fin.val_sub]; dsimp; omega)]
  exact (by decide : ∀ (rL : Fin 4) (a b : Sign) (x : Bool), (x = false ∨ segHotMod rL a b = true) →
    segBaseMod 2 a a + segBaseMod (rL - 1) a b + (if xor x (xor (segHotMod rL a b)
    (xor (segHotMod 2 a a) (segHotMod (rL - 1) a b))) then -2 else 0) ≥
    segBaseMod rL a b + (if x then 2 else 0)) ⟨len % 4, Nat.mod_lt _ (by omega)⟩ a b x hx

private lemma xor_rot (a b c : Bool) : xor a (xor b c) = xor c (xor a b) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma xor_reassoc4 (u v y z : Bool) : xor u (xor y z) = xor (xor u v) (xor v (xor y z)) :=
  by cases u <;> cases v <;> cases y <;> cases z <;> rfl

private def scan (k : ℕ) (pos : Fin k → Option Sign) (pi : ℕ) (ps : Sign) (j : ℕ) :
    ℕ → ℤ × Bool
  | 0 => (0, false)
  | rem + 1 => if hj : j < k then match pos ⟨j, hj⟩ with
      | some b => let r := scan k pos j b (j + 1) rem
        (segBase (j - pi + 1) ps b + r.1, xor (segHot (j - pi + 1) ps b) r.2)
      | none => scan k pos pi ps (j + 1) rem
    else (0, false)

private lemma scan_congr (k : ℕ) {pos₁ pos₂ : Fin k → Option Sign} (pi : ℕ) (ps : Sign)
    (j rem : ℕ) (h : ∀ u, j ≤ u → u < j + rem → ∀ hu : u < k, pos₁ ⟨u, hu⟩ = pos₂ ⟨u, hu⟩) :
    scan k pos₁ pi ps j rem = scan k pos₂ pi ps j rem := by
  induction rem generalizing pi ps j with
  | zero => rfl
  | succ rem ih =>
    rw [scan, scan]; split_ifs with hj
    · rw [h j le_rfl (by omega) hj]; cases h2 : pos₂ ⟨j, hj⟩ with
      | none => exact ih pi ps (j + 1) fun u _ _ ↦ h u (by omega) (by omega)
      | some b => have hr := ih j b (j + 1) fun u _ _ ↦ h u (by omega) (by omega); dsimp; rw [hr]
    · rfl

private lemma scan_next_assigned (k : ℕ) (pos : Fin k → Option Sign) (j rem : ℕ)
    (hnext : ∃ u, j ≤ u ∧ u < j + rem ∧ ∃ hu : u < k, pos ⟨u, hu⟩ ≠ none) :
    ∃ j' < k, ∃ b, ∃ B₀ : ℤ, ∃ H₀ : Bool, j ≤ j' ∧ j' < j + rem ∧
      (∃ hj' : j' < k, pos ⟨j', hj'⟩ = some b) ∧
      (∀ u, j ≤ u → u < j' → ∃ hu : u < k, pos ⟨u, hu⟩ = none) ∧
      (∃ rem', scan k pos j' b (j' + 1) rem' = (B₀, H₀)) ∧ ∀ pi ps, scan k pos pi ps j rem =
        (segBase (j' - pi + 1) ps b + B₀, xor (segHot (j' - pi + 1) ps b) H₀) := by
  induction rem generalizing j with
  | zero => obtain ⟨u, h1, h2, _⟩ := hnext; omega
  | succ rem ih =>
    obtain ⟨u, h1, h2, hu, hpu⟩ := hnext; have hj : j < k := by omega
    cases hpj : pos ⟨j, hj⟩ with
    | some b =>
      let r := scan k pos j b (j + 1) rem
      exact ⟨j, hj, b, r.1, r.2, le_rfl, by omega, ⟨hj, hpj⟩, fun _ _ _ ↦ by omega,
        ⟨rem, rfl⟩, fun pi ps ↦ by simp [scan, hj, hpj, r]⟩
    | none =>
      have hnext' : ∃ u, j + 1 ≤ u ∧ u < j + 1 + rem ∧ ∃ hu : u < k, pos ⟨u, hu⟩ ≠ none :=
        ⟨u, by cases Nat.eq_or_lt_of_le h1 with
          | inl h => subst h; exact absurd hpj hpu | inr h => exact h, by omega, hu, hpu⟩
      obtain ⟨j', hjk, b, B₀, H₀, hjj', _, hpj', hnone, hr0, hs⟩ := ih (j + 1) hnext'
      refine ⟨j', hjk, b, B₀, H₀, by omega, by omega, hpj', fun v h3 h4 ↦ ?_, hr0, fun pi ps ↦ ?_⟩
      · cases Nat.eq_or_lt_of_le h3 with
        | inl h => subst h; exact ⟨hj, hpj⟩ | inr h => exact hnone v h h4
      · simp [scan, hj, hpj, hs]

private lemma scan_split_at (k : ℕ) (pos : Fin k → Option Sign) {w : Fin k} (hw : pos w = none) :
    ∀ rem pi ps j, pi < w.1 → (∃ hpi : pi < k, pos ⟨pi, hpi⟩ = some ps) →
      (∀ u, pi < u → u < j → ∃ hu : u < k, pos ⟨u, hu⟩ = none) → j ≤ w.1 → w.1 < j + rem →
      (∃ u, w.1 < u ∧ u < j + rem ∧ ∃ hu : u < k, pos ⟨u, hu⟩ ≠ none) →
      ∃ (B₀ : ℤ) (H₀ : Bool) (i : ℕ) (a : Sign) (j' : ℕ) (b : Sign),
        i < w.1 ∧ w.1 < j' ∧ (∃ hi : i < k, pos ⟨i, hi⟩ = some a) ∧
        (∃ hj' : j' < k, pos ⟨j', hj'⟩ = some b) ∧
        (∀ u, i < u → u < j' → u ≠ w.1 → ∃ hu : u < k, pos ⟨u, hu⟩ = none) ∧
        scan k pos pi ps j rem = (B₀ + segBase (j' - i + 1) a b,
          xor H₀ (segHot (j' - i + 1) a b)) ∧ ∀ s, scan k (updatePos pos w s) pi ps j rem =
          (B₀ + segBase (w.1 - i + 1) a s + segBase (j' - w.1 + 1) s b,
            xor H₀ (xor (segHot (w.1 - i + 1) a s) (segHot (j' - w.1 + 1) s b))) := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ h1 _; omega
  | succ rem ih =>
    intro pi ps j hpi ⟨hpik, hps⟩ hgap hjw hwrem hlast
    have hj : j < k := by have := w.isLt; omega
    cases Nat.eq_or_lt_of_le hjw with
    | inl heq =>
      have hwj : ⟨j, hj⟩ = w := Fin.ext heq; have hnone : pos ⟨j, hj⟩ = none := hwj ▸ hw
      obtain ⟨j', _, b, B₀, H₀, hjj', _, hpj', hmid, _, hs⟩ := scan_next_assigned k pos (j + 1) rem
        (let ⟨u, h1, h2, hu, hpu⟩ := hlast; ⟨u, by omega, by omega, hu, hpu⟩)
      refine ⟨B₀, H₀, pi, ps, j', b, hpi, by omega, ⟨hpik, hps⟩, hpj', ?_, ?_, fun s ↦ ?_⟩
      · intro u h1 h2 hne; rcases Nat.lt_trichotomy u j with h | rfl | h <;>
          first | exact hgap u h1 h | exact absurd heq hne | exact hmid u (by omega) h2
      · simp only [scan, hj, ↓reduceDIte, hnone, hs]
        exact Prod.ext (add_comm _ _) (Bool.xor_comm _ _)
      · have hupd : updatePos pos w s ⟨j, hj⟩ = some s := hwj ▸ updatePos_self pos w s
        have hc := scan_congr k j s (j + 1) rem (pos₁ := updatePos pos w s) (pos₂ := pos)
          fun u _ _ _ ↦ updatePos_of_ne pos
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) s
        simp only [scan, hj, ↓reduceDIte, hupd]; rw [hc, hs, heq]
        exact Prod.ext (by ring) (xor_rot _ _ _)
    | inr hlt =>
      have hne : ⟨j, hj⟩ ≠ w := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      have hlast' : ∃ u, w.1 < u ∧ u < j + 1 + rem ∧ ∃ hu : u < k, pos ⟨u, hu⟩ ≠ none :=
        let ⟨u, h1, h2, hu, hpu⟩ := hlast; ⟨u, h1, by omega, hu, hpu⟩
      cases hpj : pos ⟨j, hj⟩ with
      | none =>
        obtain ⟨B₀, H₀, i, a, j', b, hiw, hwj', hia, hj'b, hmid, hs1, hs2⟩ := ih pi ps (j + 1)
          hpi ⟨hpik, hps⟩ (fun u h1 _ ↦ if hu : u = j then ⟨by omega, by subst hu; exact hpj⟩
            else hgap u h1 (by omega)) (by omega) (by omega) hlast'
        refine ⟨B₀, H₀, i, a, j', b, hiw, hwj', hia, hj'b, hmid,
          by simp only [scan, hj, ↓reduceDIte, hpj, hs1], fun s ↦ ?_⟩
        have hupd : updatePos pos w s ⟨j, hj⟩ = none := by rw [updatePos_of_ne pos hne s, hpj]
        simp only [scan, hj, ↓reduceDIte, hupd, hs2 s]
      | some c =>
        obtain ⟨B₀, H₀, i, a, j', b, hiw, hwj', hia, hj'b, hmid, hs1, hs2⟩ :=
          ih j c (j + 1) hlt ⟨hj, hpj⟩ (fun _ _ _ ↦ by omega) (by omega) (by omega) hlast'
        refine ⟨segBase (j - pi + 1) ps c + B₀, xor (segHot (j - pi + 1) ps c) H₀,
          i, a, j', b, hiw, hwj', hia, hj'b, hmid, ?_, fun s ↦ ?_⟩
        · simp only [scan, hj, ↓reduceDIte, hpj, hs1]
          exact Prod.ext (by ring) (Bool.xor_assoc _ _ _).symm
        · have hupd : updatePos pos w s ⟨j, hj⟩ = some c := by rw [updatePos_of_ne pos hne s, hpj]
          simp only [scan, hj, ↓reduceDIte, hupd, hs2 s]
          exact Prod.ext (by ring) (Bool.xor_assoc _ _ _).symm

private lemma scan_hot_witness (k : ℕ) (pos : Fin k → Option Sign) :
    ∀ rem pi ps j, (scan k pos pi ps j rem).2 = true → (∃ hpi : pi < k, pos ⟨pi, hpi⟩ = some ps) →
      (∀ u, pi < u → u < j → ∃ hu : u < k, pos ⟨u, hu⟩ = none) →
      ∃ (i : ℕ) (a : Sign) (j' : ℕ) (b : Sign), i + 1 < j' ∧
        (∃ hi : i < k, pos ⟨i, hi⟩ = some a) ∧ (∃ hj' : j' < k, pos ⟨j', hj'⟩ = some b) ∧
        (∀ u, i < u → u < j' → ∃ hu : u < k, pos ⟨u, hu⟩ = none) ∧
        segHot (j' - i + 1) a b = true := by
  intro rem; induction rem with
  | zero => intro _ _ _ h; simp [scan] at h
  | succ rem ih =>
    intro pi ps j h ⟨hpik, hps⟩ hgap; by_cases hj : j < k
    · simp only [scan, hj, ↓reduceDIte] at h; cases hpj : pos ⟨j, hj⟩ with
      | none => rw [hpj] at h; exact ih pi ps (j + 1) h ⟨hpik, hps⟩ fun u h1 _ ↦
          if hu : u = j then ⟨by omega, by subst hu; exact hpj⟩ else hgap u h1 (by omega)
      | some b =>
        rw [hpj] at h; dsimp only at h; by_cases hhot : segHot (j - pi + 1) ps b = true
        · have h3 : 3 ≤ j - pi + 1 := by rw [segHot_def] at hhot; exact (of_decide_eq_true hhot).1
          exact ⟨pi, ps, j, b, by omega, ⟨hpik, hps⟩, ⟨hj, hpj⟩, hgap, hhot⟩
        · exact ih j b (j + 1) (by cases h1 : segHot (j - pi + 1) ps b <;>
            cases h3 : (scan k pos j b (j + 1) rem).2 <;> simp_all) ⟨hj, hpj⟩ fun _ _ _ ↦ by omega
    · simp [scan, hj] at h

private def valAt {k : ℕ} (pos : Fin k → Option Sign) (i : ℕ) : Sign :=
  if h : i < k then completeVal pos ⟨i, h⟩ else .pos

private lemma scan_full (m : ℕ) (pos : Fin (m + 1) → Option Sign)
    (hFull : ∀ v, ∃ s, pos v = some s) :
    ∀ n a (han : a + n ≤ m) s, pos ⟨a, by omega⟩ = some s → scan (m + 1) pos a s (a + 1) n =
      (∑ i : Fin n, (valAt pos (a + i.1)).toInt * (valAt pos (a + i.1 + 1)).toInt, false) := by
  intro n; induction n with
  | zero => intro a _ _ _; simp [scan]
  | succ n ih =>
    intro a han s hs; obtain ⟨s1, hs1⟩ := hFull ⟨a + 1, by omega⟩
    have ih' := ih (a + 1) (by omega) s1 hs1
    simp only [scan, show a + 1 < m + 1 by omega, ↓reduceDIte, hs1, ih']
    have hbase : segBase (a + 1 - a + 1) s s1 = s.toInt * s1.toInt := by
      rw [show a + 1 - a + 1 = 2 by omega, segBase_def]; cases s <;> cases s1 <;> decide
    have hhot : segHot (a + 1 - a + 1) s s1 = false := by
      rw [show a + 1 - a + 1 = 2 by omega, segHot_def]; simp
    rw [hbase, hhot, Bool.false_xor]
    refine Prod.ext ?_ rfl
    rw [Fin.sum_univ_succ, Fin.val_zero,
      show valAt pos (a + 0) = s by simp [valAt, show a < m + 1 by omega, hs],
      show valAt pos (a + 0 + 1) = s1 by simp [valAt, show a + 1 < m + 1 by omega, hs1]]
    refine congrArg (s.toInt * s1.toInt + ·) ?_
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.val_succ, show a + 1 + i.1 = a + (i.1 + 1) by omega]

private def potPhi (k : ℕ) (hk : 1 ≤ k) (pos : Fin k → Option Sign) (turn : SignPlayer) : ℤ :=
  let r := scan k pos 0 ((pos ⟨0, hk⟩).getD .pos) 1 (k - 1)
  r.1 + if r.2 then (if turn = .P then 2 else -2) else 0

private lemma gap_unique {k : ℕ} (pos : Fin k → Option Sign) {w i i₀ j' j₀ : ℕ} {a a₀' b b₀' : Sign}
    (hiw : i < w) (hwj' : w < j') (hwi0 : i₀ + 1 = w) (hwj0 : w < j₀)
    (hia : ∃ hi : i < k, pos ⟨i, hi⟩ = some a) (hjb : ∃ hj : j' < k, pos ⟨j', hj⟩ = some b)
    (hi0a : ∃ hi : i₀ < k, pos ⟨i₀, hi⟩ = some a₀')
    (hj0b : ∃ hj : j₀ < k, pos ⟨j₀, hj⟩ = some b₀')
    (hmid : ∀ u, i < u → u < j' → u ≠ w → ∃ hu : u < k, pos ⟨u, hu⟩ = none)
    (hgap : ∀ u, i₀ < u → u < j₀ → ∃ hu : u < k, pos ⟨u, hu⟩ = none) :
    i = i₀ ∧ j' = j₀ ∧ a = a₀' ∧ b = b₀' := by
  obtain ⟨hi, hia⟩ := hia; obtain ⟨hj', hj'b⟩ := hjb
  obtain ⟨hi₀, hpa⟩ := hi0a; obtain ⟨hj₀, hpb⟩ := hj0b
  have hi_eq : i = i₀ := by
    rcases Nat.lt_trichotomy i i₀ with h | rfl | h
    · obtain ⟨_, hpu⟩ := hmid i₀ h (by omega) (by omega); rw [hpa] at hpu; cases hpu
    · rfl
    · omega
  have hj_eq : j' = j₀ := by
    rcases Nat.lt_trichotomy j' j₀ with h | rfl | h
    · obtain ⟨_, hpu⟩ := hgap j' (by omega) h; rw [hj'b] at hpu; cases hpu
    · rfl
    · obtain ⟨_, hpu⟩ := hmid j₀ (by omega) h (by omega); rw [hpb] at hpu; cases hpu
  subst hi_eq; subst hj_eq
  exact ⟨rfl, rfl, Option.some.inj (hia.symm.trans hpa), Option.some.inj (hj'b.symm.trans hpb)⟩

private lemma canForce_path_potPhi (k : ℕ) (hk : 3 ≤ k) : ∀ n : ℕ, ∀ (turn : SignPlayer)
    (pos : Fin k → Option Sign), (unassignedFinset pos).card = n →
    (∃ a₀, pos ⟨0, by omega⟩ = some a₀) → (∃ bₙ, pos ⟨k - 1, by omega⟩ = some bₙ) →
    CanForce (SimpleGraph.pathGraph k) (· ≥ potPhi k (by omega) pos turn) .P turn pos := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro turn pos hn ⟨a₀, ha₀⟩ ⟨bₙ, hbₙ⟩
    have hN_if : (if SignPlayer.N = SignPlayer.P then (2 : ℤ) else -2) = -2 := rfl
    by_cases hne : ∃ v : Fin k, pos v = none
    · have hlt : ∀ {v : Fin k}, pos v = none → ∀ s : Sign,
          (unassignedFinset (updatePos pos v s)).card < n := fun hv s ↦ by
        have := card_unassignedFinset_updatePos hv s; omega
      have hupd0 : ∀ {v : Fin k}, pos v = none → ∀ s,
          updatePos pos v s ⟨0, by omega⟩ = some a₀ := fun {v} hv s ↦ by
        rw [updatePos_of_ne _ fun h ↦ by rw [← h, ha₀] at hv; cases hv]; exact ha₀
      have hupdl : ∀ {v : Fin k}, pos v = none → ∀ s,
          updatePos pos v s ⟨k - 1, by omega⟩ = some bₙ := fun {v} hv s ↦ by
        rw [updatePos_of_ne _ fun h ↦ by rw [← h, hbₙ] at hv; cases hv]; exact hbₙ
      let hSplit {w : Fin k} (hw : pos w = none) :=
        have hw0 : w.1 ≠ 0 := fun h ↦ by
          have h1 : w = ⟨0, by omega⟩ := Fin.ext h; rw [h1, ha₀] at hw; cases hw
        have hwl : w.1 ≠ k - 1 := fun h ↦ by
          have h1 : w = ⟨k - 1, by omega⟩ := Fin.ext h; rw [h1, hbₙ] at hw; cases hw
        have hwlt := w.isLt
        scan_split_at k pos hw (k - 1) 0 a₀ 1 (by omega) ⟨by omega, ha₀⟩ (fun _ _ _ ↦ by omega)
          (by omega) (by omega) ⟨k - 1, by omega, by omega, by omega, by simp [hbₙ]⟩
      cases turn with
      | P =>
        have hWit : ∃ i₀ a₀' j₀ b₀', i₀ + 1 < j₀ ∧ (∃ hi : i₀ < k, pos ⟨i₀, hi⟩ = some a₀') ∧
            (∃ hj : j₀ < k, pos ⟨j₀, hj⟩ = some b₀') ∧
            (∀ u, i₀ < u → u < j₀ → ∃ hu : u < k, pos ⟨u, hu⟩ = none) ∧
            ((scan k pos 0 a₀ 1 (k - 1)).2 = false ∨ segHot (j₀ - i₀ + 1) a₀' b₀' = true) := by
          by_cases hhot : (scan k pos 0 a₀ 1 (k - 1)).2 = true
          · obtain ⟨i₀, a₀', j₀, b₀', hij, hia, hjb, hgap0, hHot⟩ := scan_hot_witness k pos (k - 1)
              0 a₀ 1 hhot ⟨by omega, ha₀⟩ (fun _ _ _ ↦ by omega)
            exact ⟨i₀, a₀', j₀, b₀', hij, hia, hjb, hgap0, Or.inr hHot⟩
          · obtain ⟨v, hv⟩ := hne
            obtain ⟨_, _, i₀, a₀', j₀, b₀', hiv, hvj, hia, hjb, hmid, _⟩ := hSplit hv
            exact ⟨i₀, a₀', j₀, b₀', by omega, hia, hjb, fun u h1 h2 ↦
              if huv : u = v.1 then ⟨huv ▸ v.isLt, by subst huv; exact hv⟩ else hmid u h1 h2 huv,
              Or.inl (Bool.eq_false_iff.mpr hhot)⟩
        obtain ⟨i₀, a₀', j₀, b₀', hij, hpa, hpb, hgap0, hCond⟩ := hWit; have := hpb.1
        let w : Fin k := ⟨i₀ + 1, by omega⟩
        have hnone : pos w = none := (hgap0 (i₀ + 1) (by omega) hij).2
        obtain ⟨B₀, H₀, i, a, j', b, hiw, hwj', hia, hj'b, hmid, hs1, hs2⟩ := hSplit hnone
        obtain ⟨rfl, rfl, rfl, rfl⟩ := gap_unique pos hiw hwj' rfl hij hia hj'b hpa hpb hmid hgap0
        have hw1 : w.1 = i + 1 := rfl
        have hpot : potPhi k (by omega) (updatePos pos w a) .N ≥ potPhi k (by omega) pos .P := by
          simp only [potPhi, ha₀, hupd0 hnone a, Option.getD_some, hs1, hs2 a]
          rw [show w.1 - i + 1 = 2 by omega, show j' - w.1 + 1 = (j' - i + 1) - 1 by omega]
          have hineq := seg_split_turnP (by omega : 3 ≤ j' - i + 1) a b
            (xor H₀ (segHot (j' - i + 1) a b)) (by rw [hs1] at hCond; exact hCond)
          rw [xor_reassoc4 H₀ (segHot (j' - i + 1) a b) (segHot 2 a a)
            (segHot (j' - i + 1 - 1) a b)]
          simp only [ite_true]; split_ifs at hineq ⊢ <;> linarith
        exact CanForce.myTurn w hnone a ((ih _ (hlt hnone a) .N (updatePos pos w a) rfl
          ⟨a₀, hupd0 hnone a⟩ ⟨bₙ, hupdl hnone a⟩).mono fun _ hz ↦ le_trans hpot hz)
      | N =>
        refine CanForce.oppTurn hne fun w hw s ↦ ?_
        obtain ⟨B₀, H₀, i, a, j', b, hiw, hwj', _, _, _, hs1, hs2⟩ := hSplit hw
        have hpot : potPhi k (by omega) (updatePos pos w s) .P ≥ potPhi k (by omega) pos .N := by
          simp only [potPhi, ha₀, hupd0 hw s, Option.getD_some, hs1, hs2 s]
          rw [show j' - w.1 + 1 = (j' - i + 1) - (w.1 - i) by omega]
          have hineq := seg_split_turnN (by omega : 3 ≤ j' - i + 1) (by omega : 1 ≤ w.1 - i)
            (by omega : w.1 - i + 2 ≤ j' - i + 1) a b s (xor H₀ (segHot (j' - i + 1) a b))
          rw [xor_reassoc4 H₀ (segHot (j' - i + 1) a b) (segHot (w.1 - i + 1) a s)
            (segHot (j' - i + 1 - (w.1 - i)) s b), hN_if]
          simp only [ite_true]; split_ifs at hineq ⊢ <;> linarith
        exact (ih _ (hlt hw s) .P (updatePos pos w s) rfl ⟨a₀, hupd0 hw s⟩
          ⟨bₙ, hupdl hw s⟩).mono fun _ hz ↦ le_trans hpot hz
    · have hFull : ∀ v : Fin k, ∃ s, pos v = some s := fun v ↦ by
        cases hpv : pos v with | none => exact False.elim (hne ⟨v, hpv⟩) | some s => exact ⟨s, rfl⟩
      refine CanForce.done hFull ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      simp only [potPhi, ha₀, Option.getD_some, scan_full m pos hFull m 0 (by omega) a₀ ha₀,
        Nat.add_sub_cancel, Bool.false_eq_true, ↓reduceIte, add_zero, totalScore_pathGraph_succ]
      exact le_of_eq <| Finset.sum_congr rfl fun i _ ↦ by
        have h1 : i.1 < m + 1 := Nat.lt_succ_of_lt i.isLt
        have h2 : i.1 + 1 < m + 1 := Nat.succ_lt_succ i.isLt
        simp [valAt, h1, h2, show (⟨i.1, h1⟩ : Fin (m + 1)) = i.castSucc from rfl,
          show (⟨i.1 + 1, h2⟩ : Fin (m + 1)) = i.succ from rfl]

private lemma potPhi_fixedEndsPos {k : ℕ} (hk : 3 ≤ k) (a b : Sign) (turn : SignPlayer) :
    potPhi k (by omega) (fixedEndsPos k (by omega) a b) turn = fixedEndsTarget k a b turn := by
  obtain ⟨j', hj'k, b', B₀, H₀, h1j', _, ⟨_, hj'b'⟩, _, ⟨rem', hrem'⟩, hs⟩ :=
    scan_next_assigned k (fixedEndsPos k (by omega) a b) 1 (k - 1)
      ⟨k - 1, by omega, by omega, by omega, by simp [fixedEndsPos_last]⟩
  have hj'eq : j' = k - 1 := by
    by_contra hne; have hnone := fixedEndsPos_interior (by omega : 1 ≤ k) a b
      (i := ⟨j', hj'k⟩) (by simp; omega) (by simp; omega); rw [hnone] at hj'b'; cases hj'b'
  subst hj'eq; rw [fixedEndsPos_last (by omega) a b] at hj'b'
  obtain rfl := (Option.some.inj hj'b').symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (B₀, H₀) = (0, false) from by cases rem' with
    | zero => exact hrem'.symm
    | succ m => rw [scan] at hrem'; split_ifs at hrem' <;> first | omega | exact hrem'.symm)
  rw [potPhi, fixedEndsTarget_def, fixedEndsPos_zero (by omega : 2 ≤ k), Option.getD_some,
    hs 0 a, Nat.sub_zero, show k - 1 + 1 = k by omega, add_zero, Bool.xor_false]

/-- Period-4 lower bound for Player P on `P_k` (`k ≥ 3`) with fixed endpoints `a` and `b`. -/
theorem fixedEndsPath_P_lower {k : ℕ} (hk : 3 ≤ k) (a b : Sign) (turn : SignPlayer) :
    CanForce (SimpleGraph.pathGraph k) (· ≥ fixedEndsTarget k a b turn) .P turn
      (fixedEndsPos k (by omega) a b) := by
  rw [← potPhi_fixedEndsPos hk a b turn]
  exact canForce_path_potPhi k hk _ turn (fixedEndsPos k (by omega) a b) rfl
    ⟨a, fixedEndsPos_zero (by omega) a b⟩ ⟨b, fixedEndsPos_last (by omega) a b⟩

/-- Period-4 upper bound for Player N on `P_k` (`k ≥ 3`) with fixed endpoints `a` and `b`. -/
theorem fixedEndsPath_N_upper {k : ℕ} (hk : 3 ≤ k) (a b : Sign) (turn : SignPlayer) :
    CanForce (SimpleGraph.pathGraph k) (· ≤ fixedEndsTarget k a b turn) .N turn
      (fixedEndsPos k (by omega) a b) := by
  let ε : Fin k → Sign := fun i ↦ if i.1 % 2 = 0 then .pos else .neg
  have hε : ∀ u v : Fin k, (SimpleGraph.pathGraph k).Adj u v → ε u ≠ ε v := fun u v huv ↦ by
    rw [SimpleGraph.pathGraph_adj] at huv
    simp only [ε]; rcases huv with h | h <;> split_ifs <;> simp_all <;> omega
  let b' := if k % 2 = 1 then b else b.flip
  have hTw := CanForce.of_twist ε hε (fixedEndsPath_P_lower hk a b' turn.other)
  have hPos : (fun v ↦ (fixedEndsPos k (by omega) a b' v).map fun s ↦
      if ε v = .pos then s else s.flip) = fixedEndsPos k (by omega) a b := by
    ext v; by_cases hv0 : v = ⟨0, by omega⟩
    · subst hv0; simp [ε, fixedEndsPos_zero (by omega : 2 ≤ k)]
    · by_cases hvl : v = ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
      · subst hvl; by_cases hk2 : k % 2 = 1 <;>
          simp [ε, b', hk2, show (k - 1) % 2 = 0 ↔ k % 2 = 1 by omega, fixedEndsPos_last]
      · simp [fixedEndsPos_interior (by omega) _ _ (Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h))
          (Nat.lt_of_le_of_ne (by have := v.isLt; omega) fun h ↦ hvl (Fin.ext h))]
  have hTgt : -fixedEndsTarget k a b' turn.other = fixedEndsTarget k a b turn := by
    by_cases hk2 : k % 2 = 1
    · simp only [fixedEndsTarget_def, segBase_def, hk2, ↓reduceIte, b']
      cases turn <;> cases segHot k a b <;> simp
    · simp only [fixedEndsTarget_def, segBase_def, hk2, ↓reduceIte, b', show ∀ x y, segHot k x y =
          false from fun x y ↦ by simp [segHot_def]; omega, Bool.false_eq_true, add_zero]
      by_cases h4 : k % 4 = 0 <;> simp only [h4, ↓reduceIte] <;> cases a <;> cases b <;> rfl
  rw [SignPlayer.other_P, SignPlayer.other_other, hPos] at hTw; exact hTw.mono fun z hz ↦ by omega

/-- Combined period-4 forcing theorem on `P_k` (`k ≥ 3`) with fixed endpoints `a` and `b`. -/
theorem fixedEndsPath_outcome {k : ℕ} (hk : 3 ≤ k) (a b : Sign) (turn : SignPlayer) :
    CanForce (SimpleGraph.pathGraph k) (· ≥ fixedEndsTarget k a b turn) .P turn
        (fixedEndsPos k (by omega) a b) ∧
      CanForce (SimpleGraph.pathGraph k) (· ≤ fixedEndsTarget k a b turn) .N turn
        (fixedEndsPos k (by omega) a b) :=
  ⟨fixedEndsPath_P_lower hk a b turn, fixedEndsPath_N_upper hk a b turn⟩

end FixedEndsPath

/-! ### 3. Complete Mod-4 Classification on Cycle Graphs -/

section CycleTheorem

private lemma cycleGraph_P_of_path {n : ℕ} (hn : 3 ≤ n) (R : ℤ → Prop) (turn : SignPlayer)
    (hMove : ∀ (_ : Fin n) (s : Sign), CanForce (SimpleGraph.pathGraph (n + 1)) R .P turn.other
      (fixedEndsPos (n + 1) (by omega) s s)) :
    CanForce (SimpleGraph.cycleGraph n) R .P turn (emptyPos (Fin n)) := by
  cases turn with
  | P =>
    refine CanForce.myTurn ⟨0, by omega⟩ (emptyPos_apply _) .pos ?_
    have hP := hMove ⟨0, by omega⟩ .pos; rw [fixedEndsPos_succ] at hP
    exact ((sgEquivalent_def _ _ _ _).mp
      (cycleGraph_move_sgEquiv hn ⟨0, by omega⟩ .pos) .N R).mpr hP
  | N =>
    refine CanForce.oppTurn ⟨⟨0, by omega⟩, emptyPos_apply _⟩ fun v _ s ↦ ?_
    have hP := hMove v s; rw [fixedEndsPos_succ] at hP
    exact ((sgEquivalent_def _ _ _ _).mp (cycleGraph_move_sgEquiv hn v s) .P R).mpr hP

private lemma cycleGraph_N_of_path {n : ℕ} (hn : 3 ≤ n) (R : ℤ → Prop) (turn : SignPlayer)
    (hMove : ∀ (_ : Fin n) (s : Sign), CanForce (SimpleGraph.pathGraph (n + 1)) R .N turn.other
      (fixedEndsPos (n + 1) (by omega) s s)) :
    CanForce (SimpleGraph.cycleGraph n) R .N turn (emptyPos (Fin n)) := by
  cases turn with
  | P =>
    refine CanForce.oppTurn ⟨⟨0, by omega⟩, emptyPos_apply _⟩ fun v _ s ↦ ?_
    have hN := hMove v s; rw [fixedEndsPos_succ] at hN
    exact ((cycleGraph_move_sgEquiv hn v s).canForce_N_iff .N R).mpr hN
  | N =>
    refine CanForce.myTurn ⟨0, by omega⟩ (emptyPos_apply _) .pos ?_
    have hN := hMove ⟨0, by omega⟩ .pos; rw [fixedEndsPos_succ] at hN
    exact ((cycleGraph_move_sgEquiv hn ⟨0, by omega⟩ .pos).canForce_N_iff .P R).mpr hN

private lemma target_cycle_eval {n : ℕ} (hn : 3 ≤ n) (s : Sign) (t : SignPlayer) :
    (n % 4 = 0 → fixedEndsTarget (n + 1) s s t = 0) ∧
    (n % 4 = 1 → fixedEndsTarget (n + 1) s s t = 1) ∧
    (n % 4 = 2 → fixedEndsTarget (n + 1) s s t = if t = .P then 2 else -2) ∧
    (n % 4 = 3 → fixedEndsTarget (n + 1) s s t = -1) := by
  have hm4 : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
  have hm2 : (n + 1) % 2 = (n + 1) % 4 % 2 := by omega
  rcases show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega with h | h | h | h <;>
    simp [fixedEndsTarget_def, segBase_def, segHot_def, hm2, hm4, h, show 3 ≤ n + 1 by omega]

/-- Case `n % 4 = 0` of Theorem `\label{cycletheorem}`: `C_n` (`n ≥ 3`) is a draw. -/
theorem cycleGraph_outcome_mod0 {n : ℕ} (hn : 3 ≤ n) (fp : SignPlayer) (hmod : n % 4 = 0) :
    IsDraw (SimpleGraph.cycleGraph n) fp := by
  rw [isDraw_def]
  exact ⟨cycleGraph_P_of_path hn (· ≥ 0) fp fun _ s ↦ by
      simpa [(target_cycle_eval hn s fp.other).1 hmod] using
        fixedEndsPath_P_lower (k := n + 1) (by omega) s s fp.other,
    cycleGraph_N_of_path hn (· ≤ 0) fp fun _ s ↦ by
      simpa [(target_cycle_eval hn s fp.other).1 hmod] using
        fixedEndsPath_N_upper (k := n + 1) (by omega) s s fp.other⟩

/-- Case `n % 4 = 1` of Theorem `\label{cycletheorem}`: Player P wins on `C_n` (`n ≥ 3`). -/
theorem cycleGraph_outcome_mod1 {n : ℕ} (hn : 3 ≤ n) (fp : SignPlayer) (hmod : n % 4 = 1) :
    PlayerPWins (SimpleGraph.cycleGraph n) fp := by
  rw [playerPWins_def]; exact cycleGraph_P_of_path hn (· > 0) fp fun _ s ↦
    (fixedEndsPath_P_lower (k := n + 1) (by omega) s s fp.other).mono fun z hz ↦ by
      rw [(target_cycle_eval hn s fp.other).2.1 hmod] at hz; omega

/-- Case `n % 4 = 2` of Theorem `\label{cycletheorem}`: Player 2 wins on `C_n` (`n ≥ 3`). -/
theorem cycleGraph_outcome_mod2 {n : ℕ} (hn : 3 ≤ n) (fp : SignPlayer) (hmod : n % 4 = 2) :
    Player2Wins (SimpleGraph.cycleGraph n) fp := by
  cases fp with
  | P =>
    rw [player2Wins_P, playerNWins_def]; exact cycleGraph_N_of_path hn (· < 0) .P fun _ s ↦
      (fixedEndsPath_N_upper (k := n + 1) (by omega) s s .N).mono fun z hz ↦ by
        rw [(target_cycle_eval hn s .N).2.2.1 hmod] at hz; simp at hz; omega
  | N =>
    rw [player2Wins_N, playerPWins_def]; exact cycleGraph_P_of_path hn (· > 0) .N fun _ s ↦
      (fixedEndsPath_P_lower (k := n + 1) (by omega) s s .P).mono fun z hz ↦ by
        rw [(target_cycle_eval hn s .P).2.2.1 hmod] at hz; simp at hz; omega

/-- Case `n % 4 = 3` of Theorem `\label{cycletheorem}`: Player N wins on `C_n` (`n ≥ 3`). -/
theorem cycleGraph_outcome_mod3 {n : ℕ} (hn : 3 ≤ n) (fp : SignPlayer) (hmod : n % 4 = 3) :
    PlayerNWins (SimpleGraph.cycleGraph n) fp := by
  rw [playerNWins_def]; exact cycleGraph_N_of_path hn (· < 0) fp fun _ s ↦
    (fixedEndsPath_N_upper (k := n + 1) (by omega) s s fp.other).mono fun z hz ↦ by
      rw [(target_cycle_eval hn s fp.other).2.2.2 hmod] at hz; omega

/-- Theorem `\label{cycletheorem}` (`L566-568`): complete mod-4 outcome classification of the
Sign Game on cycle graphs `C_n` for all `n ≥ 3`. -/
theorem cycleGraph_outcome {n : ℕ} (hn : 3 ≤ n) (fp : SignPlayer) :
    (n % 4 = 0 → IsDraw (SimpleGraph.cycleGraph n) fp) ∧
      (n % 4 = 1 → PlayerPWins (SimpleGraph.cycleGraph n) fp) ∧
      (n % 4 = 2 → Player2Wins (SimpleGraph.cycleGraph n) fp) ∧
      (n % 4 = 3 → PlayerNWins (SimpleGraph.cycleGraph n) fp) :=
  ⟨cycleGraph_outcome_mod0 hn fp, cycleGraph_outcome_mod1 hn fp,
   cycleGraph_outcome_mod2 hn fp, cycleGraph_outcome_mod3 hn fp⟩

end CycleTheorem

end Papers.arxiv_2511_05451
