module

public import Papers.arxiv_2512_17071.Gadgets

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Schreier-Decorated Gadget Flows

Formalizes the `d`-label Schreier decoration `gadSchreierFlow` on `gadGraph (2 * d) m hm` from
Kun–Tóth Section 3.3.2 (`arXiv:2512.17071`, `\label{subsec:Shreier_graphing}`), constructed via a
`ZMod (2 * d - 1)` 1-factorization so that every internal layer vertex has one incoming and one
outgoing edge of each label, while `gadLeft` lacks `c₀`-IN and `gadRight` lacks `c₀`-OUT.
-/

public section

namespace Papers.arxiv_2512_17071

private lemma depthLift_antisymm {α : Type*} (dep : α → ℕ) (f : α → α → ℝ) (x y : α) :
    (if dep x = dep y + 1 then f y x else if dep y = dep x + 1 then -f x y else 0) =
    -(if dep y = dep x + 1 then f x y else if dep x = dep y + 1 then -f y x else 0) := by
  split_ifs <;> first | omega | ring

section SchreierDecoration

private def encodeC {d : ℕ} (r : Fin d) (dir : Bool) : ZMod (2 * d - 1) :=
  if r.1 = 0 then 0
  else if dir then (r.1 : ZMod (2 * d - 1))
  else ((d - 1 + r.1 : ℕ) : ZMod (2 * d - 1))

private def decodeC {d : ℕ} (hd : 0 < d) (c : ZMod (2 * d - 1)) : Fin d × Bool :=
  have : NeZero (2 * d - 1) := ⟨by omega⟩
  if hc0 : c.val = 0 then (⟨0, hd⟩, false)
  else if hcd : c.val < d then (⟨c.val, hcd⟩, true)
  else (⟨c.val - (d - 1), by have := c.val_lt; omega⟩, false)

private lemma encodeC_val {d : ℕ} (hd : 0 < d) (r : Fin d) (dir : Bool) :
    (encodeC r dir).val = if r.1 = 0 then 0 else if dir then r.1 else d - 1 + r.1 := by
  have : NeZero (2 * d - 1) := ⟨by omega⟩
  dsimp only [encodeC]; split_ifs
  · exact ZMod.val_zero
  · exact ZMod.val_natCast_of_lt (by have := r.isLt; omega)
  · exact ZMod.val_natCast_of_lt (by have := r.isLt; omega)

private lemma decodeC_encodeC {d : ℕ} (hd : 0 < d) {r : Fin d} {dir : Bool}
    (hnt : ¬(r.1 = 0 ∧ dir = true)) : decodeC hd (encodeC r dir) = (r, dir) := by
  have : NeZero (2 * d - 1) := ⟨by omega⟩
  have hv := encodeC_val hd r dir
  dsimp only [decodeC]
  by_cases hr0 : r.1 = 0
  · have hdir : dir = false := by cases dir <;> simp_all
    rw [dite_eq_left (by rw [hv, ite_eq_left hr0])]
    exact Prod.ext (Fin.ext hr0.symm) hdir.symm
  · cases dir
    · have hv' : (encodeC r false).val = d - 1 + r.1 := by rw [hv, ite_eq_right hr0]; rfl
      rw [dite_eq_right (by rw [hv']; omega), dite_eq_right (by rw [hv']; omega)]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · have hv' : (encodeC r true).val = r.1 := by rw [hv, ite_eq_right hr0]; rfl
      rw [dite_eq_right (by rw [hv']; exact hr0), dite_eq_left (by rw [hv']; exact r.isLt)]
      exact Prod.ext (Fin.ext hv') rfl

private lemma encodeC_decodeC {d : ℕ} (hd : 0 < d) (c : ZMod (2 * d - 1)) :
    ¬((decodeC hd c).1.1 = 0 ∧ (decodeC hd c).2 = true) ∧
      encodeC (decodeC hd c).1 (decodeC hd c).2 = c := by
  have : NeZero (2 * d - 1) := ⟨by omega⟩
  have hlt := ZMod.val_lt c
  dsimp only [decodeC, encodeC]
  by_cases hc0 : c.val = 0
  · rw [dite_eq_left hc0]; dsimp only
    exact ⟨by simp, by rw [ite_eq_left (rfl : (0 : ℕ) = 0), ← ZMod.natCast_zmod_val c, hc0,
      Nat.cast_zero]⟩
  · by_cases hcd : c.val < d
    · rw [dite_eq_right hc0, dite_eq_left hcd]; dsimp only
      exact ⟨by intro ⟨h, _⟩; exact hc0 h,
        by rw [ite_eq_right hc0, ite_eq_left rfl, ZMod.natCast_zmod_val]⟩
    · rw [dite_eq_right hc0, dite_eq_right hcd]; dsimp only
      refine ⟨by simp, ?_⟩
      have hne : c.val - (d - 1) ≠ 0 := by omega
      rw [ite_eq_right hne, ite_eq_right Bool.false_ne_true,
        show d - 1 + (c.val - (d - 1)) = c.val by omega, ZMod.natCast_zmod_val]

private lemma decodeC_eq_iff {d : ℕ} (hd : 0 < d) (c : ZMod (2 * d - 1))
    (r : Fin d) (dir : Bool) :
    decodeC hd c = (r, dir) ↔ ¬(r.1 = 0 ∧ dir = true) ∧ c = encodeC r dir := by
  constructor
  · intro h; have h1 := encodeC_decodeC hd c; rw [h] at h1; exact ⟨h1.1, h1.2.symm⟩
  · rintro ⟨hnt, rfl⟩; exact decodeC_encodeC hd hnt

private def matchCutPair {d : ℕ} (hd : 0 < d) (j : Fin (2 * d - 1)) : Fin d × Bool :=
  let p := decodeC hd (j.1 : ZMod (2 * d - 1))
  (p.1, !p.2)

private lemma matchCutPair_eq_iff {d : ℕ} (hd : 0 < d) (j : Fin (2 * d - 1))
    (r : Fin d) (dir : Bool) :
    matchCutPair hd j = (r, dir) ↔
      ¬(r.1 = 0 ∧ dir = false) ∧ (j.1 : ZMod (2 * d - 1)) = encodeC r (!dir) := by
  dsimp only [matchCutPair]
  have heq : ((decodeC hd (j.1 : ZMod (2 * d - 1))).1, !(decodeC hd (j.1 : ZMod (2 * d - 1))).2) =
      (r, dir) ↔ decodeC hd (j.1 : ZMod (2 * d - 1)) = (r, !dir) := by
    constructor <;> intro h <;> ext <;> simp_all
  rw [heq, decodeC_eq_iff hd]; cases dir <;> simp

private lemma matchCutPair_ne_zero_false {d : ℕ} (hd : 0 < d) (j : Fin (2 * d - 1)) :
    ¬((matchCutPair hd j).1.1 = 0 ∧ (matchCutPair hd j).2 = false) :=
  ((matchCutPair_eq_iff hd j _ _).mp rfl).1

private lemma matchCutPair_surj {d : ℕ} (hd : 0 < d) (r : Fin d) (dir : Bool)
    (hne : ¬(r.1 = 0 ∧ dir = false)) :
    ∃! j : Fin (2 * d - 1), matchCutPair hd j = (r, dir) := by
  have : NeZero (2 * d - 1) := ⟨by omega⟩
  simp_rw [matchCutPair_eq_iff]
  let c := encodeC r (!dir)
  refine ⟨⟨c.val, c.val_lt⟩, ⟨hne, by dsimp only; rw [ZMod.natCast_zmod_val]⟩,
    fun j ⟨_, hj⟩ ↦ Fin.ext ?_⟩
  have hv := congrArg ZMod.val hj
  rwa [ZMod.val_natCast_of_lt j.isLt] at hv

private def k22Pair {d : ℕ} (hd : 0 < d) (j₁ j₂ : Fin (2 * d - 1)) : Fin d × Bool :=
  let a : ZMod (2 * d - 1) := (j₁.1 : ZMod (2 * d - 1))
  let b : ZMod (2 * d - 1) := (j₂.1 : ZMod (2 * d - 1))
  if a = b then (⟨0, hd⟩, true) else decodeC hd ((d : ZMod (2 * d - 1)) * (a + b))

private lemma k22Pair_symm {d : ℕ} (hd : 0 < d) (j₁ j₂ : Fin (2 * d - 1)) :
    k22Pair hd j₁ j₂ = k22Pair hd j₂ j₁ := by
  dsimp only [k22Pair]
  by_cases h : (j₁.1 : ZMod (2 * d - 1)) = (j₂.1 : ZMod (2 * d - 1))
  · simp [h]
  · simp [h, Ne.symm h, add_comm]

private lemma two_mul_d_zmod {d : ℕ} (hd : 1 ≤ d) :
    (2 : ZMod (2 * d - 1)) * (d : ZMod (2 * d - 1)) = 1 := by
  have : NeZero (2 * d - 1) := ⟨by omega⟩
  have h : (2 : ℕ) * d = (2 * d - 1) + 1 := by omega
  calc (2 : ZMod (2 * d - 1)) * (d : ZMod (2 * d - 1))
      = ((2 * d : ℕ) : ZMod (2 * d - 1)) := by norm_cast
    _ = (((2 * d - 1) + 1 : ℕ) : ZMod (2 * d - 1)) := congrArg Nat.cast h
    _ = 1 := by rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]

private lemma k22Pair_eq_iff {d : ℕ} (hd : 0 < d) (j₁ j₂ : Fin (2 * d - 1))
    (r : Fin d) (dir : Bool) :
    k22Pair hd j₁ j₂ = (r, dir) ↔
      if r.1 = 0 ∧ dir = true then j₂ = j₁
      else (j₂.1 : ZMod (2 * d - 1)) =
        2 * encodeC r dir - (j₁.1 : ZMod (2 * d - 1)) ∧
        (r, dir) ≠ ((matchCutPair hd j₁).1, !(matchCutPair hd j₁).2) := by
  have : NeZero (2 * d - 1) := ⟨by omega⟩
  have h2d : (2 : ZMod (2 * d - 1)) * (d : ZMod (2 * d - 1)) = 1 := two_mul_d_zmod hd
  have hd2 : (d : ZMod (2 * d - 1)) * 2 = 1 := by simpa [mul_comm] using h2d
  have hmod : ∀ x y : Fin (2 * d - 1),
      (x.1 : ZMod (2 * d - 1)) = (y.1 : ZMod (2 * d - 1)) ↔ x = y := fun x y ↦
    ⟨fun h ↦ Fin.ext (by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at hv),
      fun h ↦ by rw [h]⟩
  dsimp only [k22Pair]
  by_cases hrt : r.1 = 0 ∧ dir = true
  · rw [ite_eq_left hrt]; rcases hrt with ⟨hr0, rfl⟩
    constructor
    · intro h
      by_cases hab : (j₁.1 : ZMod (2 * d - 1)) = (j₂.1 : ZMod (2 * d - 1))
      · exact ((hmod j₁ j₂).mp hab).symm
      · rw [ite_eq_right hab, decodeC_eq_iff] at h; exact absurd ⟨hr0, rfl⟩ h.1
    · intro h; subst h; rw [ite_eq_left rfl]; exact Prod.ext (Fin.ext hr0.symm) rfl
  · rw [ite_eq_right hrt]
    have hflip : ((r, dir) ≠ ((matchCutPair hd j₁).1, !(matchCutPair hd j₁).2)) ↔
        (j₁.1 : ZMod (2 * d - 1)) ≠ encodeC r dir := by
      have heq : (r, dir) = ((matchCutPair hd j₁).1, !(matchCutPair hd j₁).2) ↔
          matchCutPair hd j₁ = (r, !dir) :=
        ⟨fun h ↦ by ext <;> simp_all, fun h ↦ by ext <;> simp_all⟩
      rw [ne_eq, heq, matchCutPair_eq_iff]; cases dir <;> simp_all
    rw [hflip]; constructor
    · intro h
      by_cases hab : (j₁.1 : ZMod (2 * d - 1)) = (j₂.1 : ZMod (2 * d - 1))
      · rw [ite_eq_left hab] at h
        exact absurd (⟨congrArg (fun p : Fin d × Bool ↦ p.1.1) h.symm,
          congrArg Prod.snd h.symm⟩ : r.1 = 0 ∧ dir = true) hrt
      · rw [ite_eq_right hab, decodeC_eq_iff] at h
        have h2c : (2 : ZMod (2 * d - 1)) * encodeC r dir =
            (j₁.1 : ZMod (2 * d - 1)) + (j₂.1 : ZMod (2 * d - 1)) := by
          rw [← h.2, ← mul_assoc, h2d, one_mul]
        refine ⟨eq_sub_of_add_eq' h2c.symm, fun hca ↦ hab ?_⟩
        have h2 : (j₁.1 : ZMod (2 * d - 1)) + (j₁.1 : ZMod (2 * d - 1)) =
            (j₁.1 : ZMod (2 * d - 1)) + (j₂.1 : ZMod (2 * d - 1)) :=
          calc (j₁.1 : ZMod (2 * d - 1)) + (j₁.1 : ZMod (2 * d - 1))
              = 2 * encodeC r dir := by rw [← two_mul, hca]
            _ = (j₁.1 : ZMod (2 * d - 1)) + (j₂.1 : ZMod (2 * d - 1)) := h2c
        exact add_left_cancel h2
    · rintro ⟨hb, hca⟩
      have hab : (j₁.1 : ZMod (2 * d - 1)) ≠ (j₂.1 : ZMod (2 * d - 1)) := fun hab ↦ hca <| by
        have h2 : (2 : ZMod (2 * d - 1)) * (j₁.1 : ZMod (2 * d - 1)) = 2 * encodeC r dir := by
          calc (2 : ZMod (2 * d - 1)) * (j₁.1 : ZMod (2 * d - 1))
              = (j₁.1 : ZMod (2 * d - 1)) + (j₂.1 : ZMod (2 * d - 1)) := by
                rw [two_mul (j₁.1 : ZMod (2 * d - 1)), hab]
            _ = 2 * encodeC r dir := by rw [hb]; ring
        calc (j₁.1 : ZMod (2 * d - 1))
            = (d : ZMod (2 * d - 1)) * (2 * (j₁.1 : ZMod (2 * d - 1))) := by
              rw [← mul_assoc, hd2, one_mul]
          _ = encodeC r dir := by rw [h2, ← mul_assoc, hd2, one_mul]
      rw [ite_eq_right hab, decodeC_eq_iff]
      exact ⟨hrt, by rw [hb, add_sub_cancel, ← mul_assoc, hd2, one_mul]⟩

private lemma k22Pair_existsUnique_right {d : ℕ} (hd : 0 < d) (j₁ : Fin (2 * d - 1))
    (r : Fin d) (dir : Bool)
    (hne : (r, dir) ≠ ((matchCutPair hd j₁).1, !(matchCutPair hd j₁).2)) :
    ∃! j₂ : Fin (2 * d - 1), k22Pair hd j₁ j₂ = (r, dir) := by
  have : NeZero (2 * d - 1) := ⟨by omega⟩
  simp_rw [k22Pair_eq_iff hd j₁ _ r dir]
  by_cases hrt : r.1 = 0 ∧ dir = true
  · simp_rw [ite_eq_left hrt]; exact ⟨j₁, rfl, fun _ h ↦ h⟩
  · simp_rw [ite_eq_right hrt]
    let b : ZMod (2 * d - 1) := 2 * encodeC r dir - (j₁.1 : ZMod (2 * d - 1))
    refine ⟨⟨b.val, b.val_lt⟩, ⟨by dsimp only; rw [ZMod.natCast_zmod_val], hne⟩,
      fun j₂ ⟨hj₂, _⟩ ↦ Fin.ext ?_⟩
    have hv := congrArg ZMod.val hj₂
    rwa [ZMod.val_natCast_of_lt j₂.isLt] at hv

private lemma k22Pair_existsUnique_left {d : ℕ} (hd : 0 < d) (j₂ : Fin (2 * d - 1))
    (r : Fin d) (dir : Bool)
    (hne : (r, dir) ≠ ((matchCutPair hd j₂).1, !(matchCutPair hd j₂).2)) :
    ∃! j₁ : Fin (2 * d - 1), k22Pair hd j₁ j₂ = (r, dir) := by
  simp_rw [k22Pair_symm hd _ j₂]; exact k22Pair_existsUnique_right hd j₂ r dir hne

private def schreierFwd {d m : ℕ} (hd : 0 < d) (x y : GadVert (2 * d) m) :
    Option (Fin d × Bool) :=
  match x, y with
  | Sum.inl (), Sum.inr (Sum.inr (l, j)) =>
      if l.1 = 0 then some (matchCutPair hd j) else none
  | Sum.inr (Sum.inr (l, j)), Sum.inr (Sum.inl ()) =>
      if l.1 = 2 * m - 1 then some (matchCutPair hd j) else none
  | Sum.inr (Sum.inr (l₁, j₁)), Sum.inr (Sum.inr (l₂, j₂)) =>
      if l₂.1 = l₁.1 + 1 then
        if Even l₁.1 then some (k22Pair hd j₁ j₂)
        else if j₁ = j₂ then some (matchCutPair hd j₁) else none
      else none
  | _, _ => none

private lemma schreierFwd_left_layer {d m : ℕ} (hd : 0 < d) (l : Fin (2 * m))
    (j : Fin (2 * d - 1)) :
    schreierFwd hd (gadLeft (2 * d) m) (gadLayer l j) =
      if l.1 = 0 then some (matchCutPair hd j) else none := by
  rw [gadLeft_def, gadLayer_def]; rfl

private lemma schreierFwd_layer_right {d m : ℕ} (hd : 0 < d) (l : Fin (2 * m))
    (j : Fin (2 * d - 1)) :
    schreierFwd hd (gadLayer l j) (gadRight (2 * d) m) =
      if l.1 = 2 * m - 1 then some (matchCutPair hd j) else none := by
  rw [gadLayer_def, gadRight_def]; rfl

private lemma schreierFwd_layer_layer {d m : ℕ} (hd : 0 < d) (l₁ l₂ : Fin (2 * m))
    (j₁ j₂ : Fin (2 * d - 1)) :
    schreierFwd hd (gadLayer l₁ j₁) (gadLayer l₂ j₂) =
      if l₂.1 = l₁.1 + 1 then
        if Even l₁.1 then some (k22Pair hd j₁ j₂)
        else if j₁ = j₂ then some (matchCutPair hd j₁) else none
      else none := by
  rw [gadLayer_def, gadLayer_def]; rfl

private def gadSchreierFlowFwd (d m : ℕ) (c₀ c : Fin d) (x y : GadVert (2 * d) m) : ℝ :=
  match schreierFwd c₀.pos x y with
  | none => 0
  | some (r, dir) => if Equiv.swap ⟨0, c₀.pos⟩ c₀ r = c then (if dir then 1 else -1) else 0

/-- `d`-label Schreier decoration on `gadGraph (2 * d) m hm`: for each label `c : Fin d`, a
`{-1, 0, 1}`-valued antisymmetric flow supported on edges such that every internal layer has 1
outgoing and 1 incoming edge of each label, while `gadLeft` lacks `c₀`-IN and `gadRight` lacks
`c₀`-OUT. -/
def gadSchreierFlow (d m : ℕ) (c₀ c : Fin d) (x y : GadVert (2 * d) m) : ℝ :=
  if gadDepth y = gadDepth x + 1 then gadSchreierFlowFwd d m c₀ c x y
  else if gadDepth x = gadDepth y + 1 then -gadSchreierFlowFwd d m c₀ c y x
  else 0

lemma gadSchreierFlow_antisymm (d m : ℕ) (c₀ c : Fin d) (x y : GadVert (2 * d) m) :
    gadSchreierFlow d m c₀ c y x = -gadSchreierFlow d m c₀ c x y :=
  depthLift_antisymm gadDepth (gadSchreierFlowFwd d m c₀ c) x y

private lemma schreierFwd_eq_none_iff {d m : ℕ} (hm : 1 ≤ m) (hd : 0 < d)
    {a b : GadVert (2 * d) m} (hdep : gadDepth b = gadDepth a + 1) :
    schreierFwd hd a b = none ↔ ¬(gadGraph (2 * d) m hm).Adj a b := by
  induction a using gadVert_cases <;> induction b using gadVert_cases <;>
    first
    | (simp only [gadDepth_left, gadDepth_right, gadDepth_layer] at hdep; omega)
    | (rw [gadGraph_adj_left_layer, schreierFwd_left_layer]; split_ifs with h <;> simp [h])
    | (rw [gadGraph_adj_layer_right, schreierFwd_layer_right]; split_ifs with h <;> simp [h])
    | (rename_i l₁ j₁ l₂ j₂; simp only [gadDepth_layer] at hdep
       rw [gadGraph_adj_layer_layer, schreierFwd_layer_layer]
       rw [ite_eq_left (by omega : l₂.1 = l₁.1 + 1)]
       by_cases he : Even l₁.1
       · rw [ite_eq_left he]
         exact iff_of_false (by simp) (not_not.mpr (Or.inl ⟨he, by omega⟩))
       · rw [ite_eq_right he]
         by_cases hj : j₁ = j₂
         · rw [ite_eq_left hj]
           exact iff_of_false (by simp)
             (not_not.mpr (Or.inr (Or.inr (Or.inl
               ⟨Nat.not_even_iff_odd.mp he, by omega, hj⟩))))
         · rw [ite_eq_right hj]; refine iff_of_true rfl ?_
           rintro (⟨h1, _⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1, _⟩) <;>
             first | exact he h1 | exact hj h1 | omega)

lemma gadSchreierFlow_eq_zero_of_not_adj {d m : ℕ} (hm : 1 ≤ m) (c₀ c : Fin d)
    {x y : GadVert (2 * d) m} (hnot : ¬(gadGraph (2 * d) m hm).Adj x y) :
    gadSchreierFlow d m c₀ c x y = 0 := by
  dsimp only [gadSchreierFlow, gadSchreierFlowFwd]; split_ifs with h1 h2
  · rw [(schreierFwd_eq_none_iff hm c₀.pos h1).mpr hnot]
  · rw [(schreierFwd_eq_none_iff hm c₀.pos h2).mpr (fun h ↦ hnot h.symm), neg_zero]
  · rfl

lemma gadSchreierFlow_mem_neg_one_zero_one (d m : ℕ) (c₀ c : Fin d) (x y : GadVert (2 * d) m) :
    gadSchreierFlow d m c₀ c x y ∈ ({-1, 0, 1} : Set ℝ) := by
  have hfwd : ∀ a b : GadVert (2 * d) m, gadSchreierFlowFwd d m c₀ c a b ∈ ({-1, 0, 1} : Set ℝ) :=
    fun a b ↦ by
      dsimp only [gadSchreierFlowFwd]
      cases schreierFwd c₀.pos a b with
      | none => simp
      | some p => dsimp only; split_ifs <;> simp
  dsimp only [gadSchreierFlow]; split_ifs
  · exact hfwd x y
  · have hmem := hfwd y x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h | h <;> simp [h]
  · simp

lemma gadSchreierFlow_existsUnique_ne_zero {d m : ℕ} (hm : 1 ≤ m) (c₀ : Fin d)
    {x y : GadVert (2 * d) m} (hadj : (gadGraph (2 * d) m hm).Adj x y) :
    ∃! c : Fin d, gadSchreierFlow d m c₀ c x y ≠ 0 := by
  have aux : ∀ a b : GadVert (2 * d) m, (gadGraph (2 * d) m hm).Adj a b →
      gadDepth b = gadDepth a + 1 → ∃! c : Fin d, gadSchreierFlowFwd d m c₀ c a b ≠ 0 := by
    intro a b hab hdep
    have hne : schreierFwd c₀.pos a b ≠ none := by
      rw [ne_eq, schreierFwd_eq_none_iff hm c₀.pos hdep]; exact not_not.mpr hab
    obtain ⟨⟨r, dir⟩, hp⟩ := Option.ne_none_iff_exists'.mp hne
    refine ⟨Equiv.swap ⟨0, c₀.pos⟩ c₀ r, ?_, fun c' hc' ↦ ?_⟩
    · dsimp only [gadSchreierFlowFwd]; rw [hp]; dsimp only; rw [ite_eq_left rfl]
      cases dir <;> simp
    · dsimp only [gadSchreierFlowFwd] at hc'; rw [hp] at hc'; dsimp only at hc'
      by_cases heq : Equiv.swap ⟨0, c₀.pos⟩ c₀ r = c'
      · exact heq.symm
      · rw [ite_eq_right heq] at hc'; exact absurd rfl hc'
  dsimp only [gadSchreierFlow]
  rcases gadDepth_eq_of_adj hm hadj with h | h
  · simp_rw [ite_eq_left h]; exact aux x y hadj h
  · simp_rw [ite_eq_right (by omega : ¬gadDepth y = gadDepth x + 1), ite_eq_left h, neg_ne_zero]
    exact aux y x hadj.symm h

lemma gadSchreierFlow_mem_pm_one_of_ne_zero (d m : ℕ) (c₀ c : Fin d)
    {x y : GadVert (2 * d) m} (hne : gadSchreierFlow d m c₀ c x y ≠ 0) :
    gadSchreierFlow d m c₀ c x y ∈ ({1, -1} : Set ℝ) := by
  have hmem := gadSchreierFlow_mem_neg_one_zero_one d m c₀ c x y
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h | h | h
  · exact Or.inr h
  · exact absurd h hne
  · exact Or.inl h

private lemma gadSchreierFlowFwd_eq_iff {d m : ℕ} (c₀ c : Fin d) (x y : GadVert (2 * d) m)
    (s : Bool) :
    gadSchreierFlowFwd d m c₀ c x y = (if s then 1 else -1) ↔
      schreierFwd c₀.pos x y = some (Equiv.swap ⟨0, c₀.pos⟩ c₀ c, s) := by
  dsimp only [gadSchreierFlowFwd]
  cases schreierFwd c₀.pos x y with
  | none => cases s <;> norm_num
  | some p =>
    rcases p with ⟨r', b'⟩; dsimp only
    by_cases heq : Equiv.swap ⟨0, c₀.pos⟩ c₀ r' = c
    · have hr : r' = Equiv.swap ⟨0, c₀.pos⟩ c₀ c := by rw [← heq]; simp
      rw [ite_eq_left heq, Option.some.injEq, Prod.mk.injEq]
      cases s <;> cases b' <;> simp [hr] <;> norm_num
    · rw [ite_eq_right heq, Option.some.injEq, Prod.mk.injEq]
      refine ⟨fun h ↦ by cases s <;> norm_num at h, fun ⟨hr, _⟩ ↦ absurd ?_ heq⟩
      rw [hr]; simp

private lemma gadSchreierFlow_eq_pos_iff {d m : ℕ} (hm : 1 ≤ m) (c₀ c : Fin d)
    (x y : GadVert (2 * d) m) (s : Bool) :
    ((gadGraph (2 * d) m hm).Adj x y ∧ gadSchreierFlow d m c₀ c x y = if s then 1 else -1) ↔
      let r : Fin d := Equiv.swap ⟨0, c₀.pos⟩ c₀ c
      (gadDepth y = gadDepth x + 1 ∧ schreierFwd c₀.pos x y = some (r, s)) ∨
      (gadDepth x = gadDepth y + 1 ∧ schreierFwd c₀.pos y x = some (r, !s)) := by
  have hneg : ∀ z : ℝ, (-z = if s then 1 else -1) ↔ z = if !s then 1 else -1 := fun z ↦ by
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;>
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  constructor
  · rintro ⟨hadj, hflow⟩
    dsimp only [gadSchreierFlow] at hflow
    rcases gadDepth_eq_of_adj hm hadj with h | h
    · rw [ite_eq_left h, gadSchreierFlowFwd_eq_iff] at hflow; exact Or.inl ⟨h, hflow⟩
    · rw [ite_eq_right (by omega), ite_eq_left h, hneg, gadSchreierFlowFwd_eq_iff] at hflow
      exact Or.inr ⟨h, hflow⟩
  · rintro (⟨hdep, hp⟩ | ⟨hdep, hp⟩)
    · have hadj : (gadGraph (2 * d) m hm).Adj x y := by
        by_contra hnot
        have hn := (schreierFwd_eq_none_iff hm c₀.pos hdep).mpr hnot; simp [hn] at hp
      refine ⟨hadj, ?_⟩
      dsimp only [gadSchreierFlow]; rw [ite_eq_left hdep, gadSchreierFlowFwd_eq_iff]; exact hp
    · have hadj : (gadGraph (2 * d) m hm).Adj x y := SimpleGraph.Adj.symm <| by
        by_contra hnot
        have hn := (schreierFwd_eq_none_iff hm c₀.pos hdep).mpr hnot; simp [hn] at hp
      refine ⟨hadj, ?_⟩
      dsimp only [gadSchreierFlow]
      rw [ite_eq_right (by omega), ite_eq_left hdep, hneg, gadSchreierFlowFwd_eq_iff]; exact hp

private lemma schreierFwd_left_some {d m : ℕ} (hm : 1 ≤ m) (hd : 0 < d)
    {y : GadVert (2 * d) m} {p : Fin d × Bool}
    (h : gadDepth y = gadDepth (gadLeft (2 * d) m) + 1 ∧
      schreierFwd hd (gadLeft (2 * d) m) y = some p) :
    ∃ j : Fin (2 * d - 1), y = gadLayer ⟨0, by omega⟩ j ∧ matchCutPair hd j = p := by
  rcases h with ⟨hdep, hp⟩
  induction y using gadVert_cases with
  | hL => simp only [gadDepth_left] at hdep; omega
  | hR => simp only [gadDepth_left, gadDepth_right] at hdep; omega
  | hM l j =>
    rw [schreierFwd_left_layer] at hp
    split_ifs at hp with hl0; rw [Option.some.injEq] at hp
    exact ⟨j, by rw [gadLayer_inj]; exact ⟨Fin.ext hl0, rfl⟩, hp⟩

private lemma schreierFwd_right_some {d m : ℕ} (hm : 1 ≤ m) (hd : 0 < d)
    {x : GadVert (2 * d) m} {p : Fin d × Bool}
    (h : gadDepth (gadRight (2 * d) m) = gadDepth x + 1 ∧
      schreierFwd hd x (gadRight (2 * d) m) = some p) :
    ∃ j : Fin (2 * d - 1), x = gadLayer ⟨2 * m - 1, by omega⟩ j ∧ matchCutPair hd j = p := by
  rcases h with ⟨hdep, hp⟩
  induction x using gadVert_cases with
  | hL => simp only [gadDepth_left, gadDepth_right] at hdep; omega
  | hR => simp only [gadDepth_right] at hdep; omega
  | hM l j =>
    rw [schreierFwd_layer_right] at hp
    split_ifs at hp with htop; rw [Option.some.injEq] at hp
    exact ⟨j, by rw [gadLayer_inj]; exact ⟨Fin.ext htop, rfl⟩, hp⟩

private lemma schreierFwd_layer_fwd_some {d m : ℕ} (hd : 0 < d)
    {l : Fin (2 * m)} {j : Fin (2 * d - 1)} {y : GadVert (2 * d) m} {p : Fin d × Bool}
    (h : gadDepth y = gadDepth (gadLayer l j) + 1 ∧
      schreierFwd hd (gadLayer l j) y = some p) :
    (Even l.1 ∧ ∃ (hl1 : l.1 + 1 < 2 * m) (j₂ : Fin (2 * d - 1)),
      y = gadLayer ⟨l.1 + 1, hl1⟩ j₂ ∧ k22Pair hd j j₂ = p) ∨
    (¬Even l.1 ∧ y = (if htop : l.1 = 2 * m - 1 then gadRight (2 * d) m
      else gadLayer ⟨l.1 + 1, by omega⟩ j) ∧ matchCutPair hd j = p) := by
  rcases h with ⟨hdep, hp⟩
  induction y using gadVert_cases with
  | hL => simp only [gadDepth_left, gadDepth_layer] at hdep; omega
  | hR =>
    simp only [gadDepth_right, gadDepth_layer] at hdep; rw [schreierFwd_layer_right] at hp
    split_ifs at hp with htop; rw [Option.some.injEq] at hp
    exact Or.inr ⟨by rintro ⟨k, hk⟩; omega, by rw [dite_eq_left htop], hp⟩
  | hM l' j' =>
    simp only [gadDepth_layer] at hdep; rw [schreierFwd_layer_layer] at hp
    rw [ite_eq_left (by omega : l'.1 = l.1 + 1)] at hp
    by_cases he : Even l.1
    · rw [ite_eq_left he, Option.some.injEq] at hp
      exact Or.inl ⟨he, by omega, j', by
        rw [gadLayer_inj]; exact ⟨Fin.ext (by dsimp; omega), rfl⟩, hp⟩
    · rw [ite_eq_right he] at hp; split_ifs at hp with hj; rw [Option.some.injEq] at hp
      have htop : l.1 ≠ 2 * m - 1 := by omega
      exact Or.inr ⟨he, by
        rw [dite_eq_right htop, gadLayer_inj]; exact ⟨Fin.ext (by dsimp; omega), hj.symm⟩, hp⟩

private lemma schreierFwd_layer_bwd_some {d m : ℕ} (hd : 0 < d)
    {l : Fin (2 * m)} {j : Fin (2 * d - 1)} {x : GadVert (2 * d) m} {p : Fin d × Bool}
    (h : gadDepth (gadLayer l j) = gadDepth x + 1 ∧
      schreierFwd hd x (gadLayer l j) = some p) :
    (Even l.1 ∧ x = (if _h0 : l.1 = 0 then gadLeft (2 * d) m
      else gadLayer ⟨l.1 - 1, by omega⟩ j) ∧ matchCutPair hd j = p) ∨
    (¬Even l.1 ∧ ∃ (hlp : l.1 - 1 < 2 * m) (j₁ : Fin (2 * d - 1)),
      x = gadLayer ⟨l.1 - 1, hlp⟩ j₁ ∧ k22Pair hd j₁ j = p) := by
  rcases h with ⟨hdep, hp⟩
  induction x using gadVert_cases with
  | hL =>
    simp only [gadDepth_left, gadDepth_layer] at hdep; rw [schreierFwd_left_layer] at hp
    split_ifs at hp with h0; rw [Option.some.injEq] at hp
    exact Or.inl ⟨by rw [h0]; exact ⟨0, rfl⟩, by rw [dite_eq_left h0], hp⟩
  | hR => simp only [gadDepth_right, gadDepth_layer] at hdep; omega
  | hM l' j' =>
    simp only [gadDepth_layer] at hdep; rw [schreierFwd_layer_layer] at hp
    rw [ite_eq_left (by omega : l.1 = l'.1 + 1)] at hp
    by_cases he : Even l.1
    · have h0 : l.1 ≠ 0 := by omega
      have hodd' : ¬Even l'.1 := by rcases he with ⟨k, hk⟩; intro ⟨t, ht⟩; omega
      rw [ite_eq_right hodd'] at hp; split_ifs at hp with hj; rw [Option.some.injEq] at hp
      exact Or.inl ⟨he, by
        rw [dite_eq_right h0, gadLayer_inj]; exact ⟨Fin.ext (by dsimp; omega), hj⟩,
        by rw [← hj, hp]⟩
    · have he' : Even l'.1 := by
        rcases Nat.not_even_iff_odd.mp he with ⟨k, hk⟩; exact ⟨k, by omega⟩
      rw [ite_eq_left he', Option.some.injEq] at hp
      exact Or.inr ⟨he, by omega, j', by
        rw [gadLayer_inj]; exact ⟨Fin.ext (by dsimp; omega), rfl⟩, hp⟩

theorem gadSchreierFlow_layer_unique {d m : ℕ} (_hd : 2 ≤ d) (hm : 1 ≤ m)
    (c₀ c : Fin d) (l : Fin (2 * m)) (j : Fin (2 * d - 1)) (s : Bool) :
    ∃! y : GadVert (2 * d) m, (gadGraph (2 * d) m hm).Adj (gadLayer l j) y ∧
      gadSchreierFlow d m c₀ c (gadLayer l j) y = if s then 1 else -1 := by
  set r : Fin d := Equiv.swap ⟨0, c₀.pos⟩ c₀ c
  simp_rw [gadSchreierFlow_eq_pos_iff hm c₀ c (gadLayer l j) _ s]
  rcases Nat.even_or_odd l.1 with he | ho
  · have hl1 : l.1 + 1 < 2 * m := by rcases he with ⟨k, hk⟩; omega
    by_cases hmatch : (r, s) = ((matchCutPair c₀.pos j).1, !(matchCutPair c₀.pos j).2)
    · have hp : matchCutPair c₀.pos j = (r, !s) := by ext <;> simp_all
      let y₀ : GadVert (2 * d) m :=
        if h0 : l.1 = 0 then gadLeft (2 * d) m else gadLayer ⟨l.1 - 1, by omega⟩ j
      have hwit : gadDepth (gadLayer l j) = gadDepth y₀ + 1 ∧
          schreierFwd c₀.pos y₀ (gadLayer l j) = some (r, !s) := by
        dsimp only [y₀]; split_ifs with h0
        · rw [gadDepth_layer, gadDepth_left, schreierFwd_left_layer]
          exact ⟨by omega, by rw [ite_eq_left h0, hp]⟩
        · have hodd' : ¬Even (l.1 - 1) := by rcases he with ⟨k, hk⟩; intro ⟨t, ht⟩; omega
          rw [gadDepth_layer, gadDepth_layer, schreierFwd_layer_layer]
          exact ⟨by dsimp; omega, by
            rw [ite_eq_left (by dsimp; omega), ite_eq_right hodd', ite_eq_left rfl, hp]⟩
      refine ⟨y₀, Or.inr hwit, fun y hy ↦ ?_⟩
      rcases hy with hf | hb
      · rcases schreierFwd_layer_fwd_some c₀.pos hf with ⟨_, _, j₂, _, hj₂⟩ | ⟨hbad, _⟩
        · exfalso; have hbad := (k22Pair_eq_iff c₀.pos j j₂ r s).mp hj₂
          split_ifs at hbad with hrt
          · have hs2 : !(matchCutPair c₀.pos j).2 = true :=
              (congrArg Prod.snd hmatch).symm.trans hrt.2
            exact matchCutPair_ne_zero_false c₀.pos j
              ⟨(congrArg (fun p ↦ p.1.1) hmatch).symm.trans hrt.1, by
                cases hm2 : (matchCutPair c₀.pos j).2 <;> simp_all⟩
          · exact hbad.2 hmatch
        · exact absurd he hbad
      · rcases schreierFwd_layer_bwd_some c₀.pos hb with ⟨_, hy', _⟩ | ⟨hbad, _⟩
        · exact hy'
        · exact absurd he hbad
    · obtain ⟨j₂, hj₂, hj₂_uniq⟩ := k22Pair_existsUnique_right c₀.pos j r s hmatch
      have hwit : gadDepth (gadLayer ⟨l.1 + 1, hl1⟩ j₂) = gadDepth (gadLayer l j) + 1 ∧
          schreierFwd c₀.pos (gadLayer l j) (gadLayer ⟨l.1 + 1, hl1⟩ j₂) = some (r, s) := by
        rw [gadDepth_layer, gadDepth_layer, schreierFwd_layer_layer]
        exact ⟨rfl, by rw [ite_eq_left rfl, ite_eq_left he, hj₂]⟩
      refine ⟨gadLayer ⟨l.1 + 1, hl1⟩ j₂, Or.inl hwit, fun y hy ↦ ?_⟩
      rcases hy with hf | hb
      · rcases schreierFwd_layer_fwd_some c₀.pos hf with ⟨_, _, j₂', hy', hj₂'⟩ | ⟨hbad, _⟩
        · rw [hy', gadLayer_inj]; exact ⟨rfl, hj₂_uniq j₂' hj₂'⟩
        · exact absurd he hbad
      · rcases schreierFwd_layer_bwd_some c₀.pos hb with ⟨_, _, hm'⟩ | ⟨hbad, _⟩
        · exfalso; apply hmatch
          have h1 : (matchCutPair c₀.pos j).1 = r := congrArg Prod.fst hm'
          have h2 : (matchCutPair c₀.pos j).2 = !s := congrArg Prod.snd hm'
          exact Prod.ext h1.symm (by simp [h2])
        · exact absurd he hbad
  · have hodd := Nat.not_even_iff_odd.mpr ho
    rcases ho with ⟨k, hk⟩
    have hl_lt := l.isLt
    have hlprev : l.1 - 1 < 2 * m := by omega
    by_cases hmatch : (r, s) = matchCutPair c₀.pos j
    · let y₀ : GadVert (2 * d) m :=
        if htop : l.1 = 2 * m - 1 then gadRight (2 * d) m else gadLayer ⟨l.1 + 1, by omega⟩ j
      have hwit : gadDepth y₀ = gadDepth (gadLayer l j) + 1 ∧
          schreierFwd c₀.pos (gadLayer l j) y₀ = some (r, s) := by
        dsimp only [y₀]; split_ifs with htop
        · rw [gadDepth_right, gadDepth_layer, schreierFwd_layer_right]
          exact ⟨by omega, by rw [ite_eq_left htop, hmatch]⟩
        · rw [gadDepth_layer, gadDepth_layer, schreierFwd_layer_layer]
          exact ⟨rfl, by rw [ite_eq_left rfl, ite_eq_right hodd, ite_eq_left rfl, hmatch]⟩
      refine ⟨y₀, Or.inl hwit, fun y hy ↦ ?_⟩
      rcases hy with hf | hb
      · rcases schreierFwd_layer_fwd_some c₀.pos hf with ⟨hbad, _⟩ | ⟨_, hy', _⟩
        · exact absurd hbad hodd
        · exact hy'
      · rcases schreierFwd_layer_bwd_some c₀.pos hb with ⟨hbad, _⟩ | ⟨_, _, j₁, _, hj₁⟩
        · exact absurd hbad hodd
        · exfalso; rw [k22Pair_symm] at hj₁
          have hbad := (k22Pair_eq_iff c₀.pos j j₁ r (!s)).mp hj₁
          split_ifs at hbad with hrt
          · have hs2 : (matchCutPair c₀.pos j).2 = false := by
              rw [← congrArg Prod.snd hmatch]; cases s <;> simp_all
            exact matchCutPair_ne_zero_false c₀.pos j
              ⟨(congrArg (fun p ↦ p.1.1) hmatch).symm.trans hrt.1, hs2⟩
          · have h1 : r = (matchCutPair c₀.pos j).1 := congrArg Prod.fst hmatch
            have h2 : s = (matchCutPair c₀.pos j).2 := congrArg Prod.snd hmatch
            exact hbad.2 (Prod.ext h1 (congrArg not h2))
    · have hmatch' : (r, !s) ≠ ((matchCutPair c₀.pos j).1, !(matchCutPair c₀.pos j).2) := by
        intro h
        have h1 : r = (matchCutPair c₀.pos j).1 := congrArg Prod.fst h
        have h2 : (!s) = !(matchCutPair c₀.pos j).2 := congrArg Prod.snd h
        exact hmatch (Prod.ext h1 (by
          revert h2; cases s <;> cases (matchCutPair c₀.pos j).2 <;> simp))
      obtain ⟨j₁, hj₁, hj₁_uniq⟩ := k22Pair_existsUnique_left c₀.pos j r (!s) hmatch'
      have hwit : gadDepth (gadLayer l j) = gadDepth (gadLayer ⟨l.1 - 1, hlprev⟩ j₁) + 1 ∧
          schreierFwd c₀.pos (gadLayer ⟨l.1 - 1, hlprev⟩ j₁) (gadLayer l j) = some (r, !s) := by
        have he' : Even (l.1 - 1) := ⟨k, by omega⟩
        rw [gadDepth_layer, gadDepth_layer, schreierFwd_layer_layer]
        exact ⟨by dsimp; omega, by rw [ite_eq_left (by dsimp; omega), ite_eq_left he', hj₁]⟩
      refine ⟨gadLayer ⟨l.1 - 1, hlprev⟩ j₁, Or.inr hwit, fun y hy ↦ ?_⟩
      rcases hy with hf | hb
      · rcases schreierFwd_layer_fwd_some c₀.pos hf with ⟨hbad, _⟩ | ⟨_, _, hm'⟩
        · exact absurd hbad hodd
        · exact absurd hm'.symm hmatch
      · rcases schreierFwd_layer_bwd_some c₀.pos hb with ⟨hbad, _⟩ | ⟨_, _, j₁', hy', hj₁'⟩
        · exact absurd hbad hodd
        · rw [hy', gadLayer_inj]; exact ⟨rfl, hj₁_uniq j₁' hj₁'⟩

theorem gadSchreierFlow_layer_out_unique {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (c₀ c : Fin d) (l : Fin (2 * m)) (j : Fin (2 * d - 1)) :
    ∃! y : GadVert (2 * d) m, (gadGraph (2 * d) m hm).Adj (gadLayer l j) y ∧
      gadSchreierFlow d m c₀ c (gadLayer l j) y = 1 :=
  gadSchreierFlow_layer_unique hd hm c₀ c l j true

theorem gadSchreierFlow_layer_in_unique {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (c₀ c : Fin d) (l : Fin (2 * m)) (j : Fin (2 * d - 1)) :
    ∃! y : GadVert (2 * d) m, (gadGraph (2 * d) m hm).Adj (gadLayer l j) y ∧
      gadSchreierFlow d m c₀ c (gadLayer l j) y = -1 :=
  gadSchreierFlow_layer_unique hd hm c₀ c l j false

private lemma gadSchreierFlow_left_unique_aux {d m : ℕ} (hm : 1 ≤ m) (c₀ c : Fin d) (s : Bool)
    (hs : s = false → c ≠ c₀) :
    ∃! y : GadVert (2 * d) m, (gadGraph (2 * d) m hm).Adj (gadLeft (2 * d) m) y ∧
      gadSchreierFlow d m c₀ c (gadLeft (2 * d) m) y = if s then 1 else -1 := by
  set r : Fin d := Equiv.swap ⟨0, c₀.pos⟩ c₀ c
  have hne : ¬(r.1 = 0 ∧ s = false) := fun ⟨h0, hsf⟩ ↦
    hs hsf ((Equiv.swap ⟨0, c₀.pos⟩ c₀).injective (by
      change r = Equiv.swap ⟨0, c₀.pos⟩ c₀ c₀
      rw [Equiv.swap_apply_right]; exact Fin.ext h0))
  simp_rw [gadSchreierFlow_eq_pos_iff hm c₀ c (gadLeft (2 * d) m) _ s]
  obtain ⟨j, hj, hj_uniq⟩ := matchCutPair_surj c₀.pos r s hne
  refine ⟨gadLayer ⟨0, by omega⟩ j,
    Or.inl ⟨by simp, by rw [schreierFwd_left_layer, ite_eq_left rfl, hj]⟩, fun y hy ↦ ?_⟩
  rcases hy with hf | ⟨hdep, _⟩
  · obtain ⟨j', hy', hj'⟩ := schreierFwd_left_some hm c₀.pos hf
    rw [hy', gadLayer_inj]; exact ⟨rfl, hj_uniq j' hj'⟩
  · rw [gadDepth_left] at hdep; omega

theorem gadSchreierFlow_left_out_unique {d m : ℕ} (hm : 1 ≤ m) (c₀ c : Fin d) :
    ∃! y : GadVert (2 * d) m, (gadGraph (2 * d) m hm).Adj (gadLeft (2 * d) m) y ∧
      gadSchreierFlow d m c₀ c (gadLeft (2 * d) m) y = 1 :=
  gadSchreierFlow_left_unique_aux hm c₀ c true (by simp)

theorem gadSchreierFlow_left_in_eq_zero {d m : ℕ} (hm : 1 ≤ m) (c₀ : Fin d)
    (y : GadVert (2 * d) m) :
    gadSchreierFlow d m c₀ c₀ (gadLeft (2 * d) m) y ≠ -1 := by
  intro h
  have hadj : (gadGraph (2 * d) m hm).Adj (gadLeft (2 * d) m) y := by
    by_contra hn; have := gadSchreierFlow_eq_zero_of_not_adj hm c₀ c₀ hn; linarith
  rcases (gadSchreierFlow_eq_pos_iff hm c₀ c₀ (gadLeft (2 * d) m) y false).mp ⟨hadj, h⟩ with
    hf | ⟨hdep, _⟩
  · obtain ⟨j, _, hj⟩ := schreierFwd_left_some hm c₀.pos hf
    rw [Equiv.swap_apply_right] at hj
    exact matchCutPair_ne_zero_false c₀.pos j ⟨congrArg (fun p ↦ p.1.1) hj, congrArg Prod.snd hj⟩
  · rw [gadDepth_left] at hdep; omega

theorem gadSchreierFlow_left_in_unique {d m : ℕ} (hm : 1 ≤ m) {c₀ c : Fin d} (hc : c ≠ c₀) :
    ∃! y : GadVert (2 * d) m, (gadGraph (2 * d) m hm).Adj (gadLeft (2 * d) m) y ∧
      gadSchreierFlow d m c₀ c (gadLeft (2 * d) m) y = -1 :=
  gadSchreierFlow_left_unique_aux hm c₀ c false (fun _ ↦ hc)

private lemma gadSchreierFlow_right_unique_aux {d m : ℕ} (hm : 1 ≤ m) (c₀ c : Fin d) (s : Bool)
    (hs : s = true → c ≠ c₀) :
    ∃! y : GadVert (2 * d) m, (gadGraph (2 * d) m hm).Adj (gadRight (2 * d) m) y ∧
      gadSchreierFlow d m c₀ c (gadRight (2 * d) m) y = if s then 1 else -1 := by
  set r : Fin d := Equiv.swap ⟨0, c₀.pos⟩ c₀ c
  have hne : ¬(r.1 = 0 ∧ (!s) = false) := fun ⟨h0, hsf⟩ ↦
    hs (by cases s <;> simp_all) ((Equiv.swap ⟨0, c₀.pos⟩ c₀).injective
      (by change r = Equiv.swap ⟨0, c₀.pos⟩ c₀ c₀; rw [Equiv.swap_apply_right]; exact Fin.ext h0))
  simp_rw [gadSchreierFlow_eq_pos_iff hm c₀ c (gadRight (2 * d) m) _ s]
  obtain ⟨j, hj, hj_uniq⟩ := matchCutPair_surj c₀.pos r (!s) hne
  refine ⟨gadLayer ⟨2 * m - 1, by omega⟩ j,
    Or.inr ⟨by rw [gadDepth_right, gadDepth_layer]; dsimp; omega,
      by rw [schreierFwd_layer_right, ite_eq_left rfl, hj]⟩, fun y hy ↦ ?_⟩
  rcases hy with ⟨hdep, _⟩ | hb
  · have := gadDepth_le y; rw [gadDepth_right] at hdep; omega
  · obtain ⟨j', hy', hj'⟩ := schreierFwd_right_some hm c₀.pos hb
    rw [hy', gadLayer_inj]; exact ⟨rfl, hj_uniq j' hj'⟩

theorem gadSchreierFlow_right_in_unique {d m : ℕ} (hm : 1 ≤ m) (c₀ c : Fin d) :
    ∃! y : GadVert (2 * d) m, (gadGraph (2 * d) m hm).Adj (gadRight (2 * d) m) y ∧
      gadSchreierFlow d m c₀ c (gadRight (2 * d) m) y = -1 :=
  gadSchreierFlow_right_unique_aux hm c₀ c false (by simp)

theorem gadSchreierFlow_right_out_eq_zero {d m : ℕ} (hm : 1 ≤ m) (c₀ : Fin d)
    (y : GadVert (2 * d) m) :
    gadSchreierFlow d m c₀ c₀ (gadRight (2 * d) m) y ≠ 1 := by
  intro h
  have hadj : (gadGraph (2 * d) m hm).Adj (gadRight (2 * d) m) y := by
    by_contra hn; have := gadSchreierFlow_eq_zero_of_not_adj hm c₀ c₀ hn; linarith
  rcases (gadSchreierFlow_eq_pos_iff hm c₀ c₀ (gadRight (2 * d) m) y true).mp ⟨hadj, h⟩ with
    ⟨hdep, _⟩ | hb
  · have := gadDepth_le y; rw [gadDepth_right] at hdep; omega
  · obtain ⟨j, _, hj⟩ := schreierFwd_right_some hm c₀.pos hb
    rw [Equiv.swap_apply_right] at hj
    exact matchCutPair_ne_zero_false c₀.pos j ⟨congrArg (fun p ↦ p.1.1) hj, congrArg Prod.snd hj⟩

theorem gadSchreierFlow_right_out_unique {d m : ℕ} (hm : 1 ≤ m) {c₀ c : Fin d} (hc : c ≠ c₀) :
    ∃! y : GadVert (2 * d) m, (gadGraph (2 * d) m hm).Adj (gadRight (2 * d) m) y ∧
      gadSchreierFlow d m c₀ c (gadRight (2 * d) m) y = 1 :=
  gadSchreierFlow_right_unique_aux hm c₀ c true (fun _ ↦ hc)

private lemma sum_eq_of_unique_pos_neg {V : Type*} [Fintype V]
    (f : V → ℝ) (hf : ∀ y, f y ∈ ({-1, 0, 1} : Set ℝ))
    (y₁ y₂ : V) (hy₁ : f y₁ = 1 ∧ ∀ y, f y = 1 → y = y₁)
    (hy₂ : f y₂ = -1 ∧ ∀ y, f y = -1 → y = y₂) :
    ∑ y : V, f y = 0 := by
  classical
  have hne : y₁ ≠ y₂ := fun h ↦ by linarith [hy₁.1, hy₂.1, congrArg f h]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ y₁),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y₂⟩)]
  have hz : ∑ y ∈ (Finset.univ.erase y₁).erase y₂, f y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      have hm := hf y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h | h | h
      · exact absurd (hy₂.2 y h) (Finset.ne_of_mem_erase hy)
      · exact h
      · exact absurd (hy₁.2 y h) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy))
  rw [hy₁.1, hy₂.1, hz]; ring

private lemma sum_eq_of_unique_val {V : Type*} [Fintype V]
    (f : V → ℝ) (hf : ∀ y, f y ∈ ({-1, 0, 1} : Set ℝ)) (v : ℝ)
    (y₀ : V) (hy₀ : f y₀ = v) (huniq : ∀ y, f y = v → y = y₀) (hno : ∀ y, f y ≠ -v) :
    ∑ y : V, f y = v := by
  have hv : v = 1 ∨ v = -1 := by
    have hm := hf y₀; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h
    · exact Or.inr (hy₀.symm.trans h)
    · exfalso; exact hno y₀ (by linarith)
    · exact Or.inl (hy₀.symm.trans h)
  rw [Finset.sum_eq_single y₀]
  · exact hy₀
  · intro y _ hy
    have hm := hf y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h
    · rcases hv with rfl | rfl
      · exact absurd h (hno y)
      · exact absurd (huniq y h) hy
    · exact h
    · rcases hv with rfl | rfl
      · exact absurd (huniq y h) hy
      · exact absurd (by rw [h]; norm_num) (hno y)
  · intro h; exact absurd (Finset.mem_univ y₀) h

private lemma flow_sum_zero_of_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : V → V → ℝ) (hf : ∀ x y, f x y ∈ ({-1, 0, 1} : Set ℝ))
    (hz : ∀ {x y}, ¬G.Adj x y → f x y = 0) {x : V}
    (h1 : ∃! y, G.Adj x y ∧ f x y = 1) (h2 : ∃! y, G.Adj x y ∧ f x y = -1) :
    ∑ y : V, f x y = 0 := by
  obtain ⟨y₁, ⟨_, hy₁⟩, hu₁⟩ := h1; obtain ⟨y₂, ⟨_, hy₂⟩, hu₂⟩ := h2
  exact sum_eq_of_unique_pos_neg _ (hf x) y₁ y₂
    ⟨hy₁, fun y hy ↦ hu₁ y ⟨by_contra fun hn ↦ by linarith [hz hn], hy⟩⟩
    ⟨hy₂, fun y hy ↦ hu₂ y ⟨by_contra fun hn ↦ by linarith [hz hn], hy⟩⟩

private lemma flow_sum_val_of_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : V → V → ℝ) (hf : ∀ x y, f x y ∈ ({-1, 0, 1} : Set ℝ))
    (hz : ∀ {x y}, ¬G.Adj x y → f x y = 0) {x : V} {v : ℝ} (hv : v ≠ 0)
    (h1 : ∃! y, G.Adj x y ∧ f x y = v) (hno : ∀ y, f x y ≠ -v) :
    ∑ y : V, f x y = v := by
  obtain ⟨y₀, ⟨_, hy₀⟩, hu⟩ := h1
  exact sum_eq_of_unique_val _ (hf x) v y₀ hy₀
    (fun y hy ↦ hu y ⟨by_contra fun hn ↦ hv (hy.symm.trans (hz hn)), hy⟩) hno

theorem gadSchreierFlow_layer_sum {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (c₀ c : Fin d) (l : Fin (2 * m)) (j : Fin (2 * d - 1)) :
    ∑ y : GadVert (2 * d) m, gadSchreierFlow d m c₀ c (gadLayer l j) y = 0 :=
  flow_sum_zero_of_unique (gadSchreierFlow d m c₀ c)
    (gadSchreierFlow_mem_neg_one_zero_one d m c₀ c) (gadSchreierFlow_eq_zero_of_not_adj hm c₀ c)
    (gadSchreierFlow_layer_out_unique hd hm c₀ c l j)
    (gadSchreierFlow_layer_in_unique hd hm c₀ c l j)

theorem gadSchreierFlow_left_sum {d m : ℕ} (hm : 1 ≤ m) (c₀ c : Fin d) :
    ∑ y : GadVert (2 * d) m, gadSchreierFlow d m c₀ c (gadLeft (2 * d) m) y =
      if c = c₀ then 1 else 0 := by
  by_cases hc : c = c₀
  · subst hc; rw [ite_eq_left rfl]
    exact flow_sum_val_of_unique (gadSchreierFlow d m c c)
      (gadSchreierFlow_mem_neg_one_zero_one d m c c) (gadSchreierFlow_eq_zero_of_not_adj hm c c)
      one_ne_zero (gadSchreierFlow_left_out_unique hm c c) (gadSchreierFlow_left_in_eq_zero hm c)
  · rw [ite_eq_right hc]
    exact flow_sum_zero_of_unique (gadSchreierFlow d m c₀ c)
      (gadSchreierFlow_mem_neg_one_zero_one d m c₀ c) (gadSchreierFlow_eq_zero_of_not_adj hm c₀ c)
      (gadSchreierFlow_left_out_unique hm c₀ c) (gadSchreierFlow_left_in_unique hm hc)

theorem gadSchreierFlow_right_sum {d m : ℕ} (hm : 1 ≤ m) (c₀ c : Fin d) :
    ∑ y : GadVert (2 * d) m, gadSchreierFlow d m c₀ c (gadRight (2 * d) m) y =
      if c = c₀ then -1 else 0 := by
  by_cases hc : c = c₀
  · subst hc; rw [ite_eq_left rfl]
    exact flow_sum_val_of_unique (gadSchreierFlow d m c c)
      (gadSchreierFlow_mem_neg_one_zero_one d m c c) (gadSchreierFlow_eq_zero_of_not_adj hm c c)
      (by norm_num) (gadSchreierFlow_right_in_unique hm c c)
      (by simpa using gadSchreierFlow_right_out_eq_zero hm c)
  · rw [ite_eq_right hc]
    exact flow_sum_zero_of_unique (gadSchreierFlow d m c₀ c)
      (gadSchreierFlow_mem_neg_one_zero_one d m c₀ c) (gadSchreierFlow_eq_zero_of_not_adj hm c₀ c)
      (gadSchreierFlow_right_out_unique hm hc) (gadSchreierFlow_right_in_unique hm c₀ c)

/-- On even-to-odd adjacent layers, `gadSchreierFlow` depends only on `c₀`, `c`, `j₁`, `j₂`, and
is independent of the block index `l₁`. -/
lemma gadSchreierFlow_layer_layer_even_eq {d m : ℕ} (c₀ c : Fin d)
    {l₁ l₂ l₁' l₂' : Fin (2 * m)} (he : Even l₁.1) (hl : l₂.1 = l₁.1 + 1)
    (he' : Even l₁'.1) (hl' : l₂'.1 = l₁'.1 + 1) (j₁ j₂ : Fin (2 * d - 1)) :
    gadSchreierFlow d m c₀ c (gadLayer l₁ j₁) (gadLayer l₂ j₂) =
      gadSchreierFlow d m c₀ c (gadLayer l₁' j₁) (gadLayer l₂' j₂) := by
  dsimp only [gadSchreierFlow, gadSchreierFlowFwd]
  simp only [gadDepth_layer, hl, hl', ↓reduceIte, schreierFwd_layer_layer, he, he']

end SchreierDecoration

end Papers.arxiv_2512_17071
