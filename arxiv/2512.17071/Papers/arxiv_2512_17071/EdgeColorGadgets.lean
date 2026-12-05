module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Papers.arxiv_2512_17071.Gadgets

import Mathlib.Data.ZMod.Basic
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
# Proper Edge-Coloring Gadgets

Formalizes the proper `d`-edge coloring `gadEdgeColor` on `gadGraph d m hm` from Kun–Tóth
(`arXiv:2512.17071`, `\label{subsec:edge_coloring}`), showing properness, omission of target color
`c₀` at both `gadLeft` and `gadRight`, appearance of every non-`c₀` color at `gadLeft` and
`gadRight`, and appearance of all `d` colors at every internal layer vertex. Proven under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section ProperEdgeColoring

private def nzZMod {d : ℕ} (j : Fin (d - 1)) : ZMod d := ((j.1 + 1 : ℕ) : ZMod d)

private lemma nzZMod_ne_zero {d : ℕ} (j : Fin (d - 1)) : nzZMod j ≠ 0 := by
  have : NeZero d := ⟨by have := j.isLt; omega⟩
  intro h; have hv := congrArg ZMod.val h
  rw [nzZMod, ZMod.val_natCast_of_lt (by have := j.isLt; omega), ZMod.val_zero] at hv; omega

private lemma nzZMod_inj {d : ℕ} : Function.Injective (nzZMod (d := d)) := by
  intro j₁ j₂ h; have : NeZero d := ⟨by have := j₁.isLt; omega⟩
  have hv := congrArg ZMod.val h
  rw [nzZMod, nzZMod, ZMod.val_natCast_of_lt (by have := j₁.isLt; omega),
    ZMod.val_natCast_of_lt (by have := j₂.isLt; omega)] at hv
  exact Fin.ext (by omega)

private lemma exists_nzZMod_eq_of_ne_zero {d : ℕ} (hd : 0 < d) {z : ZMod d} (hz : z ≠ 0) :
    ∃ j : Fin (d - 1), nzZMod j = z := by
  have : NeZero d := ⟨by omega⟩
  have hz0 : z.val ≠ 0 := fun h ↦ hz (by rw [← ZMod.natCast_zmod_val z, h, Nat.cast_zero])
  have hlt := ZMod.val_lt z
  refine ⟨⟨z.val - 1, by omega⟩, ?_⟩
  simp only [nzZMod, Nat.sub_add_cancel (Nat.pos_of_ne_zero hz0), ZMod.natCast_zmod_val]

private def rawEdgeColor (d m : ℕ) (x y : GadVert d m) : ZMod d :=
  match x, y with
  | Sum.inl (), Sum.inr (Sum.inr (_, j)) => nzZMod j
  | Sum.inr (Sum.inr (_, j)), Sum.inl () => nzZMod j
  | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (_, j)) => nzZMod j
  | Sum.inr (Sum.inr (_, j)), Sum.inr (Sum.inl ()) => nzZMod j
  | Sum.inr (Sum.inr (l₁, j₁)), Sum.inr (Sum.inr (l₂, j₂)) =>
      if l₂.1 = l₁.1 + 1 then (if Even l₁.1 then nzZMod j₁ + nzZMod j₂ else nzZMod j₁)
      else (if Even l₂.1 then nzZMod j₁ + nzZMod j₂ else nzZMod j₁)
  | _, _ => 0

private lemma rawEdgeColor_symm {d m : ℕ} (hm : 1 ≤ m) {x y : GadVert d m}
    (h : (gadGraph d m hm).Adj x y) : rawEdgeColor d m y x = rawEdgeColor d m x y := by
  induction x using gadVert_cases <;> induction y using gadVert_cases <;>
    first
    | exact absurd h (gadGraph_adj_left_left hm) | exact absurd h (gadGraph_adj_left_right hm)
    | exact absurd h (gadGraph_adj_right_left hm) | exact absurd h (gadGraph_adj_right_right hm)
    | (simp [gadLeft_def, gadRight_def, gadLayer_def, rawEdgeColor]; done)
    | (rw [gadGraph_adj_layer_layer] at h; rw [gadLayer_def, gadLayer_def]
       dsimp [rawEdgeColor]
       rcases h with ⟨he, hl⟩ | ⟨he, hl⟩ | ⟨ho, hl, hj⟩ | ⟨ho, hl, hj⟩
       · rw [ite_eq_right (by omega), ite_eq_left he, ite_eq_left hl, ite_eq_left he, add_comm]
       · rw [ite_eq_left hl, ite_eq_left he, ite_eq_right (by omega), ite_eq_left he, add_comm]
       · rw [ite_eq_right (by omega), ite_eq_right (Nat.not_even_iff_odd.mpr ho), ite_eq_left hl,
           ite_eq_right (Nat.not_even_iff_odd.mpr ho), hj]
       · rw [ite_eq_left hl, ite_eq_right (Nat.not_even_iff_odd.mpr ho),
           ite_eq_right (by omega), ite_eq_right (Nat.not_even_iff_odd.mpr ho), hj])

/-- Proper `d`-edge coloring on `gadGraph d m hm` omitting target color `c₀` at both endpoints:
matching edges receive `nz j`, `K_{d-1, d-1}` edges receive `nz j₁ + nz j₂` in `ZMod d`, and
colors are conjugated by `Equiv.swap 0 c₀`. -/
def gadEdgeColor (d m : ℕ) (hm : 1 ≤ m) (c₀ : Fin d) :
    (gadGraph d m hm).EdgeLabeling (Fin d) :=
  have : NeZero d := ⟨by have := c₀.pos; omega⟩
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦ Equiv.swap ⟨0, c₀.pos⟩ c₀ ⟨(rawEdgeColor d m x y).val, ZMod.val_lt _⟩)
    (fun x y h ↦ by simp [rawEdgeColor_symm hm h.symm])

private lemma gadEdgeColor_get_eq {d m : ℕ} (hm : 1 ≤ m) (c₀ : Fin d)
    (x y : GadVert d m) (h : (gadGraph d m hm).Adj x y) :
    (gadEdgeColor d m hm c₀).get x y h =
      Equiv.swap ⟨0, c₀.pos⟩ c₀
        ⟨(rawEdgeColor d m x y).val, @ZMod.val_lt d ⟨by have := c₀.pos; omega⟩ _⟩ := by rfl

lemma gadEdgeColor_get_left_layer {d m : ℕ} (hm : 1 ≤ m) (c₀ : Fin d)
    (l : Fin (2 * m)) (j : Fin (d - 1))
    (h : (gadGraph d m hm).Adj (gadLeft d m) (gadLayer l j)) :
    (gadEdgeColor d m hm c₀).get (gadLeft d m) (gadLayer l j) h =
      Equiv.swap ⟨0, c₀.pos⟩ c₀ ⟨j.1 + 1, by have := j.isLt; omega⟩ := by
  have : NeZero d := ⟨by have := c₀.pos; omega⟩
  rw [gadEdgeColor_get_eq]; congr 1; apply Fin.ext; dsimp
  have hraw : rawEdgeColor d m (gadLeft d m) (gadLayer l j) = nzZMod j := by
    rw [gadLeft_def, gadLayer_def]; rfl
  rw [hraw, nzZMod, ZMod.val_natCast_of_lt (by have := j.isLt; omega)]

lemma gadEdgeColor_get_right_layer {d m : ℕ} (hm : 1 ≤ m) (c₀ : Fin d)
    (l : Fin (2 * m)) (j : Fin (d - 1))
    (h : (gadGraph d m hm).Adj (gadRight d m) (gadLayer l j)) :
    (gadEdgeColor d m hm c₀).get (gadRight d m) (gadLayer l j) h =
      Equiv.swap ⟨0, c₀.pos⟩ c₀ ⟨j.1 + 1, by have := j.isLt; omega⟩ := by
  have : NeZero d := ⟨by have := c₀.pos; omega⟩
  rw [gadEdgeColor_get_eq]; congr 1; apply Fin.ext; dsimp
  have hraw : rawEdgeColor d m (gadRight d m) (gadLayer l j) = nzZMod j := by
    rw [gadRight_def, gadLayer_def]; rfl
  rw [hraw, nzZMod, ZMod.val_natCast_of_lt (by have := j.isLt; omega)]

lemma gadEdgeColor_get_layer_layer_even {d m : ℕ} (hm : 1 ≤ m) (c₀ : Fin d)
    {l₁ l₂ : Fin (2 * m)} (he : Even l₁.1) (hl : l₂.1 = l₁.1 + 1) (j₁ j₂ : Fin (d - 1))
    (h : (gadGraph d m hm).Adj (gadLayer l₁ j₁) (gadLayer l₂ j₂)) :
    (gadEdgeColor d m hm c₀).get (gadLayer l₁ j₁) (gadLayer l₂ j₂) h =
      Equiv.swap ⟨0, c₀.pos⟩ c₀ ⟨(j₁.1 + 1 + (j₂.1 + 1)) % d, Nat.mod_lt _ c₀.pos⟩ := by
  have : NeZero d := ⟨by have := c₀.pos; omega⟩
  rw [gadEdgeColor_get_eq]; congr 1; apply Fin.ext; dsimp
  have hraw : rawEdgeColor d m (gadLayer l₁ j₁) (gadLayer l₂ j₂) =
      ((j₁.1 + 1 + (j₂.1 + 1) : ℕ) : ZMod d) := by
    rw [gadLayer_def, gadLayer_def]; dsimp only [rawEdgeColor]
    rw [ite_eq_left hl, ite_eq_left he, nzZMod, nzZMod, ← Nat.cast_add]
  rw [hraw, ZMod.val_natCast]

lemma gadEdgeColor_get_layer_layer_odd {d m : ℕ} (hm : 1 ≤ m) (c₀ : Fin d)
    {l₁ l₂ : Fin (2 * m)} (ho : Odd l₁.1) (hl : l₂.1 = l₁.1 + 1) (j : Fin (d - 1))
    (h : (gadGraph d m hm).Adj (gadLayer l₁ j) (gadLayer l₂ j)) :
    (gadEdgeColor d m hm c₀).get (gadLayer l₁ j) (gadLayer l₂ j) h =
      Equiv.swap ⟨0, c₀.pos⟩ c₀ ⟨j.1 + 1, by have := j.isLt; omega⟩ := by
  have : NeZero d := ⟨by have := c₀.pos; omega⟩
  rw [gadEdgeColor_get_eq]; congr 1; apply Fin.ext; dsimp
  have hraw : rawEdgeColor d m (gadLayer l₁ j) (gadLayer l₂ j) = nzZMod j := by
    rw [gadLayer_def, gadLayer_def]; dsimp only [rawEdgeColor]
    rw [ite_eq_left hl, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
  rw [hraw, nzZMod, ZMod.val_natCast_of_lt (by have := j.isLt; omega)]

private noncomputable def gadMatchNbr {d m : ℕ} (l : Fin (2 * m)) (j : Fin (d - 1)) :
    GadVert d m :=
  if Even l.1 then
    (if _ : l.1 = 0 then gadLeft d m else gadLayer ⟨l.1 - 1, by omega⟩ j)
  else
    (if _ : l.1 = 2 * m - 1 then gadRight d m else gadLayer ⟨l.1 + 1, by omega⟩ j)

private lemma gadLayer_adj_split {d m : ℕ} (hm : 1 ≤ m) (l : Fin (2 * m))
    (j : Fin (d - 1)) {w : GadVert d m} (hw : (gadGraph d m hm).Adj (gadLayer l j) w) :
    (w = gadMatchNbr l j ∧ rawEdgeColor d m (gadLayer l j) w = nzZMod j) ∨
      (∃ (l' : Fin (2 * m)) (j' : Fin (d - 1)),
        l'.1 = (if Even l.1 then l.1 + 1 else l.1 - 1) ∧ w = gadLayer l' j' ∧
        rawEdgeColor d m (gadLayer l j) w = nzZMod j + nzZMod j') := by
  induction w using gadVert_cases with
  | hL =>
    rw [gadGraph_adj_layer_left] at hw; have he : Even l.1 := by rw [hw]; exact ⟨0, rfl⟩
    exact Or.inl ⟨by dsimp [gadMatchNbr]; rw [ite_eq_left he, ite_eq_left hw],
      by rw [gadLayer_def, gadLeft_def]; rfl⟩
  | hR =>
    rw [gadGraph_adj_layer_right] at hw; have hodd : ¬Even l.1 := fun ⟨k, hk⟩ ↦ by omega
    exact Or.inl ⟨by dsimp [gadMatchNbr]; rw [ite_eq_right hodd, dite_eq_left hw],
      by rw [gadLayer_def, gadRight_def]; rfl⟩
  | hM l' j' =>
    rw [gadGraph_adj_layer_layer] at hw
    rcases hw with ⟨he, hl⟩ | ⟨he, hl⟩ | ⟨ho, hl, hj⟩ | ⟨ho, hl, hj⟩
    · refine Or.inr ⟨l', j', by rw [ite_eq_left he]; exact hl, rfl, ?_⟩
      rw [gadLayer_def, gadLayer_def]; dsimp only [rawEdgeColor]
      rw [ite_eq_left hl, ite_eq_left he]
    · have hodd : ¬Even l.1 := fun ⟨t, ht⟩ ↦ by rcases he with ⟨k, hk⟩; omega
      refine Or.inr ⟨l', j', by rw [ite_eq_right hodd]; omega, rfl, ?_⟩
      rw [gadLayer_def, gadLayer_def]; dsimp only [rawEdgeColor]
      rw [ite_eq_right (by omega : l'.1 ≠ l.1 + 1), ite_eq_left he]
    · have hodd := Nat.not_even_iff_odd.mpr ho; have htop : l.1 ≠ 2 * m - 1 := by omega
      refine Or.inl ⟨by
        dsimp [gadMatchNbr]; rw [ite_eq_right hodd, dite_eq_right htop, gadLayer_inj]
        exact ⟨Fin.ext hl, hj.symm⟩, ?_⟩
      rw [gadLayer_def, gadLayer_def]; dsimp only [rawEdgeColor]
      rw [ite_eq_left hl, ite_eq_right hodd]
    · have he : Even l.1 := by rcases ho with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      have h0 : l.1 ≠ 0 := by omega
      refine Or.inl ⟨by
        dsimp [gadMatchNbr]; rw [ite_eq_left he, ite_eq_right h0, gadLayer_inj]
        exact ⟨Fin.ext (by dsimp; omega), hj.symm⟩, ?_⟩
      rw [gadLayer_def, gadLayer_def]; dsimp only [rawEdgeColor]
      rw [ite_eq_right (by omega : l'.1 ≠ l.1 + 1),
        ite_eq_right (Nat.not_even_iff_odd.mpr ho)]

theorem isProperEdgeColoring_gadEdgeColor {d m : ℕ} (hm : 1 ≤ m) (c₀ : Fin d) :
    (gadGraph d m hm).IsProperEdgeColoring (gadEdgeColor d m hm c₀) := by
  have : NeZero d := ⟨by have := c₀.pos; omega⟩
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  change (gadEdgeColor d m hm c₀).get v w₁ h₁ = (gadEdgeColor d m hm c₀).get v w₂ h₂ at hcol
  simp only [gadEdgeColor_get_eq, Equiv.apply_eq_iff_eq, Fin.ext_iff] at hcol
  have hraw : rawEdgeColor d m v w₁ = rawEdgeColor d m v w₂ := by
    rw [← ZMod.natCast_zmod_val (rawEdgeColor d m v w₁),
      ← ZMod.natCast_zmod_val (rawEdgeColor d m v w₂), hcol]
  induction v using gadVert_cases with
  | hL =>
    induction w₁ using gadVert_cases <;>
      first
      | exact absurd h₁ (gadGraph_adj_left_left hm)
      | exact absurd h₁ (gadGraph_adj_left_right hm)
      | induction w₂ using gadVert_cases <;>
          first
          | exact absurd h₂ (gadGraph_adj_left_left hm)
          | exact absurd h₂ (gadGraph_adj_left_right hm)
          | (rw [gadGraph_adj_left_layer] at h₁ h₂
             simp only [gadLeft_def, gadLayer_def, rawEdgeColor] at hraw
             rw [gadLayer_inj]; exact ⟨Fin.ext (h₁.trans h₂.symm), nzZMod_inj hraw⟩)
  | hR =>
    induction w₁ using gadVert_cases <;>
      first
      | exact absurd h₁ (gadGraph_adj_right_left hm)
      | exact absurd h₁ (gadGraph_adj_right_right hm)
      | induction w₂ using gadVert_cases <;>
          first
          | exact absurd h₂ (gadGraph_adj_right_left hm)
          | exact absurd h₂ (gadGraph_adj_right_right hm)
          | (rw [gadGraph_adj_right_layer] at h₁ h₂
             simp only [gadRight_def, gadLayer_def, rawEdgeColor] at hraw
             rw [gadLayer_inj]; exact ⟨Fin.ext (h₁.trans h₂.symm), nzZMod_inj hraw⟩)
  | hM l j =>
    rcases gadLayer_adj_split hm l j h₁ with ⟨hw1, hc1⟩ | ⟨l₁, j₁, hl1, rfl, hc1⟩ <;>
      rcases gadLayer_adj_split hm l j h₂ with ⟨hw2, hc2⟩ | ⟨l₂, j₂, hl2, rfl, hc2⟩
    · exact hw1.trans hw2.symm
    · exfalso; rw [hc1, hc2] at hraw
      exact nzZMod_ne_zero j₂ (by simpa using congrArg (· - nzZMod j) hraw.symm)
    · exfalso; rw [hc1, hc2] at hraw
      exact nzZMod_ne_zero j₁ (by simpa using congrArg (· - nzZMod j) hraw)
    · rw [hc1, hc2] at hraw; rw [gadLayer_inj]
      exact ⟨Fin.ext (hl1.trans hl2.symm), nzZMod_inj (add_left_cancel hraw)⟩

private lemma gadEdgeColor_swap_ne {d : ℕ} (c₀ : Fin d) (j : Fin (d - 1)) :
    Equiv.swap ⟨0, c₀.pos⟩ c₀ ⟨j.1 + 1, by have := j.isLt; omega⟩ ≠ c₀ := by
  intro h
  have hv := congrArg Fin.val ((Equiv.swap ⟨0, c₀.pos⟩ c₀).injective
    (h.trans (Equiv.swap_apply_left ⟨0, c₀.pos⟩ c₀).symm))
  dsimp at hv; omega

theorem gadEdgeColor_left_ne {d m : ℕ} (hm : 1 ≤ m) (c₀ : Fin d) {y : GadVert d m}
    (hy : (gadGraph d m hm).Adj (gadLeft d m) y) :
    (gadEdgeColor d m hm c₀).get (gadLeft d m) y hy ≠ c₀ := by
  induction y using gadVert_cases with
  | hL => exact absurd hy (gadGraph_adj_left_left hm)
  | hR => exact absurd hy (gadGraph_adj_left_right hm)
  | hM l j => rw [gadEdgeColor_get_left_layer]; exact gadEdgeColor_swap_ne c₀ j

theorem gadEdgeColor_right_ne {d m : ℕ} (hm : 1 ≤ m) (c₀ : Fin d) {y : GadVert d m}
    (hy : (gadGraph d m hm).Adj (gadRight d m) y) :
    (gadEdgeColor d m hm c₀).get (gadRight d m) y hy ≠ c₀ := by
  induction y using gadVert_cases with
  | hL => exact absurd hy (gadGraph_adj_right_left hm)
  | hR => exact absurd hy (gadGraph_adj_right_right hm)
  | hM l j => rw [gadEdgeColor_get_right_layer]; exact gadEdgeColor_swap_ne c₀ j

private lemma gadEdgeColor_swap_preimage {d : ℕ} {c₀ c : Fin d} (hc : c ≠ c₀) :
    ∃ j : Fin (d - 1), Equiv.swap ⟨0, c₀.pos⟩ c₀ ⟨j.1 + 1, by have := j.isLt; omega⟩ = c := by
  set r : Fin d := Equiv.swap ⟨0, c₀.pos⟩ c₀ c
  have hr0 : r.1 ≠ 0 := fun h0 ↦ hc ((Equiv.swap ⟨0, c₀.pos⟩ c₀).injective
    (by change r = Equiv.swap ⟨0, c₀.pos⟩ c₀ c₀; rw [Equiv.swap_apply_right]; exact Fin.ext h0))
  refine ⟨⟨r.1 - 1, by have := r.isLt; omega⟩, ?_⟩
  rw [show (⟨(⟨r.1 - 1, _⟩ : Fin (d - 1)).1 + 1, _⟩ : Fin d) = r from
    Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0))]
  simp [r]

theorem gadEdgeColor_left_exists {d m : ℕ} (hm : 1 ≤ m) {c₀ c : Fin d} (hc : c ≠ c₀) :
    ∃ (y : GadVert d m) (hy : (gadGraph d m hm).Adj (gadLeft d m) y),
      (gadEdgeColor d m hm c₀).get (gadLeft d m) y hy = c := by
  obtain ⟨j, hj⟩ := gadEdgeColor_swap_preimage hc
  exact ⟨gadLayer ⟨0, by omega⟩ j, (gadGraph_adj_left_layer hm _ _).mpr rfl,
    by rw [gadEdgeColor_get_left_layer, hj]⟩

theorem gadEdgeColor_right_exists {d m : ℕ} (hm : 1 ≤ m) {c₀ c : Fin d} (hc : c ≠ c₀) :
    ∃ (y : GadVert d m) (hy : (gadGraph d m hm).Adj (gadRight d m) y),
      (gadEdgeColor d m hm c₀).get (gadRight d m) y hy = c := by
  obtain ⟨j, hj⟩ := gadEdgeColor_swap_preimage hc
  exact ⟨gadLayer ⟨2 * m - 1, by omega⟩ j, (gadGraph_adj_right_layer hm _ _).mpr rfl,
    by rw [gadEdgeColor_get_right_layer, hj]⟩

theorem gadEdgeColor_layer_exists {d m : ℕ} (hm : 1 ≤ m) (c₀ c : Fin d)
    (l : Fin (2 * m)) (j : Fin (d - 1)) :
    ∃ (y : GadVert d m) (hy : (gadGraph d m hm).Adj (gadLayer l j) y),
      (gadEdgeColor d m hm c₀).get (gadLayer l j) y hy = c := by
  have : NeZero d := ⟨by have := c₀.pos; omega⟩
  set r : Fin d := Equiv.swap ⟨0, c₀.pos⟩ c₀ c
  let z : ZMod d := (r.1 : ZMod d)
  have hfin : (⟨z.val, ZMod.val_lt z⟩ : Fin d) = r := Fin.ext (ZMod.val_natCast_of_lt r.isLt)
  have hfin_eq : ∀ y (hy : (gadGraph d m hm).Adj (gadLayer l j) y),
      rawEdgeColor d m (gadLayer l j) y = z →
      (gadEdgeColor d m hm c₀).get (gadLayer l j) y hy = c := fun y hy hr ↦ by
    rw [gadEdgeColor_get_eq, hr, hfin]; simp [r]
  by_cases hz : z = nzZMod j
  · rcases Nat.even_or_odd l.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · by_cases hl0 : l.1 = 0
      · exact ⟨gadLeft d m, (gadGraph_adj_layer_left hm _ _).mpr hl0,
          hfin_eq _ _ (by rw [gadLayer_def, gadLeft_def]; dsimp [rawEdgeColor]; exact hz.symm)⟩
      · refine ⟨gadLayer ⟨l.1 - 1, by omega⟩ j,
          (gadGraph_adj_layer_layer hm _ _ _ _).mpr
            (Or.inr (Or.inr (Or.inr ⟨⟨k - 1, by dsimp; omega⟩, by dsimp; omega, rfl⟩))),
          hfin_eq _ _ ?_⟩
        rw [gadLayer_def, gadLayer_def]; dsimp only [rawEdgeColor]
        rw [ite_eq_right (by dsimp; omega : (⟨l.1 - 1, by omega⟩ : Fin (2 * m)).1 ≠ l.1 + 1),
          ite_eq_right (by intro ⟨t, ht⟩; omega)]; exact hz.symm
    · by_cases htop : l.1 = 2 * m - 1
      · exact ⟨gadRight d m, (gadGraph_adj_layer_right hm _ _).mpr htop,
          hfin_eq _ _ (by rw [gadLayer_def, gadRight_def]; dsimp [rawEdgeColor]; exact hz.symm)⟩
      · refine ⟨gadLayer ⟨l.1 + 1, by omega⟩ j,
          (gadGraph_adj_layer_layer hm _ _ _ _).mpr
            (Or.inr (Or.inr (Or.inl ⟨⟨k, hk⟩, rfl, rfl⟩))),
          hfin_eq _ _ ?_⟩
        rw [gadLayer_def, gadLayer_def]; dsimp only [rawEdgeColor]
        rw [ite_eq_left rfl, ite_eq_right (by intro ⟨t, ht⟩; omega)]; exact hz.symm
  · obtain ⟨j', hj'⟩ := exists_nzZMod_eq_of_ne_zero c₀.pos (sub_ne_zero.mpr hz)
    rcases Nat.even_or_odd l.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨gadLayer ⟨l.1 + 1, by omega⟩ j',
        (gadGraph_adj_layer_layer hm _ _ _ _).mpr (Or.inl ⟨⟨k, hk⟩, rfl⟩), hfin_eq _ _ ?_⟩
      rw [gadLayer_def, gadLayer_def]; dsimp only [rawEdgeColor]
      rw [ite_eq_left rfl, ite_eq_left ⟨k, hk⟩, hj']; ring
    · have := l.isLt
      refine ⟨gadLayer ⟨l.1 - 1, by omega⟩ j', (gadGraph_adj_layer_layer hm _ _ _ _).mpr
        (Or.inr (Or.inl ⟨⟨k, by dsimp; omega⟩, by dsimp; omega⟩)), hfin_eq _ _ ?_⟩
      rw [gadLayer_def, gadLayer_def]; dsimp only [rawEdgeColor]
      rw [ite_eq_right (by dsimp; omega : (⟨l.1 - 1, by omega⟩ : Fin (2 * m)).1 ≠ l.1 + 1),
        ite_eq_left ⟨k, by omega⟩, hj']; ring

end ProperEdgeColoring

end Papers.arxiv_2512_17071
