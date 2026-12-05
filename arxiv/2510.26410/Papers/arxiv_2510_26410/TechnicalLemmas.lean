module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Bo Ning, "A new spectral Turán
   theorem for weighted graphs and consequences", arXiv:2510.26410,
   https://arxiv.org/abs/2510.26410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Degree-Reciprocal Edge Bound (`arXiv:2510.26410`)

Formalization of the quadratic degree-reciprocal edge bound (`Lemma:Main`, `eq:auxiliary-eq`)
from Section 5 of Liu and Ning, *A new spectral Turán theorem for weighted graphs and consequences*
(`arXiv:2510.26410`).

## Main declarations

- `Papers.arxiv_2510_26410.lemma_main` (`Lemma:Main`):
  quadratic degree-reciprocal upper bound on `2 * |E(G)|`.

## Source correspondence

Corresponds to Lemma 5.2 (`Lemma:Main`, `eq:auxiliary-eq`) in Section 5 of `arXiv:2510.26410`.

## Formalization Notes

In Case 1 of the proof of `Lemma:Main` (`arXiv:2510.26410`, Section 5), when `2m = n^2 - n - 2`
with minimum degree `δ = n - 2`, the preprint writes that `4` vertices have degree `n - 2` and
`n - 4` have degree `n - 1`; degree summation `k(n - 2) + (n - k)(n - 1) = n^2 - n - k` forces
`k = 2`. The theorem statement (`Lemma:Main`) holds verbatim, and the formal proof verifies
`k = 2`.
-/

public section

namespace Papers.arxiv_2510_26410

open scoped Finset

/-! ### 1. Private Helpers for `lemma_main` (`Lemma:Main`) -/

section LemmaMainHelpers

private lemma base_le_four_nat :
    ∀ a b c : Fin 5,
      2 ≤ a.1 + b.1 + c.1 → a.1 + b.1 + c.1 ≤ 4 →
      (0 < b.1 → 3 ≤ a.1 + b.1 + c.1) → (0 < c.1 → 4 ≤ a.1 + b.1 + c.1) →
      3600 * (a.1 + 2 * b.1 + 3 * c.1) ≤
        (30 * a.1 + 40 * b.1 + 45 * c.1) * (30 * a.1 + 40 * b.1 + 45 * c.1 + 60) := by
  decide

private lemma base_eq_five_nat :
    ∀ a b c : Fin 6,
      a.1 + b.1 + c.1 ≤ 5 →
      let d := 5 - (a.1 + b.1 + c.1)
      3600 * (a.1 + 2 * b.1 + 3 * c.1 + 4 * d) ≤
        (30 * a.1 + 40 * b.1 + 45 * c.1 + 48 * d) *
          (30 * a.1 + 40 * b.1 + 45 * c.1 + 48 * d + 60) := by
  decide

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    Fintype.card ({u}ᶜ : Set V) = Fintype.card V - 1 := by
  let e : ({u}ᶜ : Set V) ≃ {x : V // x ∈ Finset.univ.erase u} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ]

private lemma degree_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (v : ({u}ᶜ : Set V)) :
    (G.induce ({u}ᶜ : Set V)).degree v = #((G.neighborFinset v.1).erase u) := by
  let ι : ({u}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ((G.induce ({u}ᶜ : Set V)).neighborFinset v).map ι =
      (G.neighborFinset v.1).erase u := by
    ext z
    constructor
    · rintro hz
      rcases Finset.mem_map.mp hz with ⟨⟨x, hx⟩, hxv, rfl⟩
      exact Finset.mem_erase.mpr
        ⟨hx, (G.mem_neighborFinset v.1 x).mpr (((G.induce ({u}ᶜ : Set V)).mem_neighborFinset v
          ⟨x, hx⟩).mp hxv)⟩
    · intro hz
      rcases Finset.mem_erase.mp hz with ⟨hzu, hzv⟩
      exact Finset.mem_map.mpr ⟨⟨z, hzu⟩,
        ((G.induce ({u}ᶜ : Set V)).mem_neighborFinset v ⟨z, hzu⟩).mpr
          ((G.mem_neighborFinset v.1 z).mp hzv), rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map ι, hmap]

private lemma degree_induce_compl_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (v : ({u}ᶜ : Set V)) :
    (G.induce ({u}ᶜ : Set V)).degree v ≤ G.degree v.1 := by
  rw [degree_induce_compl, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_erase_le

private lemma degree_induce_compl_add_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (v : ({u}ᶜ : Set V)) :
    (G.induce ({u}ᶜ : Set V)).degree v + (if G.Adj u v.1 then 1 else 0) = G.degree v.1 := by
  rw [degree_induce_compl, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases huv : G.Adj u v.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h,
      Finset.card_erase_add_one ((G.mem_neighborFinset v.1 u).mpr huv.symm)]
  · have hu_nmem : u ∉ G.neighborFinset v.1 :=
      fun h ↦ huv ((G.mem_neighborFinset v.1 u).mp h).symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv, Finset.erase_eq_of_notMem hu_nmem, add_zero]

private lemma sum_compl_add {V : Type*} [Fintype V] [DecidableEq V] (u : V)
    {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ v : ({u}ᶜ : Set V), f v.1 + f u = ∑ v : V, f v := by
  have hsub : ∑ v : ({u}ᶜ : Set V), f v.1 = ∑ v ∈ Finset.univ.erase u, f v :=
    Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  rw [hsub, add_comm, Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)]

private lemma twice_edges_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    2 * #(G.induce ({u}ᶜ : Set V)).edgeFinset + 2 * G.degree u = 2 * #G.edgeFinset := by
  rw [← (G.induce ({u}ᶜ : Set V)).sum_degrees_eq_twice_card_edges,
    ← G.sum_degrees_eq_twice_card_edges]
  let f : V → ℕ := fun v ↦ if G.Adj u v then 1 else 0
  have hpoint :
      ∑ v : ({u}ᶜ : Set V), ((G.induce ({u}ᶜ : Set V)).degree v + f v.1) =
        ∑ v : ({u}ᶜ : Set V), G.degree v.1 :=
    Finset.sum_congr rfl fun v _ ↦ degree_induce_compl_add_ite G u v
  rw [Finset.sum_add_distrib] at hpoint
  have hfu : f u = 0 := ite_eq_right_iff.mpr fun h ↦ absurd rfl h.ne
  have hsum_f : ∑ v : ({u}ᶜ : Set V), f v.1 = G.degree u := by
    have h1 := sum_compl_add u f
    rw [hfu, add_zero] at h1
    rw [h1]
    simp only [f, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  have hsum_deg := sum_compl_add u (fun v ↦ G.degree v)
  omega

private lemma lemma_main_base_le_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn5 : Fintype.card V ≤ 5) (hdeg1 : ∀ v : V, 1 ≤ G.degree v) :
    (2 * (#G.edgeFinset : ℝ)) ≤
      ((Fintype.card V : ℝ) - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) *
        ((Fintype.card V : ℝ) + 1 - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) := by
  by_cases hn0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hem : G.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦ by
      induction e using Sym2.ind with | _ a _ => exact IsEmpty.false a
    simp [hem]
  · have hge2 : 2 ≤ Fintype.card V := by
      by_contra hlt
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have := G.degree_lt_card_verts v
      have := hdeg1 v
      omega
    have hdeg_le4 : ∀ v : V, G.degree v ≤ 4 := fun v ↦ by
      have := G.degree_lt_card_verts v; omega
    let c0 := #(Finset.univ.filter fun v : V ↦ G.degree v = 1)
    let c1 := #(Finset.univ.filter fun v : V ↦ G.degree v = 2)
    let c2 := #(Finset.univ.filter fun v : V ↦ G.degree v = 3)
    let c3 := #(Finset.univ.filter fun v : V ↦ G.degree v = 4)
    have hcount : ∀ (k w : ℕ),
        w * #(Finset.univ.filter fun v : V ↦ G.degree v = k) =
          ∑ v : V, (if G.degree v = k then w else 0) := fun k w ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    have hc_sum : Fintype.card V = c0 + c1 + c2 + c3 := by
      dsimp only [c0, c1, c2, c3]
      have hc0 := hcount 1 1; have hc1 := hcount 2 1
      have hc2 := hcount 3 1; have hc3 := hcount 4 1
      simp only [one_mul] at hc0 hc1 hc2 hc3
      rw [hc0, hc1, hc2, hc3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.card_univ, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have h1 := hdeg1 v; have h4 := hdeg_le4 v
      interval_cases hdv : G.degree v <;> simp
    have hm_sum : 2 * #G.edgeFinset = c0 + 2 * c1 + 3 * c2 + 4 * c3 := by
      dsimp only [c0, c1, c2, c3]
      have hc0 := hcount 1 1; rw [one_mul] at hc0
      rw [← G.sum_degrees_eq_twice_card_edges, hc0, hcount 2 2, hcount 3 3, hcount 4 4,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have h1 := hdeg1 v; have h4 := hdeg_le4 v
      interval_cases hdv : G.degree v <;> simp
    have hs_sum : (60 : ℝ) * ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) =
        30 * (c0 : ℝ) + 20 * (c1 : ℝ) + 15 * (c2 : ℝ) + 12 * (c3 : ℝ) := by
      have hcast : ∀ (k : ℕ) (w : ℝ),
          w * ((#(Finset.univ.filter fun v : V ↦ G.degree v = k) : ℕ) : ℝ) =
            ∑ v : V, (if G.degree v = k then w else 0) := fun k w ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      dsimp only [c0, c1, c2, c3]
      rw [Finset.mul_sum, hcast 1 30, hcast 2 20, hcast 3 15, hcast 4 12,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have h1 := hdeg1 v; have h4 := hdeg_le4 v
      interval_cases hdv : G.degree v <;> norm_num
    have hck_bd : ∀ k : ℕ, 0 < #(Finset.univ.filter fun v : V ↦ G.degree v = k) →
        k + 1 ≤ Fintype.card V := fun k hk ↦ by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hk
      have hdv := (Finset.mem_filter.mp hv).2; have := G.degree_lt_card_verts v; omega
    have hnat_clear :
        3600 * (c0 + 2 * c1 + 3 * c2 + 4 * c3) ≤
          (30 * c0 + 40 * c1 + 45 * c2 + 48 * c3) *
            (30 * c0 + 40 * c1 + 45 * c2 + 48 * c3 + 60) := by
      rcases lt_or_eq_of_le hn5 with hn4 | hn5eq
      · have hc3_zero : c3 = 0 := by
          by_contra hc3_ne; have := hck_bd 4 (Nat.pos_of_ne_zero hc3_ne); omega
        rw [hc3_zero] at hc_sum ⊢; simp only [mul_zero, add_zero] at hc_sum ⊢
        exact base_le_four_nat ⟨c0, by omega⟩ ⟨c1, by omega⟩ ⟨c2, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
          (fun h ↦ by dsimp at h ⊢; have := hck_bd 2 h; omega)
          (fun h ↦ by dsimp at h ⊢; have := hck_bd 3 h; omega)
      · have hd_eq : c3 = 5 - (c0 + c1 + c2) := by omega
        have hfin := base_eq_five_nat ⟨c0, by omega⟩ ⟨c1, by omega⟩ ⟨c2, by omega⟩
          (by dsimp; omega)
        dsimp only at hfin; rwa [← hd_eq] at hfin
    have hreal_clear :
        3600 * ((c0 : ℝ) + 2 * (c1 : ℝ) + 3 * (c2 : ℝ) + 4 * (c3 : ℝ)) ≤
          (30 * (c0 : ℝ) + 40 * (c1 : ℝ) + 45 * (c2 : ℝ) + 48 * (c3 : ℝ)) *
            (30 * (c0 : ℝ) + 40 * (c1 : ℝ) + 45 * (c2 : ℝ) + 48 * (c3 : ℝ) + 60) := by
      exact_mod_cast hnat_clear
    have hn_r : (Fintype.card V : ℝ) = (c0 : ℝ) + (c1 : ℝ) + (c2 : ℝ) + (c3 : ℝ) := by
      exact_mod_cast hc_sum
    have hm_r : 2 * (#G.edgeFinset : ℝ) =
        (c0 : ℝ) + 2 * (c1 : ℝ) + 3 * (c2 : ℝ) + 4 * (c3 : ℝ) := by exact_mod_cast hm_sum
    nlinarith

private lemma lemma_main_step_delta_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn6 : 6 ≤ n)
    (hcard : Fintype.card V = n) (hdeg1 : ∀ v : V, 1 ≤ G.degree v)
    {u : V} (hdu : G.degree u = 1)
    (hih : 2 * (#(G.induce ({u}ᶜ : Set V)).edgeFinset : ℝ) ≤
      (((n - 1 : ℕ) : ℝ) -
          ∑ v : ({u}ᶜ : Set V), (1 : ℝ) / (((G.induce ({u}ᶜ : Set V)).degree v : ℝ) + 1)) *
        (((n - 1 : ℕ) : ℝ) + 1 -
          ∑ v : ({u}ᶜ : Set V), (1 : ℝ) / (((G.induce ({u}ᶜ : Set V)).degree v : ℝ) + 1))) :
    2 * (#G.edgeFinset : ℝ) ≤
      ((n : ℝ) - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) *
        ((n : ℝ) + 1 - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) := by
  let V' := ({u}ᶜ : Set V)
  let G' := G.induce ({u}ᶜ : Set V)
  obtain ⟨w, huw⟩ := (G.degree_pos_iff_exists_adj u).mp (by omega)
  let w' : V' := ⟨w, huw.ne.symm⟩
  have hneigh_u : G.neighborFinset u = {w} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨(G.mem_neighborFinset u w).mpr huw, fun z hz ↦ ?_⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree u).trans hdu)
    have hwa : w ∈ ({a} : Finset V) := ha ▸ (G.mem_neighborFinset u w).mpr huw
    have hza : z ∈ ({a} : Finset V) := ha ▸ hz
    simp only [Finset.mem_singleton] at hwa hza
    exact hza.trans hwa.symm
  have hdeg_G' : ∀ v : V',
      (v = w' → G'.degree v = G.degree w - 1) ∧
        (v ≠ w' → G'.degree v = G.degree v.1) := fun v ↦ by
    constructor
    · rintro rfl
      have h := degree_induce_compl_add_ite G u w'
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd huw hne] at h
      dsimp only [w', G'] at h ⊢; omega
    · intro hne
      have h := degree_induce_compl_add_ite G u v
      have hnadj : ¬ G.Adj u v.1 := fun hadj ↦ by
        have hmem : v.1 ∈ G.neighborFinset u := (G.mem_neighborFinset u v.1).mpr hadj
        rw [hneigh_u, Finset.mem_singleton] at hmem; exact hne (Subtype.ext hmem)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnadj, add_zero] at h
      exact h
  let dw : ℝ := G.degree w
  have hdw_ge1 : (1 : ℝ) ≤ dw := by dsimp only [dw]; exact_mod_cast hdeg1 w
  let R : ℝ := ∑ v ∈ Finset.univ.erase w', (1 : ℝ) / ((G.degree v.1 : ℝ) + 1)
  let S' : ℝ := ∑ v : V', (1 : ℝ) / ((G'.degree v : ℝ) + 1)
  let S : ℝ := ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)
  have hS'_eq : S' = 1 / dw + R := by
    dsimp only [S', R]
    rw [← Finset.add_sum_erase Finset.univ (fun v : V' ↦ (1 : ℝ) / ((G'.degree v : ℝ) + 1))
      (Finset.mem_univ w')]
    have hterm_w : (1 : ℝ) / ((G'.degree w' : ℝ) + 1) = 1 / dw := by
      rw [(hdeg_G' w').1 rfl, Nat.cast_sub (hdeg1 w), Nat.cast_one]; simp [dw]
    have hrest : ∑ v ∈ Finset.univ.erase w', (1 : ℝ) / ((G'.degree v : ℝ) + 1) =
        ∑ v ∈ Finset.univ.erase w', (1 : ℝ) / ((G.degree v.1 : ℝ) + 1) :=
      Finset.sum_congr rfl fun v hv ↦ by rw [(hdeg_G' v).2 (Finset.ne_of_mem_erase hv)]
    rw [hterm_w, hrest]
  have hS_eq : S = 1 / 2 + 1 / (dw + 1) + R := by
    have hsplit : S = (1 : ℝ) / ((G.degree u : ℝ) + 1) +
        ∑ v : V', (1 : ℝ) / ((G.degree v.1 : ℝ) + 1) := by
      have h1 := sum_compl_add u (fun v : V ↦ (1 : ℝ) / ((G.degree v : ℝ) + 1))
      change ∑ v : V', (1 : ℝ) / ((G.degree v.1 : ℝ) + 1) +
        (1 : ℝ) / ((G.degree u : ℝ) + 1) = S at h1
      linarith
    rw [hsplit, hdu, show (1 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 1 / 2 by norm_num,
      ← Finset.add_sum_erase Finset.univ
        (fun v : V' ↦ (1 : ℝ) / ((G.degree v.1 : ℝ) + 1)) (Finset.mem_univ w')]
    dsimp only [R, dw, w']; ring
  let α : ℝ := 1 / 2 - 1 / (dw * (dw + 1))
  have hS_shift : S = S' + α := by
    rw [hS_eq, hS'_eq]; dsimp only [α]
    have hdw_ne : dw ≠ 0 := by linarith
    have hdw1_ne : dw + 1 ≠ 0 := by linarith
    field_simp [hdw_ne, hdw1_ne]; ring
  have hR_le : R ≤ ((n : ℝ) - 2) / 2 := by
    have hterm : ∀ v ∈ Finset.univ.erase w', (1 : ℝ) / ((G.degree v.1 : ℝ) + 1) ≤ 1 / 2 :=
      fun v _ ↦ by
        have hv1 : (1 : ℝ) ≤ G.degree v.1 := by exact_mod_cast hdeg1 v.1
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hle := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard_er : (#(Finset.univ.erase w') : ℝ) = (n : ℝ) - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w'), Finset.card_univ, card_compl_singleton u,
        hcard, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hcard_er] at hle
    linarith
  have hS'_le : S' ≤ (n : ℝ) / 2 := by
    have hdw_inv : 1 / dw ≤ 1 := div_le_one_of_le₀ hdw_ge1 (by linarith)
    linarith
  have hα_nonneg : 0 ≤ α := by
    have hden : 2 ≤ dw * (dw + 1) := by nlinarith
    have := one_div_le_one_div_of_le (by norm_num) hden
    dsimp only [α]
    linarith
  have hα_le : α ≤ 1 / 2 := by
    have : 0 ≤ 1 / (dw * (dw + 1)) := by positivity
    dsimp only [α]
    linarith
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hn_cast, sub_add_cancel] at hih
  have hdiff_id :
      ((n : ℝ) - S) * ((n : ℝ) + 1 - S) - (((n : ℝ) - 1 - S') * ((n : ℝ) - S')) =
        (2 - 2 * α) * ((n : ℝ) - S') - α + α ^ 2 := by rw [hS_shift]; ring
  have hnx : (3 : ℝ) ≤ (n : ℝ) - S' := by
    have hn6r : (6 : ℝ) ≤ n := by exact_mod_cast hn6
    linarith
  have hdiff_ge : (2 : ℝ) ≤ ((n : ℝ) - S) * ((n : ℝ) + 1 - S) -
      (((n : ℝ) - 1 - S') * ((n : ℝ) - S')) := by
    have hprod : (3 : ℝ) ≤ (2 - 2 * α) * ((n : ℝ) - S') := by nlinarith
    have hsq : 0 ≤ α ^ 2 := sq_nonneg α
    linarith
  have hm_eq : 2 * (#G.edgeFinset : ℝ) = 2 * (#G'.edgeFinset : ℝ) + 2 := by
    have hm_nat := twice_edges_induce_compl G u
    rw [hdu, mul_one] at hm_nat
    have : 2 * (#G'.edgeFinset : ℝ) + 2 = 2 * (#G.edgeFinset : ℝ) := by exact_mod_cast hm_nat
    linarith
  change 2 * (#G'.edgeFinset : ℝ) ≤ ((n : ℝ) - 1 - S') * ((n : ℝ) - S') at hih
  change 2 * (#G.edgeFinset : ℝ) ≤ ((n : ℝ) - S) * ((n : ℝ) + 1 - S)
  linarith

private lemma lemma_main_step_general {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n δ : ℕ} (hn6 : 6 ≤ n)
    (hcard : Fintype.card V = n) (hδ2 : 2 ≤ δ) (hδn : δ ≤ n - 3)
    (hmin : ∀ v : V, δ ≤ G.degree v) {u : V} (hdu : G.degree u = δ)
    (hih : 2 * (#(G.induce ({u}ᶜ : Set V)).edgeFinset : ℝ) ≤
      (((n - 1 : ℕ) : ℝ) -
          ∑ v : ({u}ᶜ : Set V), (1 : ℝ) / (((G.induce ({u}ᶜ : Set V)).degree v : ℝ) + 1)) *
        (((n - 1 : ℕ) : ℝ) + 1 -
          ∑ v : ({u}ᶜ : Set V), (1 : ℝ) / (((G.induce ({u}ᶜ : Set V)).degree v : ℝ) + 1))) :
    2 * (#G.edgeFinset : ℝ) ≤
      ((n : ℝ) - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) *
        ((n : ℝ) + 1 - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) := by
  let V' := ({u}ᶜ : Set V)
  let G' := G.induce ({u}ᶜ : Set V)
  let x : ℝ := ∑ v : V', (1 : ℝ) / ((G'.degree v : ℝ) + 1)
  let y : ℝ := ∑ v : V', (1 : ℝ) / ((G.degree v.1 : ℝ) + 1)
  let d : ℝ := 1 / ((δ : ℝ) + 1)
  let S : ℝ := ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)
  have hS_eq : S = d + y := by
    have h1 := sum_compl_add u (fun v : V ↦ (1 : ℝ) / ((G.degree v : ℝ) + 1))
    have hu_eq : (1 : ℝ) / ((G.degree u : ℝ) + 1) = d := by rw [hdu]
    change y + (1 : ℝ) / ((G.degree u : ℝ) + 1) = S at h1
    linarith
  have hy_nonneg : 0 ≤ y := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hy_le_x : y ≤ x := by
    refine Finset.sum_le_sum fun v _ ↦ one_div_le_one_div_of_le (by
      have : (0 : ℝ) ≤ G'.degree v := Nat.cast_nonneg _; linarith) ?_
    have hle_r : (G'.degree v : ℝ) ≤ G.degree v.1 := by
      exact_mod_cast degree_induce_compl_le G u v
    linarith
  have hx_le : x ≤ (n : ℝ) - 1 := by
    have hterm : ∀ v : V', (1 : ℝ) / ((G'.degree v : ℝ) + 1) ≤ 1 := fun v ↦ by
      have h0 : (0 : ℝ) ≤ G'.degree v := Nat.cast_nonneg _
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hterm v
    rwa [Finset.sum_const, Finset.card_univ, card_compl_singleton u, hcard, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega), Nat.cast_one] at hsum
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hy_le_bound : y ≤ ((n : ℝ) - 1) * d := by
    have hterm : ∀ v : V', (1 : ℝ) / ((G.degree v.1 : ℝ) + 1) ≤ d := fun v ↦ by
      have hdv : (δ : ℝ) ≤ G.degree v.1 := by exact_mod_cast hmin v.1
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hterm v
    rwa [Finset.sum_const, Finset.card_univ, card_compl_singleton u, hcard, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one] at hsum
  have hdiff_id :
      ((n : ℝ) - (d + y)) * ((n : ℝ) + 1 - (d + y)) - (((n : ℝ) - 1 - x) * ((n : ℝ) - x)) =
        (x - y) * (2 * (n : ℝ) - 1 - x - y) + 2 * (n : ℝ) - 2 * y -
          (2 * (n : ℝ) + 1) * d + 2 * y * d + d ^ 2 := by ring
  have hxy_term : 0 ≤ (x - y) * (2 * (n : ℝ) - 1 - x - y) :=
    mul_nonneg (by linarith) (by linarith)
  have hyd_nonneg : 0 ≤ 2 * y * d := by positivity
  have hd_sq_nonneg : 0 ≤ d ^ 2 := sq_nonneg d
  have hpoly_pos :
      0 < 2 * ((n : ℝ) - (δ : ℝ)) * ((δ : ℝ) + 1) - (4 * (n : ℝ) - 1) := by
    have hid :
        2 * ((n : ℝ) - (δ : ℝ)) * ((δ : ℝ) + 1) - (4 * (n : ℝ) - 1) =
          2 * ((δ : ℝ) - 2) * ((n : ℝ) - 3 - (δ : ℝ)) + (2 * (n : ℝ) - 11) := by ring
    have hδ2r : (0 : ℝ) ≤ (δ : ℝ) - 2 := by
      have : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
      linarith
    have hδnr : (0 : ℝ) ≤ (n : ℝ) - 3 - (δ : ℝ) := by
      have : (δ : ℝ) + 3 ≤ n := by exact_mod_cast (by omega : δ + 3 ≤ n)
      linarith
    have hn6r : (6 : ℝ) ≤ n := by exact_mod_cast hn6
    have hprod : 0 ≤ 2 * ((δ : ℝ) - 2) * ((n : ℝ) - 3 - (δ : ℝ)) := by positivity
    linarith
  have hnum_pos : 0 < 2 * ((n : ℝ) - (δ : ℝ)) - (4 * (n : ℝ) - 1) * d := by
    have hδ1_pos : (0 : ℝ) < (δ : ℝ) + 1 := by positivity
    have hmul : (2 * ((n : ℝ) - (δ : ℝ)) - (4 * (n : ℝ) - 1) * d) * ((δ : ℝ) + 1) =
        2 * ((n : ℝ) - (δ : ℝ)) * ((δ : ℝ) + 1) - (4 * (n : ℝ) - 1) := by
      dsimp only [d]
      field_simp [hδ1_pos.ne']
    nlinarith
  have hdiff_ge :
      2 * (δ : ℝ) ≤ ((n : ℝ) - S) * ((n : ℝ) + 1 - S) -
        (((n : ℝ) - 1 - x) * ((n : ℝ) - x)) := by
    rw [hS_eq, hdiff_id]; linarith
  have hm_eq : 2 * (#G.edgeFinset : ℝ) = 2 * (#G'.edgeFinset : ℝ) + 2 * (δ : ℝ) := by
    have hm_nat := twice_edges_induce_compl G u; rw [hdu] at hm_nat
    have : 2 * (#G'.edgeFinset : ℝ) + 2 * (δ : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast hm_nat
    linarith
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hn_cast, sub_add_cancel] at hih
  change 2 * (#G'.edgeFinset : ℝ) ≤ ((n : ℝ) - 1 - x) * ((n : ℝ) - x) at hih
  change 2 * (#G.edgeFinset : ℝ) ≤ ((n : ℝ) - S) * ((n : ℝ) + 1 - S)
  linarith

private lemma lemma_main_step_delta_sub_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn6 : 6 ≤ n)
    (hcard : Fintype.card V = n) (hmin : ∀ v : V, n - 2 ≤ G.degree v)
    {u : V} (hdu : G.degree u = n - 2) :
    2 * (#G.edgeFinset : ℝ) ≤
      ((n : ℝ) - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) *
        ((n : ℝ) + 1 - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) := by
  classical
  have hn_r : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hS_ub : ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
    have hterm : ∀ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) ≤ 1 / ((n : ℝ) - 1) := fun v ↦ by
      have hv_r : (n : ℝ) - 2 ≤ G.degree v := by
        have := Nat.cast_le (α := ℝ).mpr (hmin v)
        rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
      exact one_div_le_one_div_of_le hn1_pos (by linarith)
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hterm v
    rwa [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one_div] at hsum
  have hm_lt : 2 * #G.edgeFinset < n * (n - 1) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have hle : ∀ v ∈ (Finset.univ : Finset V), G.degree v ≤ n - 1 := fun v _ ↦ by
      have := G.degree_lt_card_verts v; omega
    simpa [hcard] using Finset.sum_lt_sum hle ⟨u, Finset.mem_univ u, by omega⟩
  rcases Nat.even_mul_pred_self n with ⟨t, ht⟩
  have hm_cases : 2 * #G.edgeFinset ≤ n * (n - 1) - 4 ∨
      2 * #G.edgeFinset = n * (n - 1) - 2 := by omega
  let S : ℝ := ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hn_prod : 4 ≤ n * (n - 1) := by
    have : 6 * 5 ≤ n * (n - 1) := Nat.mul_le_mul hn6 (by omega); omega
  rcases hm_cases with hm_small | hm_exact
  · have hm_r : 2 * (#G.edgeFinset : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) - 4 := by
      have hcast : (2 * #G.edgeFinset : ℝ) ≤ ((n * (n - 1) - 4 : ℕ) : ℝ) := by
        exact_mod_cast hm_small
      rw [Nat.cast_sub hn_prod, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
      simpa using hcast
    have hmono :
        ((n : ℝ) - (n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) + 1 - (n : ℝ) / ((n : ℝ) - 1)) ≤
          ((n : ℝ) - S) * ((n : ℝ) + 1 - S) := by
      have h1 : 0 ≤ (n : ℝ) - (n : ℝ) / ((n : ℝ) - 1) := by
        rw [sub_nonneg, div_le_iff₀ hn1_pos]; nlinarith
      have h3 : 0 ≤ (n : ℝ) - S := by
        have hlt2 : (n : ℝ) / ((n : ℝ) - 1) ≤ (n : ℝ) := by
          rw [div_le_iff₀ hn1_pos]; nlinarith
        linarith
      exact mul_le_mul (by linarith) (by linarith) (by linarith) h3
    have halg :
        (n : ℝ) * ((n : ℝ) - 1) - 4 ≤
          ((n : ℝ) - (n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) + 1 - (n : ℝ) / ((n : ℝ) - 1)) := by
      have hden_pos : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 := by positivity
      rw [← sub_nonneg]
      have hid :
          ((n : ℝ) - (n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) + 1 - (n : ℝ) / ((n : ℝ) - 1)) -
              ((n : ℝ) * ((n : ℝ) - 1) - 4) =
            (2 * (n : ℝ) ^ 2 - 5 * (n : ℝ) + 4) / ((n : ℝ) - 1) ^ 2 := by
        field_simp [hn1_pos.ne']; ring
      rw [hid]; exact div_nonneg (by nlinarith) hden_pos.le
    change 2 * (#G.edgeFinset : ℝ) ≤ ((n : ℝ) - S) * ((n : ℝ) + 1 - S); linarith
  · have hm_r : 2 * (#G.edgeFinset : ℝ) = (n : ℝ) * ((n : ℝ) - 1) - 2 := by
      have hcast : (2 * #G.edgeFinset : ℝ) = ((n * (n - 1) - 2 : ℕ) : ℝ) := by
        exact_mod_cast hm_exact
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
      simpa using hcast
    let S₂ := Finset.univ.filter fun v : V ↦ G.degree v = n - 2
    have hsum_dich : ∑ v : V, G.degree v + #S₂ = n * (n - 1) := by
      have hpoint : ∑ v : V, (G.degree v + (if G.degree v = n - 2 then 1 else 0)) =
          ∑ _v : V, (n - 1) := Finset.sum_congr rfl fun v _ ↦ by
        have := hmin v; have := G.degree_lt_card_verts v; split_ifs <;> omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
        at hpoint
      have hS₂_sum : ∑ v : V, (if G.degree v = n - 2 then 1 else 0) = #S₂ := by
        dsimp only [S₂]; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rwa [hS₂_sum] at hpoint
    have hk_eq : #S₂ = 2 := by
      rw [G.sum_degrees_eq_twice_card_edges, hm_exact] at hsum_dich; omega
    have hS_exact : S = 1 + 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hterm : ∀ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) =
          1 / (n : ℝ) + (if G.degree v = n - 2 then 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) else 0) :=
        fun v ↦ by
          by_cases hv : G.degree v = n - 2
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, hv, Nat.cast_sub (by omega),
              Nat.cast_ofNat]; ring
          · have h1 := hmin v; have h2 := G.degree_lt_card_verts v
            have hv1 : G.degree v = n - 1 := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, hv1, Nat.cast_sub (by omega),
              Nat.cast_one]; ring
      have hsum : S = ∑ _v : V, (1 : ℝ) / (n : ℝ) +
          ∑ v : V, (if G.degree v = n - 2 then 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) else 0) := by
        dsimp only [S]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ hterm v
      have h1 : ∑ _v : V, (1 : ℝ) / (n : ℝ) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
          mul_one_div_cancel hn_pos.ne']
      have h2 : ∑ v : V, (if G.degree v = n - 2 then 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) else 0) =
          2 * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const]
        change #S₂ • (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = _
        rw [hk_eq, nsmul_eq_mul, Nat.cast_ofNat]
      rw [hsum, h1, h2]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
    change 2 * (#G.edgeFinset : ℝ) ≤ ((n : ℝ) - S) * ((n : ℝ) + 1 - S)
    rw [hm_r, hS_exact, ← sub_nonneg]
    have hden_pos : (0 : ℝ) < ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 := by positivity
    have hid :
        ((n : ℝ) - (1 + 2 / ((n : ℝ) * ((n : ℝ) - 1)))) *
            ((n : ℝ) + 1 - (1 + 2 / ((n : ℝ) * ((n : ℝ) - 1)))) -
            ((n : ℝ) * ((n : ℝ) - 1) - 2) =
          (2 * ((n : ℝ) * ((n : ℝ) - 1)) * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) + 4) /
            ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 := by
      field_simp [hn_pos.ne', hn1_pos.ne']; ring
    rw [hid]
    have hq : 0 ≤ (n : ℝ) ^ 2 - 3 * (n : ℝ) + 1 := by nlinarith
    have hp : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    exact div_nonneg (by nlinarith) hden_pos.le

private lemma lemma_main_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (2 * (#G.edgeFinset : ℝ)) ≤
        ((Fintype.card V : ℝ) - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) *
          ((Fintype.card V : ℝ) + 1 - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard
    by_cases hiso : ∃ u : V, G.degree u = 0
    · obtain ⟨u, hdu⟩ := hiso
      let V' := ({u}ᶜ : Set V)
      let G' := G.induce ({u}ᶜ : Set V)
      have hcard' : Fintype.card V' = n - 1 := by rw [card_compl_singleton u, hcard]
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      have hih_G' := ih (n - 1) (by omega) G' hcard'
      have hm_eq : #G'.edgeFinset = #G.edgeFinset := by
        have hm := twice_edges_induce_compl G u
        rw [hdu, mul_zero, add_zero] at hm
        dsimp only [G']
        omega
      have hdeg_eq : ∀ v : V', G'.degree v = G.degree v.1 := fun v ↦ by
        have h := degree_induce_compl_add_ite G u v
        have hnadj : ¬ G.Adj u v.1 := fun hadj ↦ by
          have := (G.degree_pos_iff_exists_adj u).mpr ⟨v.1, hadj⟩; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnadj, add_zero] at h
        exact h
      have hS_eq :
          ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) =
            1 + ∑ v : V', (1 : ℝ) / ((G'.degree v : ℝ) + 1) := by
        have h1 := sum_compl_add u (fun v : V ↦ (1 : ℝ) / ((G.degree v : ℝ) + 1))
        have hu1 : (1 : ℝ) / ((G.degree u : ℝ) + 1) = 1 := by simp [hdu]
        have hrest :
            ∑ v : V', (1 : ℝ) / ((G.degree v.1 : ℝ) + 1) =
              ∑ v : V', (1 : ℝ) / ((G'.degree v : ℝ) + 1) :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hdeg_eq v]
        linarith
      have hcard_cast : (Fintype.card V : ℝ) = (Fintype.card V' : ℝ) + 1 := by
        have hnat : Fintype.card V = Fintype.card V' + 1 := by
          rw [card_compl_singleton u]; omega
        exact_mod_cast hnat
      have hsimp :
          ((Fintype.card V : ℝ) - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) *
              ((Fintype.card V : ℝ) + 1 - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) =
            ((Fintype.card V' : ℝ) - ∑ v : V', (1 : ℝ) / ((G'.degree v : ℝ) + 1)) *
              ((Fintype.card V' : ℝ) + 1 - ∑ v : V', (1 : ℝ) / ((G'.degree v : ℝ) + 1)) := by
        rw [hcard_cast, hS_eq]; ring
      rw [hsimp, ← hm_eq]
      exact hih_G'
    · push Not at hiso
      have hdeg1 : ∀ v : V, 1 ≤ G.degree v := fun v ↦ Nat.pos_of_ne_zero (hiso v)
      by_cases hn5 : n ≤ 5
      · exact lemma_main_base_le_five G (hcard ▸ hn5) hdeg1
      · have hn6 : 6 ≤ n := by omega
        have hne_univ : (Finset.univ : Finset V).Nonempty := by
          rw [Finset.univ_nonempty_iff]; exact Fintype.card_pos_iff.mp (by omega)
        obtain ⟨u, _, hmin_u⟩ :=
          Finset.exists_min_image Finset.univ (fun v : V ↦ G.degree v) hne_univ
        let δ := G.degree u
        have hmin : ∀ v : V, δ ≤ G.degree v := fun v ↦ hmin_u v (Finset.mem_univ v)
        have hδ_lt : δ < n := hcard ▸ G.degree_lt_card_verts u
        by_cases hδ_top : δ = n - 1
        · have hdeg_all : ∀ v : V, G.degree v = n - 1 := fun v ↦ by
            have h1 := hmin v; have h2 := G.degree_lt_card_verts v; omega
          have hm_nat : 2 * #G.edgeFinset = n * (n - 1) := by
            rw [← G.sum_degrees_eq_twice_card_edges]
            have : ∑ v : V, G.degree v = ∑ _v : V, (n - 1) :=
              Finset.sum_congr rfl fun v _ ↦ hdeg_all v
            rw [this, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
          have hm_r : 2 * (#G.edgeFinset : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
            have hcast : 2 * (#G.edgeFinset : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
              exact_mod_cast hm_nat
            rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
          have hS_r : ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) = 1 := by
            have hterm : ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) =
                ∑ _v : V, (1 : ℝ) / (n : ℝ) :=
              Finset.sum_congr rfl fun v _ ↦ by
                rw [hdeg_all v, Nat.cast_sub (by omega), Nat.cast_one]; ring
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            rw [hterm, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
              mul_one_div_cancel hn_ne]
          rw [hcard, hm_r, hS_r]
          linarith [show ((n : ℝ) - 1) * ((n : ℝ) + 1 - 1) = (n : ℝ) * ((n : ℝ) - 1) by ring]
        · by_cases hδ_sub2 : δ = n - 2
          · rw [hcard]
            exact lemma_main_step_delta_sub_two G hn6 hcard (hδ_sub2 ▸ hmin) hδ_sub2
          · let G' := G.induce ({u}ᶜ : Set V)
            have hcard' : Fintype.card ({u}ᶜ : Set V) = n - 1 := by
              rw [card_compl_singleton u, hcard]
            have hih_G' := ih (n - 1) (by omega) G' hcard'
            rw [hcard'] at hih_G'
            rw [hcard]
            by_cases hδ_one : δ = 1
            · exact lemma_main_step_delta_one G hn6 hcard hdeg1 hδ_one hih_G'
            · have hδ1 := hdeg1 u
              exact lemma_main_step_general G hn6 hcard (by omega) (by omega) hmin rfl hih_G'

end LemmaMainHelpers

/-! ### 3. Main Quadratic Degree-Reciprocal Bound -/

section LemmaMain

/-- **Quadratic degree-reciprocal edge bound** (`Lemma:Main`, `eq:auxiliary-eq`): for every
finite simple graph `G`,
`2 * |E(G)| ≤ (|V| - ∑ v, 1 / (d_G(v) + 1)) * (|V| + 1 - ∑ v, 1 / (d_G(v) + 1))`. -/
theorem lemma_main {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 * (#G.edgeFinset : ℝ)) ≤
      ((Fintype.card V : ℝ) - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) *
        ((Fintype.card V : ℝ) + 1 - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) :=
  lemma_main_aux (Fintype.card V) G rfl

end LemmaMain

end Papers.arxiv_2510_26410
