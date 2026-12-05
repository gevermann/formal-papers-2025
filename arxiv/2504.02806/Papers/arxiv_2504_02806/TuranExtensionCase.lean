module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Turán's Theorem", arXiv:2504.02806,
   https://arxiv.org/abs/2504.02806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02806.ExtremalStructure

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turán-Extension Case Analysis for Vertex-Localized Extremal Graphs

This module formalizes Case 1 (`G' ∈ 𝒮`) in Section 2.2.3 of
*Vertex-Based Localization of Turán's Theorem* (`arXiv:2504.02806`), analyzing an extremal graph
`G ≠ ⊤` whose complement `G' = G \ V(C)` with respect to a maximum clique `C` belongs to the
floor-Turán class `IsFloorTuranGraph`, proved under standard Lean axioms.

## Main declarations

- `subcase_one_one_induce_isFloorTuranGraph`: when `G \ V(C)` belongs to `IsFloorTuranGraph` and
  `G` has a unique light vertex `v₀ ∉ C` of weight `c(u) - 1`, `G` is isomorphic either to the
  paraglider graph `X = \overline{P_2 \cup P_3}` or to `Y = \overline{P_3}`.
- `subcase_one_two_induce_isFloorTuranGraph`: when `G \ V(C)` belongs to `IsFloorTuranGraph` and
  every vertex of `G` has weight `c(u)`, `G` itself belongs to `IsFloorTuranGraph`.
- `case_one_induce_isFloorTuranGraph`: combined classification showing that whenever `G ≠ ⊤` is
  vertex-localized extremal and `G \ V(C)` belongs to `IsFloorTuranGraph`, `G` belongs to
  `IsFloorTuranGraph` or is isomorphic to `X` or `Y`.

## Source correspondence

- `\label{sbc1.1}`, `\label{**}`:
  `subcase_one_one_induce_isFloorTuranGraph`.
- `\label{1.2.1}`, `\label{1.2.3}`:
  `subcase_one_two_induce_isFloorTuranGraph`.
- Case 1: `case_one_induce_isFloorTuranGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_02806

open Finset Fintype SimpleGraph

/-! ### 1. Shared Induced-Complement and Edge-Bound Helpers -/

private lemma card_compl_eq_sub {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V) :
    Fintype.card ↥((C : Set V)ᶜ) = Fintype.card V - #C := by
  change Fintype.card {x // x ∉ C} = Fintype.card V - #C
  rw [Fintype.card_subtype_compl (fun x ↦ x ∈ C), Fintype.card_coe]

private lemma card_add_card_compl_eq {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V) :
    #C + Fintype.card ↥((C : Set V)ᶜ) = Fintype.card V := by
  have hle : #C ≤ Fintype.card V := C.card_le_univ
  have hsub := card_compl_eq_sub C
  omega

private lemma card_compl_real_eq_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (Fintype.card ↥((C : Set V)ᶜ) : ℝ) =
      (Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ) := by
  have hcu : vertexCliqueWeight G u = G.cliqueNum :=
    vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
  have hcard : #C = vertexCliqueWeight G u := hC.card_eq.trans hcu.symm
  rw [card_compl_eq_sub C, Nat.cast_sub C.card_le_univ, hcard]

private lemma sum_compl_add_sum_clique {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset V) (f : V → ℝ) :
    (∑ v : ↥((C : Set V)ᶜ), f v.1) + ∑ v ∈ C, f v = ∑ v : V, f v := by
  have hcompl : (∑ v : ↥((C : Set V)ᶜ), f v.1) = ∑ v ∈ Finset.univ \ C, f v := by
    refine Finset.sum_bij (fun (v : ↥((C : Set V)ᶜ)) _ ↦ v.1)
      (fun v _ ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    rw [Finset.mem_sdiff] at hx
    exact ⟨⟨x, hx.2⟩, Finset.mem_univ _, rfl⟩
  rw [hcompl, Finset.sum_sdiff (Finset.subset_univ C)]

private lemma sum_induce_const_wt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {r : ℕ}
    (hG'_wt : ∀ v : ↥((C : Set V)ᶜ), vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v = r) :
    (∑ v : ↥((C : Set V)ᶜ),
        ((vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ) - 1) /
          (vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ)) =
      (Fintype.card ↥((C : Set V)ᶜ) : ℝ) * (((r : ℝ) - 1) / (r : ℝ)) := by
  have hcongr :
      (∑ v : ↥((C : Set V)ᶜ),
        ((vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ) - 1) /
          (vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ)) =
        ∑ _v : ↥((C : Set V)ᶜ), (((r : ℝ) - 1) / (r : ℝ)) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [hG'_wt v]
  rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma choose_two_real_eq {k : ℕ} :
    ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hk : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hk' := congrArg (Nat.cast (R := ℝ)) hk
  cases k with
  | zero => simp
  | succ m => push_cast at hk' ⊢; linarith

private lemma bound_sub_edges_lt_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hExt : IsVertexLocalizedExtremal G) :
    vertexLocalizedBound G - (#G.edgeFinset : ℝ) < 1 := by
  have hlt := Int.lt_floor_add_one (vertexLocalizedBound G)
  rw [← (isVertexLocalizedExtremal_iff G).mp hExt] at hlt
  push_cast at hlt
  linarith

private lemma eq_top_of_iso_turanGraph_le {W : Type*} [Fintype W] {H : SimpleGraph W}
    {r : ℕ} (e : H ≃g turanGraph (Fintype.card W) r) (hcard : Fintype.card W ≤ r) :
    H = ⊤ := by
  have htop : turanGraph (Fintype.card W) r = ⊤ := turanGraph_eq_top.mpr (Or.inr hcard)
  ext x y
  rw [← e.map_rel_iff, top_adj]
  have h_adj := (congrFun₂ (congrArg SimpleGraph.Adj htop) (e x) (e y)).to_iff
  rw [top_adj] at h_adj
  exact h_adj.trans e.injective.ne_iff

/-! ### 2. Subcase 1.1: Fractional-Part Bounds and Subsubcase 1.1.1 -/

private lemma subcase_one_one_fract_B_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u v₀ : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) (hv₀ : v₀ ∉ C)
    (ht2 : 2 ≤ vertexCliqueWeight G u)
    (hwt₀ : vertexCliqueWeight G v₀ = vertexCliqueWeight G u - 1)
    (hwt : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) :
    Int.fract ((vertexCliqueWeight G u : ℝ) *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) =
      ((vertexCliqueWeight G v₀ : ℝ) - 1) / (vertexCliqueWeight G v₀ : ℝ) := by
  set S := (C : Set V)ᶜ
  let s₀ : S := ⟨v₀, hv₀⟩
  let f : V → ℝ := fun v ↦ ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)
  have hfl := extremal_weight_sum_floor_eq hExt hC hu
  change Int.fract ((vertexCliqueWeight G u : ℝ) * ∑ v : S, f v.1) = f v₀
  rw [Int.fract, hfl, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
  have herase :
      ∑ v ∈ Finset.univ.erase s₀,
        ((vertexCliqueWeight G u : ℝ) * f v.1 - (vertexCliqueWeight G v.1 : ℝ) * f v.1) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [hwt v.1 (fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)), sub_self]
  rw [herase, add_zero]
  have hsub1 : (vertexCliqueWeight G u : ℝ) - (vertexCliqueWeight G v₀ : ℝ) = 1 := by
    rw [hwt₀, Nat.cast_sub (by omega : 1 ≤ vertexCliqueWeight G u), Nat.cast_one]
    ring
  change (vertexCliqueWeight G u : ℝ) * f v₀ - (vertexCliqueWeight G v₀ : ℝ) * f v₀ = f v₀
  linear_combination f v₀ * hsub1

private lemma subcase_one_one_fract_A_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u v₀ : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) (hv₀ : v₀ ∉ C)
    {r : ℕ} (hr1 : 1 ≤ r)
    (hG'_wt : ∀ v : ↥((C : Set V)ᶜ), vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v = r)
    (hc₀_ge : r ≤ vertexCliqueWeight G v₀)
    (ht_ge : r + 1 ≤ vertexCliqueWeight G u)
    (hwt : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) :
    ((Fintype.card ↥((C : Set V)ᶜ) : ℝ) - 1) * (Fintype.card ↥((C : Set V)ᶜ) : ℝ) /
        (2 * (r : ℝ) * ((r : ℝ) + 1)) ≤
      Int.fract (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) := by
  set S := (C : Set V)ᶜ
  let s₀ : S := ⟨v₀, hv₀⟩
  set m := Fintype.card S
  let f : V → ℝ := fun v ↦ ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)
  let g : S → ℝ := fun v ↦
    ((vertexCliqueWeight (G.induce S) v : ℝ) - 1) / (vertexCliqueWeight (G.induce S) v : ℝ)
  have hfl := extremal_induce_floor_eq hExt hC hu
  change Int.floor (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 * ∑ v : S, g v) =
    Int.floor (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 * ∑ v : S, f v.1) at hfl
  have hm_real : (m : ℝ) = (Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ) :=
    card_compl_real_eq_sub hC hu
  have hfract_ge :
      (m : ℝ) / 2 * (∑ v : S, (f v.1 - g v)) ≤
        Int.fract (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
          ∑ v : S, f v.1) := by
    rw [Int.fract, ← hfl, ← hm_real, Finset.sum_sub_distrib]
    have hle := Int.floor_le ((m : ℝ) / 2 * ∑ v : S, g v)
    linarith
  have hg_eq : ∀ v : S, g v = ((r : ℝ) - 1) / (r : ℝ) := fun v ↦ by dsimp only [g]; rw [hG'_wt v]
  have hs₀_nonneg : 0 ≤ f v₀ - g s₀ := by
    rw [hg_eq s₀]; exact sub_nonneg.mpr (sub_one_div_mono hr1 hc₀_ge)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have herase_ge : ∀ v ∈ Finset.univ.erase s₀,
      1 / ((r : ℝ) * ((r : ℝ) + 1)) ≤ f v.1 - g v := fun v hv ↦ by
    have hv_ne : v.1 ≠ v₀ := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
    have hfv : ((r : ℝ) + 1 - 1) / ((r : ℝ) + 1) ≤ f v.1 := by
      dsimp only [f]; rw [hwt v.1 hv_ne]
      have hcast := sub_one_div_mono (by omega : 1 ≤ r + 1) ht_ge
      push_cast at hcast; exact hcast
    rw [hg_eq v]
    have hdiff_id : ((r : ℝ) + 1 - 1) / ((r : ℝ) + 1) - ((r : ℝ) - 1) / (r : ℝ) =
        1 / ((r : ℝ) * ((r : ℝ) + 1)) := by field_simp; ring
    linarith
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hcard_erase : ((#(Finset.univ.erase s₀) : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ,
      Nat.cast_sub hm_pos, Nat.cast_one]
  have hsum_low :
      ((m : ℝ) - 1) * (1 / ((r : ℝ) * ((r : ℝ) + 1))) ≤ ∑ v : S, (f v.1 - g v) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    have hsub_sum : ((m : ℝ) - 1) * (1 / ((r : ℝ) * ((r : ℝ) + 1))) ≤
        ∑ v ∈ Finset.univ.erase s₀, (f v.1 - g v) := by
      rw [← hcard_erase, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum herase_ge
    linarith
  calc
    ((m : ℝ) - 1) * (m : ℝ) / (2 * (r : ℝ) * ((r : ℝ) + 1))
        = (m : ℝ) / 2 * (((m : ℝ) - 1) * (1 / ((r : ℝ) * ((r : ℝ) + 1)))) := by field_simp
    _ ≤ (m : ℝ) / 2 * ∑ v : S, (f v.1 - g v) :=
        mul_le_mul_of_nonneg_left hsum_low (by positivity)
    _ ≤ Int.fract (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
          ∑ v : S, f v.1) := hfract_ge

private lemma subcase_one_one_card_mul_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u v₀ : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) (hv₀ : v₀ ∉ C)
    {r : ℕ} (hr1 : 1 ≤ r)
    (hG'_wt : ∀ v : ↥((C : Set V)ᶜ), vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v = r)
    (hwt₀ : vertexCliqueWeight G v₀ = vertexCliqueWeight G u - 1)
    (hwt : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) :
    (Fintype.card ↥((C : Set V)ᶜ) - 1) * Fintype.card ↥((C : Set V)ᶜ) < 2 * (r + 1) := by
  set S := (C : Set V)ᶜ
  let s₀ : S := ⟨v₀, hv₀⟩
  set m := Fintype.card S
  have hc₀_ge : r ≤ vertexCliqueWeight G v₀ :=
    (hG'_wt s₀).symm ▸ vertexCliqueWeight_induce_le G S s₀
  have hA := subcase_one_one_fract_A_ge hExt hC hu hv₀ hr1 hG'_wt hc₀_ge (by omega) hwt
  have hB := subcase_one_one_fract_B_eq hExt hC hu hv₀ (by omega) hwt₀ hwt
  have hfract := extremal_fract_sum_lt_one hExt hC hu
  have hc₀_pos : (0 : ℝ) < (vertexCliqueWeight G v₀ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr1.trans hc₀_ge))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have h1_sub :
      1 - ((vertexCliqueWeight G v₀ : ℝ) - 1) / (vertexCliqueWeight G v₀ : ℝ) =
        1 / (vertexCliqueWeight G v₀ : ℝ) := by field_simp; ring
  have hinv_le : 1 / (vertexCliqueWeight G v₀ : ℝ) ≤ 1 / (r : ℝ) :=
    one_div_le_one_div_of_le hr_pos (by exact_mod_cast hc₀_ge)
  have hfrac_lt : ((m : ℝ) - 1) * (m : ℝ) / (2 * (r : ℝ) * ((r : ℝ) + 1)) < 1 / (r : ℝ) := by
    linarith
  rw [div_lt_iff₀ (by positivity)] at hfrac_lt
  have hrhs : 1 / (r : ℝ) * (2 * (r : ℝ) * ((r : ℝ) + 1)) = 2 * ((r : ℝ) + 1) := by field_simp
  rw [hrhs] at hfrac_lt
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hnat_real : (((m - 1) * m : ℕ) : ℝ) < ((2 * (r + 1) : ℕ) : ℝ) := by
    push_cast [hm_pos]; exact hfrac_lt
  exact_mod_cast hnat_real

private lemma subsubcase_one_one_one_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u v₀ : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) (hv₀ : v₀ ∉ C)
    {r : ℕ} (hr1 : 1 ≤ r) (hm_gt : r + 1 ≤ Fintype.card ↥((C : Set V)ᶜ))
    (hG'_wt : ∀ v : ↥((C : Set V)ᶜ), vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v = r)
    (hwt₀ : vertexCliqueWeight G v₀ = vertexCliqueWeight G u - 1)
    (hwt : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) :
    False := by
  have hsum_card := card_add_card_compl_eq C
  have hmul_lt := subcase_one_one_card_mul_lt hExt hC hu hv₀ hr1 hG'_wt hwt₀ hwt
  set S := (C : Set V)ᶜ
  set m := Fintype.card S
  have hmul_ge : r * (r + 1) ≤ (m - 1) * m := Nat.mul_le_mul (by omega) hm_gt
  have hr_eq1 : r = 1 := by nlinarith
  subst hr_eq1
  have hm_ge2 : 2 ≤ m := hm_gt
  have hc₀_ge1 : 1 ≤ vertexCliqueWeight G v₀ := one_le_vertexCliqueWeight G v₀
  have ht_ge2 : 2 ≤ vertexCliqueWeight G u := by omega
  have hcu : vertexCliqueWeight G u = G.cliqueNum :=
    vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
  have hC_ge2 : 2 ≤ #C := by rw [hC.card_eq, ← hcu]; exact ht_ge2
  have hne_bot : G ≠ ⊥ := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #C)
    exact fun hbot ↦ by have hadj := hC.isClique ha hb hab; rw [hbot] at hadj; exact hadj
  have hcardV_ge4 : 4 ≤ Fintype.card V := by omega
  have hnY : ¬ IsPathThreeComplGraph G := fun hY ↦ by have h3 := hY.card_eq; omega
  have hconn : G.Connected := claim_connected_of_extremal hExt hne_bot hnY
  have hc₀_ge2 : 2 ≤ vertexCliqueWeight G v₀ := by
    rw [two_le_vertexCliqueWeight_iff]
    obtain ⟨p⟩ := hconn.preconnected v₀ u
    cases p with
    | nil => exact False.elim (hv₀ hu)
    | cons hadj _ => exact ⟨_, hadj⟩
  have hwt_all_ge2 : ∀ v : S, 2 ≤ vertexCliqueWeight G v.1 := fun v ↦ by
    by_cases hv : v.1 = v₀
    · exact hv ▸ hc₀_ge2
    · rw [hwt v.1 hv]; exact ht_ge2
  have hfl_eq := extremal_induce_floor_eq hExt hC hu
  rw [← card_compl_real_eq_sub hC hu, sum_induce_const_wt hG'_wt] at hfl_eq
  have hzero_lhs : (m : ℝ) / 2 * ((m : ℝ) * ((((1 : ℕ) : ℝ) - 1) / ((1 : ℕ) : ℝ))) = 0 := by ring
  rw [hzero_lhs, Int.floor_zero] at hfl_eq
  change 0 = Int.floor ((m : ℝ) / 2 *
    ∑ v : S, ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) at hfl_eq
  have hS_sum_ge :
      (m : ℝ) * (1 / 2 : ℝ) ≤
        ∑ v : S, ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
    have hterm : ∀ v ∈ (Finset.univ : Finset S),
        (1 / 2 : ℝ) ≤ ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
      intro v _
      have h12 : (1 / 2 : ℝ) = ((2 : ℕ) - 1 : ℝ) / (2 : ℕ) := by norm_num
      rw [h12]; exact sub_one_div_mono (by decide : 1 ≤ 2) (hwt_all_ge2 v)
    calc
      (m : ℝ) * (1 / 2 : ℝ) = ∑ _v : S, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ v : S,
            ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) :=
          Finset.sum_le_sum hterm
  have hm_real_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
  have hone_le_A :
      (1 : ℝ) ≤
        (m : ℝ) / 2 *
          ∑ v : S, ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
    have hprod := mul_le_mul_of_nonneg_left hS_sum_ge (show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity)
    nlinarith
  have hfl_ge1 :
      (1 : ℤ) ≤
        Int.floor ((m : ℝ) / 2 *
          ∑ v : S, ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) :=
    Int.le_floor.mpr (by norm_num; exact hone_le_A)
  omega

/-! ### 3. Subsubcase 1.1.2: Complete Complement of Size `r ∈ {1, 2, 3}` -/

private lemma card_clique_and_total_of_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {u : V} {m : ℕ}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hm : Fintype.card ↥((C : Set V)ᶜ) = m) :
    #C = vertexCliqueWeight G u ∧ Fintype.card V = vertexCliqueWeight G u + m := by
  have hcard : #C = vertexCliqueWeight G u :=
    hC.card_eq.trans (vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu).symm
  have hsum := card_add_card_compl_eq C
  exact ⟨hcard, by omega⟩

private lemma subsubcase_one_one_two_r_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u v₀ : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) (hv₀ : v₀ ∉ C)
    (hm1 : Fintype.card ↥((C : Set V)ᶜ) = 1)
    (hwt₀ : vertexCliqueWeight G v₀ = vertexCliqueWeight G u - 1)
    (hwt : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) :
    IsPathThreeComplGraph G := by
  obtain ⟨hC_card, hcardV⟩ := card_clique_and_total_of_compl hC hu hm1
  set S := (C : Set V)ᶜ
  let s₀ : S := ⟨v₀, hv₀⟩
  set t := vertexCliqueWeight G u
  have hc₀_ge1 : 1 ≤ vertexCliqueWeight G v₀ := one_le_vertexCliqueWeight G v₀
  have ht_ge2 : 2 ≤ t := by omega
  have hS_sub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hm1.le
  have hS_univ : (Finset.univ : Finset S) = {s₀} := by ext x; simp [Subsingleton.elim x s₀]
  by_cases ht2 : t = 2
  · obtain ⟨u₁, u₂, hu₁₂, hC_eq⟩ := Finset.card_eq_two.mp (hC_card.trans ht2)
    have hadj₁₂ : G.Adj u₁ u₂ :=
      hC.isClique (hC_eq ▸ Finset.mem_insert_self _ _) (hC_eq ▸ by simp) hu₁₂
    have hisol : ∀ w : V, ¬ G.Adj v₀ w := (vertexCliqueWeight_eq_one_iff G v₀).mp (by omega)
    have hv₀_ne₁ : v₀ ≠ u₁ := fun h ↦ hv₀ (h ▸ hC_eq ▸ Finset.mem_insert_self _ _)
    have hv₀_ne₂ : v₀ ≠ u₂ := fun h ↦ hv₀ (h ▸ hC_eq ▸ by simp)
    let f : Fin 3 → V := fun i ↦ if i.1 = 0 then u₁ else if i.1 = 1 then v₀ else u₂
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        dsimp only [f, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          Nat.reduceEqDiff, ↓reduceIte] at hij ⊢
      all_goals
        first
        | exact False.elim (hv₀_ne₁ hij)
        | exact False.elim (hv₀_ne₁ hij.symm)
        | exact False.elim (hv₀_ne₂ hij)
        | exact False.elim (hv₀_ne₂ hij.symm)
        | exact False.elim (hu₁₂ hij)
        | exact False.elim (hu₁₂ hij.symm)
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by rw [Fintype.card_fin, hcardV, ht2]⟩
    let iso : pathThreeComplGraph ≃g G :=
      ⟨Equiv.ofBijective f hf_bij, by
        intro i j
        fin_cases i <;> fin_cases j
        all_goals
          simp only [Equiv.ofBijective_apply, f, Nat.reduceEqDiff, ↓reduceIte]
          first
          | exact iff_of_false (G.loopless.irrefl _) (by decide)
          | exact iff_of_false (hisol _) (by decide)
          | exact iff_of_false (fun h ↦ hisol _ h.symm) (by decide)
          | exact iff_of_true hadj₁₂ (by decide)
          | exact iff_of_true hadj₁₂.symm (by decide)⟩
    exact ⟨iso.symm⟩
  · exfalso
    have ht_ge3 : 3 ≤ t := by omega
    have hG'_empty : (G.induce S).edgeFinset = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false, mem_edgeFinset]
      refine Sym2.ind (fun a b hab ↦ ?_) e
      rw [mem_edgeSet] at hab
      exact (G.induce S).ne_of_adj hab (Subsingleton.elim a b)
    have hcross : ∑ v : S, #(C.filter (G.Adj v.1)) = t - 2 := by
      rw [hS_univ, Finset.sum_singleton, extremal_cross_neighbor_card hExt hC hu s₀]
      change vertexCliqueWeight G v₀ - 1 = t - 2
      omega
    have hedge_real : (#G.edgeFinset : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 + ((t : ℝ) - 2) := by
      have hedge_nat : #G.edgeFinset = t.choose 2 + (t - 2) := by
        rw [card_edgeFinset_partition G C hC.isClique, hC_card, hG'_empty, Finset.card_empty,
          add_zero, hcross]
      rw [hedge_nat, Nat.cast_add, choose_two_real_eq, Nat.cast_sub (by omega : 2 ≤ t)]
      norm_num
    let f : V → ℝ := fun v ↦ ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)
    have hsum_C : ∑ v ∈ C, f v = (t : ℝ) - 1 := by
      have hcongr : ∑ v ∈ C, f v = ∑ _v ∈ C, (((t : ℝ) - 1) / (t : ℝ)) :=
        Finset.sum_congr rfl fun v hv ↦ by dsimp only [f]; rw [hwt v (fun h ↦ hv₀ (h ▸ hv))]
      have ht_ne : (t : ℝ) ≠ 0 := by positivity
      rw [hcongr, Finset.sum_const, hC_card, nsmul_eq_mul, mul_div_cancel₀ _ ht_ne]
    have hsum_S : ∑ v : S, f v.1 = ((t : ℝ) - 2) / ((t : ℝ) - 1) := by
      rw [hS_univ, Finset.sum_singleton]
      dsimp only [f, s₀]
      rw [hwt₀, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      ring
    have hVLB :
        vertexLocalizedBound G =
          ((t : ℝ) + 1) / 2 * (((t : ℝ) - 1) + ((t : ℝ) - 2) / ((t : ℝ) - 1)) := by
      rw [vertexLocalizedBound_def, hcardV, Nat.cast_add, Nat.cast_one,
        ← sum_compl_add_sum_clique C f, hsum_S, hsum_C]
      ring
    have hlt := bound_sub_edges_lt_one hExt
    rw [hVLB, hedge_real] at hlt
    have ht_real : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge3
    have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    have hident :
        2 * ((t : ℝ) - 1) *
            (((t : ℝ) + 1) / 2 * (((t : ℝ) - 1) + ((t : ℝ) - 2) / ((t : ℝ) - 1)) -
              ((t : ℝ) * ((t : ℝ) - 1) / 2 + ((t : ℝ) - 2))) =
          3 * (t : ℝ) - 5 := by field_simp [ht1_pos.ne']; ring
    nlinarith

private lemma subsubcase_one_one_two_r_eq_two_wt_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u v₀ : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) (hv₀ : v₀ ∉ C)
    (hm2 : Fintype.card ↥((C : Set V)ᶜ) = 2)
    (ht_ge3 : 3 ≤ vertexCliqueWeight G u)
    {s₁ : ↥((C : Set V)ᶜ)} (hs₁_ne : s₁ ≠ ⟨v₀, hv₀⟩)
    (hS_univ : (Finset.univ : Finset ↥((C : Set V)ᶜ)) = {⟨v₀, hv₀⟩, s₁})
    (hwt₀ : vertexCliqueWeight G v₀ = vertexCliqueWeight G u - 1)
    (hwt : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) :
    vertexCliqueWeight G u = 3 := by
  set t := vertexCliqueWeight G u
  let f : V → ℝ := fun v ↦ ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)
  have hv₁_ne_v₀ : s₁.1 ≠ v₀ := fun h ↦ hs₁_ne (Subtype.ext h)
  have hsum_S :
      ∑ v : ↥((C : Set V)ᶜ), f v.1 = ((t : ℝ) - 2) / ((t : ℝ) - 1) + ((t : ℝ) - 1) / (t : ℝ) := by
    rw [hS_univ, Finset.sum_pair hs₁_ne.symm]
    dsimp only [f]
    rw [hwt₀, hwt s₁.1 hv₁_ne_v₀, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    ring
  let A : ℝ := ((Fintype.card V : ℝ) - (t : ℝ)) / 2 * ∑ v : ↥((C : Set V)ᶜ), f v.1
  have hA_eq : A = ((t : ℝ) - 2) / ((t : ℝ) - 1) + ((t : ℝ) - 1) / (t : ℝ) := by
    dsimp only [A]; rw [← card_compl_real_eq_sub hC hu, hm2, hsum_S]; norm_num
  have ht_real : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge3
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have hfl_A : Int.floor A = 1 := by
    rw [Int.floor_eq_iff, hA_eq]
    refine ⟨?_, ?_⟩
    · have h1 : (1 / 2 : ℝ) ≤ ((t : ℝ) - 2) / ((t : ℝ) - 1) := by
        rw [div_le_div_iff₀ (by positivity) ht1_pos]; linarith
      have h2 : (2 / 3 : ℝ) ≤ ((t : ℝ) - 1) / (t : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) ht_pos]; linarith
      linarith
    · have h1 : ((t : ℝ) - 2) / ((t : ℝ) - 1) < 1 := (div_lt_one ht1_pos).mpr (by linarith)
      have h2 : ((t : ℝ) - 1) / (t : ℝ) < 1 := (div_lt_one ht_pos).mpr (by linarith)
      linarith
  have hfract_A : Int.fract A = A - 1 := by rw [Int.fract, hfl_A]; norm_num
  have hfract_B := subcase_one_one_fract_B_eq hExt hC hu hv₀ (by omega) hwt₀ hwt
  have hfract_sum := extremal_fract_sum_lt_one hExt hC hu
  change Int.fract A + Int.fract ((t : ℝ) * ∑ v : ↥((C : Set V)ᶜ), f v.1) < 1 at hfract_sum
  rw [hfract_A, hA_eq, hfract_B, hwt₀, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    at hfract_sum
  have hprod_pos : (0 : ℝ) < (t : ℝ) * ((t : ℝ) - 1) := by positivity
  have hident :
      (t : ℝ) * ((t : ℝ) - 1) *
          ((((t : ℝ) - 2) / ((t : ℝ) - 1) + ((t : ℝ) - 1) / (t : ℝ) - 1) +
            (((t : ℝ) - 1 - 1) / ((t : ℝ) - 1))) =
        2 * (t : ℝ) ^ 2 - 5 * (t : ℝ) + 1 := by
    field_simp [ht_pos.ne', ht1_pos.ne']; ring
  have ht_lt4_real : (t : ℝ) < 4 := by nlinarith
  have ht_lt4 : t < 4 := by exact_mod_cast ht_lt4_real
  omega

private lemma subsubcase_one_one_two_r_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u v₀ : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) (hv₀ : v₀ ∉ C)
    (hm2 : Fintype.card ↥((C : Set V)ᶜ) = 2)
    (hG'_top : G.induce ((C : Set V)ᶜ) = ⊤)
    (hwt₀ : vertexCliqueWeight G v₀ = vertexCliqueWeight G u - 1)
    (hwt : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) :
    IsParagliderGraph G := by
  obtain ⟨hC_card, hcardV⟩ := card_clique_and_total_of_compl hC hu hm2
  set S := (C : Set V)ᶜ
  let s₀ : S := ⟨v₀, hv₀⟩
  set t := vertexCliqueWeight G u
  have hc₀_ge2 : 2 ≤ vertexCliqueWeight G v₀ := by
    have htop_wt : vertexCliqueWeight (G.induce S) s₀ = 2 := by
      rw [hG'_top, vertexCliqueWeight_top, hm2]
    exact htop_wt ▸ vertexCliqueWeight_induce_le G S s₀
  have ht_ge3 : 3 ≤ t := by omega
  have herase_card1 : #((Finset.univ : Finset S).erase s₀) = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ, hm2]
  obtain ⟨s₁, hs₁_eq⟩ := Finset.card_eq_one.mp herase_card1
  have hs₁_ne_s₀ : s₁ ≠ s₀ :=
    (Finset.mem_erase.mp (hs₁_eq ▸ Finset.mem_singleton_self s₁)).1
  let v₁ : V := s₁.1
  have hv₁_notC : v₁ ∉ C := s₁.2
  have hv₁_ne_v₀ : v₁ ≠ v₀ := fun h ↦ hs₁_ne_s₀ (Subtype.ext h)
  have hS_univ : (Finset.univ : Finset S) = {s₀, s₁} := by
    rw [← Finset.insert_erase (Finset.mem_univ s₀), hs₁_eq]
  have hadj_v₀v₁ : G.Adj v₀ v₁ := by
    change (G.induce S).Adj s₀ s₁; rw [hG'_top, top_adj]; exact hs₁_ne_s₀.symm
  have ht_eq3 : t = 3 :=
    subsubcase_one_one_two_r_eq_two_wt_eq_three hExt hC hu hv₀ hm2 ht_ge3 hs₁_ne_s₀ hS_univ
      hwt₀ hwt
  have hc₀_eq2 : vertexCliqueWeight G v₀ = 2 := by omega
  have hc₁_eq3 : vertexCliqueWeight G v₁ = 3 := (hwt v₁ hv₁_ne_v₀).trans ht_eq3
  have hNv₀_card : #(C.filter (G.Adj v₀)) = 1 := by
    rw [extremal_cross_neighbor_card hExt hC hu s₀]
    change vertexCliqueWeight G v₀ - 1 = 1; omega
  have hNv₁_card : #(C.filter (G.Adj v₁)) = 2 := by
    rw [extremal_cross_neighbor_card hExt hC hu s₁]
    change vertexCliqueWeight G v₁ - 1 = 2; omega
  obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hNv₀_card
  have hu₀_mem : u₀ ∈ C.filter (G.Adj v₀) := hu₀_eq ▸ Finset.mem_singleton_self u₀
  have hu₀_C : u₀ ∈ C := (Finset.mem_filter.mp hu₀_mem).1
  have hadj_v₀u₀ : G.Adj v₀ u₀ := (Finset.mem_filter.mp hu₀_mem).2
  have hnadj_v₁u₀ : ¬ G.Adj v₁ u₀ := by
    intro hadj_v₁u₀
    let K : Finset V := {v₀, v₁, u₀}
    have hv₀_u₀ : v₀ ≠ u₀ := fun h ↦ hv₀ (h ▸ hu₀_C)
    have hv₁_u₀ : v₁ ≠ u₀ := fun h ↦ hv₁_notC (h ▸ hu₀_C)
    have hK_card : #K = 3 := by
      have h1 : v₀ ∉ ({v₁, u₀} : Finset V) := by simp [hv₁_ne_v₀.symm, hv₀_u₀]
      have h2 : v₁ ∉ ({u₀} : Finset V) := by simp [hv₁_u₀]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_singleton]
    have hK_cl : G.IsClique (K : Set V) := by
      intro a ha b hb hab
      simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (hab rfl)
        | exact hadj_v₀v₁
        | exact hadj_v₀v₁.symm
        | exact hadj_v₀u₀
        | exact hadj_v₀u₀.symm
        | exact hadj_v₁u₀
        | exact hadj_v₁u₀.symm
    have h3_le : 3 ≤ vertexCliqueWeight G v₀ :=
      le_vertexCliqueWeight_of_isNClique (by simp [K]) ⟨hK_cl, hK_card⟩
    omega
  have hNv₁_sub : C.filter (G.Adj v₁) ⊆ C.erase u₀ := fun w hw ↦ by
    rw [Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨fun h ↦ hnadj_v₁u₀ (h ▸ hw.2), hw.1⟩
  have hC_erase_card : #(C.erase u₀) = 2 := by
    rw [Finset.card_erase_of_mem hu₀_C, hC_card, ht_eq3]
  have hNv₁_eq : C.filter (G.Adj v₁) = C.erase u₀ :=
    Finset.eq_of_subset_of_card_le hNv₁_sub (by omega)
  obtain ⟨u₁, u₂, hu₁₂, herase_u₀_eq⟩ := Finset.card_eq_two.mp hC_erase_card
  have hu₁_erase : u₁ ∈ C.erase u₀ := herase_u₀_eq ▸ Finset.mem_insert_self _ _
  have hu₂_erase : u₂ ∈ C.erase u₀ := herase_u₀_eq ▸ by simp
  have hu₁_ne_u₀ : u₁ ≠ u₀ := (Finset.mem_erase.mp hu₁_erase).1
  have hu₂_ne_u₀ : u₂ ≠ u₀ := (Finset.mem_erase.mp hu₂_erase).1
  have hu₁_C : u₁ ∈ C := (Finset.mem_erase.mp hu₁_erase).2
  have hu₂_C : u₂ ∈ C := (Finset.mem_erase.mp hu₂_erase).2
  have hadj_v₁u₁ : G.Adj v₁ u₁ := (Finset.mem_filter.mp (hNv₁_eq.symm ▸ hu₁_erase)).2
  have hadj_v₁u₂ : G.Adj v₁ u₂ := (Finset.mem_filter.mp (hNv₁_eq.symm ▸ hu₂_erase)).2
  have hnadj_v₀u₁ : ¬ G.Adj v₀ u₁ := fun h ↦
    hu₁_ne_u₀ (Finset.mem_singleton.mp (hu₀_eq ▸ Finset.mem_filter.mpr ⟨hu₁_C, h⟩))
  have hnadj_v₀u₂ : ¬ G.Adj v₀ u₂ := fun h ↦
    hu₂_ne_u₀ (Finset.mem_singleton.mp (hu₀_eq ▸ Finset.mem_filter.mpr ⟨hu₂_C, h⟩))
  have hadj_u₀u₁ : G.Adj u₀ u₁ := hC.isClique hu₀_C hu₁_C hu₁_ne_u₀.symm
  have hadj_u₀u₂ : G.Adj u₀ u₂ := hC.isClique hu₀_C hu₂_C hu₂_ne_u₀.symm
  have hadj_u₁u₂ : G.Adj u₁ u₂ := hC.isClique hu₁_C hu₂_C hu₁₂
  have hv₀_ne_u₀ : v₀ ≠ u₀ := fun h ↦ hv₀ (h ▸ hu₀_C)
  have hv₀_ne_u₁ : v₀ ≠ u₁ := fun h ↦ hv₀ (h ▸ hu₁_C)
  have hv₀_ne_u₂ : v₀ ≠ u₂ := fun h ↦ hv₀ (h ▸ hu₂_C)
  have hv₁_ne_u₀ : v₁ ≠ u₀ := fun h ↦ hv₁_notC (h ▸ hu₀_C)
  have hv₁_ne_u₁ : v₁ ≠ u₁ := fun h ↦ hv₁_notC (h ▸ hu₁_C)
  have hv₁_ne_u₂ : v₁ ≠ u₂ := fun h ↦ hv₁_notC (h ▸ hu₂_C)
  have hcardV_5 : Fintype.card V = 5 := by omega
  let g : Fin 2 ⊕ Fin 3 → V
    | Sum.inl i => if i.1 = 0 then v₁ else u₀
    | Sum.inr j => if j.1 = 0 then u₁ else if j.1 = 1 then v₀ else u₂
  have hg_inj : Function.Injective g := by
    intro x y hxy
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j
    all_goals
      dsimp only [g, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.reduceEqDiff, ↓reduceIte] at hxy
      first
      | rfl
      | exact False.elim (hv₁_ne_u₀ hxy)
      | exact False.elim (hv₁_ne_u₀ hxy.symm)
      | exact False.elim (hv₁_ne_u₁ hxy)
      | exact False.elim (hv₁_ne_u₁ hxy.symm)
      | exact False.elim (hv₁_ne_v₀ hxy)
      | exact False.elim (hv₁_ne_v₀ hxy.symm)
      | exact False.elim (hv₁_ne_u₂ hxy)
      | exact False.elim (hv₁_ne_u₂ hxy.symm)
      | exact False.elim (hu₁_ne_u₀ hxy)
      | exact False.elim (hu₁_ne_u₀ hxy.symm)
      | exact False.elim (hv₀_ne_u₀ hxy)
      | exact False.elim (hv₀_ne_u₀ hxy.symm)
      | exact False.elim (hu₂_ne_u₀ hxy)
      | exact False.elim (hu₂_ne_u₀ hxy.symm)
      | exact False.elim (hv₀_ne_u₁ hxy)
      | exact False.elim (hv₀_ne_u₁ hxy.symm)
      | exact False.elim (hv₀_ne_u₂ hxy)
      | exact False.elim (hv₀_ne_u₂ hxy.symm)
      | exact False.elim (hu₁₂ hxy)
      | exact False.elim (hu₁₂ hxy.symm)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by rw [hcardV_5]; decide⟩
  let iso : paragliderGraph ≃g G :=
    ⟨Equiv.ofBijective g hg_bij, by
      intro x y
      rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j
      all_goals
        simp only [Equiv.ofBijective_apply, g, Nat.reduceEqDiff, ↓reduceIte]
        first
        | exact iff_of_false (G.loopless.irrefl _) (by decide)
        | exact iff_of_false hnadj_v₁u₀ (by decide)
        | exact iff_of_false (fun h ↦ hnadj_v₁u₀ h.symm) (by decide)
        | exact iff_of_false hnadj_v₀u₁ (by decide)
        | exact iff_of_false (fun h ↦ hnadj_v₀u₁ h.symm) (by decide)
        | exact iff_of_false hnadj_v₀u₂ (by decide)
        | exact iff_of_false (fun h ↦ hnadj_v₀u₂ h.symm) (by decide)
        | exact iff_of_true hadj_v₀v₁ (by decide)
        | exact iff_of_true hadj_v₀v₁.symm (by decide)
        | exact iff_of_true hadj_v₀u₀ (by decide)
        | exact iff_of_true hadj_v₀u₀.symm (by decide)
        | exact iff_of_true hadj_v₁u₁ (by decide)
        | exact iff_of_true hadj_v₁u₁.symm (by decide)
        | exact iff_of_true hadj_v₁u₂ (by decide)
        | exact iff_of_true hadj_v₁u₂.symm (by decide)
        | exact iff_of_true hadj_u₀u₁ (by decide)
        | exact iff_of_true hadj_u₀u₁.symm (by decide)
        | exact iff_of_true hadj_u₀u₂ (by decide)
        | exact iff_of_true hadj_u₀u₂.symm (by decide)
        | exact iff_of_true hadj_u₁u₂ (by decide)
        | exact iff_of_true hadj_u₁u₂.symm (by decide)⟩
  exact ⟨iso.symm⟩

private lemma subsubcase_one_one_two_r_eq_three_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u v₀ : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) (hv₀ : v₀ ∉ C)
    (hm3 : Fintype.card ↥((C : Set V)ᶜ) = 3)
    (hG'_top : G.induce ((C : Set V)ᶜ) = ⊤)
    (hwt₀ : vertexCliqueWeight G v₀ = vertexCliqueWeight G u - 1)
    (hwt : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) :
    False := by
  obtain ⟨hC_card, hcardV⟩ := card_clique_and_total_of_compl hC hu hm3
  set S := (C : Set V)ᶜ
  let s₀ : S := ⟨v₀, hv₀⟩
  set t := vertexCliqueWeight G u
  have hc₀_ge3 : 3 ≤ vertexCliqueWeight G v₀ := by
    have htop_wt : vertexCliqueWeight (G.induce S) s₀ = 3 := by
      rw [hG'_top, vertexCliqueWeight_top, hm3]
    exact htop_wt ▸ vertexCliqueWeight_induce_le G S s₀
  have ht_ge4 : 4 ≤ t := by omega
  have herase_card2 : #((Finset.univ : Finset S).erase s₀) = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ, hm3]
  have hG'_edges : #(G.induce S).edgeFinset = 3 := by
    have heq : (G.induce S).edgeFinset = (⊤ : SimpleGraph S).edgeFinset := by
      ext x; simp only [mem_edgeFinset]
      exact Sym2.ind (fun a b ↦ by simp only [mem_edgeSet, hG'_top]) x
    rw [heq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hm3]; decide
  have hcross : ∑ v : S, #(C.filter (G.Adj v.1)) = (t - 2) + 2 * (t - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    have hs₀_deg : #(C.filter (G.Adj v₀)) = t - 2 := by
      rw [extremal_cross_neighbor_card hExt hC hu s₀]
      change vertexCliqueWeight G v₀ - 1 = t - 2; omega
    have herase_deg : ∑ v ∈ (Finset.univ : Finset S).erase s₀, #(C.filter (G.Adj v.1)) =
        2 * (t - 1) := by
      have hcongr : ∑ v ∈ (Finset.univ : Finset S).erase s₀, #(C.filter (G.Adj v.1)) =
          ∑ _v ∈ (Finset.univ : Finset S).erase s₀, (t - 1) :=
        Finset.sum_congr rfl fun v hv ↦ by
          rw [extremal_cross_neighbor_card hExt hC hu v,
            hwt v.1 (fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h))]
      rw [hcongr, Finset.sum_const, herase_card2, smul_eq_mul]
    rw [hs₀_deg, herase_deg]
  have hedge_real :
      (#G.edgeFinset : ℝ) =
        (t : ℝ) * ((t : ℝ) - 1) / 2 + 3 + 2 * ((t : ℝ) - 1) + ((t : ℝ) - 2) := by
    have hedge_nat : #G.edgeFinset = t.choose 2 + 3 + ((t - 2) + 2 * (t - 1)) := by
      rw [card_edgeFinset_partition G C hC.isClique, hC_card, hG'_edges, hcross]
    rw [hedge_nat]; push_cast [choose_two_real_eq, (by omega : 2 ≤ t), (by omega : 1 ≤ t)]; ring
  let f : V → ℝ := fun v ↦ ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)
  have hsum_C : ∑ v ∈ C, f v = (t : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) := by
    have hcongr : ∑ v ∈ C, f v = ∑ _v ∈ C, (((t : ℝ) - 1) / (t : ℝ)) :=
      Finset.sum_congr rfl fun v hv ↦ by dsimp only [f]; rw [hwt v (fun h ↦ hv₀ (h ▸ hv))]
    rw [hcongr, Finset.sum_const, hC_card, nsmul_eq_mul]
  have hsum_S : ∑ v : S, f v.1 =
      ((t : ℝ) - 2) / ((t : ℝ) - 1) + 2 * (((t : ℝ) - 1) / (t : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    have hs₀_f : f v₀ = ((t : ℝ) - 2) / ((t : ℝ) - 1) := by
      dsimp only [f]; rw [hwt₀, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]; ring
    have herase_f : ∑ v ∈ (Finset.univ : Finset S).erase s₀, f v.1 =
        2 * (((t : ℝ) - 1) / (t : ℝ)) := by
      have hcongr : ∑ v ∈ (Finset.univ : Finset S).erase s₀, f v.1 =
          ∑ _v ∈ (Finset.univ : Finset S).erase s₀, (((t : ℝ) - 1) / (t : ℝ)) :=
        Finset.sum_congr rfl fun v hv ↦ by
          dsimp only [f]; rw [hwt v.1 (fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h))]
      rw [hcongr, Finset.sum_const, herase_card2, nsmul_eq_mul]; norm_num
    rw [hs₀_f, herase_f]
  have hVLB :
      vertexLocalizedBound G =
        ((t : ℝ) + 3) / 2 *
          (((t : ℝ) + 2) * (((t : ℝ) - 1) / (t : ℝ)) + ((t : ℝ) - 2) / ((t : ℝ) - 1)) := by
    rw [vertexLocalizedBound_def, hcardV, Nat.cast_add, ← sum_compl_add_sum_clique C f,
      hsum_S, hsum_C]
    push_cast; ring
  have hlt := bound_sub_edges_lt_one hExt
  rw [hVLB, hedge_real] at hlt
  have ht_real : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge4
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have hident :
      2 * (t : ℝ) * ((t : ℝ) - 1) *
          (((t : ℝ) + 3) / 2 *
              (((t : ℝ) + 2) * (((t : ℝ) - 1) / (t : ℝ)) + ((t : ℝ) - 2) / ((t : ℝ) - 1)) -
            ((t : ℝ) * ((t : ℝ) - 1) / 2 + 3 + 2 * ((t : ℝ) - 1) + ((t : ℝ) - 2))) =
        5 * (t : ℝ) ^ 2 - 15 * (t : ℝ) + 6 := by field_simp [ht_pos.ne', ht1_pos.ne']; ring
  have hprod_pos : (0 : ℝ) < 2 * (t : ℝ) * ((t : ℝ) - 1) := by positivity
  nlinarith

/-! ### 4. Exported Subcase 1.1 Classification -/

/-- If `G ≠ ⊤` is vertex-localized extremal, `C` is a maximum clique containing `u`, the induced
complement `G.induce ((C : Set V)ᶜ)` belongs to `IsFloorTuranGraph`, and there exists `v₀ ∉ C`
with `c(v₀) = c(u) - 1` and `c(v) = c(u)` for all `v ≠ v₀`, then `G` is isomorphic to either the
paraglider graph `paragliderGraph` or `pathThreeComplGraph`. -/
theorem subcase_one_one_induce_isFloorTuranGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) (hne_top : G ≠ ⊤)
    {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hG' : IsFloorTuranGraph (G.induce ((C : Set V)ᶜ)))
    {v₀ : V} (hv₀ : v₀ ∉ C)
    (hwt₀ : vertexCliqueWeight G v₀ = vertexCliqueWeight G u - 1)
    (hwt : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) :
    IsParagliderGraph G ∨ IsPathThreeComplGraph G := by
  have : Nonempty ↥((C : Set V)ᶜ) := nonempty_compl_of_ne_top hne_top hC
  obtain ⟨r, hr1, hrm, ⟨e⟩, -⟩ := isFloorTuranGraph_iff_exists_le.mp hG'
  have hG'_wt : ∀ v : ↥((C : Set V)ᶜ), vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v = r :=
    fun v ↦ by rw [← vertexCliqueWeight_congr e v, vertexCliqueWeight_turanGraph hr1 hrm]
  by_cases hm_gt : r + 1 ≤ Fintype.card ↥((C : Set V)ᶜ)
  · exact False.elim (subsubcase_one_one_one_false hExt hC hu hv₀ hr1 hm_gt hG'_wt hwt₀ hwt)
  · have hmr : Fintype.card ↥((C : Set V)ᶜ) = r := by omega
    have hmul_lt := subcase_one_one_card_mul_lt hExt hC hu hv₀ hr1 hG'_wt hwt₀ hwt
    rw [hmr] at hmul_lt
    have hr_le3 : r ≤ 3 := by zify [hr1] at hmul_lt; nlinarith
    have hG'_top : G.induce ((C : Set V)ᶜ) = ⊤ := eq_top_of_iso_turanGraph_le e hmr.le
    have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · exact Or.inr (subsubcase_one_one_two_r_eq_one hExt hC hu hv₀ hmr hwt₀ hwt)
    · exact Or.inl (subsubcase_one_one_two_r_eq_two hExt hC hu hv₀ hmr hG'_top hwt₀ hwt)
    · exact False.elim
        (subsubcase_one_one_two_r_eq_three_false hExt hC hu hv₀ hmr hG'_top hwt₀ hwt)

/-! ### 5. Subcase 1.2 and Combined Case 1 Classification -/

private lemma subsubcase_one_two_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ Fintype.card ↥((C : Set V)ᶜ))
    (e : G.induce ((C : Set V)ᶜ) ≃g turanGraph (Fintype.card ↥((C : Set V)ᶜ)) r)
    (hG'_wt : ∀ v : ↥((C : Set V)ᶜ), vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v = r)
    (ht_ge : r + 2 ≤ vertexCliqueWeight G u)
    (hwt : ∀ v : V, vertexCliqueWeight G v = vertexCliqueWeight G u) :
    IsFloorTuranGraph G := by
  have hdiff := extremal_induce_diff_lt_one hExt hC hu
  rw [← card_compl_real_eq_sub hC hu, sum_induce_const_wt hG'_wt] at hdiff
  set S := (C : Set V)ᶜ
  set m := Fintype.card S
  have hS_wt_ge :
      (m : ℝ) * (((r : ℝ) + 1) / ((r : ℝ) + 2)) ≤
        ∑ v : S, ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
    have hterm : ∀ v ∈ (Finset.univ : Finset S),
        ((r : ℝ) + 1) / ((r : ℝ) + 2) ≤
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := fun v _ ↦ by
      rw [hwt v.1]
      have hcast := sub_one_div_mono (by omega : 1 ≤ r + 2) ht_ge
      have hrew : (((r + 2 : ℕ) : ℝ) - 1) / ((r + 2 : ℕ) : ℝ) =
          ((r : ℝ) + 1) / ((r : ℝ) + 2) := by push_cast; ring
      rwa [hrew] at hcast
    calc
      (m : ℝ) * (((r : ℝ) + 1) / ((r : ℝ) + 2))
          = ∑ _v : S, (((r : ℝ) + 1) / ((r : ℝ) + 2)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ v : S,
            ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) :=
          Finset.sum_le_sum hterm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr2_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  have hlow :
      (m : ℝ) ^ 2 / ((r : ℝ) * ((r : ℝ) + 2)) ≤
        (m : ℝ) / 2 *
            (∑ v : S, ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) -
          (m : ℝ) / 2 * ((m : ℝ) * (((r : ℝ) - 1) / (r : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hS_wt_ge (show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity)
    have hid :
        (m : ℝ) / 2 * ((m : ℝ) * (((r : ℝ) + 1) / ((r : ℝ) + 2))) -
          (m : ℝ) / 2 * ((m : ℝ) * (((r : ℝ) - 1) / (r : ℝ))) =
        (m : ℝ) ^ 2 / ((r : ℝ) * ((r : ℝ) + 2)) := by field_simp [hr_pos.ne', hr2_pos.ne']; ring
    linarith
  have hfrac_lt : (m : ℝ) ^ 2 / ((r : ℝ) * ((r : ℝ) + 2)) < 1 := lt_of_le_of_lt hlow hdiff
  rw [div_lt_iff₀ (by positivity)] at hfrac_lt
  have hsq_nat : m ^ 2 < r * (r + 2) := by
    have hreal : ((m ^ 2 : ℕ) : ℝ) < ((r * (r + 2) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hreal
  have hmr : m = r := by nlinarith
  have hG'_top : G.induce S = ⊤ := eq_top_of_iso_turanGraph_le e hmr.le
  have hcu : vertexCliqueWeight G u = G.cliqueNum :=
    vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
  have hC_card : #C = vertexCliqueWeight G u := hC.card_eq.trans hcu.symm
  have hcross : ∀ v : S, #(C.filter (G.Adj v.1)) = #C - 1 := fun v ↦ by
    rw [extremal_cross_neighbor_card hExt hC hu v, hwt v.1, hC_card]
  exact isFloorTuranGraph_of_induce_top_cross hExt hC (by omega) hG'_top hcross

private lemma subsubcase_one_two_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ Fintype.card ↥((C : Set V)ᶜ))
    (e : G.induce ((C : Set V)ᶜ) ≃g turanGraph (Fintype.card ↥((C : Set V)ᶜ)) r)
    (hG'_wt : ∀ v : ↥((C : Set V)ᶜ), vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v = r)
    (ht_eq : vertexCliqueWeight G u = r + 1)
    (hwt : ∀ v : V, vertexCliqueWeight G v = vertexCliqueWeight G u) :
    IsFloorTuranGraph G := by
  have hsum_card := card_add_card_compl_eq C
  have hdiff := extremal_induce_diff_lt_one hExt hC hu
  rw [← card_compl_real_eq_sub hC hu, sum_induce_const_wt hG'_wt] at hdiff
  set S := (C : Set V)ᶜ
  set m := Fintype.card S
  have hS_sum :
      (∑ v : S, ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) =
        (m : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) := by
    have hcongr :
        (∑ v : S, ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) =
          ∑ _v : S, ((r : ℝ) / ((r : ℝ) + 1)) :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hwt v.1, ht_eq]; push_cast; ring
    rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hS_sum] at hdiff
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hid_diff :
      (m : ℝ) / 2 * ((m : ℝ) * ((r : ℝ) / ((r : ℝ) + 1))) -
        (m : ℝ) / 2 * ((m : ℝ) * (((r : ℝ) - 1) / (r : ℝ))) =
      (m : ℝ) ^ 2 / (2 * (r : ℝ) * ((r : ℝ) + 1)) := by field_simp [hr_pos.ne', hr1_pos.ne']; ring
  rw [hid_diff, div_lt_iff₀ (by positivity)] at hdiff
  have hsq_nat : m ^ 2 < 2 * r * (r + 1) := by
    have hreal : ((m ^ 2 : ℕ) : ℝ) < ((2 * r * (r + 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hreal
  set k := m - r
  have hm_rk : m = r + k := (Nat.add_sub_of_le hrm).symm
  have hk_lt_r : k < r := by nlinarith
  have hcu : vertexCliqueWeight G u = G.cliqueNum :=
    vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
  have hC_card : #C = r + 1 := (hC.card_eq.trans hcu.symm).trans ht_eq
  have hcross : ∀ v : S, #(C.filter (G.Adj v.1)) = r := fun v ↦ by
    rw [extremal_cross_neighbor_card hExt hC hu v, hwt v.1, ht_eq]; omega
  have hG'_edges : (#(G.induce S).edgeFinset : ℝ) =
      ((r : ℝ) + (k : ℝ)) * ((r : ℝ) + (k : ℝ) - 1) / 2 - (k : ℝ) := by
    have hnat : #(G.induce S).edgeFinset = turanNumber m r := by
      simpa [turanNumber] using e.card_edgeFinset_eq
    have hmod : m % r = k := by
      rw [hm_rk, add_comm r k, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hk_lt_r
    have hdiv : m / r = 1 := by
      rw [hm_rk, add_comm r k, Nat.add_div_right _ hr1,
        Nat.div_eq_zero_iff.mpr (Or.inr hk_lt_r), zero_add]
    rw [hnat, turanNumber_eq_paper_binom hr1, hmod, hdiv, choose_two_real_eq]
    have hc2 : (((1 + 1 : ℕ).choose 2 : ℕ) : ℝ) = 1 := by norm_num
    have hc1 : (((1 : ℕ).choose 2 : ℕ) : ℝ) = 0 := by norm_num
    rw [hc2, hc1, hm_rk]; push_cast; ring
  have hedge_real :
      (#G.edgeFinset : ℝ) =
        ((r : ℝ) + 1) * (r : ℝ) / 2 +
          (((r : ℝ) + (k : ℝ)) * ((r : ℝ) + (k : ℝ) - 1) / 2 - (k : ℝ)) +
          ((r : ℝ) + (k : ℝ)) * (r : ℝ) := by
    have hpart := card_edgeFinset_partition G C hC.isClique
    have hcross_sum : ∑ v : S, #(C.filter (G.Adj v.1)) = m * r := by
      have hcongr : ∑ v : S, #(C.filter (G.Adj v.1)) = ∑ _v : S, r :=
        Finset.sum_congr rfl fun v _ ↦ hcross v
      rw [hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hpart, hC_card, hcross_sum]
    push_cast [choose_two_real_eq]; rw [hG'_edges, hm_rk]; push_cast; ring
  have hcardV : Fintype.card V = 2 * r + k + 1 := by omega
  have hVLB :
      vertexLocalizedBound G =
        (2 * (r : ℝ) + (k : ℝ) + 1) ^ 2 * (r : ℝ) / (2 * ((r : ℝ) + 1)) := by
    rw [vertexLocalizedBound_def, hcardV]
    have hcongr :
        (∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) =
          ∑ _v : V, ((r : ℝ) / ((r : ℝ) + 1)) :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hwt v, ht_eq]; push_cast; ring
    rw [hcongr, Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]
    push_cast; field_simp [hr1_pos.ne']
  have hlt := bound_sub_edges_lt_one hExt
  rw [hVLB, hedge_real] at hlt
  have hident :
      2 * ((r : ℝ) + 1) *
          ((2 * (r : ℝ) + (k : ℝ) + 1) ^ 2 * (r : ℝ) / (2 * ((r : ℝ) + 1)) -
            (((r : ℝ) + 1) * (r : ℝ) / 2 +
              (((r : ℝ) + (k : ℝ)) * ((r : ℝ) + (k : ℝ) - 1) / 2 - (k : ℝ)) +
              ((r : ℝ) + (k : ℝ)) * (r : ℝ))) =
        (r : ℝ) * (k : ℝ) + (r : ℝ) - (k : ℝ) ^ 2 + 3 * (k : ℝ) := by
    field_simp [hr1_pos.ne']; ring
  have hpoly_lt :
      (r : ℝ) * (k : ℝ) + (r : ℝ) - (k : ℝ) ^ 2 + 3 * (k : ℝ) < 2 * ((r : ℝ) + 1) := by nlinarith
  have hk_eq0 : k = 0 := by
    by_contra hk_ne
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hk_le_r : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk_lt_r.le
    nlinarith
  have hmr : m = r := by omega
  have hG'_top : G.induce S = ⊤ := eq_top_of_iso_turanGraph_le e hmr.le
  have hcross' : ∀ v : S, #(C.filter (G.Adj v.1)) = #C - 1 := fun v ↦ by
    rw [hcross v, hC_card]; omega
  exact isFloorTuranGraph_of_induce_top_cross hExt hC (by omega) hG'_top hcross'

/-- If `G ≠ ⊤` is vertex-localized extremal, `C` is a maximum clique containing `u`, the induced
complement `G.induce ((C : Set V)ᶜ)` belongs to `IsFloorTuranGraph`, and every vertex of `G` has
vertex clique weight equal to `c(u)`, then `G` belongs to `IsFloorTuranGraph`. -/
theorem subcase_one_two_induce_isFloorTuranGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) (hne_top : G ≠ ⊤)
    {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hG' : IsFloorTuranGraph (G.induce ((C : Set V)ᶜ)))
    (hwt : ∀ v : V, vertexCliqueWeight G v = vertexCliqueWeight G u) :
    IsFloorTuranGraph G := by
  have hne_S : Nonempty ↥((C : Set V)ᶜ) := nonempty_compl_of_ne_top hne_top hC
  obtain ⟨r, hr1, hrm, ⟨e⟩, -⟩ := isFloorTuranGraph_iff_exists_le.mp hG'
  have hG'_wt : ∀ v : ↥((C : Set V)ᶜ), vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v = r :=
    fun v ↦ by rw [← vertexCliqueWeight_congr e v, vertexCliqueWeight_turanGraph hr1 hrm]
  obtain ⟨s₀⟩ := hne_S
  have hr_le_t : r ≤ vertexCliqueWeight G u := by
    rw [← hwt s₀.1, ← hG'_wt s₀]; exact vertexCliqueWeight_induce_le G ((C : Set V)ᶜ) s₀
  by_cases ht_ge2 : r + 2 ≤ vertexCliqueWeight G u
  · exact subsubcase_one_two_one hExt hC hu hr1 hrm e hG'_wt ht_ge2 hwt
  · have ht_cases : vertexCliqueWeight G u = r + 1 ∨ vertexCliqueWeight G u = r := by omega
    rcases ht_cases with ht_r1 | ht_r
    · exact subsubcase_one_two_two hExt hC hu hr1 hrm e hG'_wt ht_r1 hwt
    · have hcu : vertexCliqueWeight G u = G.cliqueNum :=
        vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
      have hcn_r : G.cliqueNum = r := hcu.symm.trans ht_r
      have hcross : ∀ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1)) = r - 1 := fun v ↦ by
        rw [extremal_cross_neighbor_card hExt hC hu v, hwt v.1, ht_r]
      exact isFloorTuranGraph_of_induce_turanGraph_cross hExt hr1 hrm hC hcn_r ⟨e⟩ hcross

/-- If `G ≠ ⊤` is vertex-localized extremal, `C` is a maximum clique containing `u`, and the
induced subgraph `G.induce ((C : Set V)ᶜ)` belongs to `IsFloorTuranGraph`, then `G` belongs to
`IsFloorTuranGraph` or is isomorphic to `paragliderGraph` or `pathThreeComplGraph`. -/
theorem case_one_induce_isFloorTuranGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) (hne_top : G ≠ ⊤)
    {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hG' : IsFloorTuranGraph (G.induce ((C : Set V)ᶜ))) :
    IsFloorTuranGraph G ∨ IsParagliderGraph G ∨ IsPathThreeComplGraph G := by
  rcases claim_extremal_weights hExt hC hu with hwt | ⟨v₀, hv₀, hwt₀, hwt⟩
  · exact Or.inl (subcase_one_two_induce_isFloorTuranGraph hExt hne_top hC hu hG' hwt)
  · exact Or.inr (subcase_one_one_induce_isFloorTuranGraph hExt hne_top hC hu hG' hv₀ hwt₀ hwt)

end Papers.arxiv_2504_02806
