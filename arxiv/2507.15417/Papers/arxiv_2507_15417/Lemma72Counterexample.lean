module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.Preclustering
import Papers.arxiv_2507_15417.PreclusteringCounterexamples
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to Color-Specific Lemma 72 (`main.tex:826-828`)

Companion module to `PreclusteringCounterexamples.lean` proving
`lemma72_colorSpecific_counterexample`: an 8-vertex, 2-color instance satisfying all standing
hypotheses of Section 4.1 (`IsOptimal φ Φ*`, `obj φ Φ3 ≤ 3 * opt φ`,
`Φp = constructAtoms φ Φ3 (1 / 10)`, `Φ₁* = conceptualSplit1 φ Φp (1 / 20) Φ*`) where
`Φ₁*(u, v) = color 0` and `v ∉ K_u`, yet `∑ p, colorWeight φ Φp 0 u p * colorWeight φ Φp 0 v p = 0`,
refuting Lemma 72 (`main.tex:826-828`) for every `ε > 0`.
-/

public section

namespace Papers.arxiv_2507_15417

private def ce72Edge (x y : Fin 8) : CCCLabel (Fin 2) :=
  if x = y then CCCLabel.diag
  else if (x.val < 6 ∧ y.val < 6) ∨ (x.val < 2 ∧ y.val = 6) ∨ (y.val < 2 ∧ x.val = 6) ∨
      (2 ≤ x.val ∧ x.val < 4 ∧ y.val = 7) ∨ (2 ≤ y.val ∧ y.val < 4 ∧ x.val = 7) then
    CCCLabel.color 0
  else if (2 ≤ x.val ∧ x.val < 6 ∧ y.val = 6) ∨ (2 ≤ y.val ∧ y.val < 6 ∧ x.val = 6) ∨
      ((x.val < 2 ∨ (4 ≤ x.val ∧ x.val < 6)) ∧ y.val = 7) ∨
      ((y.val < 2 ∨ (4 ≤ y.val ∧ y.val < 6)) ∧ x.val = 7) then CCCLabel.color 1
  else CCCLabel.neg

private def ce72Instance : CCCInstance (Fin 8) (Fin 2) where
  edge := ce72Edge
  symm x y := by
    unfold ce72Edge
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, Ne.symm hxy, ↓reduceIte]
      have h1 : ((x.val < 6 ∧ y.val < 6) ∨ (x.val < 2 ∧ y.val = 6) ∨ (y.val < 2 ∧ x.val = 6) ∨
          (2 ≤ x.val ∧ x.val < 4 ∧ y.val = 7) ∨ (2 ≤ y.val ∧ y.val < 4 ∧ x.val = 7)) ↔
          ((y.val < 6 ∧ x.val < 6) ∨ (y.val < 2 ∧ x.val = 6) ∨ (x.val < 2 ∧ y.val = 6) ∨
          (2 ≤ y.val ∧ y.val < 4 ∧ x.val = 7) ∨ (2 ≤ x.val ∧ x.val < 4 ∧ y.val = 7)) := by omega
      have h2 : ((2 ≤ x.val ∧ x.val < 6 ∧ y.val = 6) ∨ (2 ≤ y.val ∧ y.val < 6 ∧ x.val = 6) ∨
          ((x.val < 2 ∨ (4 ≤ x.val ∧ x.val < 6)) ∧ y.val = 7) ∨
          ((y.val < 2 ∨ (4 ≤ y.val ∧ y.val < 6)) ∧ x.val = 7)) ↔
          ((2 ≤ y.val ∧ y.val < 6 ∧ x.val = 6) ∨ (2 ≤ x.val ∧ x.val < 6 ∧ y.val = 6) ∨
          ((y.val < 2 ∨ (4 ≤ y.val ∧ y.val < 6)) ∧ x.val = 7) ∨
          ((x.val < 2 ∨ (4 ≤ x.val ∧ x.val < 6)) ∧ y.val = 7)) := by omega
      simp only [h1, h2]
  eq_diag_iff x y := by
    unfold ce72Edge
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]; split_ifs <;> simp

private theorem ce72Edge_of_c0 {x y : Fin 8} (hne : x ≠ y)
    (h : (x.val < 6 ∧ y.val < 6) ∨ (x.val < 2 ∧ y.val = 6) ∨ (y.val < 2 ∧ x.val = 6) ∨
      (2 ≤ x.val ∧ x.val < 4 ∧ y.val = 7) ∨ (2 ≤ y.val ∧ y.val < 4 ∧ x.val = 7)) :
    ce72Instance.edge x y = CCCLabel.color 0 := by
  change ce72Edge x y = _; unfold ce72Edge
  rw [ite_eq_right hne, ite_eq_left h]

private theorem ce72Edge_of_c1 {x y : Fin 8} (hne : x ≠ y)
    (h : (2 ≤ x.val ∧ x.val < 6 ∧ y.val = 6) ∨ (2 ≤ y.val ∧ y.val < 6 ∧ x.val = 6) ∨
      ((x.val < 2 ∨ (4 ≤ x.val ∧ x.val < 6)) ∧ y.val = 7) ∨
      ((y.val < 2 ∨ (4 ≤ y.val ∧ y.val < 6)) ∧ x.val = 7)) :
    ce72Instance.edge x y = CCCLabel.color 1 := by
  change ce72Edge x y = _; unfold ce72Edge
  have hno1 : ¬ ((x.val < 6 ∧ y.val < 6) ∨ (x.val < 2 ∧ y.val = 6) ∨ (y.val < 2 ∧ x.val = 6) ∨
      (2 ≤ x.val ∧ x.val < 4 ∧ y.val = 7) ∨ (2 ≤ y.val ∧ y.val < 4 ∧ x.val = 7)) := by omega
  rw [ite_eq_right hne, ite_eq_right hno1, ite_eq_left h]

private theorem ce72Edge_of_neg {x y : Fin 8} (hne : x ≠ y)
    (h : (x.val = 6 ∧ y.val = 7) ∨ (x.val = 7 ∧ y.val = 6)) :
    ce72Instance.edge x y = CCCLabel.neg := by
  change ce72Edge x y = _; unfold ce72Edge
  have hno1 : ¬ ((x.val < 6 ∧ y.val < 6) ∨ (x.val < 2 ∧ y.val = 6) ∨ (y.val < 2 ∧ x.val = 6) ∨
      (2 ≤ x.val ∧ x.val < 4 ∧ y.val = 7) ∨ (2 ≤ y.val ∧ y.val < 4 ∧ x.val = 7)) := by omega
  have hno2 : ¬ ((2 ≤ x.val ∧ x.val < 6 ∧ y.val = 6) ∨ (2 ≤ y.val ∧ y.val < 6 ∧ x.val = 6) ∨
      ((x.val < 2 ∨ (4 ≤ x.val ∧ x.val < 6)) ∧ y.val = 7) ∨
      ((y.val < 2 ∨ (4 ≤ y.val ∧ y.val < 6)) ∧ x.val = 7)) := by omega
  rw [ite_eq_right hne, ite_eq_right hno1, ite_eq_right hno2]

private def ce72Opt : ChromaticClustering (Fin 8) (Fin 2) where
  val x y := if x = y then CCCLabel.diag else CCCLabel.color 0
  symm x y := by by_cases hxy : x = y <;> simp [hxy, Ne.symm]
  eq_diag_iff x y := by by_cases hxy : x = y <;> simp [hxy]
  color_trans x y c h w hwu hwv := by
    have hxy : x ≠ y := by rintro rfl; simp at h
    simp only [hxy, ↓reduceIte] at h
    injection h with hc; subst hc
    simp [Ne.symm hwu, Ne.symm hwv]

private theorem ce72Opt_val_ne {x y : Fin 8} (hne : x ≠ y) :
    ce72Opt.val x y = CCCLabel.color 0 := by
  change (if x = y then _ else _) = _; rw [ite_eq_right hne]

private theorem ce72_d0_opt (x : Fin 8) :
    d0 (ce72Instance.row x) (ce72Opt.row x) =
      if x.val < 4 then 1
      else if x.val < 6 then 2
      else 5 := by
  rw [d0_eq_card_filter]
  by_cases h1 : x.val < 2
  · have h4 : x.val < 4 := by omega
    rw [ite_eq_left h4]
    have hset : Finset.univ.filter
        (fun y : Fin 8 ↦ ce72Instance.row x y ≠ ce72Opt.row x y) = {⟨7, by decide⟩} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change ce72Instance.edge x y ≠ ce72Opt.val x y ↔ y = ⟨7, by decide⟩
      by_cases hy7 : y = ⟨7, by decide⟩
      · subst hy7
        have hxy : x ≠ ⟨7, by decide⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        rw [ce72Edge_of_c1 hxy (by simp; omega), ce72Opt_val_ne hxy]
        exact ⟨fun _ ↦ rfl, fun _ ↦ color0_ne_color1.symm⟩
      · simp only [hy7, iff_false, not_not]
        have hyv : y.val ≠ 7 := fun h ↦ hy7 (Fin.ext h)
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [ce72Edge_of_c0 hxy (by omega), ce72Opt_val_ne hxy]
    rw [hset, Finset.card_singleton]
  · by_cases h2 : x.val < 4
    · rw [ite_eq_left h2]
      have hset : Finset.univ.filter
          (fun y : Fin 8 ↦ ce72Instance.row x y ≠ ce72Opt.row x y) = {⟨6, by decide⟩} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        change ce72Instance.edge x y ≠ ce72Opt.val x y ↔ y = ⟨6, by decide⟩
        by_cases hy6 : y = ⟨6, by decide⟩
        · subst hy6
          have hxy : x ≠ ⟨6, by decide⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          rw [ce72Edge_of_c1 hxy (by simp; omega), ce72Opt_val_ne hxy]
          exact ⟨fun _ ↦ rfl, fun _ ↦ color0_ne_color1.symm⟩
        · simp only [hy6, iff_false, not_not]
          have hyv : y.val ≠ 6 := fun h ↦ hy6 (Fin.ext h)
          by_cases hxy : x = y
          · subst hxy; simp
          · rw [ce72Edge_of_c0 hxy (by omega), ce72Opt_val_ne hxy]
      rw [hset, Finset.card_singleton]
    · rw [ite_eq_right h2]
      by_cases h3 : x.val < 6
      · rw [ite_eq_left h3]
        have hset : Finset.univ.filter
            (fun y : Fin 8 ↦ ce72Instance.row x y ≠ ce72Opt.row x y) =
            Finset.univ.filter fun y : Fin 8 ↦ 6 ≤ y.val := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change ce72Instance.edge x y ≠ ce72Opt.val x y ↔ 6 ≤ y.val
          by_cases hxy : x = y
          · subst hxy; simp; omega
          · by_cases hy6 : 6 ≤ y.val
            · rw [ce72Edge_of_c1 hxy (by omega), ce72Opt_val_ne hxy]
              exact ⟨fun _ ↦ hy6, fun _ ↦ color0_ne_color1.symm⟩
            · rw [ce72Edge_of_c0 hxy (by omega), ce72Opt_val_ne hxy]; simp [hy6]
        rw [hset]; decide
      · rw [ite_eq_right h3]
        by_cases h6 : x.val = 6
        · have hset : Finset.univ.filter
              (fun y : Fin 8 ↦ ce72Instance.row x y ≠ ce72Opt.row x y) =
              Finset.univ.filter fun y : Fin 8 ↦ (2 ≤ y.val ∧ y.val < 6) ∨ y.val = 7 := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change ce72Instance.edge x y ≠ ce72Opt.val x y ↔ (2 ≤ y.val ∧ y.val < 6) ∨ y.val = 7
            by_cases hxy : x = y
            · subst hxy; simp [h6]
            · by_cases hy2 : y.val < 2
              · rw [ce72Edge_of_c0 hxy (by omega), ce72Opt_val_ne hxy]; simp; omega
              · by_cases hy7 : y.val = 7
                · rw [ce72Edge_of_neg hxy (by omega), ce72Opt_val_ne hxy]
                  exact ⟨fun _ ↦ Or.inr hy7, fun _ ↦ by simp⟩
                · have hyv : y.val ≠ 6 := fun h ↦ hxy (Fin.ext (h6.trans h.symm))
                  rw [ce72Edge_of_c1 hxy (by omega), ce72Opt_val_ne hxy]
                  exact ⟨fun _ ↦ Or.inl ⟨by omega, by omega⟩, fun _ ↦ color0_ne_color1.symm⟩
          rw [hset]; decide
        · have h7 : x.val = 7 := by omega
          have hset : Finset.univ.filter
              (fun y : Fin 8 ↦ ce72Instance.row x y ≠ ce72Opt.row x y) =
              Finset.univ.filter fun y : Fin 8 ↦ y.val < 2 ∨ 4 ≤ y.val ∧ y.val < 7 := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change ce72Instance.edge x y ≠ ce72Opt.val x y ↔ y.val < 2 ∨ 4 ≤ y.val ∧ y.val < 7
            by_cases hxy : x = y
            · subst hxy; simp [h7]
            · by_cases hy : 2 ≤ y.val ∧ y.val < 4
              · rw [ce72Edge_of_c0 hxy (by omega), ce72Opt_val_ne hxy]; simp; omega
              · by_cases hy6 : y.val = 6
                · rw [ce72Edge_of_neg hxy (by omega), ce72Opt_val_ne hxy]
                  exact ⟨fun _ ↦ Or.inr ⟨by omega, by omega⟩, fun _ ↦ by simp⟩
                · have hyv : y.val ≠ 7 := fun h ↦ hxy (Fin.ext (h7.trans h.symm))
                  rw [ce72Edge_of_c1 hxy (by omega), ce72Opt_val_ne hxy]
                  exact ⟨fun _ ↦ by omega, fun _ ↦ color0_ne_color1.symm⟩
          rw [hset]; decide

private theorem ce72_pos_deg (x : Fin 8) :
    (Finset.univ.filter fun y : Fin 8 ↦ y ≠ x ∧ ce72Instance.edge x y ≠ CCCLabel.neg).card =
      if x.val < 6 then 7 else 6 := by
  by_cases h6 : x.val < 6
  · rw [ite_eq_left h6]
    have hset : (Finset.univ.filter fun y : Fin 8 ↦
        y ≠ x ∧ ce72Instance.edge x y ≠ CCCLabel.neg) = Finset.univ.erase x := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [ne_eq, hyx, not_false_eq_true, true_and, iff_true]
        by_cases hc0 : (x.val < 6 ∧ y.val < 6) ∨ (x.val < 2 ∧ y.val = 6) ∨
            (2 ≤ x.val ∧ x.val < 4 ∧ y.val = 7)
        · rw [ce72Edge_of_c0 (Ne.symm hyx) (by omega)]; simp
        · rw [ce72Edge_of_c1 (Ne.symm hyx) (by omega)]; simp
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right h6]
    have hset : (Finset.univ.filter fun y : Fin 8 ↦
        y ≠ x ∧ ce72Instance.edge x y ≠ CCCLabel.neg) =
        Finset.univ.filter fun y : Fin 8 ↦ y.val < 6 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hyx : y = x
      · subst hyx; simp [h6]
      · simp only [ne_eq, hyx, not_false_eq_true, true_and]
        by_cases hy6 : y.val < 6
        · simp only [hy6, iff_true]
          by_cases hc0 : (y.val < 2 ∧ x.val = 6) ∨ (2 ≤ y.val ∧ y.val < 4 ∧ x.val = 7)
          · rw [ce72Edge_of_c0 (Ne.symm hyx) (by omega)]; simp
          · rw [ce72Edge_of_c1 (Ne.symm hyx) (by omega)]; simp
        · have hne_val : x.val ≠ y.val := fun h ↦ hyx (Fin.ext h.symm)
          rw [ce72Edge_of_neg (Ne.symm hyx) (by omega)]; simp [hy6]
    rw [hset]; decide

private theorem ce72_obj_opt : obj ce72Instance ce72Opt = 9 := by
  have h2 : 2 * obj ce72Instance ce72Opt = 18 := by
    rw [two_mul_obj]; simp_rw [ce72_d0_opt]; decide
  omega

private theorem ce72_obj_allSingletons :
    obj ce72Instance (ChromaticClustering.allSingletons (Fin 8) (Fin 2)) = 27 := by
  have hd0 : ∀ x : Fin 8, d0 (ce72Instance.row x)
      ((ChromaticClustering.allSingletons (Fin 8) (Fin 2)).row x) =
      (Finset.univ.filter fun y : Fin 8 ↦ y ≠ x ∧ ce72Instance.edge x y ≠ CCCLabel.neg).card := by
    intro x; rw [d0_eq_card_filter]; congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [CCCInstance.row_apply, ChromaticClustering.row_apply, ChromaticClustering.allSingletons_val]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  have h2 : 2 * obj ce72Instance (ChromaticClustering.allSingletons (Fin 8) (Fin 2)) = 54 := by
    rw [two_mul_obj]; simp_rw [hd0, ce72_pos_deg]; decide
  omega

private theorem ce72_opt_le (Ψ : ChromaticClustering (Fin 8) (Fin 2)) :
    9 ≤ obj ce72Instance Ψ := by
  suffices h18 : 18 ≤ 2 * obj ce72Instance Ψ by omega
  rw [two_mul_obj_eq_sum_pairs]
  set E := (Finset.univ : Finset (Fin 8 × Fin 8)).filter
    (fun p ↦ ce72Instance.edge p.1 p.2 ≠ Ψ.val p.1 p.2)
  let u : Fin 8 := ⟨6, by decide⟩
  let v : Fin 8 := ⟨7, by decide⟩
  let W : Finset (Fin 8) := Finset.univ.filter fun x ↦ x.val < 6
  let Su : Finset (Fin 8) := Finset.univ.filter fun x ↦ x.val < 2
  let Sv : Finset (Fin 8) := Finset.univ.filter fun x ↦ 2 ≤ x.val ∧ x.val < 4
  let U1 : Finset (Fin 8) := Finset.univ.filter fun x ↦ 2 ≤ x.val ∧ x.val < 6
  let V1 : Finset (Fin 8) := Finset.univ.filter fun x ↦ x.val < 2 ∨ (4 ≤ x.val ∧ x.val < 6)
  have hW_card : W.card = 6 := by decide
  have hSu_card : Su.card = 2 := by decide
  have hSv_card : Sv.card = 2 := by decide
  have hU1_card : U1.card = 4 := by decide
  have hV1_card : V1.card = 4 := by decide
  have hW_col1_err : ∀ (S : Finset (Fin 8)), S ⊆ W →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ψ.val a b ≠ CCCLabel.color 0) →
      (∀ a ∈ S, ∀ b ∈ W \ S, Ψ.val a b = CCCLabel.neg) →
      S.card * (S.card - 1) + 2 * (S.card * (W \ S).card) ≤
        (E.filter fun p ↦ p.1.val < 6 ∧ p.2.val < 6).card := by
    intro S hSW hSin hSout
    let EW := E.filter fun p ↦ p.1.val < 6 ∧ p.2.val < 6
    let P1 := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
    let P2 := S ×ˢ (W \ S)
    let P3 := (W \ S) ×ˢ S
    have hP1 : P1 ⊆ EW := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hprod, hne⟩
      rcases Finset.mem_product.1 hprod with ⟨h1, h2⟩
      have h1W := (Finset.mem_filter.1 (hSW h1)).2
      have h2W := (Finset.mem_filter.1 (hSW h2)).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩, h1W, h2W⟩
      rw [ce72Edge_of_c0 hne (by omega)]
      exact (hSin p.1 h1 p.2 h2 hne).symm
    have hP2 : P2 ⊆ EW := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨h1, h2⟩
      have h1W := (Finset.mem_filter.1 (hSW h1)).2
      have h2W := (Finset.mem_filter.1 (Finset.mem_sdiff.1 h2).1).2
      have hne : p.1 ≠ p.2 := fun h ↦ (Finset.mem_sdiff.1 h2).2 (h ▸ h1)
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩, h1W, h2W⟩
      rw [ce72Edge_of_c0 hne (by omega), hSout p.1 h1 p.2 h2]; simp
    have hP3 : P3 ⊆ EW := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨h1, h2⟩
      have hp' : p.swap ∈ P2 := Finset.mem_product.2 ⟨h2, h1⟩
      have hswap := hP2 hp'
      simp only [EW, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hswap ⊢
      exact ⟨by rw [ce72Instance.symm, Ψ.symm]; exact hswap.1, hswap.2.2, hswap.2.1⟩
    have hd12 : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_sdiff.1 (Finset.mem_product.1 h2).2).2
        (Finset.mem_product.1 (Finset.mem_filter.1 h1).1).2
    have hd123 : Disjoint (P1 ∪ P2) P3 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have h1S : p.1 ∈ S := by
        rcases Finset.mem_union.1 h1 with h | h
        · exact (Finset.mem_product.1 (Finset.mem_filter.1 h).1).1
        · exact (Finset.mem_product.1 h).1
      exact (Finset.mem_sdiff.1 (Finset.mem_product.1 h2).1).2 h1S
    have hc := Finset.card_le_card (Finset.union_subset (Finset.union_subset hP1 hP2) hP3)
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12] at hc
    have hP1c : P1.card = S.card * (S.card - 1) := card_off_diag_filter S
    have hP2c : P2.card = S.card * (W \ S).card := Finset.card_product _ _
    have hP3c : P3.card = (W \ S).card * S.card := Finset.card_product _ _
    have hcomm : (W \ S).card * S.card = S.card * (W \ S).card := Nat.mul_comm _ _
    dsimp only [EW] at hc
    omega
  let EW := E.filter fun p ↦ p.1.val < 6 ∧ p.2.val < 6
  let EU := E.filter fun p ↦ (p.1 = u ∧ p.2.val < 6) ∨ (p.1.val < 6 ∧ p.2 = u)
  let EV := E.filter fun p ↦ (p.1 = v ∧ p.2.val < 6) ∨ (p.1.val < 6 ∧ p.2 = v)
  let Euv := E.filter fun p ↦ (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)
  have hE_ge : EW.card + EU.card + EV.card + Euv.card ≤ E.card := by
    have hd1 : Disjoint EW EU := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [EW, EU, u, Finset.mem_filter] at h1 h2
      rcases h2.2 with ⟨h2a, _⟩ | ⟨_, h2b⟩
      · have := congrArg Fin.val h2a; simp at this; omega
      · have := congrArg Fin.val h2b; simp at this; omega
    have hd2 : Disjoint (EW ∪ EU) EV := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [EW, EU, EV, u, v, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2.2 with ⟨h2a, _⟩ | ⟨_, h2b⟩
      · have hv := congrArg Fin.val h2a; simp at hv
        rcases h1 with ⟨_, h1a, _⟩ | ⟨_, ⟨h1a, _⟩ | ⟨h1a, _⟩⟩
        · omega
        · have := congrArg Fin.val h1a; simp at this; omega
        · omega
      · have hv := congrArg Fin.val h2b; simp at hv
        rcases h1 with ⟨_, _, h1b⟩ | ⟨_, ⟨_, h1b⟩ | ⟨_, h1b⟩⟩
        · omega
        · omega
        · have := congrArg Fin.val h1b; simp at this; omega
    have hd3 : Disjoint (EW ∪ EU ∪ EV) Euv := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [EW, EU, EV, Euv, u, v, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2.2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · have ha := congrArg Fin.val h2a; have hb := congrArg Fin.val h2b; simp at ha hb
        rcases h1 with (⟨_, h1a, _⟩ | ⟨_, ⟨_, h1b⟩ | ⟨h1a, _⟩⟩) | ⟨_, ⟨h1a, _⟩ | ⟨h1a, _⟩⟩
        · omega
        · omega
        · omega
        · have := congrArg Fin.val h1a; simp at this; omega
        · omega
      · have ha := congrArg Fin.val h2a; have hb := congrArg Fin.val h2b; simp at ha hb
        rcases h1 with (⟨_, h1a, _⟩ | ⟨_, ⟨h1a, _⟩ | ⟨h1a, _⟩⟩) | ⟨_, ⟨_, h1b⟩ | ⟨h1a, _⟩⟩
        · omega
        · have := congrArg Fin.val h1a; simp at this; omega
        · omega
        · omega
        · omega
    have hsub : EW ∪ EU ∪ EV ∪ Euv ⊆ E := by
      intro p hp; simp only [Finset.mem_union] at hp
      rcases hp with ((h | h) | h) | h <;> exact (Finset.mem_filter.1 h).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1] at hc
    exact hc
  have hEU_of_col1 : (∃ w ∈ W, Ψ.val u w = CCCLabel.color 1) → 4 ≤ EU.card := by
    rintro ⟨w₀, hw₀W, hw₀⟩
    have huw : u ≠ w₀ := fun h ↦ by
      have h1 := congrArg Fin.val h; have h2 := (Finset.mem_filter.1 hw₀W).2; simp [u] at h1; omega
    let L1 := ({u} : Finset (Fin 8)) ×ˢ Su
    let L2 := Su ×ˢ ({u} : Finset (Fin 8))
    have hL1 : L1 ⊆ EU := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp1u := Finset.mem_singleton.1 hp1
      have hp2v := (Finset.mem_filter.1 hp2).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩,
        Or.inl ⟨hp1u, by omega⟩⟩
      rw [hp1u]
      have hne : u ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; simp [u] at this; omega
      rw [ce72Edge_of_c0 hne (by simp [u]; omega)]
      by_cases hs : Ψ.sameCluster u p.2
      · have heq := Ψ.val_eq_of_sameCluster huw hne
          ((Ψ.sameCluster_iff _ _).2 (by rw [hw₀]; simp)) (Ψ.sameCluster_refl u) hs
        rw [← heq, hw₀]; exact color0_ne_color1
      · have hneg : Ψ.val u p.2 = CCCLabel.neg := by
          by_contra h; exact hs ((Ψ.sameCluster_iff _ _).2 h)
        rw [hneg]; simp
    have hL2 : L2 ⊆ EU := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp' : p.swap ∈ L1 := Finset.mem_product.2 ⟨hp2, hp1⟩
      have hswap := hL1 hp'
      simp only [EU, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hswap ⊢
      exact ⟨by rw [ce72Instance.symm, Ψ.symm]; exact hswap.1,
        hswap.2.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
    have hd : Disjoint L1 L2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [L1, L2, Su, u, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      have := congrArg Fin.val h1.1; simp at this; omega
    have hc := Finset.card_le_card (Finset.union_subset hL1 hL2)
    rw [Finset.card_union_of_disjoint hd] at hc
    simp only [L1, L2, Finset.card_product, Finset.card_singleton, one_mul, mul_one,
      hSu_card] at hc
    omega
  have hEV_of_col1 : (∃ w ∈ W, Ψ.val v w = CCCLabel.color 1) → 4 ≤ EV.card := by
    rintro ⟨w₀, hw₀W, hw₀⟩
    have hvw : v ≠ w₀ := fun h ↦ by
      have h1 := congrArg Fin.val h; have h2 := (Finset.mem_filter.1 hw₀W).2; simp [v] at h1; omega
    let L1 := ({v} : Finset (Fin 8)) ×ˢ Sv
    let L2 := Sv ×ˢ ({v} : Finset (Fin 8))
    have hL1 : L1 ⊆ EV := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp1v := Finset.mem_singleton.1 hp1
      have hp2v := (Finset.mem_filter.1 hp2).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩,
        Or.inl ⟨hp1v, by omega⟩⟩
      rw [hp1v]
      have hne : v ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; simp [v] at this; omega
      rw [ce72Edge_of_c0 hne (by simp [v]; omega)]
      by_cases hs : Ψ.sameCluster v p.2
      · have heq := Ψ.val_eq_of_sameCluster hvw hne
          ((Ψ.sameCluster_iff _ _).2 (by rw [hw₀]; simp)) (Ψ.sameCluster_refl v) hs
        rw [← heq, hw₀]; exact color0_ne_color1
      · have hneg : Ψ.val v p.2 = CCCLabel.neg := by
          by_contra h; exact hs ((Ψ.sameCluster_iff _ _).2 h)
        rw [hneg]; simp
    have hL2 : L2 ⊆ EV := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp' : p.swap ∈ L1 := Finset.mem_product.2 ⟨hp2, hp1⟩
      have hswap := hL1 hp'
      simp only [EV, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hswap ⊢
      exact ⟨by rw [ce72Instance.symm, Ψ.symm]; exact hswap.1,
        hswap.2.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
    have hd : Disjoint L1 L2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [L1, L2, Sv, v, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      have := congrArg Fin.val h1.1; simp at this; omega
    have hc := Finset.card_le_card (Finset.union_subset hL1 hL2)
    rw [Finset.card_union_of_disjoint hd] at hc
    simp only [L1, L2, Finset.card_product, Finset.card_singleton, one_mul, mul_one,
      hSv_card] at hc
    omega
  have hEU_of_no_col1 : (∀ w ∈ W, Ψ.val u w ≠ CCCLabel.color 1) → 8 ≤ EU.card := by
    intro hno
    let L1 := ({u} : Finset (Fin 8)) ×ˢ U1
    let L2 := U1 ×ˢ ({u} : Finset (Fin 8))
    have hL1 : L1 ⊆ EU := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp1u := Finset.mem_singleton.1 hp1
      have hp2v := (Finset.mem_filter.1 hp2).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩,
        Or.inl ⟨hp1u, by omega⟩⟩
      rw [hp1u]
      have hne : u ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; simp [u] at this; omega
      rw [ce72Edge_of_c1 hne (by simp [u]; omega)]
      exact (hno p.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)).symm
    have hL2 : L2 ⊆ EU := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp' : p.swap ∈ L1 := Finset.mem_product.2 ⟨hp2, hp1⟩
      have hswap := hL1 hp'
      simp only [EU, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hswap ⊢
      exact ⟨by rw [ce72Instance.symm, Ψ.symm]; exact hswap.1,
        hswap.2.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
    have hd : Disjoint L1 L2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [L1, L2, U1, u, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      have := congrArg Fin.val h1.1; simp at this; omega
    have hc := Finset.card_le_card (Finset.union_subset hL1 hL2)
    rw [Finset.card_union_of_disjoint hd] at hc
    simp only [L1, L2, Finset.card_product, Finset.card_singleton, one_mul, mul_one,
      hU1_card] at hc
    omega
  have hEV_of_no_col1 : (∀ w ∈ W, Ψ.val v w ≠ CCCLabel.color 1) → 8 ≤ EV.card := by
    intro hno
    let L1 := ({v} : Finset (Fin 8)) ×ˢ V1
    let L2 := V1 ×ˢ ({v} : Finset (Fin 8))
    have hL1 : L1 ⊆ EV := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp1v := Finset.mem_singleton.1 hp1
      have hp2v := (Finset.mem_filter.1 hp2).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩,
        Or.inl ⟨hp1v, by omega⟩⟩
      rw [hp1v]
      have hne : v ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; simp [v] at this; omega
      rw [ce72Edge_of_c1 hne (by simp [v]; omega)]
      exact (hno p.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)).symm
    have hL2 : L2 ⊆ EV := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp' : p.swap ∈ L1 := Finset.mem_product.2 ⟨hp2, hp1⟩
      have hswap := hL1 hp'
      simp only [EV, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hswap ⊢
      exact ⟨by rw [ce72Instance.symm, Ψ.symm]; exact hswap.1,
        hswap.2.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
    have hd : Disjoint L1 L2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [L1, L2, V1, v, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      have := congrArg Fin.val h1.1; simp at this; omega
    have hc := Finset.card_le_card (Finset.union_subset hL1 hL2)
    rw [Finset.card_union_of_disjoint hd] at hc
    simp only [L1, L2, Finset.card_product, Finset.card_singleton, one_mul, mul_one,
      hV1_card] at hc
    omega
  by_cases hu1 : ∃ w ∈ W, Ψ.val u w = CCCLabel.color 1
  · by_cases hv1 : ∃ w ∈ W, Ψ.val v w = CCCLabel.color 1
    · have hEU4 := hEU_of_col1 hu1
      have hEV4 := hEV_of_col1 hv1
      rcases hu1 with ⟨wu, hwuW, hwu⟩
      rcases hv1 with ⟨wv, hwvW, hwv⟩
      by_cases huv_same : Ψ.sameCluster u v
      · have hEuv2 : 2 ≤ Euv.card := by
          have hsub : ({(u, v), (v, u)} : Finset (Fin 8 × Fin 8)) ⊆ Euv := by
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · refine Finset.mem_filter.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
              rw [ce72Edge_of_neg (by decide) (by simp [u, v])]
              exact ((Ψ.sameCluster_iff u v).1 huv_same).symm
            · refine Finset.mem_filter.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
              rw [ce72Edge_of_neg (by decide) (by simp [u, v])]
              exact ((Ψ.sameCluster_iff v u).1 (Ψ.sameCluster_symm huv_same)).symm
          have hc := Finset.card_le_card hsub
          have hpair : ({(u, v), (v, u)} : Finset (Fin 8 × Fin 8)).card = 2 := by decide
          omega
        let S := Ψ.clusterOf u ∩ W
        have hS1 : 1 ≤ S.card := Finset.card_pos.2 ⟨wu, Finset.mem_inter.2
          ⟨(Ψ.mem_clusterOf u wu).2 ((Ψ.sameCluster_iff _ _).2 (by rw [hwu]; simp)), hwuW⟩⟩
        have hS_split : S.card + (W \ S).card = 6 := by
          have h : (W \ S).card + S.card = W.card :=
            Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
          rw [hW_card] at h; omega
        have hEW_ge := hW_col1_err S Finset.inter_subset_right
          (fun a ha b hb hab ↦ by
            have huw : u ≠ wu := fun h ↦ by
              have h1 := congrArg Fin.val h; have h2 := (Finset.mem_filter.1 hwuW).2
              simp [u] at h1; omega
            have heq := Ψ.val_eq_of_sameCluster huw hab
              ((Ψ.sameCluster_iff _ _).2 (by rw [hwu]; simp))
              ((Ψ.mem_clusterOf u a).1 (Finset.mem_inter.1 ha).1)
              ((Ψ.mem_clusterOf u b).1 (Finset.mem_inter.1 hb).1)
            rw [← heq, hwu]; exact color0_ne_color1.symm)
          (fun a ha b hb ↦ by
            by_contra hneg
            have hbU : b ∈ Ψ.clusterOf u := (Ψ.mem_clusterOf u b).2
              (Ψ.sameCluster_trans ((Ψ.mem_clusterOf u a).1 (Finset.mem_inter.1 ha).1)
                ((Ψ.sameCluster_iff _ _).2 hneg))
            exact (Finset.mem_sdiff.1 hb).2 (Finset.mem_inter.2 ⟨hbU, (Finset.mem_sdiff.1 hb).1⟩))
        have hEW10 : 10 ≤ EW.card := by
          have h6 : S.card ≤ 6 := by omega
          have hq : 10 ≤ S.card * (S.card - 1) + 2 * (S.card * (6 - S.card)) := by
            interval_cases S.card <;> decide
          have heq : (W \ S).card = 6 - S.card := by omega
          rw [heq] at hEW_ge; dsimp only [EW]; omega
        omega
      · let S := (Ψ.clusterOf u ∪ Ψ.clusterOf v) ∩ W
        have hwuS : wu ∈ S := Finset.mem_inter.2 ⟨Finset.mem_union_left _
          ((Ψ.mem_clusterOf u wu).2 ((Ψ.sameCluster_iff _ _).2 (by rw [hwu]; simp))), hwuW⟩
        have hwvS : wv ∈ S := Finset.mem_inter.2 ⟨Finset.mem_union_right _
          ((Ψ.mem_clusterOf v wv).2 ((Ψ.sameCluster_iff _ _).2 (by rw [hwv]; simp))), hwvW⟩
        have hwne : wu ≠ wv := by
          rintro rfl
          exact huv_same (Ψ.sameCluster_trans ((Ψ.sameCluster_iff _ _).2 (by rw [hwu]; simp))
            (Ψ.sameCluster_symm ((Ψ.sameCluster_iff _ _).2 (by rw [hwv]; simp))))
        have hS2 : 2 ≤ S.card := by
          have hsub : ({wu, wv} : Finset (Fin 8)) ⊆ S := by
            intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hwuS
            · rw [Finset.mem_singleton.1 hx]; exact hwvS
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hwne] at hc; exact hc
        have hS_split : S.card + (W \ S).card = 6 := by
          have h : (W \ S).card + S.card = W.card :=
            Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
          rw [hW_card] at h; omega
        have hEW_ge := hW_col1_err S Finset.inter_subset_right
          (fun a ha b hb hab ↦ by
            have huw : u ≠ wu := fun h ↦ by
              have h1 := congrArg Fin.val h; have h2 := (Finset.mem_filter.1 hwuW).2
              simp [u] at h1; omega
            have hvw : v ≠ wv := fun h ↦ by
              have h1 := congrArg Fin.val h; have h2 := (Finset.mem_filter.1 hwvW).2
              simp [v] at h1; omega
            rcases Finset.mem_union.1 (Finset.mem_inter.1 ha).1 with haU | haV <;>
              rcases Finset.mem_union.1 (Finset.mem_inter.1 hb).1 with hbU | hbV
            · have heq := Ψ.val_eq_of_sameCluster huw hab
                ((Ψ.sameCluster_iff _ _).2 (by rw [hwu]; simp))
                ((Ψ.mem_clusterOf u a).1 haU) ((Ψ.mem_clusterOf u b).1 hbU)
              rw [← heq, hwu]; exact color0_ne_color1.symm
            · have hneg : Ψ.val a b = CCCLabel.neg := by
                by_contra h
                exact huv_same (Ψ.sameCluster_trans ((Ψ.mem_clusterOf u a).1 haU)
                  (Ψ.sameCluster_trans ((Ψ.sameCluster_iff _ _).2 h)
                    (Ψ.sameCluster_symm ((Ψ.mem_clusterOf v b).1 hbV))))
              rw [hneg]; simp
            · have hneg : Ψ.val a b = CCCLabel.neg := by
                by_contra h
                exact huv_same (Ψ.sameCluster_trans ((Ψ.mem_clusterOf u b).1 hbU)
                  (Ψ.sameCluster_trans (Ψ.sameCluster_symm ((Ψ.sameCluster_iff _ _).2 h))
                    (Ψ.sameCluster_symm ((Ψ.mem_clusterOf v a).1 haV))))
              rw [hneg]; simp
            · have heq := Ψ.val_eq_of_sameCluster hvw hab
                ((Ψ.sameCluster_iff _ _).2 (by rw [hwv]; simp))
                ((Ψ.mem_clusterOf v a).1 haV) ((Ψ.mem_clusterOf v b).1 hbV)
              rw [← heq, hwv]; exact color0_ne_color1.symm)
          (fun a ha b hb ↦ by
            by_contra hneg
            have hbUV : b ∈ Ψ.clusterOf u ∪ Ψ.clusterOf v := by
              rcases Finset.mem_union.1 (Finset.mem_inter.1 ha).1 with haU | haV
              · exact Finset.mem_union_left _ ((Ψ.mem_clusterOf u b).2
                  (Ψ.sameCluster_trans ((Ψ.mem_clusterOf u a).1 haU)
                    ((Ψ.sameCluster_iff _ _).2 hneg)))
              · exact Finset.mem_union_right _ ((Ψ.mem_clusterOf v b).2
                  (Ψ.sameCluster_trans ((Ψ.mem_clusterOf v a).1 haV)
                    ((Ψ.sameCluster_iff _ _).2 hneg)))
            exact (Finset.mem_sdiff.1 hb).2 (Finset.mem_inter.2 ⟨hbUV, (Finset.mem_sdiff.1 hb).1⟩))
        have hEW18 : 18 ≤ EW.card := by
          have h6 : S.card ≤ 6 := by omega
          have hq : 18 ≤ S.card * (S.card - 1) + 2 * (S.card * (6 - S.card)) := by
            interval_cases S.card <;> decide
          have heq : (W \ S).card = 6 - S.card := by omega
          rw [heq] at hEW_ge; dsimp only [EW]; omega
        omega
    · push Not at hv1
      have hEU4 := hEU_of_col1 hu1
      have hEV8 := hEV_of_no_col1 hv1
      rcases hu1 with ⟨wu, hwuW, hwu⟩
      let S := Ψ.clusterOf u ∩ W
      have hS1 : 1 ≤ S.card := Finset.card_pos.2 ⟨wu, Finset.mem_inter.2
        ⟨(Ψ.mem_clusterOf u wu).2 ((Ψ.sameCluster_iff _ _).2 (by rw [hwu]; simp)), hwuW⟩⟩
      have hS_split : S.card + (W \ S).card = 6 := by
        have h : (W \ S).card + S.card = W.card :=
          Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
        rw [hW_card] at h; omega
      have hEW_ge := hW_col1_err S Finset.inter_subset_right
        (fun a ha b hb hab ↦ by
          have huw : u ≠ wu := fun h ↦ by
            have h1 := congrArg Fin.val h; have h2 := (Finset.mem_filter.1 hwuW).2
            simp [u] at h1; omega
          have heq := Ψ.val_eq_of_sameCluster huw hab
            ((Ψ.sameCluster_iff _ _).2 (by rw [hwu]; simp))
            ((Ψ.mem_clusterOf u a).1 (Finset.mem_inter.1 ha).1)
            ((Ψ.mem_clusterOf u b).1 (Finset.mem_inter.1 hb).1)
          rw [← heq, hwu]; exact color0_ne_color1.symm)
        (fun a ha b hb ↦ by
          by_contra hneg
          have hbU : b ∈ Ψ.clusterOf u := (Ψ.mem_clusterOf u b).2
            (Ψ.sameCluster_trans ((Ψ.mem_clusterOf u a).1 (Finset.mem_inter.1 ha).1)
              ((Ψ.sameCluster_iff _ _).2 hneg))
          exact (Finset.mem_sdiff.1 hb).2 (Finset.mem_inter.2 ⟨hbU, (Finset.mem_sdiff.1 hb).1⟩))
      have hEW10 : 10 ≤ EW.card := by
        have h6 : S.card ≤ 6 := by omega
        have hq : 10 ≤ S.card * (S.card - 1) + 2 * (S.card * (6 - S.card)) := by
          interval_cases S.card <;> decide
        have heq : (W \ S).card = 6 - S.card := by omega
        rw [heq] at hEW_ge; dsimp only [EW]; omega
      omega
  · push Not at hu1
    by_cases hv1 : ∃ w ∈ W, Ψ.val v w = CCCLabel.color 1
    · have hEU8 := hEU_of_no_col1 hu1
      have hEV4 := hEV_of_col1 hv1
      rcases hv1 with ⟨wv, hwvW, hwv⟩
      let S := Ψ.clusterOf v ∩ W
      have hS1 : 1 ≤ S.card := Finset.card_pos.2 ⟨wv, Finset.mem_inter.2
        ⟨(Ψ.mem_clusterOf v wv).2 ((Ψ.sameCluster_iff _ _).2 (by rw [hwv]; simp)), hwvW⟩⟩
      have hS_split : S.card + (W \ S).card = 6 := by
        have h : (W \ S).card + S.card = W.card :=
          Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
        rw [hW_card] at h; omega
      have hEW_ge := hW_col1_err S Finset.inter_subset_right
        (fun a ha b hb hab ↦ by
          have hvw : v ≠ wv := fun h ↦ by
            have h1 := congrArg Fin.val h; have h2 := (Finset.mem_filter.1 hwvW).2
            simp [v] at h1; omega
          have heq := Ψ.val_eq_of_sameCluster hvw hab
            ((Ψ.sameCluster_iff _ _).2 (by rw [hwv]; simp))
            ((Ψ.mem_clusterOf v a).1 (Finset.mem_inter.1 ha).1)
            ((Ψ.mem_clusterOf v b).1 (Finset.mem_inter.1 hb).1)
          rw [← heq, hwv]; exact color0_ne_color1.symm)
        (fun a ha b hb ↦ by
          by_contra hneg
          have hbV : b ∈ Ψ.clusterOf v := (Ψ.mem_clusterOf v b).2
            (Ψ.sameCluster_trans ((Ψ.mem_clusterOf v a).1 (Finset.mem_inter.1 ha).1)
              ((Ψ.sameCluster_iff _ _).2 hneg))
          exact (Finset.mem_sdiff.1 hb).2 (Finset.mem_inter.2 ⟨hbV, (Finset.mem_sdiff.1 hb).1⟩))
      have hEW10 : 10 ≤ EW.card := by
        have h6 : S.card ≤ 6 := by omega
        have hq : 10 ≤ S.card * (S.card - 1) + 2 * (S.card * (6 - S.card)) := by
          interval_cases S.card <;> decide
        have heq : (W \ S).card = 6 - S.card := by omega
        rw [heq] at hEW_ge; dsimp only [EW]; omega
      omega
    · push Not at hv1
      have hEU8 := hEU_of_no_col1 hu1
      have hEV8 := hEV_of_no_col1 hv1
      let x0 : Fin 8 := ⟨0, by decide⟩
      let x2 : Fin 8 := ⟨2, by decide⟩
      by_cases huv_same : Ψ.sameCluster u v
      · have hEuv2 : 2 ≤ Euv.card := by
          have hsub : ({(u, v), (v, u)} : Finset (Fin 8 × Fin 8)) ⊆ Euv := by
            intro p hp; rcases Finset.mem_insert.1 hp with rfl | hp
            · refine Finset.mem_filter.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
              rw [ce72Edge_of_neg (by decide) (by simp [u, v])]
              exact ((Ψ.sameCluster_iff u v).1 huv_same).symm
            · rw [Finset.mem_singleton.1 hp]
              refine Finset.mem_filter.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
              rw [ce72Edge_of_neg (by decide) (by simp [u, v])]
              exact ((Ψ.sameCluster_iff v u).1 (Ψ.sameCluster_symm huv_same)).symm
          have hc := Finset.card_le_card hsub
          have hpair : ({(u, v), (v, u)} : Finset (Fin 8 × Fin 8)).card = 2 := by decide
          omega
        omega
      · by_cases hu0 : Ψ.val u x0 = CCCLabel.color 0
        · by_cases hv2 : Ψ.val v x2 = CCCLabel.color 0
          · have h02_neg : Ψ.val x0 x2 = CCCLabel.neg := by
              by_contra h
              exact huv_same (Ψ.sameCluster_trans ((Ψ.sameCluster_iff _ _).2 (by rw [hu0]; simp))
                (Ψ.sameCluster_trans ((Ψ.sameCluster_iff _ _).2 h)
                  (Ψ.sameCluster_symm ((Ψ.sameCluster_iff _ _).2 (by rw [hv2]; simp)))))
            have hEW2 : 2 ≤ EW.card := by
              have hsub : ({(x0, x2), (x2, x0)} : Finset (Fin 8 × Fin 8)) ⊆ EW := by
                intro p hp; rcases Finset.mem_insert.1 hp with rfl | hp
                · refine Finset.mem_filter.2
                    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by decide⟩
                  rw [ce72Edge_of_c0 (by decide) (by simp [x0, x2]), h02_neg]; simp
                · rw [Finset.mem_singleton.1 hp]
                  refine Finset.mem_filter.2
                    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by decide⟩
                  rw [ce72Edge_of_c0 (by decide) (by simp [x0, x2]), Ψ.symm, h02_neg]; simp
              have hc := Finset.card_le_card hsub
              have hpair : ({(x0, x2), (x2, x0)} : Finset (Fin 8 × Fin 8)).card = 2 := by decide
              omega
            omega
          · let L1 := ({v} : Finset (Fin 8)) ×ˢ (insert x2 V1)
            let L2 := (insert x2 V1) ×ˢ ({v} : Finset (Fin 8))
            have hL1 : L1 ⊆ EV := by
              intro p hp
              rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
              have hp1v := Finset.mem_singleton.1 hp1
              rcases Finset.mem_insert.1 hp2 with hp2x | hp2V1
              · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
                  Or.inl ⟨hp1v, by rw [hp2x]; decide⟩⟩
                rw [hp1v, hp2x, ce72Edge_of_c0 (by decide) (by simp [v, x2])]; exact Ne.symm hv2
              · have hp2v := (Finset.mem_filter.1 hp2V1).2
                refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
                  Or.inl ⟨hp1v, by omega⟩⟩
                rw [hp1v]
                have hne : v ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; simp [v] at this; omega
                rw [ce72Edge_of_c1 hne (by simp [v]; omega)]
                exact (hv1 p.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)).symm
            have hL2 : L2 ⊆ EV := by
              intro p hp
              rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
              have hp' : p.swap ∈ L1 := Finset.mem_product.2 ⟨hp2, hp1⟩
              have hswap := hL1 hp'
              simp only [EV, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
                Prod.snd_swap] at hswap ⊢
              exact ⟨by rw [ce72Instance.symm, Ψ.symm]; exact hswap.1,
        hswap.2.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
            have hd : Disjoint L1 L2 := by
              rw [Finset.disjoint_left]; intro p h1 h2
              simp only [L1, L2, V1, v, x2, Finset.mem_product, Finset.mem_singleton,
                Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              have hv := congrArg Fin.val h1.1; simp at hv
              rcases h2.1 with h2x | h2v
              · have := congrArg Fin.val h2x; simp at this; omega
              · omega
            have hc := Finset.card_le_card (Finset.union_subset hL1 hL2)
            rw [Finset.card_union_of_disjoint hd] at hc
            have hcard5 : (insert x2 V1).card = 5 := by decide
            simp only [L1, L2, Finset.card_product, Finset.card_singleton, one_mul, mul_one,
              hcard5] at hc
            omega
        · let L1 := ({u} : Finset (Fin 8)) ×ˢ (insert x0 U1)
          let L2 := (insert x0 U1) ×ˢ ({u} : Finset (Fin 8))
          have hL1 : L1 ⊆ EU := by
            intro p hp
            rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
            have hp1u := Finset.mem_singleton.1 hp1
            rcases Finset.mem_insert.1 hp2 with hp2x | hp2U1
            · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
                Or.inl ⟨hp1u, by rw [hp2x]; decide⟩⟩
              rw [hp1u, hp2x, ce72Edge_of_c0 (by decide) (by simp [u, x0])]; exact Ne.symm hu0
            · have hp2v := (Finset.mem_filter.1 hp2U1).2
              refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
                Or.inl ⟨hp1u, by omega⟩⟩
              rw [hp1u]
              have hne : u ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; simp [u] at this; omega
              rw [ce72Edge_of_c1 hne (by simp [u]; omega)]
              exact (hu1 p.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)).symm
          have hL2 : L2 ⊆ EU := by
            intro p hp
            rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
            have hp' : p.swap ∈ L1 := Finset.mem_product.2 ⟨hp2, hp1⟩
            have hswap := hL1 hp'
            simp only [EU, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
              Prod.snd_swap] at hswap ⊢
            exact ⟨by rw [ce72Instance.symm, Ψ.symm]; exact hswap.1,
        hswap.2.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
          have hd : Disjoint L1 L2 := by
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [L1, L2, U1, u, x0, Finset.mem_product, Finset.mem_singleton,
              Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            have hu := congrArg Fin.val h1.1; simp at hu
            rcases h2.1 with h2x | h2v
            · have := congrArg Fin.val h2x; simp at this; omega
            · omega
          have hc := Finset.card_le_card (Finset.union_subset hL1 hL2)
          rw [Finset.card_union_of_disjoint hd] at hc
          have hcard5 : (insert x0 U1).card = 5 := by decide
          simp only [L1, L2, Finset.card_product, Finset.card_singleton, one_mul, mul_one,
            hcard5] at hc
          omega

/-- Counterexample to Lemma 72 (`main.tex:826-828`) with color-specific normalized weights
`w_{up}^c`, verified under all standing hypotheses (`IsOptimal φ Φ*`, `obj φ Φ3 ≤ 3 * opt φ`,
`Φp = constructAtoms φ Φ3 (1 / 10)`, `Φ₁* = conceptualSplit1 φ Φp (1 / 20) Φ*`): even summed over
all `p : Fin 8`, `∑ p, w_{up}^0 w_{vp}^0 = 0`, refuting `> ε (w_u^0 + w_v^0)` for every `ε > 0`.
Repaired in `Preclustering.lean` via `posWeight` and `repaired_lemma72`. -/
theorem lemma72_colorSpecific_counterexample :
    ∃ (φ : CCCInstance (Fin 8) (Fin 2)) (Φstar Φ3 : ChromaticClustering (Fin 8) (Fin 2))
      (u v : Fin 8),
      let ε : ℝ := 1 / 20
      let Φp := constructAtoms φ Φ3 (1 / 10)
      let Φ₁star := conceptualSplit1 φ Φp ε Φstar
      IsOptimal φ Φstar ∧
      obj φ Φ3 ≤ 3 * opt φ ∧
      Φ₁star.val u v = CCCLabel.color 0 ∧
      v ∉ Φp.clusterOf u ∧
      (∑ p : Fin 8, colorWeight φ Φp 0 u p * colorWeight φ Φp 0 v p) = 0 ∧
      ∀ (S : Finset (Fin 8)) {ε' : ℝ}, 0 < ε' →
        ¬ (∑ p ∈ S, colorWeight φ Φp 0 u p * colorWeight φ Φp 0 v p >
          ε' * (colorDeg φ Φp 0 u + colorDeg φ Φp 0 v)) := by
  let u : Fin 8 := ⟨6, by decide⟩
  let v : Fin 8 := ⟨7, by decide⟩
  let Φ3 := ChromaticClustering.allSingletons (Fin 8) (Fin 2)
  refine ⟨ce72Instance, ce72Opt, Φ3, u, v, ?_⟩
  dsimp only
  have hΦp : constructAtoms ce72Instance Φ3 (1 / 10) = Φ3 :=
    constructAtoms_allSingletons ce72Instance (1 / 10)
  have hopt : IsOptimal ce72Instance ce72Opt := fun Ψ ↦ by
    rw [ce72_obj_opt]; exact ce72_opt_le Ψ
  have hopt_val : opt ce72Instance = 9 := by
    rw [← hopt.obj_eq_opt, ce72_obj_opt]
  have h3approx : obj ce72Instance Φ3 ≤ 3 * opt ce72Instance := by
    rw [ce72_obj_allSingletons, hopt_val]
  have hno_split : ∀ K, ¬ canSplit1 ce72Instance Φ3 ce72Opt (1 / 20) K := by
    refine not_canSplit1_allSingletons_of_lt ce72Instance ce72Opt (1 / 20) fun x _ ↦ ?_
    rw [ce72_d0_opt x, ce72_pos_deg x]
    by_cases h1 : x.val < 4
    · have h6 : x.val < 6 := by omega
      simp [h1, h6]; norm_num
    · by_cases h2 : x.val < 6
      · simp [h1, h2]; norm_num
      · simp [h1, h2]; norm_num
  have hΦ₁ : conceptualSplit1 ce72Instance Φ3 (1 / 20) ce72Opt = ce72Opt :=
    conceptualSplit1_eq_self_of_no_split ce72Instance Φ3 ce72Opt (1 / 20) hno_split
  rw [hΦp, hΦ₁]
  have hterm0 : ∀ p : Fin 8, colorWeight ce72Instance Φ3 0 u p *
      colorWeight ce72Instance Φ3 0 v p = 0 := by
    intro p
    rw [colorWeight_allSingletons, colorWeight_allSingletons]
    by_cases hp2 : p.val < 2
    · have hvp : v ≠ p := fun h ↦ by have := congrArg Fin.val h; simp [v] at this; omega
      rw [ce72Edge_of_c1 hvp (by simp [v]; omega), ite_eq_right color0_ne_color1.symm, mul_zero]
    · by_cases hp6 : p.val < 6
      · have hup : u ≠ p := fun h ↦ by have := congrArg Fin.val h; simp [u] at this; omega
        rw [ce72Edge_of_c1 hup (by simp [u]; omega), ite_eq_right color0_ne_color1.symm, zero_mul]
      · by_cases hup : u = p
        · subst hup; simp
        · have hp7 : p.val = 7 := by
            have : p.val ≠ 6 := fun h ↦ hup (Fin.ext (by simp [u, h]))
            omega
          rw [ce72Edge_of_neg hup (by simp [u, hp7])]; simp
  refine ⟨hopt, h3approx, ce72Opt_val_ne (by decide),
    by rw [allSingletons_clusterOf]; decide, ?_, ?_⟩
  · simp [hterm0]
  · intro S ε' hε'
    have hsum0 : ∑ p ∈ S, colorWeight ce72Instance Φ3 0 u p *
        colorWeight ce72Instance Φ3 0 v p = 0 := by
      simp [hterm0]
    rw [hsum0, colorDeg_allSingletons, colorDeg_allSingletons]
    have hpos : 0 < ((Finset.univ.filter fun y : Fin 8 ↦
          ce72Instance.edge u y = CCCLabel.color 0).card : ℝ) + 1 +
        (((Finset.univ.filter fun y : Fin 8 ↦
          ce72Instance.edge v y = CCCLabel.color 0).card : ℝ) + 1) := by positivity
    nlinarith

end Papers.arxiv_2507_15417
