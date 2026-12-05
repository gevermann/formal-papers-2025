module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Hypergraph.Colored.Counting
public import TauCeti.Combinatorics.Hypergraph.Polyad.Subpolyad
public import TauCeti.Combinatorics.Hypergraph.Triadic.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Hypergraph.PairColor.Approximation
import TauCeti.Combinatorics.Hypergraph.Polyad.Coarsening
import TauCeti.Combinatorics.Hypergraph.Polyad.Energy.Basic
import TauCeti.Combinatorics.Hypergraph.Triadic.TopRegularization
import TauCeti.Data.Fintype.BigOperators

/-!
# Simultaneous Triadic Regularity and Rank-`r` Subpolyad Discrepancy

This module proves two core analytic tools used in the `3`-uniform `K₄⁽³⁾` removal lemma
(`TriadicRemoval.lean`), strictly under standard Lean axioms:

* `Papers.arxiv_2503_17114.exists_simultaneous_regular_complex`: zero-edit simultaneous
  lower-skeleton and top-polyad regularity via an energy-increment loop combining `TauCeti`'s
  top-regularity refinement with pair-color regular approximation and polyad energy stability
  under small pair recolorings.
* `Papers.arxiv_2503_17114.abs_sum_subpolyad_discrepancy_le`: rank-`r` Bonferroni-order-2
  averaging bound converting `(δ_top, r)`-top-regularity over a polyad `P` into a summed
  discrepancy bound over a family of subpolyads with bounded pairwise overlap.
-/

public section

namespace Papers.arxiv_2503_17114

open Finset Function TauCeti

/-! ### 1. Polyad Energy Stability under Pair Recoloring and Simultaneous Regularity -/

private theorem div_sq_sub_div_sq_le {a b n₁ n₂ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ n₁) (hb0 : 0 ≤ b) (hb1 : b ≤ n₂) :
    (if n₁ = 0 then (0 : ℝ) else a ^ 2 / n₁) -
      (if n₁ + n₂ = 0 then (0 : ℝ) else (a + b) ^ 2 / (n₁ + n₂)) ≤ n₂ := by
  by_cases hn1 : n₁ = 0
  · simp only [hn1, ↓reduceIte, zero_add]
    have hnn : 0 ≤ (if n₂ = 0 then (0 : ℝ) else (a + b) ^ 2 / n₂) := by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (by linarith)
    linarith
  · have hn1_pos : 0 < n₁ := lt_of_le_of_ne (ha0.trans ha1) (Ne.symm hn1)
    have hn2_nn : 0 ≤ n₂ := hb0.trans hb1
    have hsum_pos : 0 < n₁ + n₂ := by linarith
    simp only [hn1, hsum_pos.ne', ↓reduceIte]
    rw [div_sub_div _ _ hn1_pos.ne' hsum_pos.ne', div_le_iff₀ (mul_pos hn1_pos hsum_pos)]
    have hsq : a ^ 2 ≤ n₁ ^ 2 := by nlinarith
    have h1 : 0 ≤ n₂ * (n₁ ^ 2 - a ^ 2) := mul_nonneg hn2_nn (sub_nonneg.mpr hsq)
    have h2 : 0 ≤ n₁ * n₂ ^ 2 := mul_nonneg hn1_pos.le (sq_nonneg n₂)
    have h3 : 0 ≤ n₁ * (2 * a * b + b ^ 2) :=
      mul_nonneg hn1_pos.le (add_nonneg (mul_nonneg (mul_nonneg zero_le_two ha0) hb0) (sq_nonneg b))
    linarith

private def pairColorProd {κ₁ κ₂ V : Type*} (S₁ : PairColorSystem κ₁ V)
    (S₂ : PairColorSystem κ₂ V) : PairColorSystem (κ₁ × κ₂) V where
  color p := (S₁.color p, S₂.color p)
  rev c := (S₁.rev c.1, S₂.rev c.2)
  rev_involutive c := Prod.ext (S₁.rev_involutive c.1) (S₂.rev_involutive c.2)
  color_rev p := Prod.ext (S₁.color_rev p) (S₂.color_rev p)

private theorem polyadEnergy_sub_le_of_pair_recolor {κ κ₁ κ₂ V : Type*}
    [Fintype κ] [DecidableEq κ] [Finite κ₁] [Finite κ₂] [DecidableEq κ₂]
    [Fintype V] [DecidableEq V]
    (H : Colored3Graph κ V) (P : Finpartition (univ : Finset V))
    (S₁ : PairColorSystem κ₁ V) (S₂ : PairColorSystem κ₂ V)
    (g : κ₁ → κ₂) (hg_inj : Injective g)
    (hV6 : 6 ≤ Fintype.card V) {α : ℝ}
    (hE : (#{p : {p : V × V // p.1 ≠ p.2} | S₂.color p ≠ g (S₁.color p)} : ℝ) ≤
      α * (Fintype.card V : ℝ) ^ 2) :
    H.polyadEnergy (⟨P, S₁⟩ : PairSkeleton3 κ₁ V) -
      H.polyadEnergy (⟨P, S₂⟩ : PairSkeleton3 κ₂ V) ≤
      12 * (Fintype.card κ : ℝ) * α := by
  have : Fintype κ₁ := Fintype.ofFinite κ₁
  have : Fintype κ₂ := Fintype.ofFinite κ₂
  classical
  let Sk₁ : PairSkeleton3 κ₁ V := ⟨P, S₁⟩
  let Sk₂ : PairSkeleton3 κ₂ V := ⟨P, S₂⟩
  let Sk₁₂ : PairSkeleton3 (κ₁ × κ₂) V := ⟨P, pairColorProd S₁ S₂⟩
  have hmono : H.polyadEnergy Sk₁ ≤ H.polyadEnergy Sk₁₂ := by
    refine H.polyadEnergy_mono_of_refines (S := Sk₁) (T := Sk₁₂) fun x y hxy => ?_
    exact Polyad3.ofTriple_eq_ofTriple_of_le (S := Sk₁) (T := Sk₁₂) le_rfl Prod.fst
      (fun _ => rfl) hxy
  -- Bad triples: at least one of their three ordered pairs `(0,1), (0,2), (1,2)` was recolored.
  let E : Finset {p : V × V // p.1 ≠ p.2} := univ.filter fun p => S₂.color p ≠ g (S₁.color p)
  let B : Finset {x : Fin 3 → V // Injective x} :=
    univ.filter fun x =>
      coordPair x 0 1 (by decide) ∈ E ∨
      coordPair x 0 2 (by decide) ∈ E ∨
      coordPair x 1 2 (by decide) ∈ E
  have hB_card : #B ≤ 3 * #E * Fintype.card V := by
    have hsub : B ⊆
        (univ.filter fun x : {x : Fin 3 → V // Injective x} => coordPair x 0 1 (by decide) ∈ E) ∪
        ((univ.filter fun x : {x : Fin 3 → V // Injective x} => coordPair x 0 2 (by decide) ∈ E) ∪
         (univ.filter fun x : {x : Fin 3 → V // Injective x} =>
           coordPair x 1 2 (by decide) ∈ E)) := by
      intro x hx
      simp only [B, mem_filter, mem_univ, true_and, mem_union] at hx ⊢
      exact hx
    have h1 := card_filter_coordPair_mem_le (V := V) E (i := 0) (j := 1) (k := 2)
      (by decide) (fun l => by fin_cases l <;> simp)
    have h2 := card_filter_coordPair_mem_le (V := V) E (i := 0) (j := 2) (k := 1)
      (by decide) (fun l => by fin_cases l <;> simp)
    have h3 := card_filter_coordPair_mem_le (V := V) E (i := 1) (j := 2) (k := 0)
      (by decide) (fun l => by fin_cases l <;> simp)
    have hu := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    calc #B ≤ #E * Fintype.card V + (#E * Fintype.card V + #E * Fintype.card V) := by omega
      _ = 3 * #E * Fintype.card V := by ring
  -- Per-polyad comparison between `Sk₁₂` and `Sk₂`.
  have hper_polyad : ∀ Q : Polyad3 Sk₂, ∀ c : κ,
      ∑ x ∈ Q.support, (H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) : ℝ) ^ 2 -
        ∑ x ∈ Q.support, (H.relativeDensity c (Polyad3.ofTriple Sk₂ x) : ℝ) ^ 2 ≤
        2 * (#(Q.support ∩ B) : ℝ) := by
    intro Q c
    let G := Q.support \ B
    let M := Q.support ∩ B
    have hdisj : Disjoint G M := disjoint_sdiff_inter Q.support B
    have hunion : G ∪ M = Q.support := sdiff_union_inter Q.support B
    have hsum12 : ∑ x ∈ Q.support, (H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) : ℝ) ^ 2 =
        ∑ x ∈ G, (H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) : ℝ) ^ 2 +
        ∑ x ∈ M, (H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) : ℝ) ^ 2 := by
      rw [← hunion, sum_union hdisj]
    have hbad_le : ∑ x ∈ M, (H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) : ℝ) ^ 2 ≤ #M := by
      calc ∑ x ∈ M, (H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) : ℝ) ^ 2
          ≤ ∑ _x ∈ M, (1 : ℝ) := by
            refine sum_le_sum fun x _ => ?_
            have h0 : (0 : ℝ) ≤ H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) := by
              exact_mod_cast H.relativeDensity_nonneg c _
            have h1 : (H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) : ℝ) ≤ 1 := by
              exact_mod_cast H.relativeDensity_le_one c _
            nlinarith
        _ = #M := by simp
    -- On `G`, all elements share the same `Sk₁₂`-polyad, whose support equals `G`.
    have hG_const : ∀ x ∈ G, (Polyad3.ofTriple Sk₁₂ x).support = G := by
      intro x hx
      have hxQ : x ∈ Q.support := (mem_sdiff.mp hx).1
      have hxB : x ∉ B := (mem_sdiff.mp hx).2
      have hx_ok :
          S₂.color (coordPair x 0 1 (by decide)) = g (S₁.color (coordPair x 0 1 (by decide))) ∧
          S₂.color (coordPair x 0 2 (by decide)) = g (S₁.color (coordPair x 0 2 (by decide))) ∧
          S₂.color (coordPair x 1 2 (by decide)) = g (S₁.color (coordPair x 1 2 (by decide))) := by
        simp only [B, E, mem_filter, mem_univ, true_and, not_or, not_ne_iff] at hxB
        exact hxB
      ext y
      rw [Polyad3.mem_support_iff_eq_ofTriple]
      constructor
      · intro hxy
        have hQeq : Polyad3.ofTriple Sk₂ y = Polyad3.ofTriple Sk₂ x :=
          Polyad3.ofTriple_eq_ofTriple_of_le (S := Sk₂) (T := Sk₁₂) le_rfl Prod.snd
            (fun _ => rfl) hxy.symm
        have hyQ : y ∈ Q.support := by
          rw [Polyad3.mem_support_iff_eq_ofTriple] at hxQ ⊢
          exact hxQ.trans hQeq.symm
        have hyB : y ∉ B := by
          have hc01 : (Polyad3.ofTriple Sk₁₂ x).color₀₁ = (Polyad3.ofTriple Sk₁₂ y).color₀₁ :=
            congrArg Polyad3.color₀₁ hxy
          have hc02 : (Polyad3.ofTriple Sk₁₂ x).color₀₂ = (Polyad3.ofTriple Sk₁₂ y).color₀₂ :=
            congrArg Polyad3.color₀₂ hxy
          have hc12 : (Polyad3.ofTriple Sk₁₂ x).color₁₂ = (Polyad3.ofTriple Sk₁₂ y).color₁₂ :=
            congrArg Polyad3.color₁₂ hxy
          simp only [Polyad3.ofTriple_color₀₁, Polyad3.ofTriple_color₀₂,
            Polyad3.ofTriple_color₁₂, Sk₁₂, pairColorProd, Prod.mk.injEq] at hc01 hc02 hc12
          simp only [B, E, mem_filter, mem_univ, true_and, not_or, not_ne_iff]
          exact ⟨by rw [← hc01.2, ← hc01.1, hx_ok.1],
            by rw [← hc02.2, ← hc02.1, hx_ok.2.1],
            by rw [← hc12.2, ← hc12.1, hx_ok.2.2]⟩
        exact mem_sdiff.mpr ⟨hyQ, hyB⟩
      · intro hy
        have hyQ : y ∈ Q.support := (mem_sdiff.mp hy).1
        have hyB : y ∉ B := (mem_sdiff.mp hy).2
        have hy_ok :
            S₂.color (coordPair y 0 1 (by decide)) = g (S₁.color (coordPair y 0 1 (by decide))) ∧
            S₂.color (coordPair y 0 2 (by decide)) = g (S₁.color (coordPair y 0 2 (by decide))) ∧
            S₂.color (coordPair y 1 2 (by decide)) =
              g (S₁.color (coordPair y 1 2 (by decide))) := by
          simp only [B, E, mem_filter, mem_univ, true_and, not_or, not_ne_iff] at hyB
          exact hyB
        have hQxy : Polyad3.ofTriple Sk₂ x = Polyad3.ofTriple Sk₂ y := by
          rw [Polyad3.mem_support_iff_eq_ofTriple] at hxQ hyQ
          exact hxQ.symm.trans hyQ
        have hc0 := congrArg Polyad3.c₀ hQxy
        have hc1 := congrArg Polyad3.c₁ hQxy
        have hc2 := congrArg Polyad3.c₂ hQxy
        have hk01 := congrArg Polyad3.color₀₁ hQxy
        have hk02 := congrArg Polyad3.color₀₂ hQxy
        have hk12 := congrArg Polyad3.color₁₂ hQxy
        simp only [Polyad3.ofTriple_c₀, Polyad3.ofTriple_c₁, Polyad3.ofTriple_c₂,
          Polyad3.ofTriple_color₀₁, Polyad3.ofTriple_color₀₂, Polyad3.ofTriple_color₁₂,
          Sk₂] at hc0 hc1 hc2 hk01 hk02 hk12
        refine Polyad3.ext_data ?_ ?_ ?_ ?_ ?_ ?_
        · simpa [Polyad3.ofTriple_c₀, Sk₁₂] using hc0
        · simpa [Polyad3.ofTriple_c₁, Sk₁₂] using hc1
        · simpa [Polyad3.ofTriple_c₂, Sk₁₂] using hc2
        · simp only [Polyad3.ofTriple_color₀₁, Sk₁₂, pairColorProd, Prod.mk.injEq]
          exact ⟨hg_inj (by rw [← hx_ok.1, hk01, hy_ok.1]), hk01⟩
        · simp only [Polyad3.ofTriple_color₀₂, Sk₁₂, pairColorProd, Prod.mk.injEq]
          exact ⟨hg_inj (by rw [← hx_ok.2.1, hk02, hy_ok.2.1]), hk02⟩
        · simp only [Polyad3.ofTriple_color₁₂, Sk₁₂, pairColorProd, Prod.mk.injEq]
          exact ⟨hg_inj (by rw [← hx_ok.2.2, hk12, hy_ok.2.2]), hk12⟩
    let a : ℝ := (#{x ∈ G | H.color (Set.powersetCard.ofFinEmb 3 V ⟨x.1, x.2⟩) = c} : ℝ)
    let b : ℝ := (#{x ∈ M | H.color (Set.powersetCard.ofFinEmb 3 V ⟨x.1, x.2⟩) = c} : ℝ)
    let n₁ : ℝ := (#G : ℝ)
    let n₂ : ℝ := (#M : ℝ)
    have hgood_eq : ∑ x ∈ G, (H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) : ℝ) ^ 2 =
        if n₁ = 0 then 0 else a ^ 2 / n₁ := by
      by_cases hGe : G = ∅
      · simp [hGe, n₁]
      · have hGn : n₁ ≠ 0 := by
          dsimp only [n₁]
          exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hGe))
        simp only [hGn, ↓reduceIte]
        have hval : ∀ x ∈ G, (H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) : ℝ) = a / n₁ := by
          intro x hx
          rw [H.relativeDensity_def, hG_const x hx]
          have hmul : (H.relDensityOn c G : ℝ) * n₁ = a := by
            dsimp only [n₁, a]
            exact_mod_cast H.relDensityOn_mul_card c G
          rw [eq_div_iff hGn, hmul]
        rw [sum_congr rfl fun x hx => by rw [hval x hx], sum_const, nsmul_eq_mul]
        change n₁ * (a / n₁) ^ 2 = a ^ 2 / n₁
        field_simp
    have hQ_eq : ∑ x ∈ Q.support, (H.relativeDensity c (Polyad3.ofTriple Sk₂ x) : ℝ) ^ 2 =
        if n₁ + n₂ = 0 then 0 else (a + b) ^ 2 / (n₁ + n₂) := by
      have hcard_sum : (#Q.support : ℝ) = n₁ + n₂ := by
        dsimp only [n₁, n₂]
        rw [← hunion, card_union_of_disjoint hdisj, Nat.cast_add]
      have hab_sum :
          (#{x ∈ Q.support | H.color (Set.powersetCard.ofFinEmb 3 V ⟨x.1, x.2⟩) = c} : ℝ) =
          a + b := by
        dsimp only [a, b]
        rw [← hunion, filter_union, card_union_of_disjoint
          (hdisj.mono (filter_subset _ _) (filter_subset _ _)), Nat.cast_add]
      by_cases hQe : Q.support = ∅
      · have h0 : n₁ + n₂ = 0 := by rw [← hcard_sum, hQe]; simp
        simp [hQe, h0]
      · have hQn : n₁ + n₂ ≠ 0 := by
          rw [← hcard_sum]
          exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hQe))
        simp only [hQn, ↓reduceIte]
        have hval : ∀ x ∈ Q.support,
            (H.relativeDensity c (Polyad3.ofTriple Sk₂ x) : ℝ) = (a + b) / (n₁ + n₂) := by
          intro x hx
          have hPeq : Polyad3.ofTriple Sk₂ x = Q := (Polyad3.mem_support_iff_eq_ofTriple.mp hx).symm
          rw [hPeq, H.relativeDensity_def]
          have hmul : (H.relDensityOn c Q.support : ℝ) * (n₁ + n₂) = a + b := by
            rw [← hcard_sum, ← hab_sum]
            exact_mod_cast H.relDensityOn_mul_card c Q.support
          rw [eq_div_iff hQn, hmul]
        rw [sum_congr rfl fun x hx => by rw [hval x hx], sum_const, nsmul_eq_mul, hcard_sum]
        field_simp
    have ha1 : a ≤ n₁ := by dsimp only [a, n₁]; exact_mod_cast card_filter_le G _
    have hb1 : b ≤ n₂ := by dsimp only [b, n₂]; exact_mod_cast card_filter_le M _
    have hmain := div_sq_sub_div_sq_le (Nat.cast_nonneg _) ha1 (Nat.cast_nonneg _) hb1
    rw [hsum12, hgood_eq, hQ_eq]
    dsimp only [n₂] at hmain ⊢
    linarith
  -- Sum over all polyads `Q` of `Sk₂` and all colors `c : κ`.
  have hD_pos : (0 : ℝ) < ((Fintype.card V).descFactorial 3 : ℝ) := by
    have : 0 < (Fintype.card V).descFactorial 3 := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
      have h0 : 0 < Fintype.card V := by omega
      have h1 : 0 < Fintype.card V - 1 := by omega
      have h2 : 0 < Fintype.card V - 2 := by omega
      exact Nat.mul_pos h2 (Nat.mul_pos h1 h0)
    exact_mod_cast this
  have hV_cube : (Fintype.card V : ℝ) ^ 3 ≤ 2 * ((Fintype.card V).descFactorial 3 : ℝ) := by
    have hnat : (Fintype.card V) ^ 3 ≤ 2 * (Fintype.card V).descFactorial 3 := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
      obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 6 := ⟨Fintype.card V - 6, by omega⟩
      rw [hk, show k + 6 - 2 = k + 4 by omega, show k + 6 - 1 = k + 5 by omega, pow_three]
      calc (k + 6) * ((k + 6) * (k + 6))
          ≤ (k + 6) * (2 * ((k + 4) * (k + 5))) := Nat.mul_le_mul_left (k + 6) (by nlinarith)
        _ = 2 * ((k + 4) * ((k + 5) * (k + 6))) := by ring
    exact_mod_cast hnat
  have hdiff12 : H.polyadEnergy Sk₁₂ - H.polyadEnergy Sk₂ ≤ 12 * (Fintype.card κ : ℝ) * α := by
    rw [H.polyadEnergy_def, H.polyadEnergy_def, ← sub_div, div_le_iff₀ hD_pos]
    have hsplit : ∀ f : {x : Fin 3 → V // Injective x} → ℝ,
        ∑ x : {x : Fin 3 → V // Injective x}, f x = ∑ Q : Polyad3 Sk₂, ∑ x ∈ Q.support, f x := by
      intro f
      rw [← sum_fiberwise univ (Polyad3.ofTriple Sk₂)]
      refine sum_congr rfl fun Q _ => sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [mem_filter, mem_univ, true_and, Polyad3.mem_support_iff_eq_ofTriple, eq_comm]
    rw [hsplit, hsplit, ← sum_sub_distrib]
    have hle1 : ∑ Q : Polyad3 Sk₂,
        ((∑ x ∈ Q.support, ∑ c : κ, (H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) : ℝ) ^ 2) -
         (∑ x ∈ Q.support, ∑ c : κ, (H.relativeDensity c (Polyad3.ofTriple Sk₂ x) : ℝ) ^ 2)) ≤
        ∑ Q : Polyad3 Sk₂, (Fintype.card κ : ℝ) * (2 * (#(Q.support ∩ B) : ℝ)) := by
      refine sum_le_sum fun Q _ => ?_
      rw [sum_comm, sum_comm (s := Q.support), ← sum_sub_distrib]
      calc ∑ c : κ, ((∑ x ∈ Q.support, (H.relativeDensity c (Polyad3.ofTriple Sk₁₂ x) : ℝ) ^ 2) -
              (∑ x ∈ Q.support, (H.relativeDensity c (Polyad3.ofTriple Sk₂ x) : ℝ) ^ 2))
          ≤ ∑ _c : κ, 2 * (#(Q.support ∩ B) : ℝ) :=
            sum_le_sum fun c _ => hper_polyad Q c
        _ = (Fintype.card κ : ℝ) * (2 * (#(Q.support ∩ B) : ℝ)) := by simp
    have hsumB : ∑ Q : Polyad3 Sk₂, (#(Q.support ∩ B) : ℝ) = (#B : ℝ) := by
      have := Polyad3.sum_card_inter_support (S := Sk₂) B
      have hcomm : ∑ Q : Polyad3 Sk₂, #(Q.support ∩ B) = #B := by
        simpa only [inter_comm] using this
      exact_mod_cast hcomm
    have hB_real : (#B : ℝ) ≤ 3 * α * (Fintype.card V : ℝ) ^ 3 := by
      have h1 : (#B : ℝ) ≤ 3 * (#E : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hB_card
      have h2 : (#E : ℝ) ≤ α * (Fintype.card V : ℝ) ^ 2 := hE
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    calc _ ≤ ∑ Q : Polyad3 Sk₂, (Fintype.card κ : ℝ) * (2 * (#(Q.support ∩ B) : ℝ)) := hle1
      _ = 2 * (Fintype.card κ : ℝ) * ∑ Q : Polyad3 Sk₂, (#(Q.support ∩ B) : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      _ = 2 * (Fintype.card κ : ℝ) * (#B : ℝ) := by rw [hsumB]
      _ ≤ 2 * (Fintype.card κ : ℝ) * (3 * α * (Fintype.card V : ℝ) ^ 3) := by
          gcongr
      _ ≤ 2 * (Fintype.card κ : ℝ) * (3 * α * (2 * ((Fintype.card V).descFactorial 3 : ℝ))) := by
          have hα0 : 0 ≤ α := by
            have hE0 : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
            have hV2 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
              have : 0 < Fintype.card V := by omega
              positivity
            nlinarith
          have hnn : 0 ≤ 2 * (Fintype.card κ : ℝ) * (3 * α) := by positivity
          calc 2 * (Fintype.card κ : ℝ) * (3 * α * (Fintype.card V : ℝ) ^ 3)
              = (2 * (Fintype.card κ : ℝ) * (3 * α)) * (Fintype.card V : ℝ) ^ 3 := by ring
            _ ≤ (2 * (Fintype.card κ : ℝ) * (3 * α)) *
                  (2 * ((Fintype.card V).descFactorial 3 : ℝ)) :=
                mul_le_mul_of_nonneg_left hV_cube hnn
            _ = _ := by ring
      _ = 12 * (Fintype.card κ : ℝ) * α * ((Fintype.card V).descFactorial 3 : ℝ) := by ring
  linarith

/-- One-color pair system on `V`. -/
private def constPairColorSystem (V : Type*) : PairColorSystem (Fin 1) V where
  color _ := 0
  rev _ := 0
  rev_involutive x := Subsingleton.elim _ x
  color_rev _ := rfl

/-- Auxiliary bounding recursion for simultaneous lower- and top-regularization: returns
`(M_parts, M_colors, N_min)` after `j` energy-increment rounds. -/
private noncomputable def simRegStep (α : ℝ) (F : ℕ → ℝ) (r : ℕ → ℕ) (p : ℕ × ℕ × ℕ) :
    ℕ × ℕ × ℕ :=
  let t := p.1
  let m := p.2.1
  let nMin := p.2.2
  let compMax := t + m + t ^ 3 * m ^ 3
  let rMax := (range (compMax + 1)).sup r
  let m' := m * 2 ^ (6 * rMax * (t ^ 3 * m ^ 3))
  let tNext := (range (t + 1)).sup fun t' =>
    (range (m' + 1)).sup fun m'' => pairApproximationPartsBound m'' α F t'
  let nReq := (range (t + 1)).sup fun t' =>
    (range (m' + 1)).sup fun m'' => pairApproximationBound m'' α F t'
  (max t tNext, max m (m' + 1), max nMin nReq)

private theorem simRegStep_mono_parts (α : ℝ) (F : ℕ → ℝ) (r : ℕ → ℕ) (p : ℕ × ℕ × ℕ) :
    p.1 ≤ (simRegStep α F r p).1 := le_max_left _ _

private theorem simRegStep_mono_colors (α : ℝ) (F : ℕ → ℝ) (r : ℕ → ℕ) (p : ℕ × ℕ × ℕ) :
    p.2.1 ≤ (simRegStep α F r p).2.1 := le_max_left _ _

private theorem simRegStep_mono_nMin (α : ℝ) (F : ℕ → ℝ) (r : ℕ → ℕ) (p : ℕ × ℕ × ℕ) :
    p.2.2 ≤ (simRegStep α F r p).2.2 := le_max_left _ _

/-- **Simultaneous lower- and top-regular `3`-uniform partition** (zero edits to `H`):
given any `t₀ ≥ 1`, `δ_top > 0`, `ε_top > 0`, positive lower schedule `F`, and rank schedule `r`,
there exist host-independent bounds `(M_parts, M_colors, N₀)` such that every `2`-colored
`3`-uniform hypergraph `H` on `|V| ≥ N₀` vertices admits a triadic complex `C` with
`C.skeleton.LowerSkeletonRegular F`, `H.TopRegularOverMostPolyads C δ_top ε_top (r C.complexity)`,
equitable vertex partition of size in `[t₀, M_parts]`, and `C.pairColorCount ≤ M_colors`. -/
theorem exists_simultaneous_regular_complex (t₀ : ℕ) (ht₀ : 1 ≤ t₀)
    {δ_top ε_top : ℝ} (hδ : 0 < δ_top) (hε : 0 < ε_top)
    {F : ℕ → ℝ} (hF : ∀ n, 0 < F n) (r : ℕ → ℕ) :
    ∃ (M_parts M_colors N₀ : ℕ),
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (H : Colored3Graph Bool V),
        N₀ ≤ Fintype.card V →
        ∃ C : TriadicComplex3 V,
          C.skeleton.vertexPart.IsEquipartition ∧
          t₀ ≤ #C.skeleton.vertexPart.parts ∧
          #C.skeleton.vertexPart.parts ≤ M_parts ∧
          C.pairColorCount ≤ M_colors ∧
          C.polyads = univ ∧
          C.skeleton.LowerSkeletonRegular F ∧
          H.TopRegularOverMostPolyads C δ_top ε_top (r C.complexity) := by
  classical
  let g : ℝ := δ_top ^ 3 * ε_top
  have hg : 0 < g := by positivity
  let α : ℝ := g / 48
  have hα : 0 < α := by positivity
  let K : ℕ := ⌊2 / g⌋₊ + 1
  let base : ℕ × ℕ × ℕ :=
    (pairApproximationPartsBound 1 α F t₀, 2,
      max 6 (max t₀ (pairApproximationBound 1 α F t₀)))
  let finalB := (simRegStep α F r)^[K] base
  refine ⟨max t₀ finalB.1, finalB.2.1, finalB.2.2, fun V _ _ H hV => ?_⟩
  have hstep_le : ∀ j ≤ K,
      ((simRegStep α F r)^[j] base).1 ≤ finalB.1 ∧
      ((simRegStep α F r)^[j] base).2.1 ≤ finalB.2.1 ∧
      ((simRegStep α F r)^[j] base).2.2 ≤ finalB.2.2 := by
    have hiter : ∀ (x : ℕ × ℕ × ℕ) (d : ℕ),
        x.1 ≤ ((simRegStep α F r)^[d] x).1 ∧
        x.2.1 ≤ ((simRegStep α F r)^[d] x).2.1 ∧
        x.2.2 ≤ ((simRegStep α F r)^[d] x).2.2 := by
      intro x d
      induction d with
      | zero => exact ⟨le_rfl, le_rfl, le_rfl⟩
      | succ d ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨ih.1.trans (simRegStep_mono_parts ..),
          ih.2.1.trans (simRegStep_mono_colors ..),
          ih.2.2.trans (simRegStep_mono_nMin ..)⟩
    intro j hj
    have hd := hiter ((simRegStep α F r)^[j] base) (K - j)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj] at hd
    exact hd
  have hbase_le := hstep_le 0 (Nat.zero_le _)
  have hV6 : 6 ≤ Fintype.card V := ((le_max_left _ _).trans hbase_le.2.2).trans hV
  have hVt0 : t₀ ≤ Fintype.card V :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hbase_le.2.2).trans hV
  have hV_init : pairApproximationBound 1 α F t₀ ≤ Fintype.card V :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hbase_le.2.2).trans hV
  -- Construct the initial lower-regular complex `C₀`.
  obtain ⟨P₀, hP₀_eq, hP₀_card⟩ :=
    Finpartition.exists_equipartition_card_eq (s := (univ : Finset V)) (n := t₀)
      (by omega) (by simpa using hVt0)
  have hV_init' : pairApproximationBound (Fintype.card (Fin 1)) α F #P₀.parts ≤
      Fintype.card V := by
    simpa [hP₀_card] using hV_init
  obtain ⟨P₁, T₁, hP₁_le, hP₁_eq, hP₁_card, -, hT₁_reg, -⟩ :=
    (constPairColorSystem V).exists_refining_equipartition_lowerSkeletonRegular
      P₀ hP₀_eq hα hF hV_init'
  let e₁ : Option (Fin 1) ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide)
  let C₀ : TriadicComplex3 V := ⟨2, (⟨P₁, T₁⟩ : PairSkeleton3 (Option (Fin 1)) V).relabel e₁, univ⟩
  have hC₀_vp : C₀.skeleton.vertexPart = P₁ := PairSkeleton3.relabel_vertexPart e₁
  have hC₀_parts_ge : t₀ ≤ #C₀.skeleton.vertexPart.parts := by
    rw [hC₀_vp]
    have := Finpartition.card_mono hP₁_le
    simpa [hP₀_card] using this
  have hC₀_parts_le : #C₀.skeleton.vertexPart.parts ≤ base.1 := by
    rw [hC₀_vp]
    simpa [base, hP₀_card] using hP₁_card
  have hC₀_reg : C₀.skeleton.LowerSkeletonRegular F := hT₁_reg.relabel e₁
  -- Energy-increment loop: after `j` steps, either we already found a good `C`, or we have `C_j`
  -- with energy at least `j * (g / 2)`.
  let Good (C : TriadicComplex3 V) : Prop :=
    C.skeleton.vertexPart.IsEquipartition ∧
    t₀ ≤ #C.skeleton.vertexPart.parts ∧
    #C.skeleton.vertexPart.parts ≤ max t₀ finalB.1 ∧
    C.pairColorCount ≤ finalB.2.1 ∧
    C.polyads = univ ∧
    C.skeleton.LowerSkeletonRegular F ∧
    H.TopRegularOverMostPolyads C δ_top ε_top (r C.complexity)
  have hloop : ∀ j ≤ K,
      (∃ C, Good C) ∨
      ∃ C : TriadicComplex3 V,
        C.skeleton.vertexPart.IsEquipartition ∧
        t₀ ≤ #C.skeleton.vertexPart.parts ∧
        #C.skeleton.vertexPart.parts ≤ ((simRegStep α F r)^[j] base).1 ∧
        C.pairColorCount ≤ ((simRegStep α F r)^[j] base).2.1 ∧
        C.polyads = univ ∧
        C.skeleton.LowerSkeletonRegular F ∧
        (j : ℝ) * (g / 2) ≤ H.polyadEnergy C.skeleton := by
    intro j hj
    induction j with
    | zero =>
      refine Or.inr ⟨C₀, hC₀_vp ▸ hP₁_eq, hC₀_parts_ge, hC₀_parts_le, le_rfl, rfl, hC₀_reg, ?_⟩
      simpa using H.polyadEnergy_nonneg C₀.skeleton
    | succ j ih =>
      obtain hfound | ⟨Cj, hCj_eq, hCj_ge, hCj_parts, hCj_col, hCj_pol, hCj_reg, hCj_en⟩ :=
        ih (Nat.le_of_succ_le hj)
      · exact Or.inl hfound
      by_cases htop : H.TopRegularOverMostPolyads Cj δ_top ε_top (r Cj.complexity)
      · have hb := hstep_le j (Nat.le_of_succ_le hj)
        exact Or.inl ⟨Cj, hCj_eq, hCj_ge, hCj_parts.trans (hb.1.trans (le_max_right _ _)),
          hCj_col.trans hb.2.1, hCj_pol, hCj_reg, htop⟩
      · -- Not top-regular: refine pair colors to gain `g = δ_top^3 * ε_top` energy.
        set bj := (simRegStep α F r)^[j] base
        have hbj_le := hstep_le (j + 1) hj
        obtain ⟨m', Sk', π', hm'_le, hSk'_vp, -, -, hEn_inc⟩ :=
          H.exists_refinement_polyadEnergy_add_le Cj.skeleton (η := δ_top) (r Cj.complexity)
        have hmass_gt : ε_top < H.exceptionalPolyadMass Cj δ_top (r Cj.complexity) := by
          rw [Colored3Graph.topRegularOverMostPolyads_iff] at htop
          exact not_le.mp htop
        rw [Colored3Graph.exceptionalPolyadMass_eq_sum_div
          (Cj.isPolyadDecomposition_of_polyads_eq_univ hCj_pol)] at hmass_gt
        have hEn_step1 : H.polyadEnergy Cj.skeleton + g ≤ H.polyadEnergy Sk' := by
          have : g ≤ δ_top ^ 3 * ((∑ P : Polyad3 Cj.skeleton with
              ¬H.IsTopRegularOverPolyad P δ_top (r Cj.complexity), (#P.support : ℝ)) /
              (Fintype.card V).descFactorial 3) := by
            dsimp only [g]
            exact mul_le_mul_of_nonneg_left hmass_gt.le (by positivity)
          linarith
        -- Bound `m'` using `bj`.
        have hcomp_le : Cj.complexity ≤ bj.1 + bj.2.1 + bj.1 ^ 3 * bj.2.1 ^ 3 := by
          refine Cj.complexity_le.trans ?_
          have h1 : #Cj.skeleton.vertexPart.parts ≤ bj.1 := hCj_parts
          have h2 : Cj.pairColorCount ≤ bj.2.1 := hCj_col
          gcongr
        have hr_le : r Cj.complexity ≤
            (range (bj.1 + bj.2.1 + bj.1 ^ 3 * bj.2.1 ^ 3 + 1)).sup r :=
          le_sup (f := r) (mem_range.mpr (Nat.lt_succ_of_le hcomp_le))
        have hm'_bound : m' ≤ bj.2.1 * 2 ^ (6 * ((range (bj.1 + bj.2.1 +
            bj.1 ^ 3 * bj.2.1 ^ 3 + 1)).sup r) * (bj.1 ^ 3 * bj.2.1 ^ 3)) := by
          refine hm'_le.trans ?_
          rw [Fintype.card_fin]
          exact Nat.mul_le_mul hCj_col (Nat.pow_le_pow_right Nat.two_pos
            (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hr_le)
              (Nat.mul_le_mul (Nat.pow_le_pow_left hCj_parts 3)
                (Nat.pow_le_pow_left hCj_col 3))))
        -- Apply lower-skeleton regular approximation to `Sk'.pairColors` and
        -- `Cj.skeleton.vertexPart`.
        have hV_req : pairApproximationBound (Fintype.card (Fin m')) α F
            #Cj.skeleton.vertexPart.parts ≤ Fintype.card V := by
          rw [Fintype.card_fin]
          have h1 : pairApproximationBound m' α F #Cj.skeleton.vertexPart.parts ≤
              (simRegStep α F r bj).2.2 := by
            refine le_trans ?_ (le_max_right _ _)
            refine le_trans (le_sup (f := fun m'' => pairApproximationBound m'' α F
              #Cj.skeleton.vertexPart.parts) (mem_range.mpr (Nat.lt_succ_of_le hm'_bound))) ?_
            exact le_sup (f := fun t' => (range _).sup fun m'' =>
              pairApproximationBound m'' α F t') (mem_range.mpr (Nat.lt_succ_of_le hCj_parts))
          have h2 : (simRegStep α F r bj).2.2 = ((simRegStep α F r)^[j + 1] base).2.2 := by
            rw [Function.iterate_succ_apply']
          exact h1.trans (h2 ▸ hbj_le.2.2.trans hV)
        obtain ⟨Pnext, Tnext, hPnext_le, hPnext_eq, hPnext_card, -, hTnext_reg, hTnext_edit⟩ :=
          Sk'.pairColors.exists_refining_equipartition_lowerSkeletonRegular
            Cj.skeleton.vertexPart hCj_eq hα hF hV_req
        -- Energy loss from vertex refinement (`≥ 0`) and pair recoloring (`≤ 24 α = g / 2`).
        have hEn_vp : H.polyadEnergy Sk' ≤
            H.polyadEnergy (⟨Pnext, Sk'.pairColors⟩ : PairSkeleton3 (Fin m') V) := by
          refine H.polyadEnergy_mono_of_refines (S := Sk')
            (T := (⟨Pnext, Sk'.pairColors⟩ : PairSkeleton3 (Fin m') V)) fun x y hxy => ?_
          exact Polyad3.ofTriple_eq_ofTriple_of_le (S := Sk')
            (T := (⟨Pnext, Sk'.pairColors⟩ : PairSkeleton3 (Fin m') V))
            (hSk'_vp.symm ▸ hPnext_le) id (fun _ => rfl) hxy
        have hEn_rec : H.polyadEnergy (⟨Pnext, Sk'.pairColors⟩ : PairSkeleton3 (Fin m') V) -
            H.polyadEnergy (⟨Pnext, Tnext⟩ : PairSkeleton3 (Option (Fin m')) V) ≤
            12 * (Fintype.card Bool : ℝ) * α :=
          polyadEnergy_sub_le_of_pair_recolor H Pnext Sk'.pairColors Tnext Option.some
            (Option.some_injective _) hV6
            (by convert hTnext_edit using 2; congr 1; ext p; simp)
        have hcardBool : (Fintype.card Bool : ℝ) = 2 := by norm_num
        rw [hcardBool] at hEn_rec
        let eNext : Option (Fin m') ≃ Fin (m' + 1) :=
          Fintype.equivFinOfCardEq (by simp)
        let Cnext : TriadicComplex3 V :=
          ⟨m' + 1, (⟨Pnext, Tnext⟩ : PairSkeleton3 (Option (Fin m')) V).relabel eNext, univ⟩
        have hCnext_vp : Cnext.skeleton.vertexPart = Pnext :=
          PairSkeleton3.relabel_vertexPart eNext
        have hEn_relabel : H.polyadEnergy Cnext.skeleton =
            H.polyadEnergy (⟨Pnext, Tnext⟩ : PairSkeleton3 (Option (Fin m')) V) := by
          have h1 : H.polyadEnergy (⟨Pnext, Tnext⟩ : PairSkeleton3 (Option (Fin m')) V) ≤
              H.polyadEnergy Cnext.skeleton :=
            H.polyadEnergy_mono_of_refines fun x y hxy =>
              (Polyad3.ofTriple_relabel_eq_ofTriple_relabel_iff eNext).mp hxy
          have h2 : H.polyadEnergy Cnext.skeleton ≤
              H.polyadEnergy (⟨Pnext, Tnext⟩ : PairSkeleton3 (Option (Fin m')) V) :=
            H.polyadEnergy_mono_of_refines fun x y hxy =>
              (Polyad3.ofTriple_relabel_eq_ofTriple_relabel_iff eNext).mpr hxy
          linarith
        have hCnext_parts_le : #Cnext.skeleton.vertexPart.parts ≤
            ((simRegStep α F r)^[j + 1] base).1 := by
          rw [hCnext_vp, Function.iterate_succ_apply']
          refine hPnext_card.trans (le_trans ?_ (le_max_right _ _))
          rw [Fintype.card_fin]
          refine le_trans (le_sup (f := fun m'' => pairApproximationPartsBound m'' α F
            #Cj.skeleton.vertexPart.parts) (mem_range.mpr (Nat.lt_succ_of_le hm'_bound))) ?_
          exact le_sup (f := fun t' => (range _).sup fun m'' =>
            pairApproximationPartsBound m'' α F t') (mem_range.mpr (Nat.lt_succ_of_le hCj_parts))
        have hCnext_col_le : Cnext.pairColorCount ≤ ((simRegStep α F r)^[j + 1] base).2.1 := by
          rw [Function.iterate_succ_apply']
          exact (Nat.add_le_add_right hm'_bound 1).trans (le_max_right _ _)
        refine Or.inr ⟨Cnext, hCnext_vp ▸ hPnext_eq,
          hCj_ge.trans (hCnext_vp ▸ Finpartition.card_mono hPnext_le),
          hCnext_parts_le, hCnext_col_le, rfl, hTnext_reg.relabel eNext, ?_⟩
        rw [hEn_relabel]
        push_cast
        dsimp only [α] at hEn_rec
        linarith
  obtain ⟨C, hC⟩ | ⟨CK, -, -, -, -, -, -, hEn⟩ := hloop K le_rfl
  · exact ⟨C, hC⟩
  · exfalso
    have hK_gt : (1 : ℝ) < (K : ℝ) * (g / 2) := by
      dsimp only [K]
      rw [Nat.cast_add, Nat.cast_one]
      have h1 : 2 / g < (⌊2 / g⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 / g)
      have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < g / 2)
      have h3 : (2 / g) * (g / 2) = 1 := by field_simp
      linarith
    linarith [H.polyadEnergy_le_one CK.skeleton]

/-! ### 2. Rank-`r` Subpolyad Discrepancy via Bonferroni Averaging -/

private theorem card_prod_filter_lt {ι : Type*} [LinearOrder ι] (A : Finset ι) :
    #((A ×ˢ A).filter fun p => p.1 < p.2) = #A * (#A - 1) / 2 := by
  classical
  have hlt_eq_gt : #((A ×ˢ A).filter fun p => p.1 < p.2) =
      #((A ×ˢ A).filter fun p => p.2 < p.1) := by
    refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hdisj : Disjoint ((A ×ˢ A).filter fun p => p.1 < p.2)
      ((A ×ˢ A).filter fun p => p.2 < p.1) := by
    rw [disjoint_left]; intro p h1 h2
    simp only [mem_filter] at h1 h2; exact (lt_asymm h1.2 h2.2).elim
  have hunion : ((A ×ˢ A).filter fun p => p.1 < p.2) ∪
      ((A ×ˢ A).filter fun p => p.2 < p.1) = A.offDiag := by
    ext p; simp only [mem_union, mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hlt⟩)
      · exact ⟨h1, h2, ne_of_lt hlt⟩
      · exact ⟨h1, h2, ne_of_gt hlt⟩
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨h1, h2⟩, h⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
  have htot : #((A ×ˢ A).filter fun p => p.1 < p.2) * 2 = #A * #A - #A := by
    have := card_union_of_disjoint hdisj
    rw [hunion, A.offDiag_card, ← hlt_eq_gt] at this
    omega
  have hfact : #A * #A - #A = #A * (#A - 1) := by
    cases hA : #A with
    | zero => simp
    | succ m => simp [Nat.mul_succ, Nat.succ_mul]
  omega

private theorem bonferroni_union_sum_ge {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Fin k → Finset α) (f : α → ℝ) (hf_le : ∀ x, |f x| ≤ 1) :
    (∑ a : Fin k, ∑ x ∈ S a, f x) -
      ∑ a : Fin k, ∑ b : Fin k, (if a < b then (#(S a ∩ S b) : ℝ) else 0) ≤
      ∑ x ∈ univ.biUnion S, f x := by
  classical
  have hpt : ∀ x ∈ univ.biUnion S,
      (∑ a : Fin k, if x ∈ S a then f x else 0) -
        ∑ a : Fin k, ∑ b : Fin k, (if a < b ∧ x ∈ S a ∧ x ∈ S b then (1 : ℝ) else 0) ≤
        f x := by
    intro x hx
    let A : Finset (Fin k) := univ.filter fun a => x ∈ S a
    have hA_pos : 1 ≤ #A := by
      obtain ⟨a, -, ha⟩ := mem_biUnion.mp hx
      exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    have h1 : (∑ a : Fin k, if x ∈ S a then f x else 0) = (#A : ℝ) * f x := by
      rw [← sum_filter]; simp [A]
    have h2 : ∑ a : Fin k, ∑ b : Fin k, (if a < b ∧ x ∈ S a ∧ x ∈ S b then (1 : ℝ) else 0) =
        ((#A * (#A - 1) / 2 : ℕ) : ℝ) := by
      have hfilt : (∑ a : Fin k, ∑ b : Fin k,
            if a < b ∧ x ∈ S a ∧ x ∈ S b then (1 : ℝ) else 0) =
          (#((A ×ˢ A).filter fun p => p.1 < p.2) : ℝ) := by
        rw [← sum_product', natCast_card_filter]
        have hprod : A ×ˢ A = (univ ×ˢ univ : Finset (Fin k × Fin k)).filter
            fun p => x ∈ S p.1 ∧ x ∈ S p.2 := by
          ext p; simp [A]
        rw [hprod, sum_filter]
        refine sum_congr rfl fun p _ => ?_
        by_cases h1 : p.1 < p.2 <;> by_cases h2 : x ∈ S p.1 <;> by_cases h3 : x ∈ S p.2 <;>
          simp [h1, h2, h3]
      rw [hfilt, card_prod_filter_lt A]
    rw [h1, h2]
    have hbinom : (#A - 1 : ℝ) ≤ ((#A * (#A - 1) / 2 : ℕ) : ℝ) := by
      have hnat : #A - 1 ≤ #A * (#A - 1) / 2 := by
        cases hA : #A with
        | zero => omega
        | succ m =>
          cases m with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.le_div_iff_mul_le (by decide)]
            nlinarith
      have : ((#A - 1 : ℕ) : ℝ) ≤ ((#A * (#A - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hA_pos, Nat.cast_one] at this
      exact this
    have hfx : f x ≤ 1 := (le_abs_self _).trans (hf_le x)
    have hA_ge1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA_pos
    nlinarith
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib] at hsum
  have hLHS1 : (∑ x ∈ univ.biUnion S, ∑ a : Fin k, if x ∈ S a then f x else 0) =
      ∑ a : Fin k, ∑ x ∈ S a, f x := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨a, h⟩, h⟩⟩
  have hLHS2 : (∑ x ∈ univ.biUnion S, ∑ a : Fin k, ∑ b : Fin k,
        if a < b ∧ x ∈ S a ∧ x ∈ S b then (1 : ℝ) else 0) =
      ∑ a : Fin k, ∑ b : Fin k, if a < b then (#(S a ∩ S b) : ℝ) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, true_and, ↓reduceIte]
      rw [← sum_filter, sum_const, nsmul_one]
      congr 2
      ext x
      simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_inter]
      exact ⟨fun h => h.2, fun h => ⟨⟨a, h.1⟩, h⟩⟩
    · simp [hab]
  rw [hLHS1, hLHS2] at hsum
  exact hsum

/-- Average over all `k`-tuples `u : Fin k → A` of the sum of `g (u a)`. -/
private theorem sum_pi_sum_apply {α : Type*} (A : Finset α) (k : ℕ) (g : α → ℝ) :
    ∑ u ∈ Fintype.piFinset (fun _ : Fin k => A), ∑ a : Fin k, g (u a) =
      (k : ℝ) * (#A : ℝ) ^ (k - 1) * ∑ v ∈ A, g v := by
  classical
  cases k with
  | zero => simp
  | succ k =>
    rw [sum_comm]
    have hterm : ∀ a : Fin (k + 1),
        ∑ u ∈ Fintype.piFinset (fun _ : Fin (k + 1) => A), g (u a) =
          (#A : ℝ) ^ k * ∑ v ∈ A, g v := by
      intro a
      have hfib (v : α) (hv : v ∈ A) :
          #{u ∈ Fintype.piFinset (fun _ : Fin (k + 1) => A) | u a = v} = (#A) ^ k := by
        have h1 := Fintype.card_filter_piFinset_forall_eq_of_forall_mem
          (fun _ : Fin (k + 1) => A) {a} (a := fun _ _ => v) (by simp [hv])
        calc #{u ∈ Fintype.piFinset (fun _ : Fin (k + 1) => A) | u a = v}
            = ∏ _m ∈ univ \ ({a} : Finset (Fin (k + 1))), #A := by
              rw [← h1]; congr 1; ext u; simp
          _ = (#A) ^ k := by
              rw [prod_const, card_sdiff_of_subset (subset_univ _), card_univ,
                Fintype.card_fin, card_singleton]
              simp
      rw [← sum_fiberwise_of_maps_to (g := fun u : Fin (k + 1) → α => u a) (t := A)
        (fun u hu => Fintype.mem_piFinset.mp hu a)]
      calc ∑ v ∈ A, ∑ u ∈ Fintype.piFinset (fun _ : Fin (k + 1) => A) with u a = v, g (u a)
          = ∑ v ∈ A, (#A : ℝ) ^ k * g v := by
            refine sum_congr rfl fun v hv => ?_
            have hcongr :
                (∑ u ∈ Fintype.piFinset (fun _ : Fin (k + 1) => A) with u a = v, g (u a)) =
                ∑ _u ∈ (Fintype.piFinset (fun _ : Fin (k + 1) => A)).filter (fun u => u a = v),
                  g v :=
              sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]
            rw [hcongr, sum_const, hfib v hv, nsmul_eq_mul, Nat.cast_pow]
        _ = (#A : ℝ) ^ k * ∑ v ∈ A, g v := by rw [← mul_sum]
    rw [sum_congr rfl fun a _ => hterm a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
    ring

/-- Average over `u : Fin k → A` of pairwise sums `∑_{a < b} h (u a) (u b)`. -/
private theorem sum_pi_sum_pairs {α : Type*} (A : Finset α) (k : ℕ) (h : α → α → ℝ) :
    ∑ u ∈ Fintype.piFinset (fun _ : Fin k => A),
        ∑ a : Fin k, ∑ b : Fin k, (if a < b then h (u a) (u b) else 0) =
      ((k * (k - 1) / 2 : ℕ) : ℝ) * (#A : ℝ) ^ (k - 2) * ∑ v ∈ A, ∑ w ∈ A, h v w := by
  classical
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero =>
      simp
    | succ k =>
      have hk2 : 2 ≤ k + 2 := by omega
      rw [sum_comm]
      have hinner : ∀ a : Fin (k + 2),
          (∑ u ∈ Fintype.piFinset (fun _ : Fin (k + 2) => A),
              ∑ b : Fin (k + 2), if a < b then h (u a) (u b) else 0) =
            ∑ b : Fin (k + 2), if a < b then (#A : ℝ) ^ k * ∑ v ∈ A, ∑ w ∈ A, h v w else 0 := by
        intro a
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte]
          have h1 := Fintype.sum_piFinset_apply_apply (ne_of_lt hab) (fun _ : Fin (k + 2) => A) h
          have hcard : (∏ _i ∈ univ \ ({a, b} : Finset (Fin (k + 2))), #A) = (#A) ^ k := by
            rw [prod_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
              card_pair (ne_of_lt hab)]
            simp
          rw [h1, hcard, nsmul_eq_mul, Nat.cast_pow]
        · simp [hab]
      rw [sum_congr rfl fun a _ => hinner a]
      have hcount : ∑ a : Fin (k + 2), ∑ b : Fin (k + 2), (if a < b then (1 : ℝ) else 0) =
          (((k + 2) * (k + 2 - 1) / 2 : ℕ) : ℝ) := by
        have h1 : (∑ a : Fin (k + 2), ∑ b : Fin (k + 2), if a < b then (1 : ℝ) else 0) =
            (#(((univ : Finset (Fin (k + 2))) ×ˢ univ).filter fun p => p.1 < p.2) : ℝ) := by
          rw [← sum_product', natCast_card_filter]
        rw [h1, card_prod_filter_lt (univ : Finset (Fin (k + 2))), card_univ, Fintype.card_fin]
      calc ∑ a : Fin (k + 2), ∑ b : Fin (k + 2),
              (if a < b then (#A : ℝ) ^ k * ∑ v ∈ A, ∑ w ∈ A, h v w else 0)
          = (∑ a : Fin (k + 2), ∑ b : Fin (k + 2), if a < b then (1 : ℝ) else 0) *
              ((#A : ℝ) ^ k * ∑ v ∈ A, ∑ w ∈ A, h v w) := by
            rw [sum_mul]; refine sum_congr rfl fun a _ => ?_
            rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
            split_ifs <;> ring
        _ = (((k + 2) * (k + 2 - 1) / 2 : ℕ) : ℝ) * (#A : ℝ) ^ (k + 2 - 2) *
              ∑ v ∈ A, ∑ w ∈ A, h v w := by
            rw [hcount]; simp only [Nat.add_sub_cancel]; ring

/-- **Discrepancy bound for a family of subpolyads via rank-`r` top regularity**:
if `H` is `(δ_top, r)`-top-regular over `P`, `{Q v | v ∈ A}` is a family of subpolyads of `P`,
the pairwise overlaps satisfy `∑_{v, w ∈ A} |Q v ∩ Q w| ≤ 5 * p^2 * |P| * |A|^2`,
`δ_top ≤ δ^4 / 64`, and `⌈δ^2 / (5 * p)⌉₊ + 2 ≤ r`, then
`|∑_{v ∈ A} ∑_{x ∈ Q v} (1_{H x = c} - d_c(P))| ≤ 2 * δ * p * |P| * |A| + δ * ∑_v |Q v|`. -/
theorem abs_sum_subpolyad_discrepancy_le {κ κ₂ V α : Type*}
    [DecidableEq κ] [Fintype V] [DecidableEq V]
    {S : PairSkeleton3 κ₂ V} {P : Polyad3 S} {H : Colored3Graph κ V}
    {δ δ_top p : ℝ} {r : ℕ}
    (hreg : H.IsTopRegularOverPolyad P δ_top r) (c : κ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hp : 0 < p)
    (hδ_top : δ_top ≤ δ ^ 4 / 64)
    (A : Finset α) (Q : α → Subpolyad3 P)
    (hov : (∑ v ∈ A, ∑ w ∈ A, (#((Q v).support ∩ (Q w).support) : ℝ)) ≤
      5 * p ^ 2 * (#P.support : ℝ) * (#A : ℝ) ^ 2)
    (hr : ⌈δ ^ 2 / (5 * p)⌉₊ + 2 ≤ r) :
    |∑ v ∈ A, ∑ x ∈ (Q v).support,
        ((if H.color (Set.powersetCard.ofFinEmb 3 V ⟨x.1, x.2⟩) = c then (1 : ℝ) else 0) -
          (H.relativeDensity c P : ℝ))| ≤
      2 * δ * p * (#P.support : ℝ) * (#A : ℝ) + δ * ∑ v ∈ A, (#(Q v).support : ℝ) := by
  classical
  let f : {x : Fin 3 → V // Injective x} → ℝ := fun x =>
    (if H.color (Set.powersetCard.ofFinEmb 3 V ⟨x.1, x.2⟩) = c then (1 : ℝ) else 0) -
      (H.relativeDensity c P : ℝ)
  have hf_le : ∀ x, |f x| ≤ 1 := by
    intro x
    have h0 : (0 : ℝ) ≤ H.relativeDensity c P := by exact_mod_cast H.relativeDensity_nonneg c P
    have h1 : (H.relativeDensity c P : ℝ) ≤ 1 := by exact_mod_cast H.relativeDensity_le_one c P
    dsimp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hone_side : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      (∑ v ∈ A, ∑ x ∈ (Q v).support, sgn * f x) ≤
        2 * δ * p * (#P.support : ℝ) * (#A : ℝ) + δ * ∑ v ∈ A, (#(Q v).support : ℝ) := by
    intro sgn hsgn
    by_cases hAe : A = ∅
    · simp [hAe]
    have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr (nonempty_iff_ne_empty.mpr hAe).card_pos
    by_cases hPe : P.support = ∅
    · have hQe : ∀ v, (Q v).support = ∅ := fun v => subset_empty.mp (hPe ▸ (Q v).support_subset)
      simp [hQe, hPe]
    have hPpos : (0 : ℝ) < #P.support := Nat.cast_pos.mpr (nonempty_iff_ne_empty.mpr hPe).card_pos
    let Aplus := A.filter fun v => δ * (#(Q v).support : ℝ) < ∑ x ∈ (Q v).support, sgn * f x
    have hrest : ∑ v ∈ A \ Aplus, ∑ x ∈ (Q v).support, sgn * f x ≤
        δ * ∑ v ∈ A, (#(Q v).support : ℝ) := by
      calc ∑ v ∈ A \ Aplus, ∑ x ∈ (Q v).support, sgn * f x
          ≤ ∑ v ∈ A \ Aplus, δ * (#(Q v).support : ℝ) := by
            refine sum_le_sum fun v hv => ?_
            simp only [Aplus, mem_sdiff, mem_filter] at hv
            exact not_lt.mp (fun hlt => hv.2 ⟨hv.1, hlt⟩)
        _ ≤ ∑ v ∈ A, δ * (#(Q v).support : ℝ) :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
        _ = δ * ∑ v ∈ A, (#(Q v).support : ℝ) := by rw [← mul_sum]
    have hplus_le : ∑ v ∈ Aplus, ∑ x ∈ (Q v).support, sgn * f x ≤
        ∑ v ∈ Aplus, (#(Q v).support : ℝ) := by
      refine sum_le_sum fun v _ => ?_
      calc ∑ x ∈ (Q v).support, sgn * f x
          ≤ ∑ _x ∈ (Q v).support, (1 : ℝ) := by
            refine sum_le_sum fun x _ => ?_
            have := hf_le x
            rcases hsgn with rfl | rfl <;> rw [abs_le] at this <;> linarith
        _ = (#(Q v).support : ℝ) := by simp
    suffices hAplus_sum : ∑ v ∈ Aplus, (#(Q v).support : ℝ) ≤
        2 * δ * p * (#P.support : ℝ) * (#A : ℝ) by
      have hsplit : ∑ v ∈ A, ∑ x ∈ (Q v).support, sgn * f x =
          (∑ v ∈ A \ Aplus, ∑ x ∈ (Q v).support, sgn * f x) +
          (∑ v ∈ Aplus, ∑ x ∈ (Q v).support, sgn * f x) := by
        rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (filter_subset _ _)]
      linarith
    by_contra hgt
    push Not at hgt
    let Q' : α → Subpolyad3 P := fun v =>
      if v ∈ Aplus then Q v else ⟨∅, ∅, ∅, empty_subset _, empty_subset _, empty_subset _⟩
    have hQ'_supp : ∀ v, (Q' v).support = if v ∈ Aplus then (Q v).support else ∅ := by
      intro v
      dsimp only [Q']
      split_ifs with hv
      · rfl
      · ext x; simp
    have hQ'_card : ∀ v, (#(Q' v).support : ℝ) = if v ∈ Aplus then (#(Q v).support : ℝ) else 0 := by
      intro v; rw [hQ'_supp]; split_ifs <;> simp
    have hQ'_sub : ∀ v, (Q' v).support ⊆ (Q v).support := by
      intro v; rw [hQ'_supp]; split_ifs <;> simp
    have hQ'_disc : ∀ v, δ * (#(Q' v).support : ℝ) ≤ ∑ x ∈ (Q' v).support, sgn * f x := by
      intro v
      rw [hQ'_supp]
      split_ifs with hv
      · exact (mem_filter.mp hv).2.le
      · simp
    have hsumQ'_eq : ∑ v ∈ A, (#(Q' v).support : ℝ) = ∑ v ∈ Aplus, (#(Q v).support : ℝ) := by
      simp only [hQ'_card, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext v; simp [Aplus]
    have hunion_ub : ∀ (k : ℕ), k ≤ r → ∀ u : Fin k → α,
        (∑ x ∈ Subpolyad3.unionSupport (fun a => Q' (u a)), sgn * f x) ≤
          δ_top * (#P.support : ℝ) := by
      intro k hk u
      have hreg_u := hreg.abs_relDensityOn_unionSupport_sub_mul_card_le_of_card_le c
        (ι := Fin k) (by simpa using hk) (fun a => Q' (u a))
      have hsum_eq : (∑ x ∈ Subpolyad3.unionSupport (fun a => Q' (u a)), f x) =
          ((H.relDensityOn c (Subpolyad3.unionSupport (fun a => Q' (u a))) : ℝ) -
            (H.relativeDensity c P : ℝ)) * #(Subpolyad3.unionSupport (fun a => Q' (u a))) := by
        have hc : (H.relDensityOn c (Subpolyad3.unionSupport (fun a => Q' (u a))) : ℝ) *
            #(Subpolyad3.unionSupport (fun a => Q' (u a))) =
            (#{x ∈ Subpolyad3.unionSupport (fun a => Q' (u a)) |
              H.color (Set.powersetCard.ofFinEmb 3 V ⟨x.1, x.2⟩) = c} : ℝ) := by
          exact_mod_cast H.relDensityOn_mul_card c _
        dsimp only [f]
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_boole, ← hc]
        ring
      rw [← mul_sum, hsum_eq]
      have habs : |((H.relDensityOn c (Subpolyad3.unionSupport (fun a => Q' (u a))) : ℝ) -
            (H.relativeDensity c P : ℝ)) * #(Subpolyad3.unionSupport (fun a => Q' (u a)))| ≤
          δ_top * (#P.support : ℝ) := by
        rw [abs_mul, Nat.abs_cast]
        exact hreg_u
      rcases hsgn with rfl | rfl <;> rw [abs_le] at habs <;> linarith
    by_cases hsmall : δ ^ 2 ≤ 5 * p
    · have h1r : 1 ≤ r := by omega
      have hsum_ub : ∑ v ∈ A, ∑ x ∈ (Q' v).support, sgn * f x ≤
          (#A : ℝ) * (δ_top * (#P.support : ℝ)) := by
        calc ∑ v ∈ A, ∑ x ∈ (Q' v).support, sgn * f x
            ≤ ∑ _v ∈ A, δ_top * (#P.support : ℝ) := by
              refine sum_le_sum fun v _ => ?_
              have hu := hunion_ub 1 h1r (fun _ => v)
              have hsupp : Subpolyad3.unionSupport (fun _ : Fin 1 => Q' v) = (Q' v).support := by
                ext x; simp
              rwa [hsupp] at hu
          _ = (#A : ℝ) * (δ_top * (#P.support : ℝ)) := by simp
      have hsum_lb : 2 * δ ^ 2 * p * (#P.support : ℝ) * (#A : ℝ) <
          ∑ v ∈ A, ∑ x ∈ (Q' v).support, sgn * f x := by
        calc 2 * δ ^ 2 * p * (#P.support : ℝ) * (#A : ℝ)
            = δ * (2 * δ * p * (#P.support : ℝ) * (#A : ℝ)) := by ring
          _ < δ * ∑ v ∈ Aplus, (#(Q v).support : ℝ) := mul_lt_mul_of_pos_left hgt hδ
          _ = ∑ v ∈ A, δ * (#(Q' v).support : ℝ) := by rw [← hsumQ'_eq, mul_sum]
          _ ≤ ∑ v ∈ A, ∑ x ∈ (Q' v).support, sgn * f x := sum_le_sum fun v _ => hQ'_disc v
      have hcontra : δ_top * (#P.support : ℝ) * (#A : ℝ) <
          2 * δ ^ 2 * p * (#P.support : ℝ) * (#A : ℝ) := by
        have hstep : δ_top < 2 * δ ^ 2 * p := by
          have : δ ^ 4 / 64 < 2 * δ ^ 2 * p := by nlinarith [sq_pos_of_pos hδ]
          linarith
        have hPA : 0 < (#P.support : ℝ) * (#A : ℝ) := mul_pos hPpos hApos
        nlinarith
      linarith
    · push Not at hsmall
      let k : ℕ := ⌊δ ^ 2 / (5 * p)⌋₊ + 1
      have hratio_gt : 1 < δ ^ 2 / (5 * p) := by rw [one_lt_div (by positivity)]; exact hsmall
      have hk_ge2 : 2 ≤ k := by
        dsimp only [k]
        have : 1 ≤ ⌊δ ^ 2 / (5 * p)⌋₊ := Nat.le_floor (by exact_mod_cast hratio_gt.le)
        omega
      have hk_le_r : k ≤ r := by
        have h1 : ⌊δ ^ 2 / (5 * p)⌋₊ ≤ ⌈δ ^ 2 / (5 * p)⌉₊ := Nat.floor_le_ceil _
        omega
      have hk_lb : δ ^ 2 / (5 * p) < (k : ℝ) := by
        dsimp only [k]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      have hk_ub : (k : ℝ) ≤ 2 * (δ ^ 2 / (5 * p)) := by
        dsimp only [k]; rw [Nat.cast_add, Nat.cast_one]
        have hfl : (⌊δ ^ 2 / (5 * p)⌋₊ : ℝ) ≤ δ ^ 2 / (5 * p) := Nat.floor_le (by positivity)
        linarith
      let Ubox := Fintype.piFinset (fun _ : Fin k => A)
      have hUbox_card : (#Ubox : ℝ) = (#A : ℝ) ^ k := by
        simp [Ubox, Fintype.card_piFinset]
      have havg_ub : (∑ u ∈ Ubox, ∑ x ∈ Subpolyad3.unionSupport (fun a => Q' (u a)), sgn * f x) ≤
          (#A : ℝ) ^ k * (δ_top * (#P.support : ℝ)) := by
        calc _ ≤ ∑ _u ∈ Ubox, δ_top * (#P.support : ℝ) :=
              sum_le_sum fun u _ => hunion_ub k hk_le_r u
          _ = (#A : ℝ) ^ k * (δ_top * (#P.support : ℝ)) := by
              rw [sum_const, nsmul_eq_mul, hUbox_card]
      have havg_lb : (∑ u ∈ Ubox, ∑ a : Fin k, δ * (#(Q' (u a)).support : ℝ)) -
          (∑ u ∈ Ubox, ∑ a : Fin k, ∑ b : Fin k,
            if a < b then (#((Q' (u a)).support ∩ (Q' (u b)).support) : ℝ) else 0) ≤
          ∑ u ∈ Ubox, ∑ x ∈ Subpolyad3.unionSupport (fun a => Q' (u a)), sgn * f x := by
        rw [← sum_sub_distrib]
        refine sum_le_sum fun u _ => ?_
        have hbonf := bonferroni_union_sum_ge (fun a => (Q' (u a)).support)
          (fun x => sgn * f x) (fun x => by
            rcases hsgn with rfl | rfl <;> simp [hf_le x])
        have hsupp_eq : univ.biUnion (fun a : Fin k => (Q' (u a)).support) =
            Subpolyad3.unionSupport (fun a => Q' (u a)) := by
          rw [Subpolyad3.unionSupport_def]
        rw [hsupp_eq] at hbonf
        have hdisc_sum : ∑ a : Fin k, δ * (#(Q' (u a)).support : ℝ) ≤
            ∑ a : Fin k, ∑ x ∈ (Q' (u a)).support, sgn * f x :=
          sum_le_sum fun a _ => hQ'_disc (u a)
        linarith
      have hterm1 : (2 * δ ^ 2 * p * (#P.support : ℝ)) * (k : ℝ) * (#A : ℝ) ^ k <
          ∑ u ∈ Ubox, ∑ a : Fin k, δ * (#(Q' (u a)).support : ℝ) := by
        rw [sum_pi_sum_apply A k (fun v => δ * (#(Q' v).support : ℝ))]
        have hsumQ' : ∑ v ∈ A, δ * (#(Q' v).support : ℝ) =
            δ * ∑ v ∈ Aplus, (#(Q v).support : ℝ) := by
          rw [← mul_sum, hsumQ'_eq]
        rw [hsumQ']
        have hpow : (#A : ℝ) ^ (k - 1) * (#A : ℝ) = (#A : ℝ) ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have hkpos : (0 : ℝ) < k := by positivity
        have hApow : (0 : ℝ) < (#A : ℝ) ^ (k - 1) := pow_pos hApos _
        calc (2 * δ ^ 2 * p * (#P.support : ℝ)) * (k : ℝ) * (#A : ℝ) ^ k
            = (k : ℝ) * (#A : ℝ) ^ (k - 1) * (δ * (2 * δ * p * (#P.support : ℝ) * (#A : ℝ))) := by
              rw [← hpow]; ring
          _ < (k : ℝ) * (#A : ℝ) ^ (k - 1) * (δ * ∑ v ∈ Aplus, (#(Q v).support : ℝ)) := by
              exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hgt hδ) (mul_pos hkpos hApow)
      have hterm2 : (∑ u ∈ Ubox, ∑ a : Fin k, ∑ b : Fin k,
            if a < b then (#((Q' (u a)).support ∩ (Q' (u b)).support) : ℝ) else 0) ≤
          ((k : ℝ) ^ 2 / 2) * (5 * p ^ 2 * (#P.support : ℝ)) * (#A : ℝ) ^ k := by
        rw [sum_pi_sum_pairs A k (fun v w => (#((Q' v).support ∩ (Q' w).support) : ℝ))]
        have hov' : ∑ v ∈ A, ∑ w ∈ A, (#((Q' v).support ∩ (Q' w).support) : ℝ) ≤
            5 * p ^ 2 * (#P.support : ℝ) * (#A : ℝ) ^ 2 := by
          refine le_trans (sum_le_sum fun v _ => sum_le_sum fun w _ => ?_) hov
          exact_mod_cast card_le_card (inter_subset_inter (hQ'_sub v) (hQ'_sub w))
        have hchoose : ((k * (k - 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
          have h1 : 2 * (k * (k - 1) / 2) ≤ k * k :=
            (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
          have h2 : (2 : ℝ) * ((k * (k - 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
            rw [sq]; exact_mod_cast h1
          linarith
        have hpow2 : (#A : ℝ) ^ (k - 2) * (#A : ℝ) ^ 2 = (#A : ℝ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk_ge2]
        have hnn1 : (0 : ℝ) ≤ ((k : ℝ) ^ 2 / 2) * (#A : ℝ) ^ (k - 2) := by positivity
        have hnn2 : (0 : ℝ) ≤ ∑ v ∈ A, ∑ w ∈ A, (#((Q' v).support ∩ (Q' w).support) : ℝ) :=
          sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hleft : ((k * (k - 1) / 2 : ℕ) : ℝ) * (#A : ℝ) ^ (k - 2) ≤
            ((k : ℝ) ^ 2 / 2) * (#A : ℝ) ^ (k - 2) :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
        calc ((k * (k - 1) / 2 : ℕ) : ℝ) * (#A : ℝ) ^ (k - 2) *
              ∑ v ∈ A, ∑ w ∈ A, (#((Q' v).support ∩ (Q' w).support) : ℝ)
            ≤ ((k : ℝ) ^ 2 / 2) * (#A : ℝ) ^ (k - 2) *
                (5 * p ^ 2 * (#P.support : ℝ) * (#A : ℝ) ^ 2) :=
              mul_le_mul hleft hov' hnn2 hnn1
          _ = ((k : ℝ) ^ 2 / 2) * (5 * p ^ 2 * (#P.support : ℝ)) * (#A : ℝ) ^ k := by
              rw [← hpow2]; ring
      set kp : ℝ := (k : ℝ) * p
      have hkp_lb : δ ^ 2 / 5 < kp := by
        dsimp only [kp]
        have := mul_lt_mul_of_pos_right hk_lb hp
        have heq : (δ ^ 2 / (5 * p)) * p = δ ^ 2 / 5 := by field_simp
        linarith
      have hkp_ub : kp ≤ 2 * δ ^ 2 / 5 := by
        dsimp only [kp]
        have := mul_le_mul_of_nonneg_right hk_ub hp.le
        have heq : 2 * (δ ^ 2 / (5 * p)) * p = 2 * δ ^ 2 / 5 := by field_simp
        linarith
      have hquad : δ ^ 4 / 25 < 2 * δ ^ 2 * kp - (5 / 2) * kp ^ 2 := by
        have hfac : δ ^ 2 ≤ 2 * δ ^ 2 - (5 / 2) * kp := by linarith
        have h1 : (δ ^ 2 / 5) * δ ^ 2 < kp * (2 * δ ^ 2 - (5 / 2) * kp) := by
          calc (δ ^ 2 / 5) * δ ^ 2 < kp * δ ^ 2 := mul_lt_mul_of_pos_right hkp_lb (sq_pos_of_pos hδ)
            _ ≤ kp * (2 * δ ^ 2 - (5 / 2) * kp) := mul_le_mul_of_nonneg_left hfac (by positivity)
        have h2 : δ ^ 4 / 25 < (δ ^ 2 / 5) * δ ^ 2 := by
          have : 0 < δ ^ 4 := by positivity
          linarith
        linarith
      have hAk : (0 : ℝ) < (#P.support : ℝ) * (#A : ℝ) ^ k := mul_pos hPpos (pow_pos hApos k)
      have hcomb : (2 * δ ^ 2 * kp - (5 / 2) * kp ^ 2) * ((#P.support : ℝ) * (#A : ℝ) ^ k) <
          δ_top * ((#P.support : ℝ) * (#A : ℝ) ^ k) := by
        have h1 : (2 * δ ^ 2 * kp - (5 / 2) * kp ^ 2) * ((#P.support : ℝ) * (#A : ℝ) ^ k) =
            (2 * δ ^ 2 * p * (#P.support : ℝ)) * (k : ℝ) * (#A : ℝ) ^ k -
            ((k : ℝ) ^ 2 / 2) * (5 * p ^ 2 * (#P.support : ℝ)) * (#A : ℝ) ^ k := by
          dsimp only [kp]; ring
        have h2 : δ_top * ((#P.support : ℝ) * (#A : ℝ) ^ k) =
            (#A : ℝ) ^ k * (δ_top * (#P.support : ℝ)) := by ring
        linarith
      have hfinal : 2 * δ ^ 2 * kp - (5 / 2) * kp ^ 2 < δ_top :=
        lt_of_mul_lt_mul_right hcomb hAk.le
      have : δ ^ 4 / 64 < δ ^ 4 / 25 := by
        have : 0 < δ ^ 4 := by positivity
        linarith
      linarith
  rw [abs_le]
  constructor
  · have h := hone_side (-1) (Or.inr rfl)
    simp only [neg_one_mul, sum_neg_distrib] at h
    linarith
  · have h := hone_side 1 (Or.inl rfl)
    simp only [one_mul] at h
    exact h

end Papers.arxiv_2503_17114
