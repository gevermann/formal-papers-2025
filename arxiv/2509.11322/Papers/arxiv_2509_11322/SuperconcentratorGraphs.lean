module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.DepthTwoSuperconcentrator

import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Combinatorics.Expander.Power
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Size, `O(log log n)`-Depth Superconcentrator Construction

This module constructs linear-size `n`-superconcentrators of depth `O(log log n)` unconditionally
under standard Lean axioms, combining constant-degree bipartite concentrators from
`Cslib.RotationMap.arithmeticExpander` with Valiant recursive stages and the depth-2 core from
`DepthTwoSuperconcentrator.lean`.

## Main results

* `exists_linear_superconcentrator` (`Theorem thm:linearsup`, `planar-circuit.tex:190-192`):
  there exists a universal constant `C_sc : ℕ` such that for every `n : ℕ`, there exists an
  `n`-superconcentrator `G` with `G.edgeCount ≤ C_sc * n` and
  `G.depth ≤ 64 * (Nat.log 2 (Nat.log 2 n + 2) + 2)` (`O(log log n)`).
-/

public section

namespace Papers.arxiv_2509_11322

open Finset Cslib.RotationMap

section LinearSuperconcentrator

/-- Constant-degree bipartite concentrator from `n` to `m = (5 * n + 5) / 6` for all `n ≥ 12`,
built from `arithmeticExpander n` powered `t₀` times: every subset `A ⊆ Fin n` of size `≤ n / 2`
admits an injective matching into `Fin m`. -/
private lemma exists_bipartite_concentrator :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ (n : ℕ), 12 ≤ n →
      let m := (5 * n + 5) / 6
      ∃ nbrs : Fin n → Finset (Fin m),
        (∀ u, (nbrs u).card ≤ D₀) ∧
        ∀ A : Finset (Fin n), 2 * A.card ≤ n →
          ∃ matchFn : A → Fin m, Function.Injective matchFn ∧ ∀ u, matchFn u ∈ nbrs u.val := by
  classical
  -- Use `t₀` with `c ^ (2 * t₀) ≤ 1 / 400` so we don't even need `0 ≤ spectralExpansion`!
  let c : ℝ := 1 - 9 / (400 * (257 : ℝ) ^ 16)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c < 1 := by
    dsimp [c]
    have hpos : (0 : ℝ) < 9 / (400 * (257 : ℝ) ^ 16) := by positivity
    linarith
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
  obtain ⟨t₀, ht₀⟩ := (Metric.tendsto_atTop.mp htend) ((1 : ℝ) / 20) (by norm_num)
  let t := 2 * t₀
  let Lbl := Fin t → AffinePlaneFamilyLabel (ZMod 257) 257
  let D₀ : ℕ := Fintype.card Lbl
  have hD₀_pos : 1 ≤ D₀ := by
    dsimp only [D₀, Lbl]
    rw [Fintype.card_fun, card_affinePlaneFamilyLabel (Fintype.equivFinOfCardEq (ZMod.card 257))]
    have hpos : 0 < (2 * 257 ^ 12) ^ Fintype.card (Fin t) := by positivity
    omega
  refine ⟨D₀, hD₀_pos, fun n hn => ?_⟩
  intro m
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have h2m_gt : n < 2 * m := by dsimp [m]; omega
  have h6m : 5 * n ≤ 6 * m := by dsimp [m]; omega
  let G := (arithmeticExpander n).pow t
  let proj : Fin n → Fin m := fun x => ⟨x.val % m, Nat.mod_lt _ (by omega)⟩
  let nbrs (u : Fin n) : Finset (Fin m) := Finset.univ.image fun l : Lbl => proj (G.neighbor u l)
  refine ⟨nbrs, fun u => Finset.card_image_le.trans (by simp [D₀]), fun A hA => ?_⟩
  -- Apply Hall's marriage theorem (`HallMarriageTheorem.hall_hard_inductive`)!
  suffices hhall : ∀ S : Finset A, S.card ≤ (S.biUnion fun u => nbrs u.val).card by
    exact HallMarriageTheorem.hall_hard_inductive hhall
  intro S
  by_contra hlt
  push Not at hlt
  let S0 : Finset (Fin n) := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS0_card : S0.card = S.card := Finset.card_map _
  have hS0_pos : 1 ≤ S0.card := by omega
  have hS0_le : 2 * S0.card ≤ n := by
    have : S0 ⊆ A := fun x hx => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.property
    have := Finset.card_le_card this
    omega
  let T_R : Finset (Fin m) := S.biUnion fun u => nbrs u.val
  have hTR_lt : T_R.card < S0.card := by dsimp [T_R]; omega
  let T : Finset (Fin n) := Finset.univ.filter fun x => proj x ∈ T_R
  -- Bound `T.card ≤ 2 * T_R.card` and `T.card ≤ T_R.card + (n - m)`.
  have hT_le_2 : T.card ≤ 2 * T_R.card := by
    let T0 := T.filter fun x => x.val < m
    let T1 := T.filter fun x => m ≤ x.val
    have hsplit : T.card = T0.card + T1.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [T0, T1, Finset.mem_union, Finset.mem_filter]
        by_cases hx : x.val < m
        · simp [hx, show ¬ m ≤ x.val by omega]
        · simp [hx, show m ≤ x.val by omega]
      · rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have h0 : T0.card ≤ T_R.card := by
      refine Finset.card_le_card_of_injOn proj (fun x hx => (Finset.mem_filter.mp
        (Finset.mem_filter.mp hx).1).2) (fun a ha b hb h => ?_)
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h; dsimp [proj] at hv
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv
      exact Fin.ext hv
    have h1 : T1.card ≤ T_R.card := by
      refine Finset.card_le_card_of_injOn proj (fun x hx => (Finset.mem_filter.mp
        (Finset.mem_filter.mp hx).1).2) (fun a ha b hb h => ?_)
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h; dsimp [proj] at hv
      have ha_sub : a.val % m = a.val - m := by
        rw [Nat.mod_eq_sub_mod ha', Nat.mod_eq_of_lt (by omega)]
      have hb_sub : b.val % m = b.val - m := by
        rw [Nat.mod_eq_sub_mod hb', Nat.mod_eq_of_lt (by omega)]
      rw [ha_sub, hb_sub] at hv
      exact Fin.ext (by omega)
    omega
  have hT_le_shift : T.card ≤ T_R.card + (n - m) := by
    let T0 := T.filter fun x => x.val < m
    let T1 := T.filter fun x => m ≤ x.val
    have hsplit : T.card = T0.card + T1.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [T0, T1, Finset.mem_union, Finset.mem_filter]
        by_cases hx : x.val < m
        · simp [hx, show ¬ m ≤ x.val by omega]
        · simp [hx, show m ≤ x.val by omega]
      · rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have h0 : T0.card ≤ T_R.card := by
      refine Finset.card_le_card_of_injOn proj (fun x hx => (Finset.mem_filter.mp
        (Finset.mem_filter.mp hx).1).2) (fun a ha b hb h => ?_)
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h; dsimp [proj] at hv
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv
      exact Fin.ext hv
    have h1 : T1.card ≤ n - m := by
      have hsub : T1 ⊆ Finset.univ.filter fun x : Fin n => m ≤ x.val :=
        fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hcard_ge : (Finset.univ.filter fun x : Fin n => m ≤ x.val).card = n - m := by
        conv_rhs => rw [← Fintype.card_fin (n - m), ← Finset.card_univ]
        refine Finset.card_bij (fun (x : Fin n) _ => (⟨x.val - m, by omega⟩ : Fin (n - m)))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun i _ => ⟨(⟨m + i.val, by omega⟩ : Fin n),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by simp)⟩)
      exact (Finset.card_le_card hsub).trans (le_of_eq hcard_ge)
    omega
  have hTc_ge : n < 3 * Tᶜ.card := by
    have hcard_c : Tᶜ.card = n - T.card := by rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hTc_pos : 1 ≤ Tᶜ.card := by omega
  -- Zero interedges between `S0` and `Tᶜ`!
  have hinter0 : G.interedges S0 Tᶜ = ∅ := by
    ext p
    simp only [mem_interedges, Finset.mem_compl, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hpS
    obtain ⟨u, huS, hpu⟩ := Finset.mem_map.mp hpS
    change u.val = p.1 at hpu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨u, huS, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, by rw [hpu]⟩
  -- Expander mixing lemma on `G = (arithmeticExpander n).pow (2 * t₀)`!
  have hmix := G.abs_card_interedges_sub_le S0 Tᶜ
  rw [hinter0, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg] at hmix
  have hnonneg :
      (0 : ℝ) ≤ (Fintype.card Lbl : ℝ) * S0.card * Tᶜ.card / (Fintype.card (Fin n) : ℝ) :=
    by positivity
  rw [abs_of_nonneg hnonneg] at hmix
  have hlam : G.spectralExpansion ≤ (1 : ℝ) / 20 := by
    have h1 := spectralExpansion_pow_le (arithmeticExpander n) t
    have hsp_le : (arithmeticExpander n).spectralExpansion ≤ c :=
      spectralExpansion_arithmeticExpander_le n
    have hsp_sq : (arithmeticExpander n).spectralExpansion ^ 2 ≤ c ^ 2 := by
      have hpos : 0 ≤ (arithmeticExpander n).spectralExpansion := by
        by_contra hlt0
        push Not at hlt0
        let pt : Finset (Fin n) := {⟨0, by omega⟩}
        have h3 := (arithmeticExpander n).abs_card_interedges_sub_le pt pt
        have hrad : (0 : ℝ) < (Fintype.card (AffinePlaneFamilyLabel (ZMod 257) 257) : ℝ) *
            Real.sqrt ((pt.card : ℝ) * (ptᶜ.card : ℝ) * (pt.card : ℝ) * (ptᶜ.card : ℝ)) /
            (Fintype.card (Fin n) : ℝ) := by
          have hpt : 0 < pt.card := by simp [pt]
          have hfn : 0 < Fintype.card (Fin n) := by simp; omega
          have hcc : 0 < ptᶜ.card := by
            rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; omega
          have hcardD : 0 < Fintype.card (AffinePlaneFamilyLabel (ZMod 257) 257) := by
            rw [card_affinePlaneFamilyLabel (Fintype.equivFinOfCardEq (ZMod.card 257))]; positivity
          positivity
        have hneg_rhs : (arithmeticExpander n).spectralExpansion *
            ((Fintype.card (AffinePlaneFamilyLabel (ZMod 257) 257) : ℝ) *
              Real.sqrt ((pt.card : ℝ) * (ptᶜ.card : ℝ) * (pt.card : ℝ) * (ptᶜ.card : ℝ)) /
              (Fintype.card (Fin n) : ℝ)) < 0 :=
          mul_neg_of_neg_of_pos hlt0 hrad
        have hzero : (0 : ℝ) ≤ (arithmeticExpander n).spectralExpansion *
            (Fintype.card (AffinePlaneFamilyLabel (ZMod 257) 257) : ℝ) *
            Real.sqrt ((pt.card : ℝ) * (ptᶜ.card : ℝ) * (pt.card : ℝ) * (ptᶜ.card : ℝ)) /
            (Fintype.card (Fin n) : ℝ) :=
          le_trans (abs_nonneg _) h3
        rw [← mul_div_assoc, ← mul_assoc] at hneg_rhs
        linarith
      nlinarith
    have hpow : (arithmeticExpander n).spectralExpansion ^ t ≤ c ^ t := by
      dsimp only [t]
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hsp_sq t₀
    have hct : c ^ t ≤ (1 : ℝ) / 20 := by
      have h1' : c ^ t₀ ≤ (1 : ℝ) / 20 := by
        have := ht₀ t₀ le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hc0 t₀)] at this
        exact le_of_lt this
      have h2' : c ^ t = c ^ t₀ * c ^ t₀ := by dsimp [t]; rw [two_mul, pow_add]
      have hmul : c ^ t₀ * c ^ t₀ ≤ (1 : ℝ) / 20 * ((1 : ℝ) / 20) :=
        mul_le_mul h1' h1' (pow_nonneg hc0 t₀) (by norm_num)
      rw [h2']; linarith
    exact h1.trans (hpow.trans hct)
  -- Cancel `Fintype.card Lbl / n > 0` and square both sides!
  have hdn_pos : (0 : ℝ) < (Fintype.card Lbl : ℝ) / (Fintype.card (Fin n) : ℝ) := by
    have : 0 < Fintype.card Lbl := hD₀_pos
    have : 0 < Fintype.card (Fin n) := by simp; omega
    positivity
  have hcancel : (S0.card : ℝ) * (Tᶜ.card : ℝ) ≤
      (1 : ℝ) / 20 * Real.sqrt ((S0.card : ℝ) * S0ᶜ.card * Tᶜ.card * (Tᶜ)ᶜ.card) := by
    have h1 : (Fintype.card Lbl : ℝ) / (Fintype.card (Fin n) : ℝ) * ((S0.card : ℝ) * Tᶜ.card) ≤
        (Fintype.card Lbl : ℝ) / (Fintype.card (Fin n) : ℝ) *
          (G.spectralExpansion * Real.sqrt ((S0.card : ℝ) * S0ᶜ.card * Tᶜ.card * (Tᶜ)ᶜ.card)) := by
      have hL : (Fintype.card Lbl : ℝ) / (Fintype.card (Fin n) : ℝ) * ((S0.card : ℝ) * Tᶜ.card) =
          (Fintype.card Lbl : ℝ) * (S0.card : ℝ) * (Tᶜ.card : ℝ) / (Fintype.card (Fin n) : ℝ) := by
        ring
      have hR : (Fintype.card Lbl : ℝ) / (Fintype.card (Fin n) : ℝ) *
            (G.spectralExpansion *
              Real.sqrt ((S0.card : ℝ) * S0ᶜ.card * Tᶜ.card * (Tᶜ)ᶜ.card)) =
          G.spectralExpansion * (Fintype.card Lbl : ℝ) *
            Real.sqrt ((S0.card : ℝ) * S0ᶜ.card * Tᶜ.card * (Tᶜ)ᶜ.card) /
            (Fintype.card (Fin n) : ℝ) := by ring
      rw [hL, hR]
      exact hmix
    have h2 := le_of_mul_le_mul_left h1 hdn_pos
    have h3 : G.spectralExpansion * Real.sqrt ((S0.card : ℝ) * S0ᶜ.card * Tᶜ.card * (Tᶜ)ᶜ.card) ≤
        (1 : ℝ) / 20 * Real.sqrt ((S0.card : ℝ) * S0ᶜ.card * Tᶜ.card * (Tᶜ)ᶜ.card) :=
      mul_le_mul_of_nonneg_right hlam (Real.sqrt_nonneg _)
    exact h2.trans h3
  rw [compl_compl] at hcancel
  have hsq : ((S0.card : ℝ) * Tᶜ.card) ^ 2 ≤
      ((1 : ℝ) / 20 * Real.sqrt ((S0.card : ℝ) * S0ᶜ.card * Tᶜ.card * T.card)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcancel 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hS0Tc_pos : (0 : ℝ) < (S0.card : ℝ) * (Tᶜ.card : ℝ) := by positivity
  have hlin : (S0.card : ℝ) * Tᶜ.card ≤ (1 : ℝ) / 400 * ((S0ᶜ.card : ℝ) * T.card) := by
    have : ((S0.card : ℝ) * Tᶜ.card) * ((S0.card : ℝ) * Tᶜ.card) ≤
        ((S0.card : ℝ) * Tᶜ.card) * ((1 : ℝ) / 400 * ((S0ᶜ.card : ℝ) * T.card)) := by
      linarith
    exact le_of_mul_le_mul_left this hS0Tc_pos
  have hS0c_le : (S0ᶜ.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S0ᶜ).trans (by simp)
  have hT_le_2S : (T.card : ℝ) ≤ 2 * (S0.card : ℝ) := by
    exact_mod_cast (show T.card ≤ 2 * S0.card by omega)
  have hTc_gt : (n : ℝ) < 3 * (Tᶜ.card : ℝ) := by exact_mod_cast hTc_ge
  have hS0_rpos : (0 : ℝ) < (S0.card : ℝ) := by positivity
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hupper : (S0ᶜ.card : ℝ) * T.card ≤ (n : ℝ) * (2 * S0.card) :=
    mul_le_mul hS0c_le hT_le_2S (by positivity) (by positivity)
  nlinarith

/-- One Valiant expander reduction step: given an `m`-superconcentrator `H` and a bipartite
concentrator `nbrs : Fin n → Finset (Fin m)` matching every subset of size `≤ n / 2`, construct an
`n`-superconcentrator `G` with `G.depth ≤ H.depth + 2` and
`G.edgeCount ≤ H.edgeCount + (2 * D₀ + 1) * n`. -/
private lemma valiant_superconcentrator_step {n m D₀ : ℕ}
    (H : Superconcentrator m) (nbrs : Fin n → Finset (Fin m))
    (hdeg : ∀ u, (nbrs u).card ≤ D₀)
    (hmatch : ∀ A : Finset (Fin n), 2 * A.card ≤ n →
      ∃ f : A → Fin m, Function.Injective f ∧ ∀ u, f u ∈ nbrs u.val) :
    ∃ G : Superconcentrator n,
      G.depth ≤ H.depth + 2 ∧ G.edgeCount ≤ H.edgeCount + (2 * D₀ + 1) * n := by
  classical
  -- Vertex layout: `[0, n)` inputs, `[n, n + H.numVerts)` copy of `H`, rest outputs.
  let V := n + H.numVerts + n
  let inV (i : Fin n) : Fin V := ⟨i.val, by dsimp [V]; omega⟩
  let hV (x : Fin H.numVerts) : Fin V := ⟨n + x.val, by dsimp [V]; omega⟩
  let outV (j : Fin n) : Fin V := ⟨n + H.numVerts + j.val, by dsimp [V]; omega⟩
  let revNbrs (y : Fin m) : Finset (Fin n) := Finset.univ.filter fun j => y ∈ nbrs j
  let outE (u : Fin V) : Finset (Fin V) :=
    if hu : u.val < n then
      insert (outV ⟨u.val, hu⟩) ((nbrs ⟨u.val, hu⟩).image fun y => hV (H.inputs y))
    else if hh : u.val < n + H.numVerts then
      let x : Fin H.numVerts := ⟨u.val - n, by omega⟩
      let hPart := (H.outEdges x).image hV
      if hxo : ∃ y : Fin m, H.outputs y = x then
        hPart ∪ (revNbrs hxo.choose).image outV
      else hPart
    else ∅
  have hacyc : ∀ u v : Fin V, v ∈ outE u → u < v := by
    intro u v hv
    dsimp only [outE] at hv
    by_cases hu : u.val < n
    · rw [dite_eq_left hu] at hv
      rcases Finset.mem_insert.mp hv with rfl | hmem
      · exact Fin.lt_def.mpr (by dsimp [outV]; omega)
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hmem
        exact Fin.lt_def.mpr (by dsimp [hV]; omega)
    · rw [dite_eq_right hu] at hv
      by_cases hh : u.val < n + H.numVerts
      · rw [dite_eq_left hh] at hv
        by_cases hxo : ∃ y : Fin m, H.outputs y = ⟨u.val - n, by omega⟩
        · rw [dite_eq_left hxo] at hv
          rcases Finset.mem_union.mp hv with h1 | h2
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
            have hlt := Fin.lt_def.mp (H.acyclic ⟨u.val - n, by omega⟩ z hz)
            dsimp at hlt
            exact Fin.lt_def.mpr (by dsimp [hV]; omega)
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
            exact Fin.lt_def.mpr (by dsimp [outV]; omega)
        · rw [dite_eq_right hxo] at hv
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
          have hlt := Fin.lt_def.mp (H.acyclic ⟨u.val - n, by omega⟩ z hz)
          dsimp at hlt
          exact Fin.lt_def.mpr (by dsimp [hV]; omega)
      · rw [dite_eq_right hh] at hv; exact absurd hv (Finset.notMem_empty _)
  let inEmb : Fin n ↪ Fin V := ⟨inV, fun _ _ h => by
    have hv := congrArg Fin.val h; dsimp [inV] at hv; exact Fin.ext hv⟩
  let outEmb : Fin n ↪ Fin V := ⟨outV, fun _ _ h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [outV] at this; omega)⟩
  have hinEmb_val : ∀ i : Fin n, (inEmb i).val = i.val := fun _ => rfl
  have houtEmb_val : ∀ j : Fin n, (outEmb j).val = n + H.numVerts + j.val := fun _ => rfl
  let G : Superconcentrator n :=
    { numVerts := V
      outEdges := outE
      acyclic := hacyc
      inputs := inEmb
      outputs := outEmb
      inputs_indeg_zero := fun i u hu => by
        have hlt := hacyc u (inEmb i) hu
        dsimp only [outE] at hu
        by_cases h1 : u.val < n
        · rw [dite_eq_left h1] at hu
          rcases Finset.mem_insert.mp hu with h | hm
          · have := congrArg Fin.val h; rw [hinEmb_val] at this; dsimp [outV] at this; omega
          · obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm
            have := congrArg Fin.val hy; rw [hinEmb_val] at this; dsimp [hV] at this; omega
        · have : (inEmb i).val < n := i.isLt
          have := Fin.lt_def.mp hlt; omega
      outputs_outdeg_zero := fun j => by
        dsimp only [outE]
        rw [dite_eq_right (by rw [houtEmb_val]; omega),
          dite_eq_right (by rw [houtEmb_val]; omega)]
      disjoint_io := fun i j h => by
        have := congrArg Fin.val h; rw [hinEmb_val, houtEmb_val] at this; omega
      concentrates := fun k A B hA hB => by
        let C := A ∩ B
        let A' := A \ B
        let B' := B \ A
        have hA'_eq : A'.card + C.card = k := by
          rw [Finset.card_sdiff_add_card_inter, hA]
        have hB'_eq : B'.card + C.card = k := by
          have : B ∩ A = C := Finset.inter_comm B A
          rw [← this, Finset.card_sdiff_add_card_inter, hB]
        have hA'B'_card : A'.card = B'.card := by omega
        have hA'B'_disj : Disjoint A' B' := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
        have h2A' : 2 * A'.card ≤ n := by
          have h1 : (A' ∪ B').card ≤ n := (Finset.card_le_univ _).trans (by simp)
          rw [Finset.card_union_of_disjoint hA'B'_disj] at h1; omega
        have h2B' : 2 * B'.card ≤ n := by omega
        obtain ⟨fA, hfA_inj, hfA_mem⟩ := hmatch A' h2A'
        obtain ⟨fB, hfB_inj, hfB_mem⟩ := hmatch B' h2B'
        let k' := A'.card
        let A'' : Finset (Fin m) := Finset.univ.image fA
        let B'' : Finset (Fin m) := Finset.univ.image fB
        have hA'' : A''.card = k' := by
          rw [Finset.card_image_of_injective _ hfA_inj, Finset.card_univ, Fintype.card_coe]
        have hB'' : B''.card = k' := by
          rw [Finset.card_image_of_injective _ hfB_inj, Finset.card_univ, Fintype.card_coe]; omega
        obtain ⟨PH, hPH, hPH_disj⟩ := H.concentrates k' A'' B'' hA'' hB''
        -- For each `t : Fin k'`, find the unique `a_t ∈ A'` and `b_t ∈ B'` at `PH t`'s ends!
        have hex_ends : ∀ t : Fin k', ∃ (a : A') (b : B'),
            ({ Adj := fun u v => v ∈ H.outEdges u } : Digraph (Fin H.numVerts)).IsDipath
              (H.inputs (fA a)) (H.outputs (fB b)) (PH t) := by
          intro t
          obtain ⟨x, hxA, y, hyB, hdip⟩ := hPH t
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxA
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hyB
          exact ⟨a, b, hdip⟩
        choose aOf bOf hdipH using hex_ends
        have haOf_inj : Function.Injective aOf := by
          intro t₁ t₂ h
          by_contra hne
          exact hPH_disj hne (List.mem_of_head? (hdipH t₁).2.1)
            (h ▸ List.mem_of_head? (hdipH t₂).2.1)
        have hbOf_inj : Function.Injective bOf := by
          intro t₁ t₂ h
          by_contra hne
          exact hPH_disj hne (List.mem_of_getLast? (hdipH t₁).2.2.1)
            (h ▸ List.mem_of_getLast? (hdipH t₂).2.2.1)
        -- Index `Fin k ≃ Fin C.card ⊕ Fin k'`!
        let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (by simp)).symm
        let eK : Fin k ≃ Fin C.card ⊕ Fin k' :=
          (finCongr (by omega : k = C.card + k')).trans finSumFinEquiv.symm
        let P : Fin k → List (Fin V) := fun idx =>
          match eK idx with
          | Sum.inl c => [inV (eC c).val, outV (eC c).val]
          | Sum.inr t => inV (aOf t).val :: (PH t).map hV ++ [outV (bOf t).val]
        refine ⟨P, fun idx => ?_, ?_⟩
        · dsimp only [P]
          cases he : eK idx with
          | inl c =>
            refine ⟨(eC c).val, (Finset.mem_inter.mp (eC c).property).1,
              (eC c).val, (Finset.mem_inter.mp (eC c).property).2, ?_⟩
            refine ⟨?_, rfl, rfl, ?_⟩
            · rw [List.nodup_cons]
              refine ⟨fun h => ?_, List.nodup_singleton _⟩
              rw [List.mem_singleton] at h
              have := congrArg Fin.val h; dsimp [inV, outV] at this; omega
            · rw [List.isChain_cons_cons]
              refine ⟨?_, List.isChain_singleton _⟩
              dsimp only [outE, inV]; rw [dite_eq_left (eC c).val.isLt]
              exact Finset.mem_insert_self _ _
          | inr t =>
            refine ⟨(aOf t).val, (Finset.mem_sdiff.mp (aOf t).property).1,
              (bOf t).val, (Finset.mem_sdiff.mp (bOf t).property).1, ?_⟩
            have hHnd := (hdipH t).1
            have hHhead := (hdipH t).2.1
            have hHlast := (hdipH t).2.2.1
            have hHchain := (hdipH t).2.2.2
            have hV_inj : Function.Injective hV := fun _ _ h =>
              Fin.ext (by have := congrArg Fin.val h; dsimp [hV] at this; omega)
            have hnd : (inV (aOf t).val :: (PH t).map hV ++ [outV (bOf t).val]).Nodup := by
              rw [List.cons_append, List.nodup_cons]
              refine ⟨?_, List.nodup_append.mpr ⟨hHnd.map hV_inj, List.nodup_singleton _, ?_⟩⟩
              · intro hm
                rcases List.mem_append.mp hm with h1 | h2
                · obtain ⟨x, _, hx⟩ := List.mem_map.mp h1
                  have := congrArg Fin.val hx; dsimp [inV, hV] at this; omega
                · have h := List.mem_singleton.mp h2
                  have := congrArg Fin.val h; dsimp [inV, outV] at this; omega
              · intro x hx y hy heq
                subst heq
                obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
                have h := List.mem_singleton.mp hy
                have := congrArg Fin.val h; dsimp [hV, outV] at this; omega
            have hnePH : PH t ≠ [] := fun h => by rw [h] at hHhead; simp at hHhead
            obtain ⟨x0, xs, hPH_cons⟩ := List.exists_cons_of_ne_nil hnePH
            have hx0 : x0 = H.inputs (fA (aOf t)) := by
              rw [hPH_cons, List.head?_cons] at hHhead; exact Option.some.inj hHhead
            have hlast_eq : (PH t).getLast hnePH = H.outputs (fB (bOf t)) := by
              rw [List.getLast?_eq_some_getLast hnePH] at hHlast
              exact Option.some.inj hHlast
            have hchain : (inV (aOf t).val :: (PH t).map hV ++ [outV (bOf t).val]).IsChain
                (fun u v => v ∈ outE u) := by
              have hmid_chain : ((PH t).map hV).IsChain (fun u v => v ∈ outE u) := by
                rw [List.isChain_map]
                refine hHchain.imp fun u v huv => ?_
                dsimp only [outE, hV]
                rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                have hu_eq : (⟨n + u.val - n, by omega⟩ : Fin H.numVerts) = u :=
                  Fin.ext (by simp)
                have hmem : hV v ∈ (H.outEdges ⟨n + u.val - n, by omega⟩).image hV :=
                  Finset.mem_image.mpr ⟨v, hu_eq.symm ▸ huv, rfl⟩
                split_ifs
                · exact Finset.mem_union_left _ hmem
                · exact hmem
              have hhead_edge : hV x0 ∈ outE (inV (aOf t).val) := by
                dsimp only [outE, inV]
                rw [dite_eq_left (aOf t).val.isLt, hx0]
                exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                  ⟨fA (aOf t), hfA_mem (aOf t), rfl⟩)
              have htail_edge : outV (bOf t).val ∈ outE (hV ((PH t).getLast hnePH)) := by
                dsimp only [outE, hV]
                rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                have hxo : ∃ y : Fin m,
                    H.outputs y = ⟨n + ((PH t).getLast hnePH).val - n, by omega⟩ :=
                  ⟨fB (bOf t), Fin.ext (by simp [hlast_eq])⟩
                rw [dite_eq_left hxo]
                refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(bOf t).val, ?_, rfl⟩)
                have hch : hxo.choose = fB (bOf t) := H.outputs.injective
                  (hxo.choose_spec.trans (Fin.ext (by simp [hlast_eq])))
                rw [hch]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfB_mem (bOf t)⟩
              have hmid_app : (((PH t).map hV) ++ [outV (bOf t).val]).IsChain
                  (fun u v => v ∈ outE u) := by
                rw [List.isChain_append]
                refine ⟨hmid_chain, List.isChain_singleton _, fun u hu v hv => ?_⟩
                have hne_map : (PH t).map hV ≠ [] := by simp [hnePH]
                rw [List.getLast?_eq_some_getLast hne_map, Option.mem_def] at hu
                have hu_eq : u = hV ((PH t).getLast hnePH) := by
                  rw [← Option.some.inj hu, List.getLast_map]
                have hv_eq : v = outV (bOf t).val := (by simpa using hv : outV (bOf t).val = v).symm
                rw [hu_eq, hv_eq]
                exact htail_edge
              rw [List.cons_append, hPH_cons, List.map_cons, List.cons_append,
                List.isChain_cons_cons]
              exact ⟨hhead_edge, by simpa [hPH_cons] using hmid_app⟩
            refine ⟨hnd, rfl, ?_, hchain⟩
            dsimp only
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            rfl
        · -- Pairwise vertex-disjointness of all `k` paths!
          intro i₁ i₂ hne x hx1 hx2
          have hneK : eK i₁ ≠ eK i₂ := fun h => hne (eK.injective h)
          dsimp only [P] at hx1 hx2
          cases he1 : eK i₁ with
          | inl c₁ =>
            rw [he1] at hx1
            cases he2 : eK i₂ with
            | inl c₂ =>
              rw [he2] at hx2
              have hcne : c₁ ≠ c₂ := fun h => hneK (by rw [he1, he2, h])
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
              rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
              · have hv : (eC c₁).val.val = (eC c₂).val.val := by
                  have := congrArg Fin.val h; dsimp [inV] at this; exact this
                exact hcne (eC.injective (Subtype.ext (Fin.ext hv)))
              · have := congrArg Fin.val h; dsimp [inV, outV] at this; omega
              · have := congrArg Fin.val h; dsimp [inV, outV] at this; omega
              · exact hcne (eC.injective (Subtype.ext (Fin.ext (by
                  have := congrArg Fin.val h; dsimp [outV] at this; omega))))
            | inr t₂ =>
              rw [he2] at hx2
              simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
                or_false] at hx1 hx2
              rcases hx1 with rfl | rfl
              · rcases hx2 with (h | ⟨z, _, hz⟩) | h
                · have heq : (eC c₁).val = (aOf t₂).val := Fin.ext (by
                    have := congrArg Fin.val h; dsimp [inV] at this; exact this)
                  exact (Finset.mem_sdiff.mp (aOf t₂).property).2
                    (heq ▸ (Finset.mem_inter.mp (eC c₁).property).2)
                · have := congrArg Fin.val hz; dsimp [inV, hV] at this; omega
                · have := congrArg Fin.val h; dsimp [inV, outV] at this; omega
              · rcases hx2 with (h | ⟨z, _, hz⟩) | h
                · have := congrArg Fin.val h; dsimp [inV, outV] at this; omega
                · have := congrArg Fin.val hz; dsimp [outV, hV] at this; omega
                · have heq : (eC c₁).val = (bOf t₂).val := Fin.ext (by
                    have := congrArg Fin.val h; dsimp [outV] at this; omega)
                  exact (Finset.mem_sdiff.mp (bOf t₂).property).2
                    (heq ▸ (Finset.mem_inter.mp (eC c₁).property).1)
          | inr t₁ =>
            rw [he1] at hx1
            cases he2 : eK i₂ with
            | inl c₂ =>
              rw [he2] at hx2
              simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
                or_false] at hx1 hx2
              rcases hx2 with rfl | rfl
              · rcases hx1 with (h | ⟨z, _, hz⟩) | h
                · have heq : (eC c₂).val = (aOf t₁).val := Fin.ext (by
                    have := congrArg Fin.val h; dsimp [inV] at this; exact this)
                  exact (Finset.mem_sdiff.mp (aOf t₁).property).2
                    (heq ▸ (Finset.mem_inter.mp (eC c₂).property).2)
                · have := congrArg Fin.val hz; dsimp [inV, hV] at this; omega
                · have := congrArg Fin.val h; dsimp [inV, outV] at this; omega
              · rcases hx1 with (h | ⟨z, _, hz⟩) | h
                · have := congrArg Fin.val h; dsimp [inV, outV] at this; omega
                · have := congrArg Fin.val hz; dsimp [outV, hV] at this; omega
                · have heq : (eC c₂).val = (bOf t₁).val := Fin.ext (by
                    have := congrArg Fin.val h; dsimp [outV] at this; omega)
                  exact (Finset.mem_sdiff.mp (bOf t₁).property).2
                    (heq ▸ (Finset.mem_inter.mp (eC c₂).property).1)
            | inr t₂ =>
              rw [he2] at hx2
              have htne : t₁ ≠ t₂ := fun h => hneK (by rw [he1, he2, h])
              simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
                or_false] at hx1 hx2
              rcases hx1 with (rfl | ⟨z₁, hz₁, rfl⟩) | rfl
              · rcases hx2 with (h | ⟨z₂, _, hz₂⟩) | h
                · have hv : (aOf t₁).val.val = (aOf t₂).val.val := by
                    have := congrArg Fin.val h; dsimp [inV] at this; exact this
                  exact htne (haOf_inj (Subtype.ext (Fin.ext hv)))
                · have := congrArg Fin.val hz₂; dsimp [inV, hV] at this; omega
                · have := congrArg Fin.val h; dsimp [inV, outV] at this; omega
              · rcases hx2 with (h | ⟨z₂, hz₂, hz⟩) | h
                · have := congrArg Fin.val h; dsimp [inV, hV] at this; omega
                · have heq : z₁ = z₂ := Fin.ext (by
                    have := congrArg Fin.val hz; dsimp [hV] at this; omega)
                  exact hPH_disj htne hz₁ (heq ▸ hz₂)
                · have := congrArg Fin.val h; dsimp [hV, outV] at this; omega
              · rcases hx2 with (h | ⟨z₂, _, hz₂⟩) | h
                · have := congrArg Fin.val h; dsimp [inV, outV] at this; omega
                · have := congrArg Fin.val hz₂; dsimp [hV, outV] at this; omega
                · exact htne (hbOf_inj (Subtype.ext (Fin.ext (by
                    have := congrArg Fin.val h; dsimp [outV] at this; omega)))) }
  refine ⟨G, ?_, ?_⟩
  · -- Depth bound: `G.depth ≤ H.depth + 2`!
    rw [Superconcentrator.depth_le_iff]
    have hdep_in : ∀ i : Fin n, G.vertexDepth (inV i) = 0 := by
      intro i
      rw [Superconcentrator.vertexDepth_eq]
      have hemp : (Finset.univ.filter fun w => inV i ∈ G.outEdges w) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact G.inputs_indeg_zero i w
      simp [hemp]
    have hdep_H : ∀ k : ℕ, ∀ x : Fin H.numVerts, x.val < k →
        G.vertexDepth (hV x) ≤ H.vertexDepth x + 1 := by
      intro k
      induction k with
      | zero => intro x hx; omega
      | succ k ih =>
        intro x hx
        rw [Superconcentrator.vertexDepth_eq]
        refine Finset.sup_le fun w _ => ?_
        have hw : hV x ∈ outE w.1 := (Finset.mem_filter.mp w.2).2
        by_cases h1 : w.1.val < n
        · have : w.1 = inV ⟨w.1.val, h1⟩ := Fin.ext rfl
          rw [this, hdep_in]; omega
        · dsimp only [outE] at hw
          rw [dite_eq_right h1] at hw
          by_cases h2 : w.1.val < n + H.numVerts
          · rw [dite_eq_left h2] at hw
            let wH : Fin H.numVerts := ⟨w.1.val - n, by omega⟩
            have hw_eq : w.1 = hV wH := Fin.ext (by dsimp [hV, wH]; omega)
            have hwH_adj : x ∈ H.outEdges wH := by
              by_cases hxo : ∃ y : Fin m, H.outputs y = wH
              · rw [dite_eq_left hxo] at hw
                rcases Finset.mem_union.mp hw with hm1 | hm2
                · obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hm1
                  have : z = x := Fin.ext
                    (by have := congrArg Fin.val hzx; dsimp [hV] at this; omega)
                  exact this ▸ hz
                · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm2
                  have := congrArg Fin.val hj; dsimp [hV, outV] at this; omega
              · rw [dite_eq_right hxo] at hw
                obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hw
                have : z = x := Fin.ext
                  (by have := congrArg Fin.val hzx; dsimp [hV] at this; omega)
                exact this ▸ hz
            have hlt : wH.val < k := by have := H.acyclic wH x hwH_adj; omega
            have hih := ih wH hlt
            have hle_sup : H.vertexDepth wH + 1 ≤ H.vertexDepth x := by
              conv_rhs => rw [Superconcentrator.vertexDepth_eq]
              exact Finset.le_sup
                (f := fun u : {u // u ∈ Finset.univ.filter fun u => x ∈ H.outEdges u} =>
                  H.vertexDepth u.1 + 1)
                (Finset.mem_attach _ ⟨wH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwH_adj⟩⟩)
            rw [hw_eq]; omega
          · rw [dite_eq_right h2] at hw; exact absurd hw (Finset.notMem_empty _)
    intro v
    by_cases h1 : v.val < n
    · rw [show v = inV ⟨v.val, h1⟩ from Fin.ext rfl, hdep_in]; omega
    · by_cases h2 : v.val < n + H.numVerts
      · let x : Fin H.numVerts := ⟨v.val - n, by omega⟩
        have hle := hdep_H H.numVerts x x.isLt
        have hleH : H.vertexDepth x ≤ H.depth := H.vertexDepth_le_depth x
        rw [show v = hV x from Fin.ext (by dsimp [hV, x]; omega)]
        omega
      · rw [Superconcentrator.vertexDepth_eq]
        refine Finset.sup_le fun w _ => ?_
        have hw : v ∈ outE w.1 := (Finset.mem_filter.mp w.2).2
        by_cases hw1 : w.1.val < n
        · rw [show w.1 = inV ⟨w.1.val, hw1⟩ from Fin.ext rfl, hdep_in]; omega
        · have hw2 : w.1.val < n + H.numVerts := by
            by_contra hge
            dsimp only [outE] at hw
            rw [dite_eq_right hw1, dite_eq_right hge] at hw
            exact Finset.notMem_empty _ hw
          let x : Fin H.numVerts := ⟨w.1.val - n, by omega⟩
          have hle := hdep_H H.numVerts x x.isLt
          have hleH : H.vertexDepth x ≤ H.depth := H.vertexDepth_le_depth x
          rw [show w.1 = hV x from Fin.ext (by dsimp [hV, x]; omega)]
          omega
  · -- Edge count bound: `G.edgeCount ≤ H.edgeCount + (2 * D₀ + 1) * n`!
    rw [Superconcentrator.edgeCount_eq, Superconcentrator.edgeCount_eq]
    let I_set : Finset (Fin V) := Finset.univ.filter fun u => u.val < n
    let H_set : Finset (Fin V) := Finset.univ.filter fun u => n ≤ u.val ∧ u.val < n + H.numVerts
    have hdisj : Disjoint I_set H_set := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := (Finset.mem_filter.mp hx1).2; have := (Finset.mem_filter.mp hx2).2; omega
    have hsplit : (∑ u : Fin V, (outE u).card) =
        (∑ u ∈ I_set, (outE u).card) + (∑ u ∈ H_set, (outE u).card) := by
      rw [← Finset.sum_union hdisj, ← Finset.sum_subset (Finset.subset_univ _)]
      intro u _ hnot
      have h1 : ¬ u.val < n := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩))
      have h2 : ¬ u.val < n + H.numVerts := fun h => hnot (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h⟩))
      dsimp only [outE]; rw [dite_eq_right h1, dite_eq_right h2, Finset.card_empty]
    have hI_le : (∑ u ∈ I_set, (outE u).card) ≤ (D₀ + 1) * n := by
      have hcardI : I_set.card = n := by
        conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
        refine Finset.card_bij (fun (u : Fin V) hu =>
          (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin n))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => by have := congrArg Fin.val h; dsimp at this; exact Fin.ext this)
          (fun i _ => ⟨inV i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      calc (∑ u ∈ I_set, (outE u).card)
          ≤ ∑ _u ∈ I_set, (D₀ + 1) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hlt : u.val < n := (Finset.mem_filter.mp hu).2
            dsimp only [outE]; rw [dite_eq_left hlt]
            calc (insert (outV ⟨u.val, hlt⟩)
                  ((nbrs ⟨u.val, hlt⟩).image fun y => hV (H.inputs y))).card
                ≤ ((nbrs ⟨u.val, hlt⟩).image fun y => hV (H.inputs y)).card + 1 :=
                  Finset.card_insert_le _ _
              _ ≤ (nbrs ⟨u.val, hlt⟩).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
              _ ≤ D₀ + 1 := Nat.add_le_add_right (hdeg _) 1
        _ = (D₀ + 1) * n := by simp [hcardI, Nat.mul_comm]
    have hH_le : (∑ u ∈ H_set, (outE u).card) ≤
        (∑ x : Fin H.numVerts, (H.outEdges x).card) + D₀ * n := by
      have hrew : (∑ u ∈ H_set, (outE u).card) =
          ∑ x : Fin H.numVerts, (outE (hV x)).card := by
        refine Finset.sum_bij (fun u hu => (⟨u.val - n, by
            have := (Finset.mem_filter.mp hu).2; omega⟩ : Fin H.numVerts))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega))
          (fun x _ => ⟨hV x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [hV]; omega⟩,
            Fin.ext (by simp [hV])⟩)
          (fun u hu => by
            have hu' := (Finset.mem_filter.mp hu).2
            exact congrArg (fun z => (outE z).card) (Fin.ext (by dsimp [hV]; omega)))
      rw [hrew]
      have hterm : ∀ x : Fin H.numVerts, (outE (hV x)).card ≤
          (H.outEdges x).card +
            if hx : ∃ y : Fin m, H.outputs y = x then (revNbrs hx.choose).card else 0 := by
        intro x
        dsimp only [outE, hV]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        have hx_eq : (⟨n + x.val - n, by omega⟩ : Fin H.numVerts) = x := Fin.ext (by simp)
        by_cases hxo : ∃ y : Fin m, H.outputs y = x
        · have hxo' : ∃ y : Fin m, H.outputs y = ⟨n + x.val - n, by omega⟩ := by
            rwa [hx_eq]
          rw [dite_eq_left hxo', dite_eq_left hxo]
          have hch : hxo'.choose = hxo.choose :=
            H.outputs.injective (hxo'.choose_spec.trans (hx_eq.trans hxo.choose_spec.symm))
          rw [hch, hx_eq]
          calc ((H.outEdges x).image hV ∪ (revNbrs hxo.choose).image outV).card
              ≤ ((H.outEdges x).image hV).card + ((revNbrs hxo.choose).image outV).card :=
                Finset.card_union_le _ _
            _ ≤ (H.outEdges x).card + (revNbrs hxo.choose).card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
        · have hxo' : ¬ ∃ y : Fin m, H.outputs y = ⟨n + x.val - n, by omega⟩ := by
            rwa [hx_eq]
          rw [dite_eq_right hxo', dite_eq_right hxo, hx_eq, Nat.add_zero]
          exact Finset.card_image_le
      have hsum_rev : (∑ x : Fin H.numVerts,
          if hx : ∃ y : Fin m, H.outputs y = x then (revNbrs hx.choose).card else 0) =
          ∑ y : Fin m, (revNbrs y).card := by
        let O_img := Finset.univ.image H.outputs
        rw [← Finset.sum_subset (Finset.subset_univ O_img)]
        · rw [Finset.sum_image (fun a _ b _ h => H.outputs.injective h)]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hex : ∃ y' : Fin m, H.outputs y' = H.outputs y := ⟨y, rfl⟩
          rw [dite_eq_left hex, H.outputs.injective hex.choose_spec]
        · intro x _ hnot
          have hnex : ¬ ∃ y : Fin m, H.outputs y = x := fun ⟨y, hy⟩ =>
            hnot (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)
          rw [dite_eq_right hnex]
      have hrev_le : (∑ y : Fin m, (revNbrs y).card) ≤ D₀ * n := by
        have hswap : (∑ y : Fin m, (revNbrs y).card) = ∑ j : Fin n, (nbrs j).card := by
          simp_rw [revNbrs, Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.card_filter]; congr 1; ext y; simp
        rw [hswap]
        calc ∑ j : Fin n, (nbrs j).card ≤ ∑ _j : Fin n, D₀ := Finset.sum_le_sum fun j _ => hdeg j
          _ = D₀ * n := by simp [Nat.mul_comm]
      calc ∑ x : Fin H.numVerts, (outE (hV x)).card
          ≤ ∑ x : Fin H.numVerts, ((H.outEdges x).card +
              if hx : ∃ y : Fin m, H.outputs y = x then (revNbrs hx.choose).card else 0) :=
            Finset.sum_le_sum fun x _ => hterm x
        _ = (∑ x : Fin H.numVerts, (H.outEdges x).card) +
              ∑ x : Fin H.numVerts,
                if hx : ∃ y : Fin m, H.outputs y = x then (revNbrs hx.choose).card else 0 :=
            Finset.sum_add_distrib
        _ ≤ (∑ x : Fin H.numVerts, (H.outEdges x).card) + D₀ * n := by rw [hsum_rev]; omega
    change ∑ u : Fin V, (outE u).card ≤ _
    rw [hsplit]
    have : (D₀ + 1) * n + D₀ * n = (2 * D₀ + 1) * n := by ring
    omega

/-- `Theorem thm:linearsup` (`planar-circuit.tex:190-192`): there exists a universal constant
`C_sc : ℕ` such that for every `n : ℕ`, there exists an `n`-superconcentrator `G` of linear size
`G.edgeCount ≤ C_sc * n` and depth `≤ 64 * (Nat.log 2 (Nat.log 2 n + 2) + 2)` (`O(log log n)`). -/
theorem exists_linear_superconcentrator :
    ∃ C_sc : ℕ, ∀ n : ℕ, ∃ G : Superconcentrator n,
      G.edgeCount ≤ C_sc * n ∧ G.depth ≤ 64 * (Nat.log 2 (Nat.log 2 n + 2) + 2) := by
  obtain ⟨D₀, _, hconc⟩ := exists_bipartite_concentrator
  let B : ℕ := 12 * (2 * D₀ + 1)
  refine ⟨B + 160, fun n => ?_⟩
  -- For any `t` and target size `n`, iterate `valiant_superconcentrator_step` at most `t` times
  -- starting from `n`, stopping early if the size drops to `≤ 12`!
  let shrink (k : ℕ) : ℕ := (5 * k + 5) / 6
  have hshrink_step : ∀ k, 12 ≤ k → 12 * shrink k ≤ 11 * k := fun k hk => by dsimp [shrink]; omega
  -- Helper: run `r` Valiant rounds from `k` down to `k_r` (stopping if `< 12`), returning a
  -- `k`-superconcentrator whose extra edge count telescopes to `≤ B * (k - k_r)`!
  have hiter : ∀ (r k : ℕ), ∃ (k' : ℕ) (G : Superconcentrator k),
      (k' < 12 ∨ 12 ^ r * k' ≤ 11 ^ r * k) ∧
      k' ≤ k ∧
      G.depth ≤ 2 * r + 2 ∧
      G.edgeCount ≤ B * (k - k') +
        (if k' < 12 then 12 * k' else 80 * k' * (Nat.log 2 k' + 2) ^ 2) := by
    intro r
    induction r with
    | zero =>
      intro k
      by_cases hk : k < 12
      · refine ⟨k, completeBipartiteSuperconcentrator k, Or.inl hk, le_rfl,
          (completeBipartiteSuperconcentrator_depth k).trans (by decide), ?_⟩
        rw [completeBipartiteSuperconcentrator_edgeCount, ite_eq_left hk]
        nlinarith
      · obtain ⟨G, hd, he⟩ := exists_depth_two_superconcentrator k
        refine ⟨k, G, Or.inr (by simp), le_rfl, hd, ?_⟩
        rw [ite_eq_right hk]; omega
    | succ r ih =>
      intro k
      by_cases hk : k < 12
      · refine ⟨k, completeBipartiteSuperconcentrator k, Or.inl hk, le_rfl,
          (completeBipartiteSuperconcentrator_depth k).trans (by omega), ?_⟩
        rw [completeBipartiteSuperconcentrator_edgeCount, ite_eq_left hk]
        nlinarith
      · have hk12 : 12 ≤ k := by omega
        obtain ⟨nbrs, hdeg, hmatch⟩ := hconc k hk12
        obtain ⟨k', H, hbound, hk'le, hdepH, hedgeH⟩ := ih (shrink k)
        obtain ⟨G, hdepG, hedgeG⟩ := valiant_superconcentrator_step H nbrs hdeg hmatch
        have hsk_le : shrink k ≤ k := by dsimp [shrink]; omega
        have hstep12 : k ≤ 12 * (k - shrink k) := by
          have := hshrink_step k hk12; omega
        refine ⟨k', G, ?_, hk'le.trans hsk_le, by omega, ?_⟩
        · rcases hbound with hlt | hpow
          · exact Or.inl hlt
          · right
            have h1 := hshrink_step k hk12
            calc 12 ^ (r + 1) * k' = 12 * (12 ^ r * k') := by ring
              _ ≤ 12 * (11 ^ r * shrink k) := Nat.mul_le_mul_left 12 hpow
              _ = 11 ^ r * (12 * shrink k) := by ring
              _ ≤ 11 ^ r * (11 * k) := Nat.mul_le_mul_left _ h1
              _ = 11 ^ (r + 1) * k := by ring
        · have htele : (2 * D₀ + 1) * k ≤ B * (k - shrink k) := by
            calc (2 * D₀ + 1) * k ≤ (2 * D₀ + 1) * (12 * (k - shrink k)) :=
                  Nat.mul_le_mul_left _ hstep12
              _ = B * (k - shrink k) := by dsimp [B]; ring
          have hsub : B * (shrink k - k') + B * (k - shrink k) = B * (k - k') := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
  -- Pick `r = 24 * (Nat.log 2 (Nat.log 2 n + 2) + 1)`: then
  -- `(12 / 11)^r ≥ 4^(log₂(log₂ n + 2) + 1) > (log₂ n + 2)^2`,
  -- so either `k' < 12` or `k' * (Nat.log 2 k' + 2)^2 ≤ n`.
  let s := Nat.log 2 (Nat.log 2 n + 2) + 1
  let r := 24 * s
  obtain ⟨k', G, hbound, hk'le, hdepG, hedgeG⟩ := hiter r n
  refine ⟨G, ?_, ?_⟩
  · by_cases hk' : k' < 12
    · rw [ite_eq_left hk'] at hedgeG
      have h1 : B * (n - k') ≤ B * n := Nat.mul_le_mul_left B (Nat.sub_le n k')
      nlinarith
    · rw [ite_eq_right hk'] at hedgeG
      have hpow : 12 ^ r * k' ≤ 11 ^ r * n := hbound.resolve_left hk'
      -- `4 * 11^24 ≤ 12^24` since `(12/11)^24 ≈ 8.95 > 4`.
      have h24 : 4 * 11 ^ 24 ≤ 12 ^ 24 := by norm_num
      have h4s : 4 ^ s * 11 ^ r ≤ 12 ^ r := by
        dsimp only [r]
        rw [pow_mul, pow_mul, ← mul_pow]
        exact Nat.pow_le_pow_left h24 s
      have hlog_lt : Nat.log 2 n + 2 < 2 ^ s :=
        Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 n + 2)
      have hlog_sq : (Nat.log 2 n + 2) ^ 2 ≤ 4 ^ s := by
        have h1 : (Nat.log 2 n + 2) ^ 2 ≤ (2 ^ s) ^ 2 := Nat.pow_le_pow_left (le_of_lt hlog_lt) 2
        have h2 : (2 ^ s) ^ 2 = 4 ^ s := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        omega
      have hk'log : (Nat.log 2 k' + 2) ^ 2 ≤ (Nat.log 2 n + 2) ^ 2 :=
        Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hk'le) 2) 2
      have hprod_le : k' * (Nat.log 2 k' + 2) ^ 2 ≤ n := by
        have h1 : 11 ^ r * (k' * (Nat.log 2 k' + 2) ^ 2) ≤ 11 ^ r * n := by
          calc 11 ^ r * (k' * (Nat.log 2 k' + 2) ^ 2)
              ≤ 11 ^ r * (k' * 4 ^ s) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hk'log.trans hlog_sq))
            _ = (4 ^ s * 11 ^ r) * k' := by ring
            _ ≤ 12 ^ r * k' := Nat.mul_le_mul_right k' h4s
            _ ≤ 11 ^ r * n := hpow
        exact Nat.le_of_mul_le_mul_left h1 (by positivity)
      have hB_le : B * (n - k') ≤ B * n := Nat.mul_le_mul_left B (Nat.sub_le n k')
      nlinarith
  · have : 2 * r + 2 ≤ 64 * (Nat.log 2 (Nat.log 2 n + 2) + 2) := by dsimp [r, s]; omega
    exact hdepG.trans this

end LinearSuperconcentrator

end Papers.arxiv_2509_11322
