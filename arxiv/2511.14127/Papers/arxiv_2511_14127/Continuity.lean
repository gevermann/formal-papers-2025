module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14127.Defs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.DyadicWeightAfterCond
import Papers.arxiv_2511_14127.Hypergraph
import Papers.arxiv_2511_14127.LocalLimit
import Papers.arxiv_2511_14127.NeighborhoodWeight
import Papers.arxiv_2511_14127.Prelim

/-!
# Approximate Continuity of Output Weight (Section 3.3, Proposition 3.8)

This module proves Proposition 3.8 (`prop:continuity`) unconditionally under standard Lean axioms,
decomposing `outputDist f` into a mixture of an exceptional distribution `E` far from every
symmetric distribution supported near weight `γ n` and a smooth distribution `W` whose Hamming
weight satisfies `|Pr[|W| = w] - Pr[|W| = w + Δ]| ≤ O_d(|Δ| / n)` (for all `Δ` if `γ ≠ 1/2`, or
even `Δ` if `γ = 1/2`).

## Main results

- `prop_continuity`: Proposition 3.8 (`prop:continuity`).
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-- Smoothness of a single good restricted function `g = restrictFuncSub f S ρ` (Conclusion 2 of
Proposition 3.8): given `r' ≥ 1` pairwise non-adjacent neighborhoods `{N v : v ∈ R_good}` of size
`≤ t` (with `T_llt = max t 3`), each having `marginal (outputDist g) (N v) = pi (biasedBit γ)`,
the output weight of `g` satisfies
`|Pr[|g(x)| = w] - Pr[|g(x)| = w + Δ]| ≤ T_llt * exp(-r' / (8 * 2^(d * t))) +
((π + 2 * T_llt^4) / (2^(-d*(t+1) - 1))) * (|Δ| / r')`. -/
private theorem good_restrict_weight_continuity {m n d t : ℕ} (ht1 : 1 ≤ t)
    (g : BitString m → BitString n) (hg : IsLocal d g)
    (R_good : Finset (Fin n)) (hRne : R_good.Nonempty)
    (N : Fin n → Finset (Fin n))
    (hself : ∀ v ∈ R_good, v ∈ N v)
    (hNcard : ∀ v ∈ R_good, (N v).card ≤ t)
    (hN_out : ∀ v ∈ R_good, ∀ w : Fin n, w ∉ N v → Disjoint (depInputs g w) (depInputs g v))
    (hN_nonadj : ∀ u ∈ R_good, ∀ v ∈ R_good, u ≠ v →
      Disjoint (N u) (N v) ∧ Disjoint ((N u).biUnion (depInputs g)) ((N v).biUnion (depInputs g)))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hgood : ∀ v ∈ R_good, marginal (outputDist g) (N v) =
      pi (fun _ : N v => biasedBit γ hγ0.le hγ1.le))
    (w Δ : ℤ) (hΔ_cond : γ ≠ 1 / 2 ∨ Even Δ) :
    |((outputDist g).toOuterMeasure {y | (weight y : ℤ) = w}).toReal -
      ((outputDist g).toOuterMeasure {y | (weight y : ℤ) = w + Δ}).toReal| ≤
      ((max t 3 : ℕ) : ℝ) * Real.exp (-(R_good.card : ℝ) / (8 * (2 : ℝ) ^ (d * t))) +
        ((Real.pi + 2 * ((max t 3 : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (d * (t + 1) + 1)) *
          (|(Δ : ℝ)| / (R_good.card : ℝ)) := by
  classical
  let T_llt : ℕ := max t 3
  have hT3 : 3 ≤ T_llt := le_max_right t 3
  have htT : t ≤ T_llt := le_max_left t 3
  let r' : ℕ := R_good.card
  have hr'1 : 1 ≤ r' := hRne.card_pos
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by positivity
  -- Partition `Fin m` into central inputs `C_in = ⋃_{v ∈ R_good} depInputs g v` and extraneous
  -- inputs `B_in = Finset.univ \ C_in`.
  let I_v : Fin n → Finset (Fin m) := fun v => depInputs g v
  let C_in : Finset (Fin m) := R_good.biUnion I_v
  let B_in : Finset (Fin m) := Finset.univ \ C_in
  have hI_disj : ∀ u ∈ R_good, ∀ v ∈ R_good, u ≠ v → Disjoint (I_v u) (I_v v) := by
    intro u hu v hv huv
    have h1 := (hN_nonadj u hu v hv huv).2
    exact h1.mono
      (Finset.subset_biUnion_of_mem (depInputs g) (hself u hu))
      (Finset.subset_biUnion_of_mem (depInputs g) (hself v hv))
  have hBI_disj : ∀ v ∈ R_good, Disjoint B_in (I_v v) := by
    intro v hv
    rw [Finset.disjoint_left]
    intro j hjB hjI
    exact (Finset.mem_sdiff.mp hjB).2 (Finset.mem_biUnion.mpr ⟨v, hv, hjI⟩)
  have hdepN : ∀ v ∈ R_good, ∀ u ∈ N v, depInputs g u ⊆ B_in ∪ I_v v := by
    intro v hv u hu j hj
    by_cases hjC : j ∈ C_in
    · obtain ⟨v', hv'R, hjv'⟩ := Finset.mem_biUnion.mp hjC
      by_cases hvv' : v' = v
      · subst hvv'; exact Finset.mem_union_right _ hjv'
      · exfalso
        have hdisj := (hN_nonadj v hv v' hv'R (Ne.symm hvv')).2
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_biUnion.mpr ⟨u, hu, hj⟩)
          (Finset.mem_biUnion.mpr ⟨v', hself v' hv'R, hjv'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjC⟩)
  -- Express `outputDist g` as the average over `σ : B_in → Bool` of `outputDist (restrictFuncSub g
  -- B_in σ)`.
  have hdecomp : ∀ z : ℤ,
      ((outputDist g).toOuterMeasure {y | (weight y : ℤ) = z}).toReal =
      ∑ σ : B_in → Bool, (uniformOfFintype (B_in → Bool) σ).toReal *
        ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure {y | (weight y : ℤ) =
          z}).toReal := by
    intro z
    rw [outputDist_eq_uniform_bind_restrictFuncSub g B_in, toOuterMeasure_apply_toReal]
    trans (∑ y : BitString n, ∑ σ : B_in → Bool, (uniformOfFintype (B_in → Bool) σ).toReal *
        (if y ∈ ({y | (weight y : ℤ) = z} : Set _) then
          (outputDist (restrictFuncSub g B_in σ) y).toReal else 0))
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : y ∈ ({y | (weight y : ℤ) = z} : Set _)
      · simp only [hy, ↓reduceIte, _root_.PMF.bind_apply, tsum_fintype]
        rw [ENNReal.toReal_sum (fun _ _ =>
          ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _))]
        congr 1; ext σ; exact ENNReal.toReal_mul
      · simp [hy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [← Finset.mul_sum, toOuterMeasure_apply_toReal]
    congr 1; exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
  -- For each `σ : B_in → Bool` and `v : R_good`, define the neighborhood weight PMF in `Fin (T_llt
  -- + 1)`.
  let eR : Fin r' ≃ R_good := Fintype.equivOfCardEq (by simp [r'])
  let wtN : (B_in → Bool) → (i : Fin r') → (I_v (eR i).1 → Bool) → Fin (T_llt + 1) :=
    fun σ i lam =>
      ⟨∑ u ∈ N (eR i).1,
        (g (fun j => if hB : j ∈ B_in then σ ⟨j, hB⟩
          else if hI : j ∈ I_v (eR i).1 then lam ⟨j, hI⟩ else false) u).toNat, by
        have hle1 : (∑ u ∈ N (eR i).1,
            (g (fun j => if hB : j ∈ B_in then σ ⟨j, hB⟩
              else if hI : j ∈ I_v (eR i).1 then lam ⟨j, hI⟩ else false) u).toNat) ≤
            (N (eR i).1).card := by
          calc
            _ ≤ ∑ _u ∈ N (eR i).1, 1 := Finset.sum_le_sum (fun u _ => by cases g _ u <;> simp)
            _ = (N (eR i).1).card := by simp
        have hle2 := hNcard (eR i).1 (eR i).2
        omega⟩
  let p_σ : (B_in → Bool) → Fin r' → PMF (Fin (T_llt + 1)) :=
    fun σ i => (uniformOfFintype (I_v (eR i).1 → Bool)).map (wtN σ i)
  -- For fixed `σ`, the weight of `restrictFuncSub g B_in σ x` equals `c_σ + ∑ i, wtN σ i
  -- (x|_{I_i})`.
  let U_out : Finset (Fin n) := R_good.biUnion N
  let constWt : (B_in → Bool) → ℕ := fun σ =>
    ∑ u ∈ Finset.univ \ U_out,
      (g (fun j => if hB : j ∈ B_in then σ ⟨j, hB⟩ else false) u).toNat
  have hwt_split : ∀ (σ : B_in → Bool) (z : ℤ),
      ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure {y | (weight y : ℤ) = z}).toReal =
      ((pi (p_σ σ)).toOuterMeasure
        {ω | (∑ i : Fin r', ((ω i).1 : ℤ)) = z - (constWt σ : ℤ)}).toReal := by
    intro σ z
    -- Bijection `BitString m ≃ (∀ i : Fin r', I_v (eR i).1 → Bool) × (B_in → Bool)`.
    let eIn : BitString m ≃ (∀ i : Fin r', I_v (eR i).1 → Bool) × (B_in → Bool) :=
      { toFun := fun x => (fun i j => x j.1, fun j => x j.1)
        invFun := fun p j =>
          if hB : j ∈ B_in then p.2 ⟨j, hB⟩
          else
            have hjC : j ∈ C_in := by
              by_contra hnot
              exact hB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩)
            have hex : ∃ i : Fin r', j ∈ I_v (eR i).1 := by
              obtain ⟨v, hvR, hjv⟩ := Finset.mem_biUnion.mp hjC
              exact ⟨eR.symm ⟨v, hvR⟩, by simpa using hjv⟩
            p.1 (Classical.choose hex) ⟨j, Classical.choose_spec hex⟩
        left_inv := fun x => by
          ext j
          by_cases hB : j ∈ B_in
          · simp [hB]
          · simp [hB]
        right_inv := fun ⟨a, b⟩ => by
          refine Prod.ext ?_ ?_
          · funext i j
            have hnotB : j.1 ∉ B_in := Finset.disjoint_right.mp (hBI_disj _ (eR i).2) j.2
            simp only [hnotB, ↓reduceDIte]
            have hjC : j.1 ∈ C_in := Finset.mem_biUnion.mpr ⟨(eR i).1, (eR i).2, j.2⟩
            have hex : ∃ k : Fin r', j.1 ∈ I_v (eR k).1 := ⟨i, j.2⟩
            have hch : Classical.choose hex = i := by
              by_contra hne
              have hne1 : (eR (Classical.choose hex)).1 ≠ (eR i).1 :=
                fun h => hne (eR.injective (Subtype.ext h))
              exact Finset.disjoint_left.mp
                (hI_disj _ (eR (Classical.choose hex)).2 _ (eR i).2 hne1)
                (Classical.choose_spec hex) j.2
            have hdep : ∀ (k : Fin r') (hk : j.1 ∈ I_v (eR k).1), k = i →
                a k ⟨j.1, hk⟩ = a i j := by rintro k hk rfl; rfl
            exact hdep (Classical.choose hex) (Classical.choose_spec hex) hch
          · funext j; simp [j.2] }
    have hwt_eval : ∀ x : BitString m,
        weight (restrictFuncSub g B_in σ x) =
        constWt σ + ∑ i : Fin r', (wtN σ i (fun j => x j.1)).1 := by
      intro x
      rw [weight_eq_sum_toNat, ← Finset.sum_sdiff (Finset.subset_univ U_out)]
      congr 1
      · refine Finset.sum_congr rfl (fun u hu => ?_)
        have hu_notU : u ∉ U_out := (Finset.mem_sdiff.mp hu).2
        congr 1
        rw [restrictFuncSub_eq_restrictFunc]
        simp only [restrictFunc_apply]
        refine eq_of_eq_on_depInputs g (fun j hj => ?_)
        have hjB : j ∈ B_in := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, ?_⟩
          intro hjC
          obtain ⟨v, hvR, hjv⟩ := Finset.mem_biUnion.mp hjC
          have hu_notN : u ∉ N v := fun h => hu_notU (Finset.mem_biUnion.mpr ⟨v, hvR, h⟩)
          exact Finset.disjoint_left.mp (hN_out v hvR u hu_notN) hj hjv
        simp [Finset.piecewise, hjB]
      · rw [show U_out = R_good.biUnion N from rfl,
          Finset.sum_biUnion (fun u hu v hv hne => (hN_nonadj u hu v hv hne).1)]
        rw [← Finset.sum_coe_sort R_good (fun v => ∑ u ∈ N v, (restrictFuncSub g B_in σ x u).toNat)]
        refine (Fintype.sum_equiv eR (fun i => (wtN σ i (fun j => x j.1)).1)
            (fun v : R_good => ∑ u ∈ N v.1, (restrictFuncSub g B_in σ x u).toNat) ?_).symm
        intro i
        refine Finset.sum_congr rfl (fun u hu => ?_)
        congr 1
        rw [restrictFuncSub_eq_restrictFunc]
        simp only [restrictFunc_apply]
        refine eq_of_eq_on_depInputs g (fun j hj => ?_)
        rcases Finset.mem_union.mp (hdepN (eR i).1 (eR i).2 u hu hj) with hB | hI
        · simp [Finset.piecewise, hB]
        · have hnotB : j ∉ B_in := Finset.disjoint_right.mp (hBI_disj _ (eR i).2) hI
          simp [Finset.piecewise, hnotB, hI]
    -- Show `pi (p_σ σ)` equals the pushforward of `uniformOfFintype (BitString m)` under `x ↦ (wtN
    -- σ i (x|_{I_i}))_i`.
    have hmap_pi : (uniformOfFintype (BitString m)).map
        (fun x (i : Fin r') => wtN σ i (fun j => x j.1)) = pi (p_σ σ) := by
      ext ω
      rw [_root_.PMF.map_apply, tsum_fintype, pi_apply]
      have hsum := Fintype.sum_equiv eIn
        (fun x => @ite ℝ≥0∞ (ω = fun i => wtN σ i (fun j => x j.1)) (Classical.propDecidable _)
          (uniformOfFintype (BitString m) x) 0)
        (fun p => if ω = fun i => wtN σ i (p.1 i) then
          ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0)
        (fun x => by simp [eIn, uniformOfFintype_apply])
      rw [hsum, Fintype.sum_prod_type]
      have hcard_e : Fintype.card (BitString m) =
          (∏ i : Fin r', Fintype.card (I_v (eR i).1 → Bool)) * Fintype.card (B_in → Bool) := by
        rw [Fintype.card_congr eIn, Fintype.card_prod, Fintype.card_pi]
      have hinner : ∀ a : ∀ i : Fin r', I_v (eR i).1 → Bool,
          (∑ _b : B_in → Bool,
            if ω = fun i => wtN σ i (a i) then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0) =
          ∏ i : Fin r',
            @ite ℝ≥0∞ (ω i = wtN σ i (a i)) (Classical.propDecidable _)
              (uniformOfFintype (I_v (eR i).1 → Bool) (a i)) 0 := by
        intro a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hiff : (ω = fun i => wtN σ i (a i)) ↔ ∀ i : Fin r', ω i = wtN σ i (a i) :=
          funext_iff
        by_cases h : ∀ i : Fin r', ω i = wtN σ i (a i)
        · rw [ite_eq_left_iff.mpr (fun hc => absurd (hiff.mpr h) hc), hcard_e, Nat.cast_mul,
            Nat.cast_prod]
          have hne0_p : (∏ i : Fin r', (Fintype.card (I_v (eR i).1 → Bool) : ℝ≥0∞)) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro i _; exact_mod_cast (Fintype.card_pos (α := I_v (eR i).1 → Bool)).ne'
          have htop_p : (∏ i : Fin r', (Fintype.card (I_v (eR i).1 → Bool) : ℝ≥0∞)) ≠ ⊤ :=
            ENNReal.prod_ne_top (fun _ _ => ENNReal.natCast_ne_top _)
          rw [ENNReal.mul_inv (Or.inl hne0_p) (Or.inl htop_p),
            mul_comm ((∏ i : Fin r', (Fintype.card (I_v (eR i).1 → Bool) : ℝ≥0∞))⁻¹), ← mul_assoc,
            ENNReal.mul_inv_cancel (by exact_mod_cast (Fintype.card_pos (α := B_in → Bool)).ne')
              (ENNReal.natCast_ne_top _), one_mul, ENNReal.prod_inv_distrib]
          · refine Finset.prod_congr rfl (fun i _ => by simp [h i, uniformOfFintype_apply])
          · intro _ _ _ _ _; exact Or.inr (ENNReal.natCast_ne_top _)
        · rw [ite_eq_right_iff.mpr (fun hc => absurd (hiff.mp hc) h), mul_zero]
          push Not at h; obtain ⟨i₀, hi₀⟩ := h
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
      simp_rw [hinner]
      rw [← Fintype.prod_sum (fun i a =>
        @ite ℝ≥0∞ (ω i = wtN σ i a) (Classical.propDecidable _)
          (uniformOfFintype (I_v (eR i).1 → Bool) a) 0)]
      refine Finset.prod_congr rfl (fun i _ => by simp [p_σ, _root_.PMF.map_apply, tsum_fintype])
    rw [← hmap_pi, outputDist_toOuterMeasure,
      _root_.PMF.toOuterMeasure_map_apply]
    congr 2
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hwt_eval x, Nat.cast_add, Nat.cast_sum]
    omega
  -- Define the good/fluid condition on `σ : B_in → Bool`:
  -- For each `s` in `{2..T_llt}` (if `γ ≠ 1/2`) or `{3..T_llt}` (if `γ = 1/2`),
  -- define indicator `E_s(i, σ) = 1` iff `maxModProb (p_σ σ i) s < 1`.
  let sMin : ℕ := if γ = 1 / 2 then 3 else 2
  have hsMin_cond : ∀ s : ℕ, sMin ≤ s → 3 ≤ s ∨ (2 ≤ s ∧ γ ≠ 1 / 2) := by
    intro s hs
    by_cases hhalf : γ = 1 / 2
    · simp only [sMin, hhalf, ↓reduceIte] at hs; exact Or.inl hs
    · simp only [sMin, hhalf, ↓reduceIte] at hs; exact Or.inr ⟨hs, hhalf⟩
  -- Key property A: if `maxModProb (p_σ σ i) s < 1`, then `1 - maxModProb (p_σ σ i) s ≥ 1 / 2^d`.
  have hgran_mod : ∀ (σ : B_in → Bool) (i : Fin r') (s : ℕ), 1 ≤ s →
      maxModProb (p_σ σ i) s < 1 → 1 / (2 : ℝ) ^ d ≤ 1 - maxModProb (p_σ σ i) s := by
    intro σ i s hs1 hlt
    have hcardI : (I_v (eR i).1).card ≤ d := hg (eR i).1
    have hmod_le : maxModProb (p_σ σ i) s ≤ 1 - 1 / (2 : ℝ) ^ d := by
      rw [maxModProb_le_iff hs1]
      intro r
      have hlt_r : ((p_σ σ i).toOuterMeasure {u | u.1 % s = r.1}).toReal < 1 :=
        lt_of_le_of_lt (le_maxModProb hs1 _ r) hlt
      rw [show p_σ σ i = (uniformOfFintype (I_v (eR i).1 → Bool)).map (wtN σ i) from rfl,
        _root_.PMF.toOuterMeasure_map_apply, toOuterMeasure_uniformOfFintype_toReal] at hlt_r ⊢
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hlt_r ⊢
      set cnt : ℕ := (Finset.univ.filter (fun lam : I_v (eR i).1 → Bool =>
        (wtN σ i lam).1 % s = r.1)).card
      have hcard_tot : Fintype.card (I_v (eR i).1 → Bool) = 2 ^ (I_v (eR i).1).card := by simp
      have hcnt_lt : cnt < 2 ^ (I_v (eR i).1).card := by
        by_contra hge
        have hge' : 2 ^ (I_v (eR i).1).card ≤ cnt := by omega
        have h1 : (1 : ℝ) ≤ (cnt : ℝ) / (Fintype.card (I_v (eR i).1 → Bool) : ℝ) := by
          rw [hcard_tot, one_le_div (by positivity)]; exact_mod_cast hge'
        linarith
      have hcnt_le : (cnt : ℝ) ≤ (2 : ℝ) ^ (I_v (eR i).1).card - 1 := by
        have : cnt + 1 ≤ 2 ^ (I_v (eR i).1).card := by omega
        have hr : (cnt : ℝ) + 1 ≤ (2 : ℝ) ^ (I_v (eR i).1).card := by exact_mod_cast this
        linarith
      have hpow_le : (2 : ℝ) ^ (I_v (eR i).1).card ≤ (2 : ℝ) ^ d :=
        pow_le_pow_right₀ (by norm_num) hcardI
      calc
        (cnt : ℝ) / (Fintype.card (I_v (eR i).1 → Bool) : ℝ)
            ≤ ((2 : ℝ) ^ (I_v (eR i).1).card - 1) / (2 : ℝ) ^ (I_v (eR i).1).card := by
              rw [hcard_tot, Nat.cast_pow, Nat.cast_ofNat]
              exact div_le_div_of_nonneg_right hcnt_le (by positivity)
        _ = 1 - 1 / (2 : ℝ) ^ (I_v (eR i).1).card := by field_simp
        _ ≤ 1 - 1 / (2 : ℝ) ^ d := by
              have hposI : (0 : ℝ) < (2 : ℝ) ^ (I_v (eR i).1).card := by positivity
              have := one_div_le_one_div_of_le hposI hpow_le
              linarith
    linarith
  -- Key property B: for each `i` and `s ≥ sMin`, `wtN σ i` depends ONLY on
  -- `B_i = (N (eR i).1).biUnion (depInputs g) ∩ B_in`, which has size `≤ d * t` and is pairwise
  -- disjoint across `i`, and by `clm_X_i_weight_fixed` there exists `σ_i` with `maxModProb < 1`,
  -- so `Pr_σ[maxModProb (p_σ σ i) s < 1] ≥ 1 / 2^(d * t)`.
  let B_i : Fin r' → Finset (Fin m) := fun i => (N (eR i).1).biUnion (depInputs g) ∩ B_in
  have hBi_sub : ∀ i : Fin r', B_i i ⊆ B_in := fun i => Finset.inter_subset_right
  have hBi_card : ∀ i : Fin r', (B_i i).card ≤ d * t := by
    intro i
    calc
      (B_i i).card ≤ ((N (eR i).1).biUnion (depInputs g)).card :=
        Finset.card_le_card Finset.inter_subset_left
      _ ≤ ∑ u ∈ N (eR i).1, (depInputs g u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ N (eR i).1, d := Finset.sum_le_sum (fun u _ => hg u)
      _ = (N (eR i).1).card * d := by simp
      _ ≤ t * d := Nat.mul_le_mul_right d (hNcard (eR i).1 (eR i).2)
      _ = d * t := Nat.mul_comm t d
  have hBi_disj : ∀ i₁ i₂ : Fin r', i₁ ≠ i₂ → Disjoint (B_i i₁) (B_i i₂) := by
    intro i₁ i₂ hne
    have hne1 : (eR i₁).1 ≠ (eR i₂).1 := fun h => hne (eR.injective (Subtype.ext h))
    exact (hN_nonadj _ (eR i₁).2 _ (eR i₂).2 hne1).2.mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hwtN_congr : ∀ (i : Fin r') (σ₁ σ₂ : B_in → Bool),
      (∀ j : Fin m, ∀ hj : j ∈ B_i i, σ₁ ⟨j, hBi_sub i hj⟩ = σ₂ ⟨j, hBi_sub i hj⟩) →
      p_σ σ₁ i = p_σ σ₂ i := by
    intro i σ₁ σ₂ heq
    simp only [p_σ]; congr 1; funext lam; apply Fin.ext
    refine Finset.sum_congr rfl (fun u hu => ?_)
    congr 1
    refine eq_of_eq_on_depInputs g (fun j hj => ?_)
    by_cases hjB : j ∈ B_in
    · have hjBi : j ∈ B_i i :=
        Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, hj⟩, hjB⟩
      simp only [hjB, ↓reduceDIte]
      exact heq j hjBi
    · simp [hjB]
  -- Chernoff bound for a single `s` with `sMin ≤ s ≤ T_llt`.
  let Bad_s : ℕ → Set (B_in → Bool) := fun s =>
    {σ | (∑ i : Fin r', if maxModProb (p_σ σ i) s < 1 then (1 : ℝ) else 0) ≤
      (r' : ℝ) / (2 * (2 : ℝ) ^ (d * t))}
  have hchernoff_s : ∀ s : ℕ, sMin ≤ s → s ≤ T_llt →
      ((uniformOfFintype (B_in → Bool)).toOuterMeasure (Bad_s s)).toReal ≤
        Real.exp (-(r' : ℝ) / (8 * (2 : ℝ) ^ (d * t))) := by
    intro s hs_lo _
    have hs1 : 1 ≤ s := by rcases hsMin_cond s hs_lo with h | ⟨h, _⟩ <;> omega
    -- Factor `B_in → Bool` into `(∀ i : Fin r', B_i i → Bool) × (B_rem → Bool)`.
    let B_rem : Finset (Fin m) := B_in \ Finset.univ.biUnion B_i
    let eB : (B_in → Bool) ≃ (∀ i : Fin r', B_i i → Bool) × (B_rem → Bool) :=
      { toFun := fun σ => (fun i j => σ ⟨j.1, hBi_sub i j.2⟩,
          fun j => σ ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)
        invFun := fun p j =>
          if h : ∃ i : Fin r', j.1 ∈ B_i i then
            p.1 (Classical.choose h) ⟨j.1, Classical.choose_spec h⟩
          else p.2 ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, by
            rw [Finset.mem_biUnion]; rintro ⟨i, _, hji⟩; exact h ⟨i, hji⟩⟩⟩
        left_inv := fun σ => by
          ext j; by_cases h : ∃ i : Fin r', j.1 ∈ B_i i <;> simp [h]
        right_inv := fun ⟨a, b⟩ => by
          refine Prod.ext ?_ ?_
          · funext i j
            have hex : ∃ k : Fin r', j.1 ∈ B_i k := ⟨i, j.2⟩
            have hch : Classical.choose hex = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (hBi_disj _ _ hne) (Classical.choose_spec hex) j.2
            simp only [hex, ↓reduceDIte]
            have hdep : ∀ (k : Fin r') (hk : j.1 ∈ B_i k), k = i → a k ⟨j.1, hk⟩ = a i j := by
              rintro k hk rfl; rfl
            exact hdep (Classical.choose hex) (Classical.choose_spec hex) hch
          · funext j
            have hnot : ¬∃ k : Fin r', j.1 ∈ B_i k := by
              rintro ⟨k, hk⟩
              exact (Finset.mem_sdiff.mp j.2).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩)
            simp [hnot] }
    let extB : ∀ i : Fin r', (B_i i → Bool) → (B_in → Bool) := fun i τ j =>
      if hj : j.1 ∈ B_i i then τ ⟨j.1, hj⟩ else false
    let X_s : ∀ i : Fin r', (B_i i → Bool) → ℝ := fun i τ =>
      if maxModProb (p_σ (extB i τ) i) s < 1 then 1 else 0
    have hX_eq : ∀ (σ : B_in → Bool) (i : Fin r'),
        (if maxModProb (p_σ σ i) s < 1 then (1 : ℝ) else 0) = X_s i ((eB σ).1 i) := by
      intro σ i
      have hp : p_σ σ i = p_σ (extB i ((eB σ).1 i)) i :=
        hwtN_congr i σ _ (fun j hj => by simp [extB, eB, hj])
      simp [X_s, hp]
    -- Show `𝔼_{τ : B_i i → Bool} [X_s i τ] ≥ 1 / 2^(d * t)` via `clm_X_i_weight_fixed`.
    have hmean_i : ∀ i : Fin r',
        1 / (2 : ℝ) ^ (d * t) ≤
          ∑ τ : B_i i → Bool, (uniformOfFintype (B_i i → Bool) τ).toReal * X_s i τ := by
      intro i
      obtain ⟨σ₀, lam₁, lam₂, hne_mod⟩ := clm_X_i_weight_fixed g (eR i).1 (N (eR i).1)
        (hself _ (eR i).2) B_in (hBI_disj _ (eR i).2) (hdepN _ (eR i).2) hγ0 hγ1
        (hgood _ (eR i).2) (hsMin_cond s hs_lo)
      let τ₀ : B_i i → Bool := fun j => σ₀ ⟨j.1, hBi_sub i j.2⟩
      have hlt_τ₀ : maxModProb (p_σ (extB i τ₀) i) s < 1 := by
        have hp_eq : p_σ (extB i τ₀) i = p_σ σ₀ i :=
          hwtN_congr i _ σ₀ (fun j hj => by simp [extB, τ₀, hj])
        rw [hp_eq, maxModProb_lt_iff hs1]
        intro r
        rw [show p_σ σ₀ i = (uniformOfFintype (I_v (eR i).1 → Bool)).map (wtN σ₀ i) from rfl,
          _root_.PMF.toOuterMeasure_map_apply, toOuterMeasure_uniformOfFintype_toReal]
        -- At least one of `lam₁, lam₂` does NOT have `wtN σ₀ i lam % s = r.1`.
        have hex_ne : ∃ lam : I_v (eR i).1 → Bool, (wtN σ₀ i lam).1 % s ≠ r.1 := by
          by_contra hall
          push Not at hall
          have h1 := hall lam₁
          have h2 := hall lam₂
          dsimp only [wtN] at h1 h2
          exact hne_mod (h1.trans h2.symm)
        obtain ⟨lam₀, hlam₀⟩ := hex_ne
        have hlt_card : (Finset.univ.filter (fun lam : I_v (eR i).1 → Bool =>
            (wtN σ₀ i lam).1 % s = r.1)).card < Fintype.card (I_v (eR i).1 → Bool) := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
            ?_⟩)
          intro heq
          have hmem : lam₀ ∈ Finset.univ.filter (fun lam : I_v (eR i).1 → Bool =>
              (wtN σ₀ i lam).1 % s = r.1) := by rw [heq]; exact Finset.mem_univ _
          exact hlam₀ (Finset.mem_filter.mp hmem).2
        rw [div_lt_one (by positivity)]
        have hfilt_eq : Finset.univ.filter (fun x : I_v (eR i).1 → Bool =>
            x ∈ wtN σ₀ i ⁻¹' {u : Fin (T_llt + 1) | (u : ℕ) % s = (r : ℕ)}) =
            Finset.univ.filter (fun lam : I_v (eR i).1 → Bool =>
              (wtN σ₀ i lam).1 % s = r.1) := by
          ext lam; simp
        rw [hfilt_eq]
        exact_mod_cast hlt_card
      have hsingle := Finset.single_le_sum
        (f := fun τ : B_i i → Bool => (uniformOfFintype (B_i i → Bool) τ).toReal * X_s i τ)
        (fun τ _ => mul_nonneg ENNReal.toReal_nonneg (by simp only [X_s]; split_ifs <;> norm_num))
        (Finset.mem_univ τ₀)
      have hX1 : X_s i τ₀ = 1 := by simp [X_s, hlt_τ₀]
      rw [hX1, mul_one, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat,
        ← one_div] at hsingle
      exact le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (hBi_card i))) hsingle
    -- Push forward `uniformOfFintype (B_in → Bool)` to `pi (fun i => uniformOfFintype (B_i i →
    -- Bool))`.
    have hmap_u : (uniformOfFintype (B_in → Bool)).map (fun σ => (eB σ).1) =
        pi (fun i : Fin r' => uniformOfFintype (B_i i → Bool)) := by
      ext a
      rw [_root_.PMF.map_apply, tsum_fintype, pi_apply]
      have hsum := Fintype.sum_equiv eB
        (fun σ => @ite ℝ≥0∞ (a = (eB σ).1) (Classical.propDecidable _)
          (uniformOfFintype (B_in → Bool) σ) 0)
        (fun p => if a = p.1 then ((Fintype.card (B_in → Bool) : ℝ≥0∞))⁻¹ else 0)
        (fun σ => by simp [uniformOfFintype_apply])
      rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          uniformOfFintype_apply]
        have hcard : Fintype.card (B_in → Bool) =
            (∏ i : Fin r', Fintype.card (B_i i → Bool)) * Fintype.card (B_rem → Bool) := by
          rw [Fintype.card_congr eB, Fintype.card_prod, Fintype.card_pi]
        rw [hcard, Nat.cast_mul, Nat.cast_prod]
        have hne0_p : (∏ i : Fin r', (Fintype.card (B_i i → Bool) : ℝ≥0∞)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro i _; exact_mod_cast (Fintype.card_pos (α := B_i i → Bool)).ne'
        have htop_p : (∏ i : Fin r', (Fintype.card (B_i i → Bool) : ℝ≥0∞)) ≠ ⊤ :=
          ENNReal.prod_ne_top (fun _ _ => ENNReal.natCast_ne_top _)
        rw [ENNReal.mul_inv (Or.inl hne0_p) (Or.inl htop_p),
          mul_comm ((∏ i : Fin r', (Fintype.card (B_i i → Bool) : ℝ≥0∞))⁻¹), ← mul_assoc,
          ENNReal.mul_inv_cancel (by exact_mod_cast (Fintype.card_pos (α := B_rem → Bool)).ne')
            (ENNReal.natCast_ne_top _), one_mul, ENNReal.prod_inv_distrib]
        intro _ _ _ _ _; exact Or.inr (ENNReal.natCast_ne_top _)
      · intro a' _ ha'; simp [Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    let μ_s : ℝ := ∑ i : Fin r', ∑ τ : B_i i → Bool,
      (uniformOfFintype (B_i i → Bool) τ).toReal * X_s i τ
    have hμ_ge : (r' : ℝ) / (2 : ℝ) ^ (d * t) ≤ μ_s := by
      calc
        (r' : ℝ) / (2 : ℝ) ^ (d * t) = ∑ _i : Fin r', 1 / (2 : ℝ) ^ (d * t) := by
          simp [div_eq_mul_inv]
        _ ≤ μ_s := Finset.sum_le_sum (fun i _ => hmean_i i)
    have hsub_ev : Bad_s s ⊆ (fun σ => (eB σ).1) ⁻¹'
        {ω | ∑ i : Fin r', X_s i (ω i) ≤ (1 - (1 / 2 : ℝ)) * μ_s} := by
      intro σ hσ
      simp only [Bad_s, Set.mem_preimage, Set.mem_ofPred_eq] at hσ ⊢
      have hrew : ∑ i : Fin r', X_s i ((eB σ).1 i) =
          ∑ i : Fin r', if maxModProb (p_σ σ i) s < 1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl (fun i _ => (hX_eq σ i).symm)
      rw [hrew]
      have hhalf : (r' : ℝ) / (2 * (2 : ℝ) ^ (d * t)) =
        (1 - (1 / 2 : ℝ)) * ((r' : ℝ) / (2 : ℝ) ^ (d * t)) := by
        ring
      nlinarith
    have hch := chernoff_lower (fun i : Fin r' => uniformOfFintype (B_i i → Bool)) X_s
      (fun i τ => by simp only [X_s]; split_ifs <;> simp) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((uniformOfFintype (B_in → Bool)).toOuterMeasure.mono hsub_ev)
    rw [← _root_.PMF.toOuterMeasure_map_apply, hmap_u] at hmono
    refine le_trans hmono (le_trans hch (Real.exp_le_exp.mpr ?_))
    have h1 : -((1 / 2 : ℝ) ^ 2 * μ_s) / 2 = -(μ_s / 8) := by ring
    have h2 : -(r' : ℝ) / (8 * (2 : ℝ) ^ (d * t)) = -(((r' : ℝ) / (2 : ℝ) ^ (d * t)) / 8) := by ring
    rw [h1, h2]
    linarith
  -- Fluid event: `σ` is fluid iff `σ ∉ Bad_s s` for every `s ∈ [sMin, T_llt]`.
  let BadAll : Set (B_in → Bool) := {σ | ∃ s : ℕ, sMin ≤ s ∧ s ≤ T_llt ∧ σ ∈ Bad_s s}
  have hBadAll_le : ((uniformOfFintype (B_in → Bool)).toOuterMeasure BadAll).toReal ≤
      (T_llt : ℝ) * Real.exp (-(r' : ℝ) / (8 * (2 : ℝ) ^ (d * t))) := by
    have hunion : ((uniformOfFintype (B_in → Bool)).toOuterMeasure BadAll).toReal ≤
        ∑ s ∈ Finset.Icc sMin T_llt,
          ((uniformOfFintype (B_in → Bool)).toOuterMeasure (Bad_s s)).toReal := by
      rw [toOuterMeasure_apply_toReal]
      simp_rw [toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun σ _ => ?_)
      by_cases hσ : σ ∈ BadAll
      · simp only [hσ, ↓reduceIte]
        obtain ⟨s₀, hs₀_lo, hs₀_hi, hs₀_mem⟩ := hσ
        have hsingle := Finset.single_le_sum
          (f := fun s => if σ ∈ Bad_s s then (uniformOfFintype (B_in → Bool) σ).toReal else 0)
          (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_Icc.mpr ⟨hs₀_lo, hs₀_hi⟩)
        simpa [hs₀_mem] using hsingle
      · simp only [hσ, ↓reduceIte]
        exact Finset.sum_nonneg (fun _ _ => by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    have hcard_Icc : ((Finset.Icc sMin T_llt).card : ℝ) ≤ (T_llt : ℝ) := by
      have : (Finset.Icc sMin T_llt).card ≤ T_llt := by
        rw [Nat.card_Icc]; have : 2 ≤ sMin := by simp only [sMin]; split_ifs <;> norm_num
        omega
      exact_mod_cast this
    calc
      ((uniformOfFintype (B_in → Bool)).toOuterMeasure BadAll).toReal
          ≤ ∑ s ∈ Finset.Icc sMin T_llt,
              ((uniformOfFintype (B_in → Bool)).toOuterMeasure (Bad_s s)).toReal := hunion
      _ ≤ ∑ _s ∈ Finset.Icc sMin T_llt, Real.exp (-(r' : ℝ) / (8 * (2 : ℝ) ^ (d * t))) :=
            Finset.sum_le_sum (fun s hs =>
              hchernoff_s s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2)
      _ = ((Finset.Icc sMin T_llt).card : ℝ) * Real.exp (-(r' : ℝ) / (8 * (2 : ℝ) ^ (d * t))) := by
            simp
      _ ≤ (T_llt : ℝ) * Real.exp (-(r' : ℝ) / (8 * (2 : ℝ) ^ (d * t))) :=
            mul_le_mul_of_nonneg_right hcard_Icc (Real.exp_nonneg _)
  -- For every fluid `σ ∉ BadAll`, apply `comp_llt_general` / `comp_llt_even`!
  let L_val : ℝ := 1 / (2 : ℝ) ^ (d * (t + 1) + 1)
  have hL_pos : 0 < L_val := by simp only [L_val]; positivity
  have hfluid_bound : ∀ σ : B_in → Bool, σ ∉ BadAll →
      |((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure {y | (weight y : ℤ) = w}).toReal -
        ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure
          {y | (weight y : ℤ) = w + Δ}).toReal| ≤
      ((Real.pi + 2 * (T_llt : ℝ) ^ 4) * (2 : ℝ) ^ (d * (t + 1) + 1)) * (|(Δ : ℝ)| / (r' : ℝ)) := by
    intro σ hσ_fluid
    rw [hwt_split σ w, hwt_split σ (w + Δ), show w + Δ - (constWt σ : ℤ) =
      (w - (constWt σ : ℤ)) + Δ by ring]
    have hvar : ∀ s : ℕ, sMin ≤ s → s ≤ T_llt →
        L_val * (r' : ℝ) ≤ ∑ i : Fin r', (1 - maxModProb (p_σ σ i) s) := by
      intro s hs_lo hs_hi
      have hnot_bad : σ ∉ Bad_s s := fun h => hσ_fluid ⟨s, hs_lo, hs_hi, h⟩
      simp only [Bad_s, Set.mem_ofPred_eq, not_le] at hnot_bad
      have hs1 : 1 ≤ s := by rcases hsMin_cond s hs_lo with h | ⟨h, _⟩ <;> omega
      have hpt : ∀ i : Fin r',
          (1 / (2 : ℝ) ^ d) * (if maxModProb (p_σ σ i) s < 1 then (1 : ℝ) else 0) ≤
          1 - maxModProb (p_σ σ i) s := by
        intro i
        by_cases hlt : maxModProb (p_σ σ i) s < 1
        · simp only [hlt, ↓reduceIte, mul_one]; exact hgran_mod σ i s hs1 hlt
        · simp only [hlt, ↓reduceIte, mul_zero]
          have hle1 : maxModProb (p_σ σ i) s ≤ 1 := maxModProb_le_one _ _
          linarith
      have hsum_ge := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
      rw [← Finset.mul_sum] at hsum_ge
      have hpow : (1 / (2 : ℝ) ^ d) * ((r' : ℝ) / (2 * (2 : ℝ) ^ (d * t))) = L_val * (r' : ℝ) := by
        simp only [L_val, mul_add, mul_one, pow_add, pow_one]; ring
      have hmul := mul_le_mul_of_nonneg_left hnot_bad.le (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ d)
      linarith
    have hrew_const : (Real.pi + 2 * (T_llt : ℝ) ^ 4) / L_val =
        (Real.pi + 2 * (T_llt : ℝ) ^ 4) * (2 : ℝ) ^ (d * (t + 1) + 1) := by
      simp only [L_val, div_div_eq_mul_div, div_one]
    by_cases hhalf : γ = 1 / 2
    · have heven : Even Δ := hΔ_cond.resolve_left (not_not.mpr hhalf)
      have hvar' : ∀ s : ℕ, 3 ≤ s → s ≤ T_llt →
          L_val * (r' : ℝ) ≤ ∑ i : Fin r', (1 - maxModProb (p_σ σ i) s) := by
        intro s hs3 hsT
        exact hvar s (by simp only [sMin, hhalf, ↓reduceIte]; exact hs3) hsT
      have hllt := comp_llt_even hr'1 hT3 (p_σ σ) hL_pos hvar' (w - (constWt σ : ℤ)) Δ heven
      rwa [hrew_const] at hllt
    · have hvar' : ∀ s : ℕ, 2 ≤ s → s ≤ T_llt →
          L_val * (r' : ℝ) ≤ ∑ i : Fin r', (1 - maxModProb (p_σ σ i) s) := by
        intro s hs2 hsT
        exact hvar s (by simp only [sMin, hhalf, ↓reduceIte]; exact hs2) hsT
      have hllt := comp_llt_general hr'1 (by omega) (p_σ σ) hL_pos hvar' (w - (constWt σ : ℤ)) Δ
      have hle_c : (Real.pi / 2 + 2 * (T_llt : ℝ) ^ 4) / L_val ≤
          (Real.pi + 2 * (T_llt : ℝ) ^ 4) / L_val :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hL_pos.le
      refine le_trans hllt ?_
      rw [← hrew_const]
      exact mul_le_mul_of_nonneg_right hle_c (by positivity)
  -- Average over `σ : B_in → Bool`!
  rw [hdecomp w, hdecomp (w + Δ), ← Finset.sum_sub_distrib]
  have hsum1 : ∑ σ : B_in → Bool, (uniformOfFintype (B_in → Bool) σ).toReal = 1 := by
    have h := _root_.PMF.tsum_coe (uniformOfFintype (B_in → Bool))
    rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
  have htri : |∑ σ : B_in → Bool, ((uniformOfFintype (B_in → Bool) σ).toReal *
        ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure {y | (weight y : ℤ) = w}).toReal -
        (uniformOfFintype (B_in → Bool) σ).toReal *
        ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure
          {y | (weight y : ℤ) = w + Δ}).toReal)| ≤
      ∑ σ : B_in → Bool, (uniformOfFintype (B_in → Bool) σ).toReal *
        |((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure {y | (weight y : ℤ) = w}).toReal -
          ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure
            {y | (weight y : ℤ) = w + Δ}).toReal| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_of_eq (Finset.sum_congr rfl (fun σ _ => ?_)))
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine le_trans htri ?_
  let B_const : ℝ := ((Real.pi + 2 * (T_llt : ℝ) ^ 4) * (2 : ℝ) ^ (d * (t + 1) + 1)) *
    (|(Δ : ℝ)| / (r' : ℝ))
  have hterm_le : ∀ σ : B_in → Bool,
      (uniformOfFintype (B_in → Bool) σ).toReal *
        |((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure {y | (weight y : ℤ) = w}).toReal -
          ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure
            {y | (weight y : ℤ) = w + Δ}).toReal| ≤
      (if σ ∈ BadAll then (uniformOfFintype (B_in → Bool) σ).toReal else 0) +
        (uniformOfFintype (B_in → Bool) σ).toReal * B_const := by
    intro σ
    by_cases hσ : σ ∈ BadAll
    · simp only [hσ, ↓reduceIte]
      have habs1 : |((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure
            {y | (weight y : ℤ) = w}).toReal -
          ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure
            {y | (weight y : ℤ) = w + Δ}).toReal| ≤ 1 := by
        have h1 : 0 ≤ ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure
            {y | (weight y : ℤ) = w}).toReal := ENNReal.toReal_nonneg
        have huniv : ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure Set.univ).toReal =
            1 := by
          rw [toOuterMeasure_apply_toReal]
          have h := _root_.PMF.tsum_coe (outputDist (restrictFuncSub g B_in σ))
          rw [tsum_fintype] at h
          have h' := congrArg ENNReal.toReal h
          rw [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _),
            ENNReal.toReal_one] at h'
          simpa using h'
        have h2 : ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure
            {y | (weight y : ℤ) = w}).toReal ≤ 1 := by
          have hle := ENNReal.toReal_mono (toOuterMeasure_ne_top _ Set.univ)
            ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure.mono
              (Set.subset_univ {y : BitString n | (weight y : ℤ) = w}))
          exact le_trans hle huniv.le
        have h3 : 0 ≤ ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure
            {y | (weight y : ℤ) = w + Δ}).toReal := ENNReal.toReal_nonneg
        have h4 : ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure
            {y | (weight y : ℤ) = w + Δ}).toReal ≤ 1 := by
          have hle := ENNReal.toReal_mono (toOuterMeasure_ne_top _ Set.univ)
            ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure.mono
              (Set.subset_univ {y : BitString n | (weight y : ℤ) = w + Δ}))
          exact le_trans hle huniv.le
        rw [abs_le]; constructor <;> linarith
      have hmul := mul_le_mul_of_nonneg_left habs1
        (ENNReal.toReal_nonneg (a := uniformOfFintype (B_in → Bool) σ))
      have hBnn : 0 ≤ (uniformOfFintype (B_in → Bool) σ).toReal * B_const :=
        mul_nonneg ENNReal.toReal_nonneg (by simp only [B_const]; positivity)
      linarith
    · simp only [hσ, ↓reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_left (hfluid_bound σ hσ) ENNReal.toReal_nonneg
  calc
    ∑ σ : B_in → Bool, (uniformOfFintype (B_in → Bool) σ).toReal *
        |((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure {y | (weight y : ℤ) = w}).toReal -
          ((outputDist (restrictFuncSub g B_in σ)).toOuterMeasure
            {y | (weight y : ℤ) = w + Δ}).toReal|
        ≤ ∑ σ : B_in → Bool,
            ((if σ ∈ BadAll then (uniformOfFintype (B_in → Bool) σ).toReal else 0) +
              (uniformOfFintype (B_in → Bool) σ).toReal * B_const) :=
          Finset.sum_le_sum (fun σ _ => hterm_le σ)
    _ = ((uniformOfFintype (B_in → Bool)).toOuterMeasure BadAll).toReal + B_const := by
          rw [Finset.sum_add_distrib, ← toOuterMeasure_apply_toReal, ← Finset.sum_mul, hsum1,
            one_mul]
    _ ≤ (T_llt : ℝ) * Real.exp (-(r' : ℝ) / (8 * (2 : ℝ) ^ (d * t))) + B_const := by
          linarith [hBadAll_le]

/-- Coordinate marginal of a product PMF `pi p` equals `p i`. -/
private theorem coordMarginal_pi_eq {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (i : ι) :
    coordMarginal (pi p) i = p i := by
  classical
  let _ : ∀ j, Fintype (α j) := fun j => Fintype.ofFinite (α j)
  ext a
  rw [coordMarginal_apply]
  let e : (∀ j, α j) ≃ α i × (∀ j : {j : ι // j ≠ i}, α j.1) :=
    { toFun := fun x => (x i, fun j => x j.1)
      invFun := fun q j => if h : j = i then h ▸ q.1 else q.2 ⟨j, h⟩
      left_inv := fun x => by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨b, r⟩ => Prod.ext (by simp) (by funext j; simp [j.2]) }
  have hsum : (∑ x : ∀ j, α j,
        @ite ℝ≥0∞ (a = x i) (Classical.propDecidable _) (pi p x) 0) =
      ∑ q : α i × (∀ j : {j : ι // j ≠ i}, α j.1),
        if a = q.1 then pi p (e.symm q) else 0 := by
    refine Fintype.sum_equiv e _ _ (fun x => ?_)
    rw [Equiv.symm_apply_apply]
    simp only [e, Equiv.coe_fn_mk]
  rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [↓reduceIte]
    have hsplit : ∀ r : ∀ j : {j : ι // j ≠ i}, α j.1,
        pi p (e.symm (a, r)) = p i a * ∏ j : {j : ι // j ≠ i}, p j.1 (r j) := by
      intro r
      rw [pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by simp [e, (Finset.mem_erase.mp hj).1])
    simp_rw [hsplit, ← Finset.mul_sum, ← Fintype.prod_sum]
    have hone : ∀ j : {j : ι // j ≠ i}, ∑ b : α j.1, p j.1 b = 1 :=
      fun j => by simpa [tsum_fintype] using _root_.PMF.tsum_coe (p j.1)
    rw [Finset.prod_eq_one (fun j _ => hone j), mul_one]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Distance lower bound for a single bad restricted function `fρ` whose neighborhoods fail to match
`pi (biasedBit γ)` on a subset `R_bad` of pairwise non-adjacent neighborhoods. -/
private theorem bad_restrict_dist_ge {m n d t : ℕ}
    (fρ : BitString m → BitString n) (hfρ : IsLocal d fρ)
    (a : Fin (2 ^ d + 1)) {γ : ℝ} (hγ_eq : γ = (a : ℝ) / (2 : ℝ) ^ d)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (R_bad : Finset (Fin n)) (hRbad_ne : R_bad.Nonempty)
    (N : Fin n → Finset (Fin n))
    (hnb_card : ∀ v ∈ R_bad, (N v).card ≤ t)
    (hN_disj : ∀ u ∈ R_bad, ∀ v ∈ R_bad, u ≠ v → Disjoint (N u) (N v))
    (hN_in_disj : ∀ u ∈ R_bad, ∀ v ∈ R_bad, u ≠ v →
      Disjoint ((N u).biUnion (depInputs fρ)) ((N v).biUnion (depInputs fρ)))
    (hbad : ∀ v ∈ R_bad,
      marginal (outputDist fρ) (N v) ≠ pi (fun _ : N v => biasedBit γ hγ0.le hγ1.le))
    (D : PMF (BitString n)) {ν₀ : ℝ} (hν₀_pos : 0 < ν₀)
    (hdom : ∀ x : BitString n, ν₀ * (D x).toReal ≤ (biasedProduct n γ hγ0.le hγ1.le x).toReal) :
    1 - 2 * Real.exp (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * (R_bad.card : ℝ)) / 2) / ν₀ ≤
      dist (outputDist fρ) D := by
  classical
  let eRb : Fin R_bad.card ≃ R_bad := Fintype.equivOfCardEq (by simp)
  let proj : BitString n → ∀ i : Fin R_bad.card, N (eRb i).1 → Bool :=
    fun y i => (N (eRb i).1).restrict y
  let P' := (outputDist fρ).map proj
  let Q' := D.map proj
  let W' := (biasedProduct n γ hγ0.le hγ1.le).map proj
  have hcastL : ∀ (a b : R_bad) (h : a = b) (z : ∀ v : R_bad, N v.1 → Bool),
      cast (by rw [h] : (N a.1 → Bool) = (N b.1 → Bool)) (z a) = z b := by
    rintro a _ rfl z; rfl
  have hcastR : ∀ (i₁ i₂ : Fin R_bad.card) (h : i₁ = i₂)
      (h' : (N (eRb i₁).1 → Bool) = (N (eRb i₂).1 → Bool))
      (y : ∀ i : (Finset.univ : Finset (Fin R_bad.card)), N (eRb i.1).1 → Bool),
      cast h' (y ⟨i₁, Finset.mem_univ _⟩) = y ⟨i₂, Finset.mem_univ _⟩ := by
    rintro i₁ _ rfl _ y; rfl
  let eF : (∀ v : R_bad, N v.1 → Bool) ≃
      (∀ i : (Finset.univ : Finset (Fin R_bad.card)), N (eRb i.1).1 → Bool) :=
    { toFun := fun z i => z (eRb i.1)
      invFun := fun y v =>
        cast (by rw [Equiv.apply_symm_apply]) (y ⟨eRb.symm v, Finset.mem_univ _⟩)
      left_inv := fun z => funext fun v => hcastL _ v (eRb.apply_symm_apply v) z
      right_inv := fun y => funext fun ⟨i, _⟩ => hcastR _ i (eRb.symm_apply_apply i) _ y }
  have hP'_prod : IsProductDist (marginal P' Finset.univ) := by
    have h1 := map_blocks_outputDist_isProduct fρ R_bad N hN_in_disj
    rw [isProductDist_iff] at h1 ⊢
    ext ω
    have hproj_eq : marginal P' Finset.univ =
        ((outputDist fρ).map (fun y (v : R_bad) => (N v.1).restrict y)).map
          (fun z (i : (Finset.univ : Finset (Fin R_bad.card))) => z (eRb i.1)) := by
      simp only [P', marginal_map_eq, _root_.PMF.map_comp]; rfl
    have hcoord_eq : ∀ i : (Finset.univ : Finset (Fin R_bad.card)),
        coordMarginal (marginal P' Finset.univ) i =
        coordMarginal ((outputDist fρ).map (fun y (v : R_bad) => (N v.1).restrict y)) (eRb i.1)
          := by
      intro i; rw [coordMarginal_marginal]; simp only [P', coordMarginal_map]; rfl
    rw [pi_apply]
    simp_rw [hcoord_eq]
    rw [hproj_eq, h1, _root_.PMF.map_apply, tsum_eq_single (eF.symm ω)]
    · simp only [show (fun i : (Finset.univ : Finset (Fin R_bad.card)) =>
        eF.symm ω (eRb i.1)) = ω from eF.apply_symm_apply ω, ↓reduceIte, pi_apply]
      symm
      refine Finset.prod_bij (fun i _ => eRb i.1) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Subtype.ext (eRb.injective h))
        (fun v _ => ⟨⟨eRb.symm v, Finset.mem_univ _⟩, Finset.mem_univ _, eRb.apply_symm_apply v⟩)
        (fun i _ => by
          rw [coordMarginal_pi_eq,
            show eF.symm ω (eRb i.1) = ω i from congrFun (eF.apply_symm_apply ω) i])
    · intro z hz
      have hne : ω ≠ (fun i : (Finset.univ : Finset (Fin R_bad.card)) => z (eRb i.1)) :=
        fun h => hz (by rw [show ω = eF z from h, Equiv.symm_apply_apply])
      simp only [hne, ↓reduceIte]
  have hW'_prod : IsProductDist (marginal W' Finset.univ) := by
    have h1 := map_blocks_biasedProduct_eq_pi hγ0.le hγ1.le R_bad N hN_disj
    rw [isProductDist_iff]
    ext ω
    have hproj_eq : marginal W' Finset.univ =
        ((biasedProduct n γ hγ0.le hγ1.le).map (fun y (v : R_bad) => (N v.1).restrict y)).map
          (fun z (i : (Finset.univ : Finset (Fin R_bad.card))) => z (eRb i.1)) := by
      simp only [W', marginal_map_eq, _root_.PMF.map_comp]; rfl
    have hcoord_eq : ∀ i : (Finset.univ : Finset (Fin R_bad.card)),
        coordMarginal (marginal W' Finset.univ) i =
        pi (fun _ : N (eRb i.1).1 => biasedBit γ hγ0.le hγ1.le) := by
      intro i
      have hc : coordMarginal (marginal W' Finset.univ) i =
          coordMarginal ((biasedProduct n γ hγ0.le hγ1.le).map
            (fun y (v : R_bad) => (N v.1).restrict y)) (eRb i.1) := by
        rw [coordMarginal_marginal]; simp only [W', coordMarginal_map]; rfl
      rw [hc, h1, coordMarginal_pi_eq]
    rw [pi_apply]
    simp_rw [hcoord_eq]
    rw [hproj_eq, h1, _root_.PMF.map_apply, tsum_eq_single (eF.symm ω)]
    · simp only [show (fun i : (Finset.univ : Finset (Fin R_bad.card)) =>
        eF.symm ω (eRb i.1)) = ω from eF.apply_symm_apply ω, ↓reduceIte, pi_apply]
      symm
      refine Finset.prod_bij (fun i _ => eRb i.1) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Subtype.ext (eRb.injective h))
        (fun v _ => ⟨⟨eRb.symm v, Finset.mem_univ _⟩, Finset.mem_univ _, eRb.apply_symm_apply v⟩)
        (fun i _ => by rw [show eF.symm ω (eRb i.1) = ω i from congrFun (eF.apply_symm_apply ω) i])
    · intro z hz
      have hne : ω ≠ (fun i : (Finset.univ : Finset (Fin R_bad.card)) => z (eRb i.1)) :=
        fun h => hz (by rw [show ω = eF z from h, Equiv.symm_apply_apply])
      simp only [hne, ↓reduceIte]
  have hdiff_coord : ∀ i ∈ (Finset.univ : Finset (Fin R_bad.card)),
      1 / (2 : ℝ) ^ (t * d) ≤ dist (coordMarginal P' i) (coordMarginal W' i) := by
    intro i _
    have hPi : coordMarginal P' i = marginal (outputDist fρ) (N (eRb i).1) := by
      simp only [P', coordMarginal_map, outputDist_map, marginal_outputDist]; rfl
    have hWi : coordMarginal W' i = pi (fun _ : N (eRb i).1 => biasedBit γ hγ0.le hγ1.le) := by
      have h1 := map_blocks_biasedProduct_eq_pi hγ0.le hγ1.le R_bad N hN_disj
      have hc : coordMarginal W' i =
          coordMarginal ((biasedProduct n γ hγ0.le hγ1.le).map
            (fun y (v : R_bad) => (N v.1).restrict y)) (eRb i) := by
        simp only [W', coordMarginal_map]; rfl
      rw [hc, h1, coordMarginal_pi_eq]
    rw [hPi, hWi]
    subst hγ_eq
    exact dist_marginal_ge_granularity hfρ (N (eRb i).1) (hnb_card _ (eRb i).2) a (hbad _ (eRb i).2)
  have hdom' : ∀ ω, ν₀ * (Q' ω).toReal ≤ (W' ω).toReal := by
    intro ω
    simp only [Q', W', _root_.PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
      Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    split_ifs
    · exact hdom x
    · simp
  have huniv_ne : (Finset.univ : Finset (Fin R_bad.card)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hRbad_ne.card_pos⟩⟩
  have hprod_tv := dist_ge_of_product_marginals P' Q' W' Finset.univ huniv_ne
    hP'_prod hW'_prod (by positivity) hν₀_pos hdiff_coord hdom'
  have hle_tv : dist P' Q' ≤ dist (outputDist fρ) D := dist_map_le _ _ proj
  have hcard_u : ((Finset.univ : Finset (Fin R_bad.card)).card : ℝ) = (R_bad.card : ℝ) := by simp
  rw [hcard_u] at hprod_tv
  linarith

/-- Exponential decay arithmetic helper for Conclusion 1 of `prop_continuity`. -/
private theorem continuity_bad_exp_bound {d T t n R_card B_card S_card : ℕ}
    {C_H c_exp γ : ℝ} (htT : t ≤ T) (hn1 : 1 ≤ n)
    (hc_eq : c_exp = 1 / (C_H * (2 : ℝ) ^ (2 * d * T + 5))) (hc_pos : 0 < c_exp)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγ1γ_lo : 1 / (2 : ℝ) ^ (2 * d) ≤ γ * (1 - γ))
    (hR_card : (n : ℝ) / C_H ≤ (R_card : ℝ))
    (hS_card : (S_card : ℝ) ≤ (R_card : ℝ) / (2 : ℝ) ^ (2 * d * t + 3))
    (hB_le_S : B_card ≤ 2 ^ S_card)
    (hn_cube : (4 * (2 : ℝ) ^ (2 * d) / c_exp) ^ 3 ≤ (n : ℝ))
    (hn_sq : (8 / c_exp) ^ 2 ≤ (n : ℝ))
    (hn_210 : (2 : ℝ) ^ 10 ≤ (n : ℝ)) :
    let ν₀ : ℝ := Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ)))) / Real.sqrt (8 * (n : ℝ))
    (B_card : ℝ) *
        (2 * Real.exp (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R_card : ℝ) / 2)) / 2) / ν₀) ≤
      Real.exp (-c_exp * (n : ℝ)) := by
  intro ν₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hB_le_exp : (B_card : ℝ) ≤ Real.exp ((R_card : ℝ) / (2 : ℝ) ^ (2 * d * t + 3)) := by
    have h1 : (B_card : ℝ) ≤ (2 : ℝ) ^ S_card := by exact_mod_cast hB_le_S
    have h2 : (2 : ℝ) ^ S_card ≤ Real.exp (S_card : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        (2 : ℝ) ^ S_card ≤ (Real.exp 1) ^ S_card := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp (S_card : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    exact le_trans h1 (le_trans h2 (Real.exp_le_exp.mpr hS_card))
  have h2sqrt : 2 * Real.sqrt (8 * (n : ℝ)) ≤ Real.exp ((c_exp / 2) * (n : ℝ)) := by
    have hsq : 2 * Real.sqrt (8 * (n : ℝ)) ≤ 8 * Real.sqrt (n : ℝ) := by
      have : Real.sqrt (8 * (n : ℝ)) = Real.sqrt 8 * Real.sqrt (n : ℝ) :=
        Real.sqrt_mul (by norm_num) _
      have hs8 : Real.sqrt 8 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [this]; nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hcn_ge : 8 * Real.sqrt (n : ℝ) ≤ c_exp * (n : ℝ) := by
      have hrt : 8 / c_exp ≤ Real.sqrt (n : ℝ) :=
        (Real.le_sqrt (by positivity) hn_pos.le).mpr hn_sq
      have hm := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg (n : ℝ))
      rw [Real.mul_self_sqrt hn_pos.le] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm hc_pos.le
      have hrew : c_exp * (8 / c_exp * Real.sqrt (n : ℝ)) = 8 * Real.sqrt (n : ℝ) := by field_simp
      linarith
    have hu_ge8 : 8 ≤ (c_exp / 2) * (n : ℝ) := by
      have : (32 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_num at hn_210 ⊢; linarith
      nlinarith
    have hexp_sq : ((c_exp / 4) * (n : ℝ)) ^ 2 ≤ Real.exp ((c_exp / 2) * (n : ℝ)) := by
      have h1 : (c_exp / 4) * (n : ℝ) ≤ Real.exp ((c_exp / 4) * (n : ℝ)) := by
        linarith [Real.add_one_le_exp ((c_exp / 4) * (n : ℝ))]
      have hsq2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [← Real.exp_nat_mul] at hsq2
      have h2eq : (2 : ℕ) * ((c_exp / 4) * (n : ℝ)) = (c_exp / 2) * (n : ℝ) := by push_cast; ring
      rwa [h2eq] at hsq2
    refine le_trans hsq (le_trans ?_ hexp_sq)
    nlinarith only [hcn_ge, hu_ge8]
  have hkl_le : (n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ)) ≤ (c_exp / 2) * (n : ℝ) := by
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have h1 : (n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ)) ≤
        (2 : ℝ) ^ (2 * d) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc
        (n : ℝ) ^ (1 / 3 : ℝ) =
            (2 : ℝ) ^ (2 * d) * (n : ℝ) ^ (1 / 3 : ℝ) * (1 / (2 : ℝ) ^ (2 * d)) := by field_simp
        _ ≤ (2 : ℝ) ^ (2 * d) * (n : ℝ) ^ (1 / 3 : ℝ) * (γ * (1 - γ)) :=
            mul_le_mul_of_nonneg_left hγ1γ_lo (by positivity)
    have h23 : (2 : ℝ) ^ (2 * d) / (c_exp / 2) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hrt := Real.rpow_le_rpow (by positivity) hn_cube (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrt
      norm_num at hrt
      have hle23 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
      have hrew : 4 * (2 : ℝ) ^ (2 * d) / c_exp = 2 * ((2 : ℝ) ^ (2 * d) / (c_exp / 2)) := by
        field_simp; ring
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * d) / (c_exp / 2) by positivity]
    have hprod : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left h23 (Real.rpow_nonneg hn_pos.le (1 / 3 : ℝ))
    rw [hprod] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ c_exp / 2)
    have hrew : (c_exp / 2) * ((n : ℝ) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (2 * d) / (c_exp / 2))) =
        (2 : ℝ) ^ (2 * d) * (n : ℝ) ^ (1 / 3 : ℝ) := by field_simp
    linarith only [h1, hmul2, hrew]
  have hgap_exp : (R_card : ℝ) / (2 : ℝ) ^ (2 * d * t + 3) -
      ((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R_card : ℝ) / 2)) / 2 ≤ -(2 * c_exp * (n : ℝ)) := by
    have hsimp : ((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R_card : ℝ) / 2)) / 2 =
        (R_card : ℝ) / (2 : ℝ) ^ (2 * d * t + 2) := by
      rw [one_div_pow, ← pow_mul, show t * d * 2 = 2 * d * t by ring,
        show 2 * d * t + 2 = 2 * d * t + 1 + 1 by omega, pow_succ, pow_succ]
      ring
    have hdiff : (R_card : ℝ) / (2 : ℝ) ^ (2 * d * t + 3) -
        (R_card : ℝ) / (2 : ℝ) ^ (2 * d * t + 2) =
        -((R_card : ℝ) / (2 : ℝ) ^ (2 * d * t + 3)) := by
      rw [show 2 * d * t + 3 = (2 * d * t + 2) + 1 by omega, pow_succ]; ring
    rw [hsimp, hdiff]
    have hpow_le : (2 : ℝ) ^ (2 * d * t + 3) ≤ (2 : ℝ) ^ (2 * d * T + 3) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have h1 : 2 * c_exp * (n : ℝ) ≤ (R_card : ℝ) / (2 : ℝ) ^ (2 * d * t + 3) := by
      calc
        2 * c_exp * (n : ℝ) = ((n : ℝ) / C_H) / (2 : ℝ) ^ (2 * d * T + 4) := by
          rw [hc_eq, show 2 * d * T + 5 = (2 * d * T + 4) + 1 by omega, pow_succ]; ring
        _ ≤ (R_card : ℝ) / (2 : ℝ) ^ (2 * d * T + 4) :=
          div_le_div_of_nonneg_right hR_card (by positivity)
        _ ≤ (R_card : ℝ) / (2 : ℝ) ^ (2 * d * T + 3) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))
        _ ≤ (R_card : ℝ) / (2 : ℝ) ^ (2 * d * t + 3) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow_le
    linarith only [h1]
  have hrew : 2 * Real.exp (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R_card : ℝ) / 2)) / 2) / ν₀ =
      (2 * Real.sqrt (8 * (n : ℝ))) *
        Real.exp ((n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ))) *
        Real.exp (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R_card : ℝ) / 2)) / 2) := by
    simp only [ν₀, div_div_eq_mul_div, Real.exp_neg, div_inv_eq_mul]; ring
  rw [hrew]
  calc
    (B_card : ℝ) * ((2 * Real.sqrt (8 * (n : ℝ))) *
        Real.exp ((n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ))) *
        Real.exp (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R_card : ℝ) / 2)) / 2))
        ≤ Real.exp ((R_card : ℝ) / (2 : ℝ) ^ (2 * d * t + 3)) *
            (Real.exp ((c_exp / 2) * (n : ℝ)) * Real.exp ((c_exp / 2) * (n : ℝ)) *
              Real.exp (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R_card : ℝ) / 2)) / 2)) := by
          have h1 := mul_le_mul h2sqrt (Real.exp_le_exp.mpr hkl_le) (Real.exp_nonneg _)
            (Real.exp_nonneg _)
          have h2 := mul_le_mul_of_nonneg_right h1
            (Real.exp_nonneg (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R_card : ℝ) / 2)) / 2))
          exact mul_le_mul hB_le_exp h2 (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (((R_card : ℝ) / (2 : ℝ) ^ (2 * d * t + 3) -
            ((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R_card : ℝ) / 2)) / 2) +
          (c_exp / 2) * (n : ℝ) + (c_exp / 2) * (n : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-c_exp * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hgap_exp])

/-- Proposition 3.8 (`prop:continuity`): every `d`-local function `f : BitString m → BitString n`
(for `n` sufficiently large in `d`) and dyadic bias `γ = a / 2^d ∈ (0, 1)` admits a mixture
decomposition `outputDist f = ν * E + (1 - ν) * W` where:
1. `dist E D ≥ 1 - exp (-c_exp * n)` for every symmetric `D` supported on weights `γ n ± n^(2/3)`;
2. `|Pr[|W| = w] - Pr[|W| = w + Δ]| ≤ C_cont * (|Δ| / n)` for all `w, Δ : ℤ` (with `γ ≠ 1/2` or
   `Even Δ`). -/
theorem prop_continuity (d : ℕ) (hd : 1 ≤ d) :
    ∃ (N₀ : ℕ) (c_exp C_cont : ℝ), 0 < c_exp ∧ 0 < C_cont ∧
    ∀ {m n : ℕ} (_ : N₀ ≤ n)
      (a : Fin (2 ^ d + 1)) (_ : 1 ≤ (a : ℕ)) (_ : (a : ℕ) < 2 ^ d)
      (f : BitString m → BitString n), IsLocal d f →
      ∃ (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (E W : PMF (BitString n)),
        outputDist f = (biasedBit ν hν0 hν1).bind (fun b => if b then E else W) ∧
        (∀ D : PMF (BitString n), IsSymmetric D →
          (∀ x : BitString n, x ∈ D.support →
            |(weight x : ℝ) - ((a : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ)) →
          1 - Real.exp (-c_exp * (n : ℝ)) ≤ dist E D) ∧
        (∀ (w Δ : ℤ),
          ((a : ℝ) / (2 : ℝ) ^ d ≠ 1 / 2 ∨ Even Δ) →
          |(W.toOuterMeasure {x | (weight x : ℤ) = w}).toReal -
            (W.toOuterMeasure {x | (weight x : ℤ) = w + Δ}).toReal| ≤
            C_cont * (|(Δ : ℝ)| / (n : ℝ))) := by
  classical
  -- Choose `F(t) = 2^(2 * d * t + 3)` and invoke Lemma 3.9 (`hypergraph_exists_neighborhoods`).
  let F : ℕ → ℕ := fun t => 2 ^ (2 * d * t + 3)
  have hFmono : Monotone F := fun t₁ t₂ h =>
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hF1 : ∀ t, 1 ≤ F t := fun t => Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨T, C_H, hT1, hCH1, hneigh⟩ := hypergraph_exists_neighborhoods d F hFmono hF1
  let T_llt : ℕ := max T 3
  let c_exp : ℝ := 1 / (C_H * (2 : ℝ) ^ (2 * d * T + 5))
  have hc_pos : 0 < c_exp := by simp only [c_exp]; positivity
  -- Continuity constant `C_cont` covering both the smooth mixture and the `G_set = ∅` fallback.
  let c_fl : ℝ := 1 / (32 * C_H * (2 : ℝ) ^ (d * T))
  have hc_fl_pos : 0 < c_fl := by simp only [c_fl]; positivity
  let C_cont : ℝ :=
    max 129 ((T_llt : ℝ) / c_fl +
      4 * C_H * ((Real.pi + 2 * (T_llt : ℝ) ^ 4) * (2 : ℝ) ^ (d * (T + 1) + 1)))
  have hC_pos : 0 < C_cont := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  -- Threshold `N₀` large enough for all asymptotic bounds in `d, T, C_H`.
  let N_band : ℕ := 2 ^ (3 * d + 4)
  let N_r : ℕ := Nat.ceil (4 * C_H) + 2
  let N_dom : ℕ := Nat.ceil ((4 * (2 : ℝ) ^ (2 * d) / c_exp) ^ 3) +
    Nat.ceil ((8 / c_exp) ^ 2) + 2 ^ 10
  let N₀ : ℕ := max (max N_band N_r) N_dom
  refine ⟨N₀, c_exp, C_cont, hc_pos, hC_pos, ?_⟩
  intro m n hnN₀ a ha_pos ha_lt f hf
  have hn_band_nat : N_band ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN₀
  have hn_r_nat : N_r ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN₀
  have hn_dom_nat : N_dom ≤ n := le_trans (le_max_right _ _) hnN₀
  have hn2 : 2 ≤ n := by
    have : 2 ≤ 2 ^ (3 * d + 4) := Nat.le_self_pow (by omega) 2
    omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let γ : ℝ := (a : ℝ) / (2 : ℝ) ^ d
  have hγ0 : 0 < γ := by simp only [γ]; positivity
  have hγ1 : γ < 1 := by
    simp only [γ]; rw [div_lt_one (by positivity)]; exact_mod_cast ha_lt
  have hγ_lo : 1 / (2 : ℝ) ^ d ≤ γ := by
    simp only [γ]; exact div_le_div_of_nonneg_right (by exact_mod_cast ha_pos) (by positivity)
  have h1γ_lo : 1 / (2 : ℝ) ^ d ≤ 1 - γ := by
    simp only [γ]
    have ha1 : (a : ℝ) + 1 ≤ (2 : ℝ) ^ d := by exact_mod_cast ha_lt
    rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
    linarith
  have hγ1γ_lo : 1 / (2 : ℝ) ^ (2 * d) ≤ γ * (1 - γ) := by
    have hmul := mul_le_mul hγ_lo h1γ_lo (by positivity) hγ0.le
    have hrew : (1 / (2 : ℝ) ^ d) * (1 / (2 : ℝ) ^ d) = 1 / (2 : ℝ) ^ (2 * d) := by
      rw [one_div_mul_one_div, ← pow_add, show d + d = 2 * d by omega]
    linarith
  -- Apply hypergraph neighborhood lemma to `depHypergraph f`.
  let G := depHypergraph f
  have hGdeg : G.MaxDegreeLe d := depHypergraph_maxDegreeLe hf
  obtain ⟨S, R, t, ht1, htT, hnb_card, hnb_nonadj, hS_card, hR_card⟩ := hneigh G hGdeg
  simp only [Fintype.card_fin] at hR_card
  let N : Fin n → Finset (Fin n) := fun v => (G.deleteEdges S).neighborhood v
  -- `R.card ≥ 4` from `n ≥ N_r ≥ 4 * C_H`.
  have hR_ge4 : 4 ≤ R.card := by
    have h1 : (4 : ℝ) ≤ (n : ℝ) / C_H := by
      rw [le_div_iff₀ (by positivity)]
      have : (Nat.ceil (4 * C_H) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ _) hn_r_nat
      linarith [Nat.le_ceil (4 * C_H)]
    have h2 : (4 : ℝ) ≤ (R.card : ℝ) := le_trans h1 hR_card
    exact_mod_cast h2
  -- Classify `ρ : S → Bool` as good or bad!
  let IsGood : (S → Bool) → Prop := fun ρ =>
    R.card / 2 ≤ (R.filter (fun v =>
      marginal (outputDist (restrictFuncSub f S ρ)) (N v) =
        pi (fun _ : N v => biasedBit γ hγ0.le hγ1.le))).card
  let B_set : Finset (S → Bool) := Finset.univ.filter (fun ρ => ¬IsGood ρ)
  let ν : ℝ := (B_set.card : ℝ) / (Fintype.card (S → Bool) : ℝ)
  have hν0 : 0 ≤ ν := by positivity
  have hν1 : ν ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Finset.card_le_univ B_set)
  let E_dummy : PMF (BitString n) := _root_.PMF.pure (fun _ => false)
  let W_dummy : PMF (BitString n) := uniformOfFintype (BitString n)
  let E : PMF (BitString n) := if hB : B_set.Nonempty then
    have : Nonempty B_set := hB.to_subtype
    (uniformOfFintype B_set).bind (fun ρ => outputDist (restrictFuncSub f S ρ.1)) else E_dummy
  let W : PMF (BitString n) := if hG : (B_setᶜ : Finset (S → Bool)).Nonempty then
    have : Nonempty (B_setᶜ : Finset (S → Bool)) := hG.to_subtype
    (uniformOfFintype (B_setᶜ : Finset (S → Bool))).bind
      (fun ρ => outputDist (restrictFuncSub f S ρ.1)) else W_dummy
  have hmix : outputDist f = (biasedBit ν hν0 hν1).bind (fun b => if b then E else W) := by
    rw [outputDist_eq_uniform_bind_restrictFuncSub f S]
    exact uniform_bind_eq_biasedBit_split B_set (fun ρ => outputDist (restrictFuncSub f S ρ))
      E_dummy W_dummy
  -- Neighborhood disjointness properties for every `ρ : S → Bool`.
  have hN_disj : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → Disjoint (N u) (N v) := fun u hu v hv huv =>
    Hypergraph.disjoint_of_nonAdjacent (hnb_nonadj u hu v hv huv)
  have hN_in_disj : ∀ (ρ : S → Bool), ∀ u ∈ R, ∀ v ∈ R, u ≠ v →
      Disjoint ((N u).biUnion (depInputs (restrictFuncSub f S ρ)))
        ((N v).biUnion (depInputs (restrictFuncSub f S ρ))) := by
    intro ρ u hu v hv huv
    rw [Finset.disjoint_left]
    intro j hju hjv
    obtain ⟨w₁, hw₁, hjw₁⟩ := Finset.mem_biUnion.mp hju
    obtain ⟨w₂, hw₂, hjw₂⟩ := Finset.mem_biUnion.mp hjv
    obtain ⟨hjw₁_f, hjS⟩ := Finset.mem_sdiff.mp (depInputs_restrictFuncSub_subset f S ρ w₁ hjw₁)
    obtain ⟨hjw₂_f, _⟩ := Finset.mem_sdiff.mp (depInputs_restrictFuncSub_subset f S ρ w₂ hjw₂)
    exact hnb_nonadj u hu v hv huv w₁ hw₁ w₂ hw₂ (Or.inr ⟨j,
      by simp [Hypergraph.deleteEdges_verts, G, depHypergraph_verts, hjS, mem_depOutputs_iff,
        (mem_depInputs_iff f w₁ j).mp hjw₁_f],
      by simp [Hypergraph.deleteEdges_verts, G, depHypergraph_verts, hjS, mem_depOutputs_iff,
        (mem_depInputs_iff f w₂ j).mp hjw₂_f]⟩)
  -- Helper: `n^(2/3) ≤ (min γ (1 - γ) / 2) * n` from `n ≥ 2^(3*d + 4)`.
  have hn_band : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (min γ (1 - γ) / 2) * (n : ℝ) := by
    have hmin_ge : 1 / (2 : ℝ) ^ d ≤ min γ (1 - γ) := le_min hγ_lo h1γ_lo
    have hpow : (2 : ℝ) ^ (d + 1) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (3 * d + 3)) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (d + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : ((3 * d + 3 : ℕ) : ℝ) * (1 / 3 : ℝ) = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast]
      rw [← h1]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have hle : 2 ^ (3 * d + 3) ≤ n :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn_band_nat
      exact_mod_cast hle
    have hprod : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h2 : (n : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (d + 1) ≤ (n : ℝ) := by
      calc
        (n : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (d + 1)
            ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := hprod
    have hdiv : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (1 / (2 : ℝ) ^ (d + 1)) * (n : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; exact h2
    have h12 : 1 / (2 : ℝ) ^ (d + 1) ≤ min γ (1 - γ) / 2 := by
      rw [pow_succ, ← one_div_mul_one_div, mul_comm, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hmin_ge (by norm_num)
    exact le_trans hdiv (mul_le_mul_of_nonneg_right h12 hn_pos.le)
  refine ⟨ν, hν0, hν1, E, W, hmix, ?_, ?_⟩
  · -- Conclusion 1: `dist E D ≥ 1 - exp (-c_exp * n)`.
    intro D hD hsupp
    by_cases hB : B_set.Nonempty
    · simp only [E, hB, ↓reduceDIte]
      have : Nonempty B_set := hB.to_subtype
      let ν₀ : ℝ := Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ)))) / Real.sqrt (8 * (n : ℝ))
      have hν₀_pos : 0 < ν₀ := by simp only [ν₀]; positivity
      have hdom : ∀ x : BitString n, ν₀ * (D x).toReal ≤
        (biasedProduct n γ hγ0.le hγ1.le x).toReal :=
        biasedProduct_dom_symmetric_weight_band hn2 hγ0 hγ1 hn_band D hD hsupp
      have hbad_dist : ∀ ρ : B_set,
          1 - 2 * Real.exp (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R.card : ℝ) / 2)) / 2) / ν₀ ≤
            dist (outputDist (restrictFuncSub f S ρ.1)) D := by
        intro ⟨ρ, hρB⟩
        let fρ := restrictFuncSub f S ρ
        have hfρ : IsLocal d fρ := isLocal_restrictFuncSub hf S ρ
        let R_bad : Finset (Fin n) := R.filter (fun v =>
          marginal (outputDist fρ) (N v) ≠ pi (fun _ : N v => biasedBit γ hγ0.le hγ1.le))
        have hRbad_ge : (R.card : ℝ) / 2 ≤ (R_bad.card : ℝ) := by
          have hnotgood : ¬IsGood ρ := (Finset.mem_filter.mp hρB).2
          simp only [IsGood, not_le] at hnotgood
          have hnotgood' : (R.filter (fun v => marginal (outputDist fρ) (N v) =
              pi (fun _ : N v => biasedBit γ hγ0.le hγ1.le))).card < R.card / 2 := hnotgood
          have hsum := Finset.card_filter_add_card_filter_not (s := R)
            (p := fun v => marginal (outputDist fρ) (N v) =
              pi (fun _ : N v => biasedBit γ hγ0.le hγ1.le))
          have hRbad_eq : R_bad = R.filter (fun v => ¬(marginal (outputDist fρ) (N v) =
              pi (fun _ : N v => biasedBit γ hγ0.le hγ1.le))) := rfl
          rw [← hRbad_eq] at hsum
          have hnat : R.card ≤ 2 * R_bad.card := by omega
          have hr : (R.card : ℝ) ≤ 2 * (R_bad.card : ℝ) := by exact_mod_cast hnat
          linarith only [hr]
        have hRbad_ne : R_bad.Nonempty := by
          rw [← Finset.card_pos]
          have : (0 : ℝ) < (R_bad.card : ℝ) := by
            have : (4 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_ge4
            linarith only [hRbad_ge, this]
          exact_mod_cast this
        have hbd := bad_restrict_dist_ge fρ hfρ a rfl hγ0 hγ1 R_bad hRbad_ne N
          (fun v hv => hnb_card v (Finset.mem_filter.mp hv).1)
          (fun u hu v hv huv => hN_disj u (Finset.mem_filter.mp hu).1 v
            (Finset.mem_filter.mp hv).1 huv)
          (fun u hu v hv huv => hN_in_disj ρ u (Finset.mem_filter.mp hu).1 v
            (Finset.mem_filter.mp hv).1 huv)
          (fun v hv => (Finset.mem_filter.mp hv).2) D hν₀_pos hdom
        have hexp_mono : Real.exp (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * (R_bad.card : ℝ)) / 2) ≤
            Real.exp (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R.card : ℝ) / 2)) / 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq0 : (0 : ℝ) ≤ (1 / (2 : ℝ) ^ (t * d)) ^ 2 := sq_nonneg _
          nlinarith only [hsq0, hRbad_ge]
        have hdiv_mono :
            2 * Real.exp (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * (R_bad.card : ℝ)) / 2) / ν₀ ≤
            2 * Real.exp (-((1 / (2 : ℝ) ^ (t * d)) ^ 2 * ((R.card : ℝ) / 2)) / 2) / ν₀ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_mono (by norm_num)) hν₀_pos.le
        linarith only [hbd, hdiv_mono]
      have hmix_tv :=
        dist_uniform_mixture_ge (fun ρ : B_set => outputDist (restrictFuncSub f S ρ.1))
        D hbad_dist
      refine le_trans ?_ hmix_tv
      have hB_le_S : Fintype.card B_set ≤ 2 ^ S.card := by
        simpa [Fintype.card_coe] using Finset.card_le_univ B_set
      have hn_cube : (4 * (2 : ℝ) ^ (2 * d) / c_exp) ^ 3 ≤ (n : ℝ) := by
        have hnat : Nat.ceil ((4 * (2 : ℝ) ^ (2 * d) / c_exp) ^ 3) ≤ n :=
          le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hn_dom_nat
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
      have hn_sq : (8 / c_exp) ^ 2 ≤ (n : ℝ) := by
        have hnat : Nat.ceil ((8 / c_exp) ^ 2) ≤ n :=
          le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hn_dom_nat
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
      have hn_210 : (2 : ℝ) ^ 10 ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_left _ _) hn_dom_nat
      have htot := continuity_bad_exp_bound htT hn1 rfl hc_pos hγ0 hγ1 hγ1γ_lo hR_card
        (by simpa [F] using hS_card) hB_le_S hn_cube hn_sq hn_210
      dsimp only [ν₀] at htot ⊢
      linarith only [htot]
    · -- `B_set = ∅`: `E = E_dummy = PMF.pure (fun _ => false)` has `dist E D = 1`.
      simp only [E, hB, ↓reduceDIte, E_dummy]
      have hnot_supp : (fun _ : Fin n => false) ∉ D.support := by
        intro hmem
        have hband := hsupp _ hmem
        have hw0 : weight (fun _ : Fin n => false) = 0 := by simp [weight_eq_sum_toNat]
        rw [hw0, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos (mul_pos hγ0 hn_pos)] at hband
        have hmin_le : min γ (1 - γ) ≤ γ := min_le_left _ _
        nlinarith [mul_pos hγ0 hn_pos]
      have hD0 : D (fun _ => false) = 0 := by
        by_contra hne; exact hnot_supp ((_root_.PMF.mem_support_iff D _).mpr hne)
      have hdist1 : dist (_root_.PMF.pure (fun _ : Fin n => false)) D = 1 := by
        refine le_antisymm (dist_le_one _ _) ?_
        have h := toOuterMeasure_sub_le_dist (_root_.PMF.pure (fun _ : Fin n => false)) D
          {fun _ => false}
        rw [_root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_apply_singleton,
          _root_.PMF.pure_apply_self, hD0, ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero] at h
        exact h
      rw [hdist1]
      linarith [Real.exp_nonneg (-c_exp * (n : ℝ))]
  · -- Conclusion 2: continuity of `|W|`.
    intro w Δ hΔ_cond
    by_cases hΔ0 : Δ = 0
    · subst hΔ0; simp
    have hΔ_ge1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by exact_mod_cast Int.one_le_abs hΔ0
    by_cases hG : (B_setᶜ : Finset (S → Bool)).Nonempty
    · simp only [W, hG, ↓reduceDIte]
      have : Nonempty (B_setᶜ : Finset (S → Bool)) := hG.to_subtype
      -- Average `good_restrict_weight_continuity` over all good `ρ ∈ B_setᶜ`!
      have hW_eval : ∀ z : ℤ,
          (((uniformOfFintype (B_setᶜ : Finset (S → Bool))).bind
            (fun ρ => outputDist (restrictFuncSub f S ρ.1))).toOuterMeasure
            {x | (weight x : ℤ) = z}).toReal =
          ∑ ρ : (B_setᶜ : Finset (S → Bool)),
            (uniformOfFintype (B_setᶜ : Finset (S → Bool)) ρ).toReal *
            ((outputDist (restrictFuncSub f S ρ.1)).toOuterMeasure {x | (weight x : ℤ) =
              z}).toReal := by
        intro z
        rw [toOuterMeasure_apply_toReal]
        trans (∑ x : BitString n, ∑ ρ : (B_setᶜ : Finset (S → Bool)),
            (uniformOfFintype (B_setᶜ : Finset (S → Bool)) ρ).toReal *
            (if x ∈ ({x | (weight x : ℤ) = z} : Set _) then
              (outputDist (restrictFuncSub f S ρ.1) x).toReal else 0))
        · refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : x ∈ ({x | (weight x : ℤ) = z} : Set _)
          · simp only [hx, ↓reduceIte, _root_.PMF.bind_apply, tsum_fintype]
            rw [ENNReal.toReal_sum (fun _ _ =>
              ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _))]
            congr 1; ext ρ; exact ENNReal.toReal_mul
          · simp [hx]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ρ _ => ?_)
        rw [← Finset.mul_sum, toOuterMeasure_apply_toReal]
        congr 1; exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
      have hgood_bound : ∀ ρ : (B_setᶜ : Finset (S → Bool)),
          |((outputDist (restrictFuncSub f S ρ.1)).toOuterMeasure {x | (weight x : ℤ) = w}).toReal -
            ((outputDist (restrictFuncSub f S ρ.1)).toOuterMeasure
              {x | (weight x : ℤ) = w + Δ}).toReal| ≤
          C_cont * (|(Δ : ℝ)| / (n : ℝ)) := by
        intro ⟨ρ, hρG⟩
        have hρ_good : IsGood ρ := by
          have hnotB : ρ ∉ B_set := Finset.mem_compl.mp hρG
          simp only [B_set, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotB
          exact hnotB
        let fρ := restrictFuncSub f S ρ
        have hfρ : IsLocal d fρ := isLocal_restrictFuncSub hf S ρ
        let R_good : Finset (Fin n) := R.filter (fun v =>
          marginal (outputDist fρ) (N v) = pi (fun _ : N v => biasedBit γ hγ0.le hγ1.le))
        have hRgood_ge : (n : ℝ) / (4 * C_H) ≤ (R_good.card : ℝ) := by
          have h1 : R.card / 2 ≤ R_good.card := hρ_good
          have h2 : R.card - 1 ≤ 2 * R_good.card := by omega
          have h3 : (R.card : ℝ) / 4 ≤ (R_good.card : ℝ) := by
            have hr : (R.card : ℝ) - 1 ≤ 2 * (R_good.card : ℝ) := by
              have h4 : (R.card : ℝ) ≤ 2 * (R_good.card : ℝ) + 1 := by
                exact_mod_cast (show R.card ≤ 2 * R_good.card + 1 by omega)
              linarith
            have h4 : (4 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_ge4
            linarith
          calc
            (n : ℝ) / (4 * C_H) = ((n : ℝ) / C_H) / 4 := by ring
            _ ≤ (R.card : ℝ) / 4 := div_le_div_of_nonneg_right hR_card (by norm_num)
            _ ≤ (R_good.card : ℝ) := h3
        have hRgood_ne : R_good.Nonempty := by
          rw [← Finset.card_pos]
          have : (0 : ℝ) < (R_good.card : ℝ) := lt_of_lt_of_le (by positivity) hRgood_ge
          exact_mod_cast this
        have hN_out : ∀ v ∈ R_good, ∀ u : Fin n, u ∉ N v →
            Disjoint (depInputs fρ u) (depInputs fρ v) := by
          intro v hv u huN
          rw [Finset.disjoint_left]
          intro j hju hjv
          obtain ⟨hju_f, hjS⟩ := Finset.mem_sdiff.mp (depInputs_restrictFuncSub_subset f S ρ u hju)
          obtain ⟨hjv_f, _⟩ := Finset.mem_sdiff.mp (depInputs_restrictFuncSub_subset f S ρ v hjv)
          apply huN
          rw [show N v = (G.deleteEdges S).neighborhood v from rfl, Hypergraph.mem_neighborhood_iff]
          exact Or.inr ⟨j,
            by simp [Hypergraph.deleteEdges_verts, G, depHypergraph_verts, hjS, mem_depOutputs_iff,
              (mem_depInputs_iff f v j).mp hjv_f],
            by simp [Hypergraph.deleteEdges_verts, G, depHypergraph_verts, hjS, mem_depOutputs_iff,
              (mem_depInputs_iff f u j).mp hju_f]⟩
        have hgc := good_restrict_weight_continuity ht1 fρ hfρ R_good hRgood_ne N
          (fun v _ => Hypergraph.self_mem_neighborhood _ v)
          (fun v hv => hnb_card v (Finset.mem_filter.mp hv).1)
          hN_out
          (fun u hu v hv huv => ⟨hN_disj u (Finset.mem_filter.mp hu).1 v
              (Finset.mem_filter.mp hv).1 huv,
            hN_in_disj ρ u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv⟩)
          hγ0 hγ1 (fun v hv => (Finset.mem_filter.mp hv).2) w Δ hΔ_cond
        refine le_trans hgc ?_
        -- Bound `exp(-R_good / (8 * 2^(dt))) ≤ exp(-c_fl * n) ≤ 1 / (c_fl * n) ≤ |Δ| / (c_fl * n)`.
        have hexp_term : ((max t 3 : ℕ) : ℝ) *
            Real.exp (-(R_good.card : ℝ) / (8 * (2 : ℝ) ^ (d * t))) ≤
            ((T_llt : ℝ) / c_fl) * (|(Δ : ℝ)| / (n : ℝ)) := by
          have hpow_le : (2 : ℝ) ^ (d * t) ≤ (2 : ℝ) ^ (d * T) :=
            pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d htT)
          have harg_le : -(R_good.card : ℝ) / (8 * (2 : ℝ) ^ (d * t)) ≤ -(c_fl * (n : ℝ)) := by
            have h1 : c_fl * (n : ℝ) ≤ (R_good.card : ℝ) / (8 * (2 : ℝ) ^ (d * t)) := by
              calc
                c_fl * (n : ℝ) = ((n : ℝ) / (4 * C_H)) / (8 * (2 : ℝ) ^ (d * T)) := by
                  simp only [c_fl]; ring
                _ ≤ (R_good.card : ℝ) / (8 * (2 : ℝ) ^ (d * T)) :=
                  div_le_div_of_nonneg_right hRgood_ge (by positivity)
                _ ≤ (R_good.card : ℝ) / (8 * (2 : ℝ) ^ (d * t)) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                    (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
            rw [neg_div]
            linarith only [h1]
          have hexp_inv : Real.exp (-(c_fl * (n : ℝ))) ≤ 1 / (c_fl * (n : ℝ)) := by
            rw [Real.exp_neg, ← one_div]
            refine one_div_le_one_div_of_le (by positivity) ?_
            linarith [Real.add_one_le_exp (c_fl * (n : ℝ))]
          have hmax_le : ((max t 3 : ℕ) : ℝ) ≤ (T_llt : ℝ) := by
            exact_mod_cast (show max t 3 ≤ max T 3 by omega)
          calc
            ((max t 3 : ℕ) : ℝ) * Real.exp (-(R_good.card : ℝ) / (8 * (2 : ℝ) ^ (d * t)))
                ≤ (T_llt : ℝ) * (1 / (c_fl * (n : ℝ))) :=
                  mul_le_mul hmax_le (le_trans (Real.exp_le_exp.mpr harg_le) hexp_inv)
                    (Real.exp_nonneg _) (Nat.cast_nonneg _)
            _ = ((T_llt : ℝ) / c_fl) * (1 / (n : ℝ)) := by ring
            _ ≤ ((T_llt : ℝ) / c_fl) * (|(Δ : ℝ)| / (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hΔ_ge1 hn_pos.le)
                    (by positivity)
        have hllt_term :
            ((Real.pi + 2 * ((max t 3 : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (d * (t + 1) + 1)) *
              (|(Δ : ℝ)| / (R_good.card : ℝ)) ≤
            (4 * C_H * ((Real.pi + 2 * (T_llt : ℝ) ^ 4) * (2 : ℝ) ^ (d * (T + 1) + 1))) *
              (|(Δ : ℝ)| / (n : ℝ)) := by
          have h1 : (Real.pi + 2 * ((max t 3 : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (d * (t + 1) + 1) ≤
              (Real.pi + 2 * (T_llt : ℝ) ^ 4) * (2 : ℝ) ^ (d * (T + 1) + 1) := by
            have hmax_le : ((max t 3 : ℕ) : ℝ) ≤ (T_llt : ℝ) := by
              exact_mod_cast (show max t 3 ≤ max T 3 by omega)
            have hpow_le : (2 : ℝ) ^ (d * (t + 1) + 1) ≤ (2 : ℝ) ^ (d * (T + 1) + 1) :=
              pow_le_pow_right₀ (by norm_num) (by nlinarith)
            gcongr
          have h2 : |(Δ : ℝ)| / (R_good.card : ℝ) ≤ (4 * C_H) * (|(Δ : ℝ)| / (n : ℝ)) := by
            calc
              |(Δ : ℝ)| / (R_good.card : ℝ) ≤ |(Δ : ℝ)| / ((n : ℝ) / (4 * C_H)) :=
                div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hRgood_ge
              _ = (4 * C_H) * (|(Δ : ℝ)| / (n : ℝ)) := by rw [div_div_eq_mul_div]; ring
          calc
            ((Real.pi + 2 * ((max t 3 : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (d * (t + 1) + 1)) *
                (|(Δ : ℝ)| / (R_good.card : ℝ))
                ≤ ((Real.pi + 2 * (T_llt : ℝ) ^ 4) * (2 : ℝ) ^ (d * (T + 1) + 1)) *
                    ((4 * C_H) * (|(Δ : ℝ)| / (n : ℝ))) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = _ := by ring
        have hC_ge : (T_llt : ℝ) / c_fl +
            4 * C_H * ((Real.pi + 2 * (T_llt : ℝ) ^ 4) * (2 : ℝ) ^ (d * (T + 1) + 1)) ≤ C_cont :=
          le_max_right _ _
        have hsum_le : ((T_llt : ℝ) / c_fl) * (|(Δ : ℝ)| / (n : ℝ)) +
            (4 * C_H * ((Real.pi + 2 * (T_llt : ℝ) ^ 4) * (2 : ℝ) ^ (d * (T + 1) + 1))) *
              (|(Δ : ℝ)| / (n : ℝ)) ≤ C_cont * (|(Δ : ℝ)| / (n : ℝ)) := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right hC_ge (by positivity)
        linarith
      rw [hW_eval w, hW_eval (w + Δ), ← Finset.sum_sub_distrib]
      have htri : |∑ ρ : (B_setᶜ : Finset (S → Bool)),
            ((uniformOfFintype (B_setᶜ : Finset (S → Bool)) ρ).toReal *
              ((outputDist (restrictFuncSub f S ρ.1)).toOuterMeasure
                {x | (weight x : ℤ) = w}).toReal -
            (uniformOfFintype (B_setᶜ : Finset (S → Bool)) ρ).toReal *
              ((outputDist (restrictFuncSub f S ρ.1)).toOuterMeasure
                {x | (weight x : ℤ) = w + Δ}).toReal)| ≤
          ∑ ρ : (B_setᶜ : Finset (S → Bool)),
            (uniformOfFintype (B_setᶜ : Finset (S → Bool)) ρ).toReal *
            |((outputDist (restrictFuncSub f S ρ.1)).toOuterMeasure
                {x | (weight x : ℤ) = w}).toReal -
              ((outputDist (restrictFuncSub f S ρ.1)).toOuterMeasure
                {x | (weight x : ℤ) = w + Δ}).toReal| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _)
          (le_of_eq (Finset.sum_congr rfl (fun ρ _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])))
      have hsum1 : ∑ ρ : (B_setᶜ : Finset (S → Bool)),
          (uniformOfFintype (B_setᶜ : Finset (S → Bool)) ρ).toReal = 1 := by
        have h := _root_.PMF.tsum_coe (uniformOfFintype (B_setᶜ : Finset (S → Bool)))
        rw [tsum_fintype] at h
        have h' := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
      calc
        _ ≤ ∑ ρ : (B_setᶜ : Finset (S → Bool)),
              (uniformOfFintype (B_setᶜ : Finset (S → Bool)) ρ).toReal *
                (C_cont * (|(Δ : ℝ)| / (n : ℝ))) :=
            le_trans htri (Finset.sum_le_sum (fun ρ _ =>
              mul_le_mul_of_nonneg_left (hgood_bound ρ) ENNReal.toReal_nonneg))
        _ = C_cont * (|(Δ : ℝ)| / (n : ℝ)) := by rw [← Finset.sum_mul, hsum1, one_mul]
    · -- `G_set = ∅`: fallback `W = uniformOfFintype (BitString n)`.
      simp only [W, hG, ↓reduceDIte, W_dummy]
      refine le_trans (uniform_weight_continuity hn1 w Δ) ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end

end Papers.arxiv_2511_14127
