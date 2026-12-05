module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo
   Wang, Guangxu Yang, and Jiapeng Zhang, "A Min-Entropy Approach to Multi-Party Communication
   Lower Bounds", lipics-ccc-2025-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2025.33.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2025_33.Defs
public import Papers.lipics_ccc_2025_33.Prelims
public import Papers.lipics_ccc_2025_33.ChainedIndexDS
public import Papers.lipics_ccc_2025_33.ChainedIndexLower

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chained Index Lower Bounds (`Claim 32`, `Lemma 31`, `Theorem 22`, `Theorem 7`)

Completes the Section 4 analysis of `CHAININD_k`:
- `base2_tail_sum_gt_one`: concrete `m = 8` counterexample showing Equation (7) of `paper.md`
  (`∑ p_j log₂(1 / ∑_{v ≥ j} p_v) ≤ 1`) exceeds `1` in base 2 (the sharp bound is `(Real.log 2)⁻¹`).
- `claim_32_avg_fixed_le` & `lemma_31_sum_avg_fixed_le`: repaired Claim 32 and Lemma 31 with the
  sharp base-2 density-increment factor `(1 + (Real.log 2)⁻¹) / (1 - γ)`.
- `theorem_22_chained_index_lower` & `theorem_22_chained_index_rand_lower`: exact literal
  **Theorem 22** (`∑ t, C t ≥ max ((1/32) * ε^2 * n / k) ((1/8) * ε * √n)`).
- `theorem_7_chained_index_randomized`: **Theorem 7** randomized communication complexity lower
  bound `Ω(n / k + √n)` under total tree depth `P.depth ≤ R`.
- `chainedIndex_nondegenerate_witness`: unconditional non-degenerate `OneWayTree` witness.
-/

public section

namespace Papers.lipics_ccc_2025_33

open Finset PaperLib.CommunicationComplexity
open scoped BigOperators ENNReal

/-! ### 1. Base-2 Tail Sum Witness (Equation (7) Counterexample) -/

/-- Counterexample witnessing that the base-2 tail-entropy sum `∑ j, p_j log₂ (1 / ∑_{v ≥ j} p_v)`
can strictly exceed `1` (`m = 8`, uniform `p_j = 1 / 8`), explaining why **Claim 32** and
**Lemma 31** carry the sharp base-2 factor `(1 + (Real.log 2)⁻¹) / (1 - γ)` rather than
`2 / (1 - γ)`. -/
theorem base2_tail_sum_gt_one :
    let p : Fin 8 → ℝ := fun _ => 1 / 8
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (1 : ℝ) < ∑ i : Fin 8, p i * Real.logb 2 (1 / ∑ j : Fin 8 with i ≤ j, p j) := by
  refine ⟨fun _ => by norm_num, by norm_num, ?_⟩
  have hterm : ∀ i : Fin 8,
      (1 / 8 : ℝ) * Real.logb 2 (1 / ∑ j : Fin 8 with i ≤ j, (1 / 8 : ℝ)) =
        (1 / 8 : ℝ) * Real.logb 2 ((8 : ℝ) / ((8 - i.1 : ℕ) : ℝ)) := by
    intro i
    congr 2
    have hcard : (Finset.univ.filter fun j : Fin 8 => i ≤ j).card = 8 - i.1 := by
      fin_cases i <;> decide
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hi : (0 : ℝ) < ((8 - i.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp
  simp_rw [hterm, ← Finset.mul_sum]
  have hprod_gt : (2 : ℝ) ^ (8 : ℕ) < ∏ i : Fin 8, ((8 : ℝ) / ((8 - i.1 : ℕ) : ℝ)) := by
    rw [Fin.prod_univ_eight]
    norm_num
  have hlog_sum :
      ∑ i : Fin 8, Real.logb 2 ((8 : ℝ) / ((8 - i.1 : ℕ) : ℝ)) =
        Real.logb 2 (∏ i : Fin 8, ((8 : ℝ) / ((8 - i.1 : ℕ) : ℝ))) := by
    refine (Real.logb_prod Finset.univ (fun i : Fin 8 => ((8 : ℝ) / ((8 - i.1 : ℕ) : ℝ)))
      fun i _ => ?_).symm
    have hi : (0 : ℝ) < ((8 - i.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [hlog_sum]
  have hlt : (8 : ℝ) < Real.logb 2 (∏ i : Fin 8, ((8 : ℝ) / ((8 - i.1 : ℕ) : ℝ))) := by
    have hlog_lt : Real.log ((2 : ℝ) ^ (8 : ℕ)) <
        Real.log (∏ i : Fin 8, ((8 : ℝ) / ((8 - i.1 : ℕ) : ℝ))) :=
      Real.log_lt_log (by positivity) hprod_gt
    have hlogb : Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) <
        Real.logb 2 (∏ i : Fin 8, ((8 : ℝ) / ((8 - i.1 : ℕ) : ℝ))) := by
      simp only [Real.logb]
      exact div_lt_div_of_pos_right hlog_lt (Real.log_pos (by norm_num))
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlogb
  linarith

/-! ### 2. Claim 32 and Lemma 31 (Density Increment under `Unif_t`) -/

private noncomputable def branchPotential {n : ℕ} (γ : ℝ) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin 2)) (hX : X.Nonempty) : ℝ :=
  minEntropyDeficiency 2 J (flatProjPMF X hX J) + (1 - γ) * ((Finset.univ \ J).card : ℝ)

private lemma branchPotential_congr {n : ℕ} {γ : ℝ} {J₁ J₂ : Finset (Fin n)}
    {X₁ X₂ : Finset (Fin n → Fin 2)} (hJ : J₁ = J₂) (hX : X₁ = X₂)
    (h1 : X₁.Nonempty) (h2 : X₂.Nonempty) :
    branchPotential γ J₁ X₁ h1 = branchPotential γ J₂ X₂ h2 := by
  subst hJ; subst hX; rfl

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α)
    (f : α → List β) : (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private lemma splitSendBranch_potential_step {n : ℕ} (γ : ℝ) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (hX_i : X_i.Nonempty)
    (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (bit : ChainIndPartyInput n → Bool) :
    ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit false).map fun q =>
        ((q.part.card : ℝ) / (X_i.card : ℝ)) * branchPotential γ q.unfixed q.part q.nonempty).sum +
      ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit true).map fun q =>
        ((q.part.card : ℝ) / (X_i.card : ℝ)) * branchPotential γ q.unfixed q.part q.nonempty).sum ≤
      branchPotential γ J_i X_i hX_i + (1 + (Real.log 2)⁻¹) := by
  classical
  set X0 := X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = false
  set X1 := X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = true
  have hX_pos : (0 : ℝ) < X_i.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hX_i)
  have hcard_sum : (X0.card : ℝ) + (X1.card : ℝ) = (X_i.card : ℝ) := by
    have hdisj : Disjoint X0 X1 := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      simp only [X0, X1, Finset.mem_filter] at hx0 hx1
      rw [hx0.2] at hx1; exact Bool.false_ne_true hx1.2
    have hunion : X0 ∪ X1 = X_i := by
      ext x; simp only [X0, X1, Finset.mem_union, Finset.mem_filter]
      cases bit (σ_i, (vecBoolEquiv n).symm x) <;> simp
    exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
  have hfix_sub : ∀ (Xb : Finset (Fin n → Fin 2)), Xb ⊆ X_i →
      ∀ x ∈ Xb, ∀ y ∈ Xb, ∀ c ∉ J_i, x c = y c := fun Xb hsub x hx y hy c hc =>
    (hfix_i x (hsub hx) c hc).trans (hfix_i y (hsub hy) c hc).symm
  have hbranch_bound : ∀ (b : Bool) (Xb : Finset (Fin n → Fin 2)), Xb ⊆ X_i →
      Xb = X_i.filter (fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b) →
      ∀ (hXb : Xb.Nonempty),
      ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).map fun q =>
        ((q.part.card : ℝ) / (Xb.card : ℝ)) * branchPotential γ q.unfixed q.part q.nonempty).sum ≤
        branchPotential γ J_i Xb hXb + (Real.log 2)⁻¹ := by
    intro b Xb hsub hXb_eq hXb
    subst hXb_eq
    have hXb_pos : (0 : ℝ) < (X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hXb)
    have hfix_Xb : ∀ x ∈ (X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b),
        ∀ y ∈ (X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b),
        ∀ c ∉ J_i, x c = y c := hfix_sub _ hsub
    set Xf := X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b
    set L := greedyDensityPartition γ J_i Xf
    have hp := isDensityRestoringPartition_greedyDensityPartition γ J_i Xf hfix_Xb
    have hsum_part : (∑ idx : Fin L.length, ((L[idx]).part.card : ℝ)) = (Xf.card : ℝ) := by
      exact_mod_cast sum_card_part_eq hp
    let pairVal : Finset (Fin n → Fin 2) × Finset (Fin n) → ℝ := fun p =>
      if hpne : p.1.Nonempty then
        ((p.1.card : ℝ) / (Xf.card : ℝ)) * branchPotential γ (J_i \ p.2) p.1 hpne
      else 0
    have hmap_lhs :
        ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).map fun q =>
          ((q.part.card : ℝ) / (Xf.card : ℝ)) * branchPotential γ q.unfixed q.part q.nonempty).sum =
          (((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).map
            fun q => (q.part, J_i \ q.unfixed)).map pairVal).sum := by
      rw [List.map_map]; refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
      have hsub_q : q.unfixed ⊆ J_i :=
        (splitSendBranch_spec γ σ_i X_i J_i β_i hfix_i bit b q hq).2.1
      dsimp only [Function.comp_def, pairVal]
      split_ifs with hpne
      · congr 1; exact branchPotential_congr (Finset.sdiff_sdiff_eq_self hsub_q).symm rfl _ _
      · exact absurd q.nonempty hpne
    have hparts := splitSendBranch_nonempty_parts γ σ_i X_i J_i β_i hfix_i bit b hXb
    have hmap_rhs :
        (((List.finRange L.length).map fun idx => ((L[idx]).part, (L[idx]).coords)).map
            pairVal).sum =
          ∑ idx : Fin L.length, (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
            branchPotential γ (J_i \ (L[idx]).coords) (L[idx]).part (hp.part_nonempty idx) := by
      rw [List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun idx _ => ?_
      dsimp only [Function.comp_def, pairVal]
      split_ifs with hpne
      · rfl
      · exact absurd (hp.part_nonempty idx) hpne
    have hmap_eq : ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).map fun q =>
          ((q.part.card : ℝ) / (Xf.card : ℝ)) * branchPotential γ q.unfixed q.part q.nonempty).sum =
        ∑ idx : Fin L.length,
          (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
            branchPotential γ (J_i \ (L[idx]).coords) (L[idx]).part (hp.part_nonempty idx) := by
      rw [hmap_lhs, hparts, hmap_rhs]
    rw [hmap_eq]
    have hpiece_le : ∀ idx : Fin L.length,
        branchPotential γ (J_i \ (L[idx]).coords) (L[idx]).part (hp.part_nonempty idx) ≤
          branchPotential γ J_i Xf hXb +
            Real.logb 2 ((Xf.card : ℝ) / ∑ j : Fin L.length with idx ≤
              j, ((L[j]).part.card : ℝ)) := by
      intro idx
      have hdef := hp.deficiency_le hXb idx
      have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
      rw [Nat.cast_ofNat, hlog2, mul_one] at hdef
      have hcompl : ((Finset.univ \ (J_i \ (L[idx]).coords)).card : ℝ) =
          ((Finset.univ \ J_i).card : ℝ) + ((L[idx]).coords.card : ℝ) := by
        have hdisj_c : Disjoint (Finset.univ \ J_i) (L[idx]).coords := by
          rw [Finset.disjoint_left]; intro c hc1 hc2
          exact (Finset.mem_sdiff.mp hc1).2 (hp.coords_subset idx hc2)
        have hunion_c : Finset.univ \ (J_i \ (L[idx]).coords) =
            (Finset.univ \ J_i) ∪ (L[idx]).coords := by
          ext c; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            not_and, not_not]
          constructor
          · intro h; by_cases hcJ : c ∈ J_i
            · exact Or.inr (h hcJ)
            · exact Or.inl hcJ
          · rintro (hcJ | hcc) hcJ'
            · exact absurd hcJ' hcJ
            · exact hcc
        rw [hunion_c, Finset.card_union_of_disjoint hdisj_c, Nat.cast_add]
      dsimp only [branchPotential]
      rw [hcompl]
      have hcast_sum : (∑ j : Fin L.length with idx ≤ j, ((L[j]).part.card : ℝ)) =
          ((∑ j : Fin L.length with idx ≤ j, (L[j]).part.card : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast_sum]
      linarith
    have hsum_le : (∑ idx : Fin L.length,
          (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
            branchPotential γ (J_i \ (L[idx]).coords) (L[idx]).part (hp.part_nonempty idx)) ≤
        ∑ idx : Fin L.length, (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
          (branchPotential γ J_i Xf hXb +
            Real.logb 2 ((Xf.card : ℝ) / ∑ j : Fin L.length with idx ≤
              j, ((L[j]).part.card : ℝ))) :=
      Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_left (hpiece_le idx) (by positivity)
    have htail : (∑ idx : Fin L.length, (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
          Real.logb 2 ((Xf.card : ℝ) / ∑ j : Fin L.length with idx ≤ j, ((L[j]).part.card : ℝ))) ≤
        (Real.log 2)⁻¹ := by
      let pv : Fin L.length → ℝ := fun idx => ((L[idx]).part.card : ℝ) / (Xf.card : ℝ)
      have hpv0 : ∀ idx, 0 ≤ pv idx := fun idx => by positivity
      have hpv_sum : ∑ idx : Fin L.length, pv idx = 1 := by
        dsimp only [pv]; rw [← Finset.sum_div, hsum_part, div_self hXb_pos.ne']
      have htm := sum_mul_logb_inv_tail_le pv hpv0 hpv_sum
      refine (le_of_eq ?_).trans htm
      refine Finset.sum_congr rfl fun idx _ => ?_
      congr 1
      have hs_pv : (∑ j : Fin L.length with idx ≤ j, pv j) =
          (∑ j : Fin L.length with idx ≤ j, ((L[j]).part.card : ℝ)) / (Xf.card : ℝ) := by
        dsimp only [pv]; rw [← Finset.sum_div]
      rw [hs_pv, one_div_div]
    have hsplit : ∑ idx : Fin L.length, (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
          (branchPotential γ J_i Xf hXb +
            Real.logb 2 ((Xf.card : ℝ) / ∑ j : Fin L.length with idx ≤ j, ((L[j]).part.card : ℝ))) =
        branchPotential γ J_i Xf hXb +
          ∑ idx : Fin L.length, (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
            Real.logb 2 ((Xf.card : ℝ) / ∑ j : Fin L.length with idx ≤
              j, ((L[j]).part.card : ℝ)) := by
      calc ∑ idx : Fin L.length, (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
              (branchPotential γ J_i Xf hXb +
                Real.logb 2
                  ((Xf.card : ℝ) / ∑ j : Fin L.length with idx ≤ j, ((L[j]).part.card : ℝ)))
          = ∑ idx : Fin L.length, ((((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
              branchPotential γ J_i Xf hXb +
              (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
                Real.logb 2
                  ((Xf.card : ℝ) / ∑ j : Fin L.length with idx ≤ j, ((L[j]).part.card : ℝ))) :=
            Finset.sum_congr rfl fun idx _ => mul_add _ _ _
        _ = (∑ idx : Fin L.length, (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
              branchPotential γ J_i Xf hXb) +
            (∑ idx : Fin L.length, (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
              Real.logb 2
                ((Xf.card : ℝ) / ∑ j : Fin L.length with idx ≤ j, ((L[j]).part.card : ℝ))) :=
            Finset.sum_add_distrib
        _ = branchPotential γ J_i Xf hXb +
            (∑ idx : Fin L.length, (((L[idx]).part.card : ℝ) / (Xf.card : ℝ)) *
              Real.logb 2
                ((Xf.card : ℝ) / ∑ j : Fin L.length with idx ≤ j, ((L[j]).part.card : ℝ))) := by
            rw [← Finset.sum_mul, ← Finset.sum_div, hsum_part, div_self hXb_pos.ne', one_mul]
    linarith
  have hweighted : ∀ b : Bool,
      let Xb := X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b
      ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).map fun q =>
          ((q.part.card : ℝ) / (X_i.card : ℝ)) *
            branchPotential γ q.unfixed q.part q.nonempty).sum ≤
        ((Xb.card : ℝ) / (X_i.card : ℝ)) *
          (branchPotential γ J_i X_i hX_i + (Real.log 2)⁻¹) +
          ((Xb.card : ℝ) / (X_i.card : ℝ)) * Real.logb 2 ((X_i.card : ℝ) / (Xb.card : ℝ)) := by
    intro b Xb
    by_cases hXb : Xb.Nonempty
    · have hXb_pos : (0 : ℝ) < Xb.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hXb)
      have hfactor :
          ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).map fun q =>
            ((q.part.card : ℝ) / (X_i.card : ℝ)) *
              branchPotential γ q.unfixed q.part q.nonempty).sum =
            ((Xb.card : ℝ) / (X_i.card : ℝ)) *
              ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).map fun q =>
                ((q.part.card : ℝ) / (Xb.card : ℝ)) *
                  branchPotential γ q.unfixed q.part q.nonempty).sum := by
        rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
        field_simp [hXb_pos.ne', hX_pos.ne']
      have hbb := hbranch_bound b Xb (Finset.filter_subset _ _) rfl hXb
      have hpot_diff :
          branchPotential γ J_i Xb hXb =
            branchPotential γ J_i X_i hX_i + Real.logb 2 ((X_i.card : ℝ) / (Xb.card : ℝ)) := by
        have hdef_b := minEntropyDeficiency_flatProjPMF_of_fixed_compl (n := 2) hXb
          (hfix_sub Xb (Finset.filter_subset _ _))
        have hdef_i := minEntropyDeficiency_flatProjPMF_of_fixed_compl (n := 2) hX_i
          (hfix_sub X_i Subset.rfl)
        have hlog2 : Real.logb 2 (2 : ℕ) = 1 := by
          rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
        rw [hlog2, mul_one] at hdef_b hdef_i
        have hdiv : Real.logb 2 ((X_i.card : ℝ) / (Xb.card : ℝ)) =
            Real.logb 2 (X_i.card : ℝ) - Real.logb 2 (Xb.card : ℝ) :=
          Real.logb_div hX_pos.ne' hXb_pos.ne'
        dsimp only [branchPotential]
        linarith
      calc ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).map fun q =>
              ((q.part.card : ℝ) / (X_i.card : ℝ)) *
                branchPotential γ q.unfixed q.part q.nonempty).sum
          ≤ ((Xb.card : ℝ) / (X_i.card : ℝ)) * (branchPotential γ J_i Xb hXb + (Real.log 2)⁻¹) := by
              rw [hfactor]; exact mul_le_mul_of_nonneg_left hbb (by positivity)
        _ = _ := by rw [hpot_diff]; ring
    · have hempty : Xb = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXb
      rw [splitSendBranch_empty γ σ_i X_i J_i β_i hfix_i bit b hXb, hempty]
      simp
  have hlog_part :
      ((X0.card : ℝ) / (X_i.card : ℝ)) * Real.logb 2 ((X_i.card : ℝ) / (X0.card : ℝ)) +
        ((X1.card : ℝ) / (X_i.card : ℝ)) * Real.logb 2 ((X_i.card : ℝ) / (X1.card : ℝ)) ≤ 1 := by
    have hbin := binary_partition_logb_le_one (Nat.cast_nonneg X0.card) (Nat.cast_nonneg X1.card)
      (by linarith)
    simpa [hcard_sum] using hbin
  have hw0 := hweighted false
  have hw1 := hweighted true
  have hsum_w :
      ((X0.card : ℝ) / (X_i.card : ℝ)) * (branchPotential γ J_i X_i hX_i + (Real.log 2)⁻¹) +
        ((X1.card : ℝ) / (X_i.card : ℝ)) * (branchPotential γ J_i X_i hX_i + (Real.log 2)⁻¹) =
        branchPotential γ J_i X_i hX_i + (Real.log 2)⁻¹ := by
    rw [← add_mul, ← add_div, hcard_sum, div_self hX_pos.ne', one_mul]
  change _ + _ ≤ branchPotential γ J_i X_i hX_i + (1 + (Real.log 2)⁻¹)
  calc _ ≤ ((X0.card : ℝ) / (X_i.card : ℝ)) * (branchPotential γ J_i X_i hX_i + (Real.log 2)⁻¹) +
          ((X0.card : ℝ) / (X_i.card : ℝ)) * Real.logb 2 ((X_i.card : ℝ) / (X0.card : ℝ)) +
          (((X1.card : ℝ) / (X_i.card : ℝ)) * (branchPotential γ J_i X_i hX_i + (Real.log 2)⁻¹) +
          ((X1.card : ℝ) / (X_i.card : ℝ)) * Real.logb 2 ((X_i.card : ℝ) / (X1.card : ℝ))) :=
        add_le_add hw0 hw1
    _ = branchPotential γ J_i X_i hX_i + (Real.log 2)⁻¹ +
          (((X0.card : ℝ) / (X_i.card : ℝ)) * Real.logb 2 ((X_i.card : ℝ) / (X0.card : ℝ)) +
          ((X1.card : ℝ) / (X_i.card : ℝ)) * Real.logb 2 ((X_i.card : ℝ) / (X1.card : ℝ))) := by
        linarith
    _ ≤ branchPotential γ J_i X_i hX_i + (1 + (Real.log 2)⁻¹) := by linarith

private lemma partyRoundAux_potential_le_bits {k n : ℕ} (γ : ℝ) {i : ℕ} (hi : i < k)
    (T : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (hX_i : X_i.Nonempty)
    (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (hdense_i : IsBlockwiseDense 2 γ J_i (flatProjPMF X_i hX_i J_i)) :
    ((partyRoundAux γ hi T σ_i X_i hX_i J_i β_i hfix_i hdense_i).map fun e =>
        ((e.sets_i.card : ℝ) / (X_i.card : ℝ)) *
          branchPotential γ e.unfixed_i e.sets_i e.sets_i_nonempty).sum ≤
      branchPotential γ J_i X_i hX_i + (1 + (Real.log 2)⁻¹) *
        ((∑ x ∈ X_i, (treePartyBits T σ_i x : ℝ)) / (X_i.card : ℝ)) := by
  classical
  induction T generalizing X_i J_i β_i with
  | output _ _ =>
      have hX_pos : (0 : ℝ) < X_i.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hX_i)
      rw [partyRoundAux_output]
      simp [treePartyBits_output, div_self hX_pos.ne']
  | nextParty _ _ =>
      have hX_pos : (0 : ℝ) < X_i.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hX_i)
      rw [partyRoundAux_nextParty]
      simp [treePartyBits_nextParty, div_self hX_pos.ne']
  | @send j hj bit b0 b1 ih0 ih1 =>
      have hX_pos : (0 : ℝ) < X_i.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hX_i)
      have hbr : ∀ (b : Bool) (subP : OneWayTree k (fun _ => ChainIndPartyInput n) Bool j),
          (∀ X' hX' J' β' hfix' hdense',
            ((partyRoundAux γ hj subP σ_i X' hX' J' β' hfix' hdense').map fun e =>
              ((e.sets_i.card : ℝ) / (X'.card : ℝ)) *
                branchPotential γ e.unfixed_i e.sets_i e.sets_i_nonempty).sum ≤
              branchPotential γ J' X' hX' + (1 + (Real.log 2)⁻¹) *
                ((∑ x ∈ X', (treePartyBits subP σ_i x : ℝ)) / (X'.card : ℝ))) →
          (((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).flatMap fun q =>
              partyRoundAux γ hj subP σ_i q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside
                q.dense).map fun e =>
              ((e.sets_i.card : ℝ) / (X_i.card : ℝ)) *
                branchPotential γ e.unfixed_i e.sets_i e.sets_i_nonempty).sum ≤
            ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).map fun q =>
              ((q.part.card : ℝ) / (X_i.card : ℝ)) *
                branchPotential γ q.unfixed q.part q.nonempty).sum +
              ((1 + (Real.log 2)⁻¹) / (X_i.card : ℝ)) *
                ∑ x ∈ X_i.filter (fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b),
                  (treePartyBits subP σ_i x : ℝ) := by
        intro b subP ih
        rw [List.map_flatMap, list_sum_flatMap]
        have hstep_q : ∀ q ∈ splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b,
            ((partyRoundAux γ hj subP σ_i q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside
                q.dense).map fun e =>
              ((e.sets_i.card : ℝ) / (X_i.card : ℝ)) *
                branchPotential γ e.unfixed_i e.sets_i e.sets_i_nonempty).sum ≤
              ((q.part.card : ℝ) / (X_i.card : ℝ)) *
                branchPotential γ q.unfixed q.part q.nonempty +
              ((1 + (Real.log 2)⁻¹) / (X_i.card : ℝ)) *
                ∑ x ∈ q.part, (treePartyBits subP σ_i x : ℝ) := by
          intro q _
          have hq_pos : (0 : ℝ) < q.part.card := Nat.cast_pos.mpr (Finset.card_pos.mpr q.nonempty)
          have hfac :
              ((partyRoundAux γ hj subP σ_i q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside
                  q.dense).map fun e =>
                ((e.sets_i.card : ℝ) / (X_i.card : ℝ)) *
                  branchPotential γ e.unfixed_i e.sets_i e.sets_i_nonempty).sum =
              ((q.part.card : ℝ) / (X_i.card : ℝ)) *
                ((partyRoundAux γ hj subP σ_i q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside
                    q.dense).map fun e =>
                  ((e.sets_i.card : ℝ) / (q.part.card : ℝ)) *
                    branchPotential γ e.unfixed_i e.sets_i e.sets_i_nonempty).sum := by
            rw [← List.sum_map_mul_left]
            refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
            field_simp [hq_pos.ne', hX_pos.ne']
          rw [hfac]
          have hih := ih q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside q.dense
          calc ((q.part.card : ℝ) / (X_i.card : ℝ)) * _
              ≤ ((q.part.card : ℝ) / (X_i.card : ℝ)) *
                  (branchPotential γ q.unfixed q.part q.nonempty + (1 + (Real.log 2)⁻¹) *
                    ((∑ x ∈ q.part, (treePartyBits subP σ_i x : ℝ)) / (q.part.card : ℝ))) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ = _ := by field_simp [hq_pos.ne', hX_pos.ne']
        have hsum_q := list_sum_map_le _ _ _ hstep_q
        have hmap_add : ∀ (l : List (BranchState n γ)) (f g : BranchState n γ → ℝ),
            (l.map fun q => f q + g q).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with
          | nil => simp
          | cons a l ihl => simp [ihl]; ring
        rw [hmap_add, List.sum_map_mul_left] at hsum_q
        refine hsum_q.trans_eq ?_
        congr 1; congr 1
        exact (splitSendBranch_sum γ σ_i X_i J_i β_i hfix_i bit b
          (fun x => (treePartyBits subP σ_i x : ℝ))).symm
      have hb0 := hbr false b0 (ih0 hj)
      have hb1 := hbr true b1 (ih1 hj)
      have hpot_step := splitSendBranch_potential_step γ σ_i X_i hX_i J_i β_i hfix_i bit
      set X0 := X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = false
      set X1 := X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = true
      have hdisj : Disjoint X0 X1 := Finset.disjoint_left.mpr fun x hx0 hx1 => by
        simp only [X0, X1, Finset.mem_filter] at hx0 hx1
        rw [hx0.2] at hx1; exact Bool.false_ne_true hx1.2
      have hunion : X0 ∪ X1 = X_i := by
        ext x; simp only [X0, X1, Finset.mem_union, Finset.mem_filter]
        cases bit (σ_i, (vecBoolEquiv n).symm x) <;> simp
      have hcard_eq : (X_i.card : ℝ) = (X0.card : ℝ) + (X1.card : ℝ) := by
        exact_mod_cast
          (congrArg Finset.card hunion.symm).trans (Finset.card_union_of_disjoint hdisj)
      have hbits_split :
          (X_i.card : ℝ) + (∑ x ∈ X0, (treePartyBits b0 σ_i x : ℝ)) +
            (∑ x ∈ X1, (treePartyBits b1 σ_i x : ℝ)) =
          ∑ x ∈ X_i, (treePartyBits (.send hj bit b0 b1) σ_i x : ℝ) := by
        have h0 : ∑ x ∈ X0, (treePartyBits (.send hj bit b0 b1) σ_i x : ℝ) =
            (X0.card : ℝ) + ∑ x ∈ X0, (treePartyBits b0 σ_i x : ℝ) := by
          have : ∀ x ∈ X0, (treePartyBits (.send hj bit b0 b1) σ_i x : ℝ) =
              1 + (treePartyBits b0 σ_i x : ℝ) := fun x hx => by
            have hx' := (Finset.mem_filter.mp hx).2
            simp [hx']
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one]
        have h1 : ∑ x ∈ X1, (treePartyBits (.send hj bit b0 b1) σ_i x : ℝ) =
            (X1.card : ℝ) + ∑ x ∈ X1, (treePartyBits b1 σ_i x : ℝ) := by
          have : ∀ x ∈ X1, (treePartyBits (.send hj bit b0 b1) σ_i x : ℝ) =
              1 + (treePartyBits b1 σ_i x : ℝ) := fun x hx => by
            have hx' := (Finset.mem_filter.mp hx).2
            simp [hx']
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one]
        rw [hcard_eq, ← hunion, Finset.sum_union hdisj, h0, h1]; ring
      rw [partyRoundAux_send, List.map_append, List.sum_append]
      calc _ ≤ ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit false).map fun q =>
                ((q.part.card : ℝ) / (X_i.card : ℝ)) *
                  branchPotential γ q.unfixed q.part q.nonempty).sum +
              ((1 + (Real.log 2)⁻¹) / (X_i.card : ℝ)) *
                ∑ x ∈ X0, (treePartyBits b0 σ_i x : ℝ) +
              (((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit true).map fun q =>
                ((q.part.card : ℝ) / (X_i.card : ℝ)) *
                  branchPotential γ q.unfixed q.part q.nonempty).sum +
              ((1 + (Real.log 2)⁻¹) / (X_i.card : ℝ)) *
                ∑ x ∈ X1, (treePartyBits b1 σ_i x : ℝ)) := add_le_add hb0 hb1
        _ ≤ branchPotential γ J_i X_i hX_i + (1 + (Real.log 2)⁻¹) +
              ((1 + (Real.log 2)⁻¹) / (X_i.card : ℝ)) *
                (∑ x ∈ X0, (treePartyBits b0 σ_i x : ℝ) +
                  ∑ x ∈ X1, (treePartyBits b1 σ_i x : ℝ)) := by linarith
        _ = branchPotential γ J_i X_i hX_i + (1 + (Real.log 2)⁻¹) *
              (((X_i.card : ℝ) + ∑ x ∈ X0, (treePartyBits b0 σ_i x : ℝ) +
                ∑ x ∈ X1, (treePartyBits b1 σ_i x : ℝ)) / (X_i.card : ℝ)) := by
              field_simp [hX_pos.ne']; ring
        _ = branchPotential γ J_i X_i hX_i + (1 + (Real.log 2)⁻¹) *
              ((∑ x ∈ X_i, (treePartyBits (.send hj bit b0 b1) σ_i x : ℝ)) / (X_i.card : ℝ)) := by
              rw [hbits_split]

private lemma claim_32_avg_fixed_le_bits {k n : ℕ} {γ : ℝ} (hγ : γ < 1)
    (t : Fin k) (s : DSState k n γ t.1) :
    ((s.exits t.2).map fun e =>
        ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) * ((Finset.univ \ e.unfixed_i).card : ℝ)).sum ≤
      ((1 + (Real.log 2)⁻¹) / (1 - γ)) *
        ((∑ x : Fin n → Fin 2, (treePartyBits s.tree (s.σ t) x : ℝ)) / (2 : ℝ) ^ n) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hsets_univ : s.sets t = Finset.univ := (s.future_univ t le_rfl).1
  have hunf_univ : s.unfixed t = Finset.univ := (s.future_univ t le_rfl).2
  have hcard_univ : ((s.sets t).card : ℝ) = (2 : ℝ) ^ n := by
    rw [hsets_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast; rfl
  have hpot_init : branchPotential γ (s.unfixed t) (s.sets t) (s.sets_nonempty t) = 0 := by
    dsimp only [branchPotential]
    have hdef := minEntropyDeficiency_flatProjPMF_of_fixed_compl (n := 2) (s.sets_nonempty t)
      (fun x _ y _ c hc => absurd (hunf_univ ▸ Finset.mem_univ c) hc)
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    rw [Nat.cast_ofNat, hlog2, mul_one] at hdef
    rw [hdef, hcard_univ, hunf_univ, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero,
      mul_zero, add_zero, Finset.card_univ, Fintype.card_fin, Real.logb_pow, hlog2, mul_one,
      sub_self]
  have hpot_le := partyRoundAux_potential_le_bits γ t.2 s.tree (s.σ t) (s.sets t)
    (s.sets_nonempty t) (s.unfixed t) (s.fixedVal t) (s.fixed_outside t) (s.dense t)
  have hsum_eq : ∑ x ∈ s.sets t, (treePartyBits s.tree (s.σ t) x : ℝ) =
      ∑ x : Fin n → Fin 2, (treePartyBits s.tree (s.σ t) x : ℝ) := by rw [hsets_univ]
  rw [hpot_init, zero_add, hcard_univ, hsum_eq] at hpot_le
  have hterm_le : ∀ e ∈ s.exits t.2,
      (1 - γ) * (((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) * ((Finset.univ \ e.unfixed_i).card : ℝ)) ≤
        ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) *
          branchPotential γ e.unfixed_i e.sets_i e.sets_i_nonempty := fun e _ => by
    have hnn := minEntropyDeficiency_nonneg (α := Fin 2) (Fintype.card_fin 2) e.unfixed_i
      (flatProjPMF e.sets_i e.sets_i_nonempty e.unfixed_i)
    dsimp only [branchPotential]
    calc (1 - γ) * (((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) *
            ((Finset.univ \ e.unfixed_i).card : ℝ))
        = ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) *
            ((1 - γ) * ((Finset.univ \ e.unfixed_i).card : ℝ)) := by ring
      _ ≤ ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) *
            (minEntropyDeficiency 2 e.unfixed_i
              (flatProjPMF e.sets_i e.sets_i_nonempty e.unfixed_i) +
              (1 - γ) * ((Finset.univ \ e.unfixed_i).card : ℝ)) := by gcongr; linarith
  have hsum_le :
      (1 - γ) * ((s.exits t.2).map fun e =>
          ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) * ((Finset.univ \ e.unfixed_i).card : ℝ)).sum ≤
        (1 + (Real.log 2)⁻¹) *
          ((∑ x : Fin n → Fin 2, (treePartyBits s.tree (s.σ t) x : ℝ)) / (2 : ℝ) ^ n) := by
    rw [← List.sum_map_mul_left]
    refine (list_sum_map_le _ _ _ hterm_le).trans ?_
    rw [DSState.exits_eq]; exact hpot_le
  calc _ = ((1 - γ) * ((s.exits t.2).map fun e =>
          ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) *
            ((Finset.univ \ e.unfixed_i).card : ℝ)).sum) / (1 - γ) := by field_simp [h1γ.ne']
    _ ≤ ((1 + (Real.log 2)⁻¹) *
          ((∑ x : Fin n → Fin 2, (treePartyBits s.tree (s.σ t) x : ℝ)) / (2 : ℝ) ^ n)) /
          (1 - γ) := div_le_div_of_nonneg_right hsum_le h1γ.le
    _ = _ := by ring

/-- **Claim 32** (`paper.md` §4.2, line 804, sharp base-2 form): conditioned on any start state `s`
of party `t` in `DS(Π)`, the expected fixed coordinate count under `Unif_t` is at most
`((1 + (Real.log 2)⁻¹) / (1 - γ)) * s.tree.partyDepth t.1`. -/
theorem claim_32_avg_fixed_le {k n : ℕ} {γ : ℝ} (hγ : γ < 1) (_hk : 0 < k)
    (_P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (t : Fin k)
    (s : DSState k n γ t.1) (_hs : s ∈ dsStartStates γ hγ.le _hk _P t.1 t.2) :
    ((s.exits t.2).map fun e =>
        ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) * ((Finset.univ \ e.unfixed_i).card : ℝ)).sum ≤
      ((1 + (Real.log 2)⁻¹) / (1 - γ)) * (s.tree.partyDepth t.1 : ℝ) := by
  have hbits := claim_32_avg_fixed_le_bits hγ t s
  have hsum : (∑ x : Fin n → Fin 2, (treePartyBits s.tree (s.σ t) x : ℝ)) / (2 : ℝ) ^ n ≤
      (s.tree.partyDepth t.1 : ℝ) := by
    have hle : ∀ x : Fin n → Fin 2,
        (treePartyBits s.tree (s.σ t) x : ℝ) ≤ (s.tree.partyDepth t.1 : ℝ) := fun x => by
      exact_mod_cast treePartyBits_le_partyDepth s.tree (s.σ t) x
    calc (∑ x : Fin n → Fin 2, (treePartyBits s.tree (s.σ t) x : ℝ)) / (2 : ℝ) ^ n
        ≤ (∑ _x : Fin n → Fin 2, (s.tree.partyDepth t.1 : ℝ)) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hle x) (by positivity)
      _ = (s.tree.partyDepth t.1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
  have hfac_nn : 0 ≤ (1 + (Real.log 2)⁻¹) / (1 - γ) :=
    div_nonneg (by positivity) (sub_pos.mpr hγ).le
  exact hbits.trans (mul_le_mul_of_nonneg_left hsum hfac_nn)

private lemma dsStartStates_partyDepth_le {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    ∀ (m : ℕ) (hm : m < k), ∀ s ∈ dsStartStates γ hγ hk P m hm,
      ∀ t : ℕ, s.tree.partyDepth t ≤ P.partyDepth t := by
  intro m; induction m with
  | zero =>
      intro hm s hs t
      simp only [dsStartStates_zero, List.mem_map] at hs
      obtain ⟨_, _, rfl⟩ := hs; exact le_rfl
  | succ m ih =>
      intro hm s' hs' t
      simp only [dsStartStates_succ, List.mem_flatMap] at hs'
      obtain ⟨s, hs, e, he, hrest⟩ := hs'
      cases hnext : e.next with
      | inl _ => simp [hnext] at hrest
      | inr p =>
          obtain ⟨hnm, cont⟩ := p
          simp only [hnext, List.mem_map] at hrest
          obtain ⟨_, _, rfl⟩ := hrest
          have hpd := (partyRoundAux_partyDepth γ (by omega : m < k) s.tree _ _ _ _ _ _ _ e
            he).2.1 hnm cont hnext t
          exact hpd.trans (ih (by omega) s hs t)

private lemma avgFixedSize_le_partyDepth {k n : ℕ} [NeZero n] {γ : ℝ} (hγ : γ < 1)
    (hk : 2 ≤ k) (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (t : Fin k) :
    avgFixedSize γ hγ.le (by omega) P t ≤
      ((1 + (Real.log 2)⁻¹) / (1 - γ)) * (P.partyDepth t.1 : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let denom : ℝ := (n : ℝ) ^ k * (2 : ℝ) ^ ((n - 1) * (k - 1) + n + 1)
  have hdenom : 0 < denom := by dsimp only [denom]; positivity
  let indF : ChainIndInput k n → ℝ := fun z => if chainIndPromise z then 1 / denom else 0
  have hcw : ∀ S : Finset (ChainIndInput k n), chiWeight k n S = ∑ z ∈ S, indF z := fun S => by
    rw [chiWeight_def, chiCount_def, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const_zero, add_zero, mul_one_div]
  have htot_eq : ((dsStartStates γ hγ.le (by omega) P t.1 t.2).map fun s =>
      chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets)).sum = 1 := by
    simp_rw [hcw]
    rw [← dsStartStates_sum γ hγ.le (by omega) P t.1 t.2 indF]
    have h1 := hcw Finset.univ
    rw [← h1, chiWeight_def, chiCount_def, card_chainIndPromise hk]
    push_cast; exact div_self hdenom.ne'
  rw [avgFixedSize_def]
  have hstep : ∀ s ∈ dsStartStates γ hγ.le (by omega) P t.1 t.2,
      chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
        ((s.exits t.2).map fun e =>
          ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) * ((Finset.univ \ e.unfixed_i).card : ℝ)).sum ≤
      chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
        (((1 + (Real.log 2)⁻¹) / (1 - γ)) * (P.partyDepth t.1 : ℝ)) := by
    intro s hs
    refine mul_le_mul_of_nonneg_left ?_ (chiWeight_nonneg _)
    have hc32 := claim_32_avg_fixed_le hγ (by omega) P t s hs
    have hpd : (s.tree.partyDepth t.1 : ℝ) ≤ (P.partyDepth t.1 : ℝ) := by
      exact_mod_cast dsStartStates_partyDepth_le γ hγ.le (by omega) P t.1 t.2 s hs t.1
    have hfac_nn : 0 ≤ (1 + (Real.log 2)⁻¹) / (1 - γ) :=
      div_nonneg (by positivity) (sub_pos.mpr hγ).le
    exact hc32.trans (mul_le_mul_of_nonneg_left hpd hfac_nn)
  calc ((dsStartStates γ hγ.le (by omega) P t.1 t.2).map fun s =>
          chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
            ((s.exits t.2).map fun e =>
              ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) *
                ((Finset.univ \ e.unfixed_i).card : ℝ)).sum).sum
      ≤ ((dsStartStates γ hγ.le (by omega) P t.1 t.2).map fun s =>
          chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
            (((1 + (Real.log 2)⁻¹) / (1 - γ)) * (P.partyDepth t.1 : ℝ))).sum :=
        list_sum_map_le _ _ _ hstep
    _ = ((dsStartStates γ hγ.le (by omega) P t.1 t.2).map fun s =>
          chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets)).sum *
          (((1 + (Real.log 2)⁻¹) / (1 - γ)) * (P.partyDepth t.1 : ℝ)) := by
        rw [List.sum_map_mul_right]
    _ = ((1 + (Real.log 2)⁻¹) / (1 - γ)) * (P.partyDepth t.1 : ℝ) := by rw [htot_eq, one_mul]

/-- **Lemma 31** (`paper.md` §4.2, line 796, sharp base-2 form): for any `γ < 1` and protocol `P`
with signature `C`, the total average fixed size is at most
`((1 + (Real.log 2)⁻¹) / (1 - γ)) * ∑ t, C t`. -/
theorem lemma_31_sum_avg_fixed_le {k n : ℕ} [NeZero n] {γ : ℝ} (hγ : γ < 1) (hk : 2 ≤ k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0)
    (C : Fin k → ℕ) (hC : P.HasSignature C) :
    ∑ t : Fin k, avgFixedSize γ hγ.le (by omega) P t ≤
      ((1 + (Real.log 2)⁻¹) / (1 - γ)) * ∑ t : Fin k, (C t : ℝ) := by
  rw [OneWayTree.hasSignature_iff] at hC
  have hfac_nn : 0 ≤ (1 + (Real.log 2)⁻¹) / (1 - γ) :=
    div_nonneg (by positivity) (sub_pos.mpr hγ).le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have h1 := avgFixedSize_le_partyDepth hγ hk P t
  have h2 : (P.partyDepth t.1 : ℝ) ≤ (C t : ℝ) := by exact_mod_cast hC t
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hfac_nn)

/-! ### 3. Theorem 22 and Theorem 7 (`CHAININD_k` Lower Bounds) -/

private lemma one_add_inv_log_two_lt_three : (1 : ℝ) + (Real.log 2)⁻¹ < 3 := by
  have hlog2 : (0.6 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hinv : (Real.log 2)⁻¹ < (0.6 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hlog2
  linarith

/-- **Theorem 22** (`paper.md` §4, line 611): every deterministic one-way `k`-party protocol `P`
(`k ≥ 2`) with signature `(C₁, ..., C_k)` achieving advantage `2ε` (`0 < ε ≤ 1/4`) on `χ_k`
satisfies `∑ t, C t ≥ max ((1/32) * ε² * n / k) ((1/8) * ε * √n)`. -/
theorem theorem_22_chained_index_lower {k n : ℕ} [NeZero n] (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0)
    (C : Fin k → ℕ) (hC : P.HasSignature C)
    (hacc : 1 / 2 + 2 * ε ≤
      ((hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z}).toReal) :
    max ((1 / 32 : ℝ) * ε ^ 2 * (n : ℝ) / (k : ℝ)) ((1 / 8 : ℝ) * ε * Real.sqrt n) ≤
      ∑ t : Fin k, (C t : ℝ) := by
  classical
  have hC' : ∀ t : Fin k, P.partyDepth t.1 ≤ C t := (OneWayTree.hasSignature_iff P C).mp hC
  let m : ℕ := max 1 (talkingParties P).card
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_le_k : m ≤ k := max_le (by omega) ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))
  let γ : ℝ := 1 - 2 * ε / (m : ℝ)
  have hγ_lt : γ < 1 := by dsimp only [γ]; linarith [show 0 < 2 * ε / (m : ℝ) by positivity]
  have hγ_cond :
      Real.logb 2 (1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^
        (1 / (max 1 (talkingParties P).card : ℝ))) ≤ γ := by
    have hrem := remark_27_gamma_bound hm1 hε0 hε1
    simpa [m, γ] using hrem
  have h26 := lemma_26_acc_le_avg_fixed hk hε0 hε1 hγ_lt.le hγ_cond
  have hsum_sub :
      ∑ t : Fin (k - 1), avgFixedSize γ hγ_lt.le (by omega) P ⟨t.1, by omega⟩ ≤
        ∑ t : Fin k, avgFixedSize γ hγ_lt.le (by omega) P t := by
    have hnn : ∀ t : Fin k, 0 ≤ avgFixedSize γ hγ_lt.le (by omega) P t := fun t => by
      rw [avgFixedSize_def]
      refine List.sum_nonneg fun x hx => ?_
      simp only [List.mem_map] at hx; obtain ⟨s, _, rfl⟩ := hx
      refine mul_nonneg (chiWeight_nonneg _) (List.sum_nonneg fun y hy => ?_)
      simp only [List.mem_map] at hy; obtain ⟨e, _, rfl⟩ := hy; positivity
    let f : Fin (k - 1) ↪ Fin k := ⟨fun t => ⟨t.1, by omega⟩, fun a b h =>
      Fin.ext (Fin.mk.inj h)⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map f))
      (fun t _ _ => hnn t)
    rw [Finset.sum_map] at hle
    exact hle
  have hsum_31 :
      ∑ t : Fin k, avgFixedSize γ hγ_lt.le (by omega) P t ≤
        ((1 + (Real.log 2)⁻¹) / (1 - γ)) * ∑ t : Fin k, (C t : ℝ) :=
    lemma_31_sum_avg_fixed_le hγ_lt hk P C hC
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hconst : (1 + (Real.log 2)⁻¹) / (1 - γ) ≤ 3 * (m : ℝ) / (2 * ε) := by
    have h1γ : 1 - γ = 2 * ε / (m : ℝ) := by dsimp only [γ]; ring
    rw [h1γ, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right one_add_inv_log_two_lt_three.le (by positivity)) (by positivity)
  have hS_nn : 0 ≤ ∑ t : Fin k, (C t : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hstep1 : ε ≤ (2 / (n : ℝ)) * ((3 * (m : ℝ) / (2 * ε)) * ∑ t : Fin k, (C t : ℝ)) := by
    have h31' : ∑ t : Fin (k - 1), avgFixedSize γ hγ_lt.le (by omega) P ⟨t.1, by omega⟩ ≤
        (3 * (m : ℝ) / (2 * ε)) * ∑ t : Fin k, (C t : ℝ) :=
      hsum_sub.trans (hsum_31.trans (mul_le_mul_of_nonneg_right hconst hS_nn))
    have hmul : (2 / (n : ℝ)) *
          ∑ t : Fin (k - 1), avgFixedSize γ hγ_lt.le (by omega) P ⟨t.1, by omega⟩ ≤
        (2 / (n : ℝ)) * ((3 * (m : ℝ) / (2 * ε)) * ∑ t : Fin k, (C t : ℝ)) :=
      mul_le_mul_of_nonneg_left h31' (by positivity)
    linarith
  have hS_ge_m_inv : ε ^ 2 * (n : ℝ) / (3 * (m : ℝ)) ≤ ∑ t : Fin k, (C t : ℝ) := by
    have hsimp : (2 / (n : ℝ)) * ((3 * (m : ℝ) / (2 * ε)) * ∑ t : Fin k, (C t : ℝ)) =
        (3 * (m : ℝ) / (ε * (n : ℝ))) * ∑ t : Fin k, (C t : ℝ) := by
      field_simp [hn_pos.ne', hε0.ne']
    rw [hsimp] at hstep1
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ ε * (n : ℝ))
    have hlhs : ε * (n : ℝ) * ((3 * (m : ℝ) / (ε * (n : ℝ))) * ∑ t : Fin k, (C t : ℝ)) =
        3 * (m : ℝ) * ∑ t : Fin k, (C t : ℝ) := by
      field_simp [hn_pos.ne', hε0.ne']
    nlinarith
  have hbound1 : (1 / 32 : ℝ) * ε ^ 2 * (n : ℝ) / (k : ℝ) ≤ ∑ t : Fin k, (C t : ℝ) := by
    have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_le_k
    have hdiv : ε ^ 2 * (n : ℝ) / (3 * (k : ℝ)) ≤ ε ^ 2 * (n : ℝ) / (3 * (m : ℝ)) := by
      gcongr
    have hcmp : (1 / 32 : ℝ) * ε ^ 2 * (n : ℝ) / (k : ℝ) ≤ ε ^ 2 * (n : ℝ) / (3 * (k : ℝ)) := by
      rw [show (1 / 32 : ℝ) * ε ^ 2 * (n : ℝ) / (k : ℝ) = (1 / 32) * (ε ^ 2 * (n : ℝ) / (k : ℝ)) by
          ring,
        show ε ^ 2 * (n : ℝ) / (3 * (k : ℝ)) = (1 / 3) * (ε ^ 2 * (n : ℝ) / (k : ℝ)) by ring]
      gcongr; norm_num
    exact (hcmp.trans hdiv).trans hS_ge_m_inv
  have htalk_ne : (talkingParties P).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hpd0 : ∀ t : Fin k, P.partyDepth t.1 = 0 := fun t => by
      by_contra hne
      have hmem : t ∈ talkingParties P := (mem_talkingParties P t).mpr (by omega)
      rw [hempty] at hmem; simp at hmem
    have havg0 : ∀ t : Fin k, avgFixedSize γ hγ_lt.le (by omega) P t ≤ 0 := fun t => by
      have hle := avgFixedSize_le_partyDepth hγ_lt hk P t
      simpa [hpd0 t] using hle
    have hsum0 : ∑ t : Fin (k - 1), avgFixedSize γ hγ_lt.le (by omega) P ⟨t.1, by omega⟩ ≤ 0 :=
      hsum_sub.trans (Finset.sum_nonpos fun t _ => havg0 t)
    have hmul0 : (2 / (n : ℝ)) *
        ∑ t : Fin (k - 1), avgFixedSize γ hγ_lt.le (by omega) P ⟨t.1, by omega⟩ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum0
    linarith
  have hm_eq : m = (talkingParties P).card :=
    max_eq_right (Finset.card_pos.mpr htalk_ne)
  have hm_le_S : (m : ℝ) ≤ ∑ t : Fin k, (C t : ℝ) := by
    have hmc : (talkingParties P).card = ∑ _ ∈ talkingParties P, 1 :=
      Finset.card_eq_sum_ones _
    rw [hm_eq, hmc, Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum fun t ht => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => Nat.cast_nonneg _)
    have hpd : 1 ≤ P.partyDepth t.1 := (mem_talkingParties P t).mp ht
    have hct : 1 ≤ C t := hpd.trans (hC' t)
    exact_mod_cast hct
  have hsq : ((1 / 8 : ℝ) * ε * Real.sqrt n) ^ 2 ≤ (∑ t : Fin k, (C t : ℝ)) ^ 2 := by
    have hmul : (m : ℝ) * (ε ^ 2 * (n : ℝ) / (3 * (m : ℝ))) ≤
        (∑ t : Fin k, (C t : ℝ)) * (∑ t : Fin k, (C t : ℝ)) :=
      mul_le_mul hm_le_S hS_ge_m_inv (by positivity) hS_nn
    have hcancel : (m : ℝ) * (ε ^ 2 * (n : ℝ) / (3 * (m : ℝ))) = ε ^ 2 * (n : ℝ) / 3 := by
      field_simp [hm_pos.ne']
    have hsq_lhs : ((1 / 8 : ℝ) * ε * Real.sqrt n) ^ 2 = (1 / 64 : ℝ) * ε ^ 2 * (n : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    rw [hcancel, ← sq] at hmul
    rw [hsq_lhs]
    have h164 : (1 / 64 : ℝ) * ε ^ 2 * (n : ℝ) ≤ ε ^ 2 * (n : ℝ) / 3 := by
      have : (0 : ℝ) ≤ ε ^ 2 * (n : ℝ) := by positivity
      linarith
    exact h164.trans hmul
  have hbound2 : (1 / 8 : ℝ) * ε * Real.sqrt n ≤ ∑ t : Fin k, (C t : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (1 / 8 : ℝ) * ε * Real.sqrt n by positivity]
  exact max_le hbound1 hbound2

private lemma hardDistChi_bind_map_toOuterMeasure {k n : ℕ} [NeZero n] (hk : 2 ≤ k)
    (μ : PMF (OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0)) :
    ((hardDistChi k n).bind fun z => μ.map fun P => (z, P.run z)).toOuterMeasure
        {p | p.2 = chainIndTarget hk p.1} =
      ∑' P, μ P * (hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z} := by
  rw [PMF.toOuterMeasure_bind_apply]
  simp_rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]; refine tsum_congr fun P => ?_; refine tsum_congr fun z => ?_
  by_cases h : P.run z = chainIndTarget hk z
  · simp [Set.indicator_of_mem, h]; ring
  · simp [Set.indicator_of_notMem, h]

private lemma hardDistChi_bind_map_toOuterMeasure_z {k n : ℕ} [NeZero n] (hk : 2 ≤ k)
    (μ : PMF (OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0)) :
    ((hardDistChi k n).bind fun z => μ.map fun P => (z, P.run z)).toOuterMeasure
        {p | p.2 = chainIndTarget hk p.1} =
      ∑' z, hardDistChi k n z * μ.toOuterMeasure {P | P.run z = chainIndTarget hk z} := by
  rw [PMF.toOuterMeasure_bind_apply]
  simp_rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_; refine tsum_congr fun P => ?_
  by_cases h : P.run z = chainIndTarget hk z
  · simp [Set.indicator_of_mem, h]
  · simp [Set.indicator_of_notMem, h]

/-- **Theorem 22 (public-coin randomized version)** (`paper.md` §4, line 611): if a public-coin
randomized protocol `μ` achieves accuracy `≥ 1/2 + 2ε` on `χ_k` (`0 < ε ≤ 1/4`), then some
deterministic protocol `P ∈ μ.support` satisfies the signature lower bound of Theorem 22. -/
theorem theorem_22_chained_index_rand_lower {k n : ℕ} [NeZero n] (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (μ : PMF (OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0))
    (hacc : 1 / 2 + 2 * ε ≤
      (((hardDistChi k n).bind fun z => μ.map fun P => (z, P.run z)).toOuterMeasure
        {p | p.2 = chainIndTarget hk p.1}).toReal) :
    ∃ P ∈ μ.support,
      1 / 2 + 2 * ε ≤
        ((hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z}).toReal ∧
      ∀ C : Fin k → ℕ, P.HasSignature C →
        max ((1 / 32 : ℝ) * ε ^ 2 * (n : ℝ) / (k : ℝ)) ((1 / 8 : ℝ) * ε * Real.sqrt n) ≤
          ∑ t : Fin k, (C t : ℝ) := by
  classical
  by_contra hnot
  push Not at hnot
  have hP_lt : ∀ P ∈ μ.support,
      (hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z} <
        ENNReal.ofReal (1 / 2 + 2 * ε) := by
    intro P hP
    by_cases hge : 1 / 2 + 2 * ε ≤
        ((hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z}).toReal
    · obtain ⟨C, hC, hlt⟩ := hnot P hP hge
      exact absurd (theorem_22_chained_index_lower hk hε0 hε1 P C hC hge) (not_le.mpr hlt)
    · push Not at hge
      have hle1 : (hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z} ≤ 1 := by
        calc _ ≤ (hardDistChi k n).toOuterMeasure Set.univ :=
              (hardDistChi k n).toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by
              rw [PMF.toOuterMeasure_apply, Set.indicator_univ]; exact (hardDistChi k n).tsum_coe
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hge
  obtain ⟨P₀, hP₀⟩ := μ.support_nonempty
  have hP₀_pos : 0 < μ P₀ := pos_iff_ne_zero.mpr ((PMF.mem_support_iff μ P₀).mp hP₀)
  have hP₀_ne_top : μ P₀ ≠ ⊤ := PMF.apply_ne_top μ P₀
  have hstrict : μ P₀ * (hardDistChi k n).toOuterMeasure {z | P₀.run z = chainIndTarget hk z} <
      μ P₀ * ENNReal.ofReal (1 / 2 + 2 * ε) := by
    rw [mul_comm (μ P₀), mul_comm (μ P₀)]
    exact ENNReal.mul_lt_mul_left hP₀_pos.ne' hP₀_ne_top (hP_lt P₀ hP₀)
  have hle_all : ∀ P,
      μ P * (hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z} ≤
        μ P * ENNReal.ofReal (1 / 2 + 2 * ε) := fun P => by
    by_cases hP : P ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (hP_lt P hP).le zero_le
    · simp [(PMF.apply_eq_zero_iff μ P).mpr hP]
  have hsum_rest_le :
      (∑' P, if P = P₀ then 0 else
          μ P * (hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z}) ≤
        (∑' P, if P = P₀ then 0 else μ P * ENNReal.ofReal (1 / 2 + 2 * ε)) := by
    refine tsum_le_tsum fun P => ?_
    split_ifs with h
    · rfl
    · exact hle_all P
  have hsum_rest_ne_top :
      (∑' P, if P = P₀ then 0 else μ P * ENNReal.ofReal (1 / 2 + 2 * ε)) ≠ ⊤ := by
    have hle : (∑' P, if P = P₀ then 0 else μ P * ENNReal.ofReal (1 / 2 + 2 * ε)) ≤
        ENNReal.ofReal (1 / 2 + 2 * ε) := by
      calc _ ≤ ∑' P, μ P * ENNReal.ofReal (1 / 2 + 2 * ε) :=
            tsum_le_tsum fun P => by split_ifs <;> simp
        _ = (∑' P, μ P) * ENNReal.ofReal (1 / 2 + 2 * ε) := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (1 / 2 + 2 * ε) := by rw [μ.tsum_coe, one_mul]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hsum_lhs_ne_top :
      (∑' P, if P = P₀ then 0 else
          μ P * (hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z}) ≠ ⊤ :=
    ne_top_of_le_ne_top hsum_rest_ne_top hsum_rest_le
  have hlt_tot :
      ((hardDistChi k n).bind fun z => μ.map fun P => (z, P.run z)).toOuterMeasure
          {p | p.2 = chainIndTarget hk p.1} < ENNReal.ofReal (1 / 2 + 2 * ε) := by
    rw [hardDistChi_bind_map_toOuterMeasure]
    have hsplit1 :
        (∑' P, μ P * (hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z}) =
          μ P₀ * (hardDistChi k n).toOuterMeasure {z | P₀.run z = chainIndTarget hk z} +
            ∑' P, if P = P₀ then 0 else
              μ P * (hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z} :=
      tsum_eq_add_tsum_ite P₀
    have hconst_eq : ENNReal.ofReal (1 / 2 + 2 * ε) =
        ∑' P, μ P * ENNReal.ofReal (1 / 2 + 2 * ε) := by
      rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    have hsplit2 : ENNReal.ofReal (1 / 2 + 2 * ε) =
        μ P₀ * ENNReal.ofReal (1 / 2 + 2 * ε) +
          ∑' P, if P = P₀ then 0 else μ P * ENNReal.ofReal (1 / 2 + 2 * ε) := by
      conv_lhs => rw [hconst_eq]
      exact tsum_eq_add_tsum_ite (f := fun P => μ P * ENNReal.ofReal (1 / 2 + 2 * ε)) P₀
    rw [hsplit1, hsplit2]
    exact ENNReal.add_lt_add_of_lt_of_le hsum_lhs_ne_top hstrict hsum_rest_le
  have hreal_lt :
      (((hardDistChi k n).bind fun z => μ.map fun P => (z, P.run z)).toOuterMeasure
          {p | p.2 = chainIndTarget hk p.1}).toReal < 1 / 2 + 2 * ε := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt_tot
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  linarith

/-! ### 3b. Depth-Based Chained Index Lower Bound (`Theorem 7`) -/

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

private lemma stage_chiWeight_sum_one {k n : ℕ} [NeZero n] (γ : ℝ) (hγ : γ ≤ 1) (hk : 2 ≤ k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (m : ℕ) (hm : m < k) :
    ((dsStartStates γ hγ (by omega) P m hm).map fun s =>
      chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets)).sum = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let denom : ℝ := (n : ℝ) ^ k * (2 : ℝ) ^ ((n - 1) * (k - 1) + n + 1)
  have hdenom : 0 < denom := by dsimp only [denom]; positivity
  let indF : ChainIndInput k n → ℝ := fun z => if chainIndPromise z then 1 / denom else 0
  have hcw : ∀ S : Finset (ChainIndInput k n), chiWeight k n S = ∑ z ∈ S, indF z := fun S => by
    rw [chiWeight_def, chiCount_def, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const_zero, add_zero, mul_one_div]
  simp_rw [hcw]
  rw [← dsStartStates_sum γ hγ (by omega) P m hm indF]
  have h1 := hcw Finset.univ
  rw [← h1, chiWeight_def, chiCount_def, card_chainIndPromise hk]
  push_cast; exact div_self hdenom.ne'

private noncomputable def stageChiBits {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 2 ≤ k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (m : ℕ) (hm : m < k) : ℝ :=
  ((dsStartStates γ hγ (by omega) P m hm).map fun s =>
    ∑ x : Fin n → Fin 2, chiNextDensity s x * (treePartyBits s.tree (s.σ ⟨m, hm⟩) x : ℝ)).sum

private lemma sum_stageChiBits_le_depth {k n : ℕ} [NeZero n] (γ : ℝ) (hγ : γ ≤ 1) (hk : 2 ≤ k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    ∑ t : Fin (k - 1), stageChiBits γ hγ hk P t.1 (by omega) ≤ (P.depth : ℝ) := by
  classical
  let denom : ℝ := (n : ℝ) ^ k * (2 : ℝ) ^ ((n - 1) * (k - 1) + n + 1)
  let indF : ChainIndInput k n → ℝ := fun z => if chainIndPromise z then 1 / denom else 0
  have hcw : ∀ S : Finset (ChainIndInput k n), chiWeight k n S = ∑ z ∈ S, indF z := fun S => by
    rw [chiWeight_def, chiCount_def, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const_zero, add_zero, mul_one_div]
  let stagePot : (m : ℕ) → m < k → ℝ := fun m hm =>
    ((dsStartStates γ hγ (by omega) P m hm).map fun s =>
      chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets) * (s.tree.depth : ℝ)).sum
  have hpot0 : stagePot 0 (by omega) = (P.depth : ℝ) := by
    dsimp only [stagePot]
    have h1 : ∀ s ∈ dsStartStates γ hγ (by omega) P 0 (by omega),
        chiWeight k n (stageRect k n 1 s.σ s.boolSets) * (s.tree.depth : ℝ) =
          chiWeight k n (stageRect k n 1 s.σ s.boolSets) * (P.depth : ℝ) := by
      intro s hs; simp only [dsStartStates_zero, List.mem_map] at hs
      obtain ⟨_, _, rfl⟩ := hs; rfl
    rw [List.map_congr_left h1, List.sum_map_mul_right,
      stage_chiWeight_sum_one γ hγ hk P 0 (by omega), one_mul]
  have hpot_nn : ∀ (m : ℕ) (hm : m < k), 0 ≤ stagePot m hm := fun m hm =>
    List.sum_nonneg fun x hx => by
      simp only [List.mem_map] at hx; obtain ⟨s, _, rfl⟩ := hx
      exact mul_nonneg (chiWeight_nonneg _) (Nat.cast_nonneg _)
  have hstep : ∀ (m : ℕ) (hm : m + 1 < k),
      stageChiBits γ hγ hk P m (by omega) + stagePot (m + 1) hm ≤ stagePot m (by omega) := by
    intro m hm
    have hpot_succ : stagePot (m + 1) hm =
        ((dsStartStates γ hγ (by omega) P m (by omega)).map fun s =>
          ((s.exits (by omega : m < k)).map fun e =>
            match e.next with
            | Sum.inl _ => 0
            | Sum.inr ⟨_, cont⟩ =>
                ((List.finRange n).map fun ρ =>
                  chiWeight k n (stageRect k n (m + 2) (dsStepState hm s e cont ρ).σ
                    (dsStepState hm s e cont ρ).boolSets) * (cont.depth : ℝ)).sum).sum).sum := by
      simp only [stagePot, dsStartStates_succ, List.map_flatMap, list_sum_flatMap]
      refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      cases e.next with
      | inl _ => simp
      | inr p => simp [List.map_map, Function.comp_def]
    have hs_le : ∀ s ∈ dsStartStates γ hγ (by omega) P m (by omega),
        (∑ x : Fin n → Fin 2,
            chiNextDensity s x * (treePartyBits s.tree (s.σ ⟨m, by omega⟩) x : ℝ)) +
          ((s.exits (by omega : m < k)).map fun e =>
            match e.next with
            | Sum.inl _ => 0
            | Sum.inr ⟨_, cont⟩ =>
                ((List.finRange n).map fun ρ =>
                  chiWeight k n (stageRect k n (m + 2) (dsStepState hm s e cont ρ).σ
                    (dsStepState hm s e cont ρ).boolSets) * (cont.depth : ℝ)).sum).sum ≤
          chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets) * (s.tree.depth : ℝ) := by
      intro s _
      have huniv : s.sets ⟨m, by omega⟩ = Finset.univ :=
        (s.future_univ ⟨m, by omega⟩ le_rfl).1
      have hsum_x : (∑ x : Fin n → Fin 2,
            chiNextDensity s x * (treePartyBits s.tree (s.σ ⟨m, by omega⟩) x : ℝ)) =
          ((s.exits (by omega : m < k)).map fun e =>
            ∑ x ∈ e.sets_i,
              chiNextDensity s x * (treePartyBits s.tree (s.σ ⟨m, by omega⟩) x : ℝ)).sum := by
        calc _ = ∑ x ∈ s.sets ⟨m, by omega⟩,
                chiNextDensity s x * (treePartyBits s.tree (s.σ ⟨m, by omega⟩) x : ℝ) := by
                rw [huniv]
          _ = _ := by
              rw [DSState.exits_eq]
              exact partyRoundAux_sum γ (by omega : m < k) s.tree (s.σ ⟨m, by omega⟩)
                (s.sets ⟨m, by omega⟩) (s.sets_nonempty _) (s.unfixed _) (s.fixedVal _)
                (s.fixed_outside _) (s.dense _) _
      have hexit_le : ∀ e ∈ s.exits (by omega : m < k),
          (∑ x ∈ e.sets_i,
              chiNextDensity s x * (treePartyBits s.tree (s.σ ⟨m, by omega⟩) x : ℝ)) +
            (match e.next with
            | Sum.inl _ => 0
            | Sum.inr ⟨_, cont⟩ =>
                ((List.finRange n).map fun ρ =>
                  chiWeight k n (stageRect k n (m + 2) (dsStepState hm s e cont ρ).σ
                    (dsStepState hm s e cont ρ).boolSets) * (cont.depth : ℝ)).sum) ≤
          (match e.next with
            | Sum.inl _ => 0
            | Sum.inr ⟨_, cont⟩ =>
                ((List.finRange n).map fun ρ =>
                  chiWeight k n (stageRect k n (m + 2) (dsStepState hm s e cont ρ).σ
                    (dsStepState hm s e cont ρ).boolSets)).sum) * (s.tree.depth : ℝ) := by
        intro e he
        cases hnext : e.next with
        | inl out =>
            exfalso
            have := (partyRoundAux_partyDepth γ (by omega : m < k) s.tree _ _ _ _ _ _ _ e
              he).2.2 out hnext
            omega
        | inr p =>
            obtain ⟨hnm, cont⟩ := p
            have hbits : ∀ x ∈ e.sets_i,
                chiNextDensity s x * (treePartyBits s.tree (s.σ ⟨m, by omega⟩) x : ℝ) ≤
                  chiNextDensity s x * ((s.tree.depth : ℝ) - (cont.depth : ℝ)) := fun x hx => by
              refine mul_le_mul_of_nonneg_left ?_ (chiNextDensity_nonneg s x)
              have hleR : (treePartyBits s.tree (s.σ ⟨m, by omega⟩) x : ℝ) + (cont.depth : ℝ) ≤
                  (s.tree.depth : ℝ) := by
                exact_mod_cast treePartyBits_add_cont_depth_le γ (by omega : m < k) s.tree
                  (s.σ ⟨m, by omega⟩) (s.sets ⟨m, by omega⟩) (s.sets_nonempty _) (s.unfixed _)
                  (s.fixedVal _) (s.fixed_outside _) (s.dense _) e he hnm cont hnext x hx
              linarith
            have hsum_b := (Finset.sum_le_sum hbits).trans_eq (Finset.sum_mul _ _ _).symm
            have hchi_eq :
                ((List.finRange n).map fun ρ =>
                  chiWeight k n (stageRect k n (m + 2) (dsStepState hm s e cont ρ).σ
                    (dsStepState hm s e cont ρ).boolSets)).sum =
                  ∑ x ∈ e.sets_i, chiNextDensity s x := by
              rw [← Fin.sum_univ_def]
              exact sum_dsStepState_chiWeight_eq hk ⟨m, by omega⟩ hm s e cont
            rw [← hchi_eq] at hsum_b
            dsimp only; rw [List.sum_map_mul_right]; linarith
      have htot_s : ((s.exits (by omega : m < k)).map fun e =>
            match e.next with
            | Sum.inl _ => 0
            | Sum.inr ⟨_, cont⟩ =>
                ((List.finRange n).map fun ρ =>
                  chiWeight k n (stageRect k n (m + 2) (dsStepState hm s e cont ρ).σ
                    (dsStepState hm s e cont ρ).boolSets)).sum).sum =
          chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets) := by
        rw [hcw, stageRect_step_split hm s indF]
        refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
        cases e.next with
        | inl _ => rfl
        | inr p => dsimp only; exact congrArg List.sum (List.map_congr_left fun ρ _ => hcw _)
      have hlist := list_sum_map_le (s.exits (by omega : m < k)) _ _ hexit_le
      rw [list_sum_map_add, List.sum_map_mul_right, htot_s, ← hsum_x] at hlist
      exact hlist
    rw [hpot_succ]; dsimp only [stageChiBits, stagePot]
    have hsum_all := list_sum_map_le (dsStartStates γ hγ (by omega) P m (by omega)) _ _ hs_le
    rwa [list_sum_map_add] at hsum_all
  have hrec : ∀ (m : ℕ) (hm : m < k),
      (∑ t ∈ Finset.range m, if ht : t < k then stageChiBits γ hγ hk P t ht else 0) +
        stagePot m hm ≤ (P.depth : ℝ) := by
    intro m; induction m with
    | zero => intro hm; simp [hpot0]
    | succ m ih =>
        intro hm
        simp only [Finset.sum_range_succ, show m < k by omega, ↓reduceDIte]
        have hs1 := hstep m hm
        have hs2 := ih (by omega)
        linarith
  have hfin := hrec (k - 1) (by omega)
  have hnn : 0 ≤ stagePot (k - 1) (by omega) := hpot_nn (k - 1) (by omega)
  rw [← Fin.sum_univ_eq_sum_range] at hfin
  have hrw : ∑ t : Fin (k - 1), stageChiBits γ hγ hk P t.1 (by omega) =
      ∑ t : Fin (k - 1), if ht : t.1 < k then stageChiBits γ hγ hk P t.1 ht else 0 :=
    Finset.sum_congr rfl fun t _ => by simp [show t.1 < k by omega]
  rw [hrw]; linarith

private lemma avgFixedSize_le_bits_term {k n : ℕ} {γ : ℝ} (hγ : γ < 1) (hk : 2 ≤ k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (t : Fin k) :
    avgFixedSize γ hγ.le (by omega) P t ≤
      ((1 + (Real.log 2)⁻¹) / (1 - γ)) *
        ((dsStartStates γ hγ.le (by omega) P t.1 t.2).map fun s =>
          chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
            ((∑ x : Fin n → Fin 2, (treePartyBits s.tree (s.σ t) x : ℝ)) / (2 : ℝ) ^ n)).sum := by
  rw [avgFixedSize_def]
  have h1 := list_sum_map_le (dsStartStates γ hγ.le (by omega) P t.1 t.2) _ _ fun s _ =>
    mul_le_mul_of_nonneg_left (claim_32_avg_fixed_le_bits hγ t s)
      (chiWeight_nonneg (stageRect k n (t.1 + 1) s.σ s.boolSets))
  refine h1.trans_eq ?_
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun s _ => by ring)

private lemma sum_avgFixedSize_depth_le {k n : ℕ} [NeZero n] {γ : ℝ} (hγ : γ < 1) (hk : 2 ≤ k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0)
    (h1D : 1 ≤ P.depth) (hDn : 96 * P.depth < n) :
    ∑ t : Fin (k - 1), avgFixedSize γ hγ.le (by omega) P ⟨t.1, by omega⟩ ≤
      ((1 + (Real.log 2)⁻¹) / (1 - γ)) * (3 * (P.depth : ℝ)) := by
  classical
  let D : ℕ := P.depth
  let bitsTerm : Fin (k - 1) → ℝ := fun t =>
    ((dsStartStates γ hγ.le (by omega) P t.1 (by omega)).map fun s =>
      chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
        ((∑ x : Fin n → Fin 2, (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ)) /
          (2 : ℝ) ^ n)).sum
  have hfac_nn : 0 ≤ (1 + (Real.log 2)⁻¹) / (1 - γ) :=
    div_nonneg (by positivity) (sub_pos.mpr hγ).le
  have havg_le_bits :
      ∑ t : Fin (k - 1), avgFixedSize γ hγ.le (by omega) P ⟨t.1, by omega⟩ ≤
        ((1 + (Real.log 2)⁻¹) / (1 - γ)) * ∑ t : Fin (k - 1), bitsTerm t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => avgFixedSize_le_bits_term hγ hk P ⟨t.1, by omega⟩
  have hterm_le : ∀ t : Fin (k - 1),
      bitsTerm t ≤ 2 * stageChiBits γ hγ.le hk P t.1 (by omega) +
        (if (⟨t.1, by omega⟩ : Fin k) ∈ talkingParties P then
          (D : ℝ) * (2 * (9 / 10 : ℝ) ^ n) else 0) := fun t => by
    by_cases htalk : (⟨t.1, by omega⟩ : Fin k) ∈ talkingParties P
    · simp only [htalk, ↓reduceIte]
      have hs_le : ∀ s ∈ dsStartStates γ hγ.le (by omega) P t.1 (by omega),
          chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
            ((∑ x : Fin n → Fin 2, (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ)) /
              (2 : ℝ) ^ n) ≤
            2 * (∑ x : Fin n → Fin 2,
              chiNextDensity s x * (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ)) +
              chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
                ((D : ℝ) * (((badX n).card : ℝ) / (2 : ℝ) ^ n)) := fun s hs => by
        have hsdepth : s.tree.depth ≤ D := dsStartStates_depth_le γ hγ.le (by omega) P t.1 _ s hs
        have hx_le : ∀ x : Fin n → Fin 2,
            chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
              ((treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ) / (2 : ℝ) ^ n) ≤
              2 * (chiNextDensity s x * (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ)) +
                (if x ∈ badX n then
                  chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
                    ((D : ℝ) / (2 : ℝ) ^ n) else 0) := fun x => by
          by_cases hx : x ∈ badX n
          · simp only [hx, ↓reduceIte]
            have hleD : (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ) ≤ D := by
              exact_mod_cast (treePartyBits_le_depth s.tree (s.σ ⟨t.1, by omega⟩) x).trans hsdepth
            have h1 : chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
                  ((treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ) / (2 : ℝ) ^ n) ≤
                chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) * ((D : ℝ) / (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hleD (by positivity))
                (chiWeight_nonneg _)
            have h2 : 0 ≤ 2 * (chiNextDensity s x *
                (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ)) :=
              mul_nonneg (by norm_num) (mul_nonneg (chiNextDensity_nonneg s x) (Nat.cast_nonneg _))
            linarith
          · simp only [hx, ↓reduceIte]
            simp only [mem_badX, not_or, not_lt] at hx
            have hcd := chiWeight_div_le_two_chiNextDensity hk s hx.1 hx.2
            have hmul := mul_le_mul_of_nonneg_right hcd
              (Nat.cast_nonneg (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x))
            linarith [show chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
                ((treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ) / (2 : ℝ) ^ n) =
                (chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) / (2 : ℝ) ^ n) *
                (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ) by ring]
        have hsum_x := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hx_le x
        rw [Finset.sum_add_distrib] at hsum_x
        have hr1 : (∑ x : Fin n → Fin 2,
              2 * (chiNextDensity s x * (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ))) =
            2 * ∑ x : Fin n → Fin 2,
              chiNextDensity s x * (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ) := by
          rw [← Finset.mul_sum]
        have hr2 : (∑ x : Fin n → Fin 2, if x ∈ badX n then
              chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
                ((D : ℝ) / (2 : ℝ) ^ n) else 0) =
            chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
              ((D : ℝ) * (((badX n).card : ℝ) / (2 : ℝ) ^ n)) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
        calc chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
              ((∑ x : Fin n → Fin 2, (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ)) /
                (2 : ℝ) ^ n)
            = ∑ x : Fin n → Fin 2,
                chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
                  ((treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ) / (2 : ℝ) ^ n) := by
              rw [Finset.sum_div, Finset.mul_sum]
          _ ≤ _ := hsum_x
          _ = _ := by rw [hr1, hr2]
      have hsum_s := list_sum_map_le (dsStartStates γ hγ.le (by omega) P t.1 (by omega)) _ _ hs_le
      rw [list_sum_map_add, List.sum_map_mul_left, List.sum_map_mul_right,
        stage_chiWeight_sum_one γ hγ.le hk P t.1 (by omega), one_mul] at hsum_s
      refine hsum_s.trans ?_
      dsimp only [stageChiBits]
      have hbad_div := card_badX_div_le (n := n)
      gcongr
    · simp only [htalk, ↓reduceIte]
      have hpd0 : P.partyDepth t.1 = 0 := by
        by_contra hne
        exact htalk ((mem_talkingParties P ⟨t.1, by omega⟩).mpr (Nat.pos_of_ne_zero hne))
      have hbits0 : bitsTerm t = 0 := by
        dsimp only [bitsTerm]
        have hz : ∀ s ∈ dsStartStates γ hγ.le (by omega) P t.1 (by omega),
            chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
              ((∑ x : Fin n → Fin 2, (treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x : ℝ)) /
                (2 : ℝ) ^ n) = 0 := fun s hs => by
          have hsd : s.tree.partyDepth t.1 = 0 :=
            Nat.eq_zero_of_le_zero
              (hpd0 ▸ dsStartStates_partyDepth_le γ hγ.le (by omega) P t.1 (by omega) s hs t.1)
          have htb : ∀ x : Fin n → Fin 2, treePartyBits s.tree (s.σ ⟨t.1, by omega⟩) x = 0 :=
            fun x => treePartyBits_eq_zero_of_partyDepth_zero s.tree (s.σ ⟨t.1, by omega⟩) x hsd
          simp [htb]
        rw [List.map_congr_left hz, List.map_const', List.sum_replicate, nsmul_zero]
      have hchi_nn : 0 ≤ stageChiBits γ hγ.le hk P t.1 (by omega) :=
        List.sum_nonneg fun y hy => by
          simp only [List.mem_map] at hy; obtain ⟨s, _, rfl⟩ := hy
          exact Finset.sum_nonneg fun x _ => mul_nonneg (chiNextDensity_nonneg s x)
            (Nat.cast_nonneg _)
      linarith
  have hsum_t := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm_le t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_t
  have htalk_sum :
      (∑ t : Fin (k - 1), if (⟨t.1, by omega⟩ : Fin k) ∈ talkingParties P then
          (D : ℝ) * (2 * (9 / 10 : ℝ) ^ n) else 0) ≤
        ((talkingParties P).card : ℝ) * ((D : ℝ) * (2 * (9 / 10 : ℝ) ^ n)) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (Finset.univ.filter fun t : Fin (k - 1) =>
          (⟨t.1, by omega⟩ : Fin k) ∈ talkingParties P).card ≤ (talkingParties P).card :=
      Finset.card_le_card_of_injOn (fun t : Fin (k - 1) => (⟨t.1, by omega⟩ : Fin k))
        (fun _ ht => (Finset.mem_filter.mp ht).2)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    have hleR : ((Finset.univ.filter fun t : Fin (k - 1) =>
          (⟨t.1, by omega⟩ : Fin k) ∈ talkingParties P).card : ℝ) ≤
        ((talkingParties P).card : ℝ) := by exact_mod_cast hcard_le
    exact mul_le_mul_of_nonneg_right hleR (by positivity)
  have hD_le_pow : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := fun m => by
    induction m with
    | zero => norm_num
    | succ m ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  have hpow910 : (9 / 10 : ℝ) ^ n ≤ (1 / 8192 : ℝ) ^ D := by
    have h96 : (9 / 10 : ℝ) ^ n ≤ (9 / 10 : ℝ) ^ (96 * D) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hDn.le
    have h91 : (9 / 10 : ℝ) ^ 96 ≤ (1 / 8192 : ℝ) := by
      have h7 : (9 / 10 : ℝ) ^ 7 ≤ (1 / 2 : ℝ) := by norm_num
      have h91_le : (9 / 10 : ℝ) ^ 96 ≤ (9 / 10 : ℝ) ^ 91 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc (9 / 10 : ℝ) ^ 96 ≤ ((9 / 10 : ℝ) ^ 7) ^ 13 := by rw [← pow_mul]; exact h91_le
        _ ≤ (1 / 2 : ℝ) ^ 13 := pow_le_pow_left₀ (by positivity) h7 13
        _ = 1 / 8192 := by norm_num
    rw [pow_mul] at h96
    exact h96.trans (pow_le_pow_left₀ (by positivity) h91 D)
  have htalk_tail :
      ((talkingParties P).card : ℝ) * ((D : ℝ) * (2 * (9 / 10 : ℝ) ^ n)) ≤ (D : ℝ) := by
    have hcard2 : ((talkingParties P).card : ℝ) ≤ (2 : ℝ) ^ D := by
      exact_mod_cast talkingParties_card_le_two_pow_depth P
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast h1D
    have h48192 : (2 : ℝ) * 2 * (1 / 8192 : ℝ) = 1 / 2048 := by norm_num
    calc ((talkingParties P).card : ℝ) * ((D : ℝ) * (2 * (9 / 10 : ℝ) ^ n))
        ≤ (2 : ℝ) ^ D * ((2 : ℝ) ^ D * (2 * (1 / 8192 : ℝ) ^ D)) := by
          gcongr; exact hD_le_pow D
      _ = 2 * ((2 : ℝ) * 2 * (1 / 8192 : ℝ)) ^ D := by rw [mul_pow, mul_pow]; ring
      _ = 2 * (1 / 2048 : ℝ) ^ D := by rw [h48192]
      _ ≤ 2 * (1 / 2048 : ℝ) ^ 1 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h1D)
            (by norm_num)
      _ ≤ (D : ℝ) := by linarith
  have hbits_sum : ∑ t : Fin (k - 1), bitsTerm t ≤ 3 * (D : ℝ) :=
    hsum_t.trans (by linarith [sum_stageChiBits_le_depth γ hγ.le hk P, htalk_sum, htalk_tail])
  exact havg_le_bits.trans (mul_le_mul_of_nonneg_left hbits_sum hfac_nn)

private theorem theorem_7_chained_index_det {k n : ℕ} [NeZero n] (hk : 2 ≤ k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0)
    (hacc : 1 / 2 + 2 * (1 / 12 : ℝ) ≤
      ((hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z}).toReal) :
    max ((1 / 4608 : ℝ) * (n : ℝ) / (k : ℝ)) ((1 / 96 : ℝ) * Real.sqrt n) ≤ (P.depth : ℝ) := by
  have h1D : 1 ≤ P.depth := by
    by_contra h0
    have hdepth0 : P.depth = 0 := by omega
    have hpd0 : ∀ t : Fin k, P.partyDepth t.1 ≤ 0 := fun t => by
      have hsub : ∀ {i : ℕ} (T : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i),
          T.partyDepth t.1 ≤ T.depth := by
        intro i T; induction T with
        | output _ _ => simp
        | nextParty _ _ ih => exact ih
        | send _ _ b0 b1 ih0 ih1 =>
            change _ ≤ max b0.depth b1.depth + 1; rw [OneWayTree.partyDepth_send]
            split_ifs <;> omega
      exact (hsub P).trans_eq hdepth0
    have h22 := theorem_22_chained_index_lower hk (ε := 1 / 12) (by norm_num) (by norm_num)
      P (fun _ => 0) ((OneWayTree.hasSignature_iff P _).mpr hpd0) hacc
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    simp only [Finset.sum_const_zero, Nat.cast_zero, max_le_iff] at h22
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hDR_pos : (0 : ℝ) < P.depth := Nat.cast_pos.mpr h1D
  by_cases hDn : 96 * P.depth < n
  · let m : ℕ := max 1 (min k P.depth)
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm_eq : m = min k P.depth := max_eq_right (le_min (by omega) h1D)
    have hm_le_k : m ≤ k := hm_eq ▸ min_le_left _ _
    have hm_le_D : m ≤ P.depth := hm_eq ▸ min_le_right _ _
    let ε : ℝ := 1 / 12
    let γ : ℝ := 1 - 2 * ε / (m : ℝ)
    have hγ_lt : γ < 1 := by
      dsimp only [γ, ε]
      linarith [show (0 : ℝ) < 2 * (1 / 12 : ℝ) / (m : ℝ) by positivity]
    have hγ_cond : Real.logb 2 (1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ))) ≤ γ :=
      remark_27_gamma_bound hm1 (by norm_num) (by norm_num)
    have hcard : ∀ ℓ ∈ dsLeaves γ hγ_lt.le (by omega) P,
        (Finset.univ.filter fun i : Fin (k - 1) =>
          ℓ.sets ⟨i.1, by omega⟩ ≠ Finset.univ).card ≤ m := fun ℓ hℓ =>
      (dsLeaves_active_card_le_min_depth γ hγ_lt.le hk P ℓ hℓ).trans (le_max_right _ _)
    have h26 := lemma_26_acc_le_avg_fixed_of_card_le hk hm1 (by norm_num) (by norm_num) hγ_lt.le
      hγ_cond hcard
    have hsum := sum_avgFixedSize_depth_le hγ_lt hk P h1D hDn
    have hconst : (1 + (Real.log 2)⁻¹) / (1 - γ) ≤ 3 * (m : ℝ) / (2 * ε) := by
      have h1γ : 1 - γ = 2 * ε / (m : ℝ) := by dsimp only [γ]; ring
      rw [h1γ, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right one_add_inv_log_two_lt_three.le (by positivity)) (by positivity)
    have hstep : ε ≤ (2 / (n : ℝ)) * ((3 * (m : ℝ) / (2 * ε)) * (3 * (P.depth : ℝ))) := by
      have h3 : ((1 + (Real.log 2)⁻¹) / (1 - γ)) * (3 * (P.depth : ℝ)) ≤
          (3 * (m : ℝ) / (2 * ε)) * (3 * (P.depth : ℝ)) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
      have h2n : (2 / (n : ℝ)) * ∑ t : Fin (k - 1),
            avgFixedSize γ hγ_lt.le (by omega) P ⟨t.1, by omega⟩ ≤
          (2 / (n : ℝ)) * ((3 * (m : ℝ) / (2 * ε)) * (3 * (P.depth : ℝ))) :=
        mul_le_mul_of_nonneg_left (hsum.trans h3) (by positivity)
      linarith
    have hprod : ε ^ 2 * (n : ℝ) / 9 ≤ (m : ℝ) * (P.depth : ℝ) := by
      have hsimp : (2 / (n : ℝ)) * ((3 * (m : ℝ) / (2 * ε)) * (3 * (P.depth : ℝ))) =
          9 * ((m : ℝ) * (P.depth : ℝ)) / (ε * (n : ℝ)) := by
        field_simp [hn_pos.ne']; ring
      rw [hsimp, le_div_iff₀ (by positivity)] at hstep
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have hbound1 : (1 / 4608 : ℝ) * (n : ℝ) / (k : ℝ) ≤ (P.depth : ℝ) := by
      have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_le_k
      have hk_pos : (0 : ℝ) < k := by positivity
      have h1 : ε ^ 2 * (n : ℝ) / 9 ≤ (k : ℝ) * (P.depth : ℝ) :=
        hprod.trans (mul_le_mul_of_nonneg_right hmk hDR_pos.le)
      rw [div_le_iff₀ hk_pos]
      linarith
    have hbound2 : (1 / 96 : ℝ) * Real.sqrt n ≤ (P.depth : ℝ) := by
      have hmD : (m : ℝ) ≤ (P.depth : ℝ) := by exact_mod_cast hm_le_D
      have h1 : ε ^ 2 * (n : ℝ) / 9 ≤ (P.depth : ℝ) ^ 2 := by
        calc ε ^ 2 * (n : ℝ) / 9 ≤ (m : ℝ) * (P.depth : ℝ) := hprod
          _ ≤ (P.depth : ℝ) * (P.depth : ℝ) := mul_le_mul_of_nonneg_right hmD hDR_pos.le
          _ = (P.depth : ℝ) ^ 2 := (sq _).symm
      have hsq : ((1 / 96 : ℝ) * Real.sqrt n) ^ 2 ≤ (P.depth : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        linarith
      nlinarith [Real.sqrt_nonneg n]
    exact max_le hbound1 hbound2
  · have hle : (n : ℝ) ≤ 96 * (P.depth : ℝ) := by exact_mod_cast not_lt.mp hDn
    have hbound1 : (1 / 4608 : ℝ) * (n : ℝ) / (k : ℝ) ≤ (P.depth : ℝ) := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      calc (1 / 4608 : ℝ) * (n : ℝ) / (k : ℝ)
          ≤ (1 / 4608 : ℝ) * (96 * (P.depth : ℝ)) / 2 := by gcongr
        _ = (1 / 96 : ℝ) * (P.depth : ℝ) := by ring
        _ ≤ (P.depth : ℝ) := by linarith
    have hbound2 : (1 / 96 : ℝ) * Real.sqrt n ≤ (P.depth : ℝ) := by
      by_cases hn_small : n ≤ 9216
      · have hrt : Real.sqrt n ≤ 96 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast (by omega : n ≤ 96 ^ 2)⟩
        have h1D_R : (1 : ℝ) ≤ P.depth := by exact_mod_cast h1D
        linarith
      · have h96 : (96 : ℝ) ≤ Real.sqrt n :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 96 ^ 2 ≤ n))
        have hsq : 96 * Real.sqrt n ≤ 96 * (P.depth : ℝ) := by
          calc 96 * Real.sqrt n ≤ Real.sqrt n * Real.sqrt n :=
                mul_le_mul_of_nonneg_right h96 (Real.sqrt_nonneg n)
            _ = n := Real.mul_self_sqrt hn_pos.le
            _ ≤ 96 * (P.depth : ℝ) := hle
        linarith
    exact max_le hbound1 hbound2

/-- **Theorem 7** (`paper.md` §1.1.3, line 127): any public-coin randomized one-way `k`-party
protocol `μ` (`k ≥ 2`) solving `CHAININD_k` with success probability `≥ 2/3` on every valid
promise input (`chainIndPromise z`), where every protocol in `μ.support` has total tree depth
`P.depth ≤ R`, requires `R ≥ max ((1/4608) * n / k) ((1/96) * √n) = Ω(n / k + √n)`. -/
theorem theorem_7_chained_index_randomized {k n : ℕ} [NeZero n] (hk : 2 ≤ k) (R : ℝ)
    (μ : PMF (OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0))
    (hR : ∀ P ∈ μ.support, (P.depth : ℝ) ≤ R)
    (hacc : ∀ z : ChainIndInput k n, chainIndPromise z →
      (2 / 3 : ℝ) ≤ (μ.toOuterMeasure {P | P.run z = chainIndTarget hk z}).toReal) :
    max ((1 / 4608 : ℝ) * (n : ℝ) / (k : ℝ)) ((1 / 96 : ℝ) * Real.sqrt n) ≤ R := by
  have hchi_acc : (2 / 3 : ℝ) ≤
      (((hardDistChi k n).bind fun z => μ.map fun P => (z, P.run z)).toOuterMeasure
        {p | p.2 = chainIndTarget hk p.1}).toReal := by
    have hterm : ∀ z : ChainIndInput k n,
        hardDistChi k n z * ENNReal.ofReal (2 / 3) ≤
          hardDistChi k n z * μ.toOuterMeasure {P | P.run z = chainIndTarget hk z} := by
      intro z
      by_cases hz : chainIndPromise z
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hle1 : μ.toOuterMeasure {P | P.run z = chainIndTarget hk z} ≤ 1 := by
          calc _ ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ _)
            _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ]; exact μ.tsum_coe
        rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)]
        exact ENNReal.ofReal_le_ofReal (hacc z hz)
      · simp only [hardDistChi_apply, hz, ↓reduceIte, zero_mul, le_refl]
    have henn : ENNReal.ofReal (2 / 3) ≤
        ((hardDistChi k n).bind fun z => μ.map fun P => (z, P.run z)).toOuterMeasure
          {p | p.2 = chainIndTarget hk p.1} := by
      rw [hardDistChi_bind_map_toOuterMeasure_z]
      calc ENNReal.ofReal (2 / 3)
          = (∑' z, hardDistChi k n z) * ENNReal.ofReal (2 / 3) := by
              rw [(hardDistChi k n).tsum_coe, one_mul]
        _ = ∑' z, hardDistChi k n z * ENNReal.ofReal (2 / 3) := ENNReal.tsum_mul_right.symm
        _ ≤ ∑' z, hardDistChi k n z * μ.toOuterMeasure {P | P.run z = chainIndTarget hk z} :=
              tsum_le_tsum hterm
    have hne : ((hardDistChi k n).bind fun z => μ.map fun P => (z, P.run z)).toOuterMeasure
          {p | p.2 = chainIndTarget hk p.1} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc _ ≤ ((hardDistChi k n).bind fun z => μ.map fun P => (z, P.run z)).toOuterMeasure
            Set.univ := PMF.toOuterMeasure _ |>.mono (Set.subset_univ _)
        _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ]; exact PMF.tsum_coe _
    have hreal := ENNReal.toReal_mono hne henn
    rwa [ENNReal.toReal_ofReal (by norm_num)] at hreal
  have hrand := theorem_22_chained_index_rand_lower hk (ε := 1 / 12) (by norm_num) (by norm_num)
    μ (by linarith)
  obtain ⟨P, hP, hP_acc, _⟩ := hrand
  exact (theorem_7_chained_index_det hk P hP_acc).trans (hR P hP)

/-! ### 4. Unconditional Non-Degenerate Witness -/

/-- Unconditional non-degenerate witness for `CHAININD_2` (`n = 2`): explicit 2-party one-way
protocol `P` with signature `(2, 0)` computing `chainIndTarget` on all inputs with accuracy
`1 ≥ 1/2 + 2 * (1/4)`. -/
theorem chainedIndex_nondegenerate_witness :
    ∃ (P : OneWayTree 2 (fun _ => ChainIndPartyInput 2) Bool 0) (C : Fin 2 → ℕ),
      P.HasSignature C ∧ (∑ t : Fin 2, C t) = 2 ∧
      (∀ z : ChainIndInput 2 2, P.run z = chainIndTarget (by decide : 2 ≤ 2) z) ∧
      (1 / 2 + 2 * (1 / 4 : ℝ) ≤
        ((hardDistChi 2 2).toOuterMeasure
          {z | P.run z = chainIndTarget (by decide : 2 ≤ 2) z}).toReal) := by
  let outFn (b0 b1 : Bool) : ChainIndPartyInput 2 → Bool := fun z1 => if z1.1 == 0 then b0 else b1
  let leaf (b0 b1 : Bool) : OneWayTree 2 (fun _ => ChainIndPartyInput 2) Bool 0 :=
    .nextParty (by decide) (.output (by decide) (outFn b0 b1))
  let P : OneWayTree 2 (fun _ => ChainIndPartyInput 2) Bool 0 :=
    .send (by decide) (fun z0 => z0.2 0)
      (.send (by decide) (fun z0 => z0.2 1) (leaf false false) (leaf false true))
      (.send (by decide) (fun z0 => z0.2 1) (leaf true false) (leaf true true))
  let C : Fin 2 → ℕ := ![2, 0]
  have hC : P.HasSignature C := by
    rw [OneWayTree.hasSignature_iff]
    intro t; fin_cases t <;>
      simp [P, leaf, OneWayTree.partyDepth_send, OneWayTree.partyDepth_nextParty,
        OneWayTree.partyDepth_output, C]
  have hsum : (∑ t : Fin 2, C t) = 2 := by decide
  have hrun : ∀ z : ChainIndInput 2 2, P.run z = chainIndTarget (by decide : 2 ≤ 2) z := by
    intro z
    rw [chainIndTarget_eq]
    dsimp only [P, leaf, outFn]
    simp only [OneWayTree.run_send, OneWayTree.run_nextParty, OneWayTree.run_output]
    have hidx : (z ⟨1, by decide⟩).1 = 0 ∨ (z ⟨1, by decide⟩).1 = 1 := by omega
    rcases Bool.dichotomy ((z ⟨0, by decide⟩).2 0) with hb0 | hb0 <;>
      rcases Bool.dichotomy ((z ⟨0, by decide⟩).2 1) with hb1 | hb1 <;>
      rcases hidx with h0 | h0 <;> simp_all
  have hacc : (1 / 2 + 2 * (1 / 4 : ℝ) ≤
      ((hardDistChi 2 2).toOuterMeasure
        {z | P.run z = chainIndTarget (by decide : 2 ≤ 2) z}).toReal) := by
    have hset : {z : ChainIndInput 2 2 | P.run z = chainIndTarget (by decide : 2 ≤ 2) z} =
        Set.univ := by ext z; simp [hrun z]
    rw [hset, PMF.toOuterMeasure_apply, Set.indicator_univ, (hardDistChi 2 2).tsum_coe,
      ENNReal.toReal_one]
    norm_num
  exact ⟨P, C, hC, hsum, hrun, hacc⟩

end Papers.lipics_ccc_2025_33
