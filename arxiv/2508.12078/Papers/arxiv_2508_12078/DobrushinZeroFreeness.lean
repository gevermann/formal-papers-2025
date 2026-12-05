module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part I", arXiv:2508.12078 (v1),
   https://arxiv.org/abs/2508.12078v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12078.DobrushinCriterion

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Zero-Freeness and Bounds for the Grand Partition Function

This module formalizes Section 2.2 and Section 4.5 of
Jan Philipp Neumann, *A Multi-Body Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`):
the simultaneous induction on volume cardinality establishing uniform bounds on effective
activities, two-sided bounds on $|Z(\Lambda)|$, and non-vanishing of $Z(\Lambda)$ under the
multi-body Dobrushin--Sokal criterion.

## Main declarations

- `effectiveActivity_norm_le`: uniform effective-activity bound $|\widehat{z}(x, \Lambda)| \le r(x)$
  for $x \notin \Lambda$.
- `partitionFunction_lower_bound`: lower bound $0 < (1 - r)^\Lambda \le |Z(\Lambda)|$.
- `partitionFunction_upper_bound`: upper bound $|Z(\Lambda)| \le (1 + r)^\Lambda$.
- `partitionFunction_ne_zero`: zero-freeness $Z(\Lambda) \neq 0$ for every finite reference volume
  $\Lambda \Subset \mathbb{X}$.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`),
  Section 2.2 (`\label{thm:dobrushin-Z-non-zero-finite}`, lines 134–142) and Section 4.5
  (lines 578–611): `dobrushin_induction`, `effectiveActivity_norm_le`,
  `partitionFunction_lower_bound`, `partitionFunction_upper_bound`, `partitionFunction_ne_zero`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

/-! ### Inductive proof of `thm:dobrushin-Z-non-zero-finite` (Section 4.5) -/

section MainTheorem

variable {𝕏 : Type*}

/-- Simultaneous inductive proof of the effective-activity bound $|\widehat{z}(x, \Lambda)| \le
r(x)$ ($x \notin \Lambda$) and the two-sided partition-function bounds
$0 < (1 - r)^\Lambda \le |Z(\Lambda)| \le (1 + r)^\Lambda$ under `DobrushinSokalCriterion z W r`
(`\label{thm:dobrushin-Z-non-zero-finite}`, Section 4.5). -/
private theorem dobrushin_induction :
    ∀ (n : ℕ) {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ},
      DobrushinSokalCriterion z W r →
      (∀ (Λ : Finset 𝕏), #Λ ≤ n →
        monomialWeight (fun y ↦ 1 - r y) Λ ≤ ‖partitionFunction z W Λ‖ ∧
          ‖partitionFunction z W Λ‖ ≤ monomialWeight (fun y ↦ 1 + r y) Λ ∧
          partitionFunction z W Λ ≠ 0) ∧
      (∀ (x : 𝕏) (Λ : Finset 𝕏), x ∉ Λ → #Λ ≤ n →
        ‖effectiveActivity z W x Λ ∅‖ ≤ r x) := by
  intro n
  induction n with
  | zero =>
    intro z W r hcrit
    rw [dobrushinSokalCriterion_def] at hcrit
    obtain ⟨hr, hbound⟩ := hcrit
    refine ⟨?_, ?_⟩
    · intro Λ hΛ
      have hemp : Λ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hΛ)
      subst hemp
      simp
    · intro x Λ hx hΛ
      have hemp : Λ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hΛ)
      subst hemp
      rw [effectiveActivity_empty, condInteraction_empty, norm_mul]
      have h0 := hbound x
      let x0 : {S : Finset 𝕏 // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
      have hα : ∀ y, 0 ≤ alphaOfRadius r y := fun y ↦
        alphaOfRadius_nonneg (hr y).1 (hr y).2
      have hfac1 : ∀ X ≠ x0,
          1 ≤ ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x X.1) := fun X hX ↦ by
        have hne : X.1 ≠ {x} := fun hEq ↦ hX (Subtype.ext hEq)
        simpa using ENNReal.ofReal_le_ofReal (one_le_dobrushinFactor_of_ne_singleton W hα hne)
      have hprod_ge : ENNReal.ofReal ‖W {x}‖ ≤ dobrushinProd W (alphaOfRadius r) x := by
        rw [dobrushinProd_def, ennreal_tprod_split_isolated x0 hfac1]
        have hx0 : ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x x0.1) =
            ENNReal.ofReal ‖W {x}‖ := by simp [x0, dobrushinFactor_singleton]
        rw [hx0]
        have htail1 : 1 ≤ ∏' j : {X : {S : Finset 𝕏 // x ∈ S} // X ≠ x0},
            ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x j.1.1) := by
          rw [ennreal_tprod_eq_iSup_of_one_le
            (f := fun j : {X : {S : Finset 𝕏 // x ∈ S} // X ≠ x0} ↦
              ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x j.1.1))
            (fun j ↦ hfac1 j.1 j.2)]
          exact le_iSup_of_le ∅ (by simp)
        exact le_mul_of_one_le_right zero_le htail1
      have hmul_le : ENNReal.ofReal (‖z x‖ * ‖W {x}‖) ≤ ENNReal.ofReal (r x) := by
        rw [ENNReal.ofReal_mul (norm_nonneg _)]
        exact (mul_le_mul_right hprod_ge _).trans h0
      exact (ENNReal.ofReal_le_ofReal_iff (hr x).1).mp hmul_le
  | succ n ih =>
    intro z W r hcrit
    have hcrit0 : DobrushinSokalCriterion z W r := hcrit
    rw [dobrushinSokalCriterion_def] at hcrit
    obtain ⟨hr, hbound⟩ := hcrit
    have hα : ∀ y, 0 ≤ alphaOfRadius r y := fun y ↦
      alphaOfRadius_nonneg (hr y).1 (hr y).2
    have hZ_succ : ∀ (Λ : Finset 𝕏), #Λ ≤ n + 1 →
        monomialWeight (fun y ↦ 1 - r y) Λ ≤ ‖partitionFunction z W Λ‖ ∧
          ‖partitionFunction z W Λ‖ ≤ monomialWeight (fun y ↦ 1 + r y) Λ ∧
          partitionFunction z W Λ ≠ 0 := by
      intro Λ hΛ
      by_cases hemp : Λ = ∅
      · subst hemp
        simp
      · classical
        obtain ⟨x, hxΛ⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let Λ' := Λ.erase x
        have hxΛ' : x ∉ Λ' := Finset.notMem_erase x Λ
        have hins : insert x Λ' = Λ := Finset.insert_erase hxΛ
        have hcard' : #Λ' ≤ n := by
          have hc : #Λ' + 1 = #Λ := Finset.card_erase_add_one hxΛ
          omega
        obtain ⟨hlow', hup', hZne'⟩ := (ih hcrit0).1 Λ' hcard'
        have hzhat : ‖effectiveActivity z W x Λ' ∅‖ ≤ r x :=
          (ih hcrit0).2 x Λ' hxΛ' hcard'
        have hr1 : r x < 1 := (hr x).2
        have h1_sub : 1 - r x ≤ ‖1 + effectiveActivity z W x Λ' ∅‖ := by
          have htri : (1 : ℝ) - ‖effectiveActivity z W x Λ' ∅‖ ≤
              ‖(1 : ℂ) + effectiveActivity z W x Λ' ∅‖ := by
            have := norm_sub_norm_le (1 : ℂ) (-effectiveActivity z W x Λ' ∅)
            simpa [sub_neg_eq_add] using this
          linarith
        have h1_add : ‖1 + effectiveActivity z W x Λ' ∅‖ ≤ 1 + r x := by
          refine (norm_add_le (1 : ℂ) _).trans ?_
          rw [norm_one]
          linarith
        have hfac_pos : 0 < ‖1 + effectiveActivity z W x Λ' ∅‖ :=
          lt_of_lt_of_le (sub_pos.mpr hr1) h1_sub
        have h1_ne0 : 1 + effectiveActivity z W x Λ' ∅ ≠ 0 :=
          norm_ne_zero_iff.mp hfac_pos.ne'
        rw [← hins, partitionFunction_insert_eq_mul_one_add z W hxΛ' hZne', norm_mul,
          monomialWeight_insert _ hxΛ', monomialWeight_insert _ hxΛ', mul_comm (1 - r x),
          mul_comm (1 + r x)]
        refine ⟨?_, ?_, mul_ne_zero hZne' h1_ne0⟩
        · exact mul_le_mul hlow' h1_sub (sub_pos.mpr hr1).le (norm_nonneg _)
        · exact mul_le_mul hup' h1_add (norm_nonneg _)
            (monomialWeight_nonneg fun y _ ↦ by linarith [(hr y).1])
    refine ⟨hZ_succ, ?_⟩
    intro x Λ hx hΛ
    classical
    by_cases h0 : z x * W {x} = 0
    · simp [effectiveActivity_eq_mul_div, h0, (hr x).1]
    · have hzx0 : z x ≠ 0 := left_ne_zero_of_mul h0
      have hWx0 : W {x} ≠ 0 := right_ne_zero_of_mul h0
      have hZΛ : partitionFunction z W Λ ≠ 0 := (hZ_succ Λ hΛ).2.2
      let ord : LinearOrder {S : Finset 𝕏 // x ∈ S} := by
        have : IsWellOrder {S : Finset 𝕏 // x ∈ S} WellOrderingRel := WellOrderingRel.isWellOrder
        exact linearOrderOfSTO WellOrderingRel
      let ordX : ∀ X : {S : Finset 𝕏 // x ∈ S}, LinearOrder {y : 𝕏 // y ∈ X.1.erase x} :=
        fun X ↦ by
          have : IsWellOrder {y : 𝕏 // y ∈ X.1.erase x} WellOrderingRel :=
            WellOrderingRel.isWellOrder
          exact linearOrderOfSTO WellOrderingRel
      have hrec_bound : ∀ X ∈ relevantBonds W x Λ, ∀ x' : {y : 𝕏 // y ∈ X.1.erase x},
          condPartitionFunction z (interpInteraction W x ord X) (Λ.erase x'.1)
              (strictPrefix (X.1.erase x) (ordX X) x') ≠ 0 ∧
            ‖effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
              (strictPrefix (X.1.erase x) (ordX X) x')‖ ≤ r x'.1 := by
        intro X hX x'
        let B := strictPrefix (X.1.erase x) (ordX X) x'
        let W' := condInteraction (interpInteraction W x ord X) B
        let z' : 𝕏 → ℂ := Function.update z x 0
        let Λ' := Λ \ insert x'.1 B
        have hXΛ : X.1.erase x ⊆ Λ := (mem_relevantBonds.mp hX).2
        have hx'Λ : x'.1 ∈ Λ := hXΛ x'.2
        have hx'B : x'.1 ∉ B := notMem_strictPrefix_self (ordX X) x'
        have hx'Λ' : x'.1 ∉ Λ' := by simp [Λ']
        have hcardΛ' : #Λ' ≤ n := by
          have hsub : Λ' ⊆ Λ.erase x'.1 := by
            intro y hy
            simp only [Λ', Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase] at hy ⊢
            exact ⟨hy.2.1, hy.1⟩
          have hle1 : #Λ' ≤ #(Λ.erase x'.1) := Finset.card_le_card hsub
          have hle2 : #(Λ.erase x'.1) + 1 = #Λ := Finset.card_erase_add_one hx'Λ
          omega
        have hxB : x ∉ B := fun hxmem ↦
          (Finset.notMem_erase x X.1) (strictPrefix_subset (ordX X) x' hxmem)
        have hcrit' : DobrushinSokalCriterion z' W' r := by
          rw [dobrushinSokalCriterion_def]
          refine ⟨hr, fun u ↦ ?_⟩
          by_cases hux : u = x
          · subst hux
            simp [z']
          · have hz'u : z' u = z u := Function.update_of_ne hux 0 z
            rw [hz'u]
            by_cases huB : u ∈ B
            · have h0 : dobrushinProd W' (alphaOfRadius r) u = 0 :=
                le_zero_iff.mp (by simpa [W', huB] using
                  dobrushinProd_cond_le (interpInteraction W x ord X) hα u B)
              simp [h0]
            · have hcond_le : dobrushinProd W' (alphaOfRadius r) u ≤
                  dobrushinProd (interpInteraction W x ord X) (alphaOfRadius r) u := by
                have h := dobrushinProd_cond_le (interpInteraction W x ord X) hα u B
                simpa [W', huB] using h
              have hinterp_le :
                  dobrushinProd (interpInteraction W x ord X) (alphaOfRadius r) u ≤
                    dobrushinProd W (alphaOfRadius r) u := by
                have h1 := dobrushinProd_interp_le W hα ord X u (Or.inl hux)
                let SubU := {Y : {S : Finset 𝕏 // u ∈ S} // ∀ hy : x ∈ Y.1, ord.le ⟨Y.1, hy⟩ X}
                let u0 : {S : Finset 𝕏 // u ∈ S} := ⟨{u}, Finset.mem_singleton_self u⟩
                let u0Sub : SubU := ⟨u0, fun hy ↦ (hux (Finset.mem_singleton.mp hy).symm).elim⟩
                have hg1 : ∀ Y : SubU, Y ≠ u0Sub →
                    1 ≤ ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) u Y.1.1) := by
                  intro Y hY
                  have hne : Y.1.1 ≠ {u} := fun hEq ↦ hY (Subtype.ext (Subtype.ext hEq))
                  simpa using ENNReal.ofReal_le_ofReal
                    (one_le_dobrushinFactor_of_ne_singleton W hα hne)
                have hf1 : ∀ Y : {S : Finset 𝕏 // u ∈ S}, Y ≠ u0 →
                    1 ≤ ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) u Y.1) := by
                  intro Y hY
                  have hne : Y.1 ≠ {u} := fun hEq ↦ hY (Subtype.ext hEq)
                  simpa using ENNReal.ofReal_le_ofReal
                    (one_le_dobrushinFactor_of_ne_singleton W hα hne)
                refine h1.trans ?_
                rw [dobrushinProd_def,
                  ennreal_tprod_split_isolated u0Sub hg1,
                  ennreal_tprod_split_isolated u0 hf1]
                refine mul_le_mul_right ?_ _
                refine ennreal_tprod_le_tprod_of_one_le (fun Y ↦ hg1 Y.1 Y.2) (fun Y ↦ hf1 Y.1 Y.2)
                  fun s ↦ ?_
                refine ⟨s.image fun Y : {Y : SubU // Y ≠ u0Sub} ↦
                    (⟨Y.1.1, fun hEq ↦ Y.2 (Subtype.ext hEq)⟩ :
                      {Y : {S : Finset 𝕏 // u ∈ S} // Y ≠ u0}), ?_⟩
                rw [Finset.prod_image]
                intro a _ b _ hEq
                dsimp only at hEq
                exact Subtype.ext (Subtype.ext (Subtype.ext
                  (congrArg (fun Y : {Y : {S : Finset 𝕏 // u ∈ S} // Y ≠ u0} ↦ Y.1.1) hEq)))
              calc ENNReal.ofReal ‖z u‖ * dobrushinProd W' (alphaOfRadius r) u
                  ≤ ENNReal.ofReal ‖z u‖ * dobrushinProd W (alphaOfRadius r) u :=
                    mul_le_mul_right (hcond_le.trans hinterp_le) _
                _ ≤ ENNReal.ofReal (r u) := hbound u
        have hz_congr : ∀ S ⊆ Λ', monomialWeight z' S = monomialWeight z S := by
          intro S hS
          refine monomialWeight_congr fun u hu ↦ ?_
          have hux : u ≠ x := fun hEq ↦ hx (Finset.sdiff_subset (hS hu) |> fun h ↦ hEq ▸ h)
          exact Function.update_of_ne hux 0 z
        have hZ_eq : condPartitionFunction z (interpInteraction W x ord X) (Λ.erase x'.1) B =
            partitionFunction z' W' Λ' := by
          rw [condPartitionFunction_sdiff_boundary,
            condPartitionFunction_eq_partitionFunction_condInteraction]
          have hdom : (Λ.erase x'.1) \ B = Λ' := by
            ext y
            simp only [Λ', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
            tauto
          rw [hdom, partitionFunction_def, partitionFunction_def]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [hz_congr S (Finset.mem_powerset.mp hS)]
        have hzhat_eq : effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1) B =
            effectiveActivity z' W' x'.1 Λ' ∅ := by
          rw [effectiveActivity_interp_excised z W ord X (ordX X) Λ x']
          rw [effectiveActivity_eq_div, effectiveActivity_eq_div, pinnedPartitionFunction_def,
            pinnedPartitionFunction_def, condPartitionFunction_def, condPartitionFunction_def]
          congr 1
          · refine Finset.sum_congr rfl fun Y hY ↦ ?_
            have hYsub : Y ⊆ Λ' \ {x'.1} := Finset.mem_powerset.mp hY
            have hx_not_ins : x ∉ {x'.1} ∪ Y := by
              simp only [Finset.mem_union, Finset.mem_singleton, not_or]
              refine ⟨Ne.symm (Finset.mem_erase.mp x'.2).1, fun hxY ↦ ?_⟩
              exact hx (Finset.sdiff_subset (Finset.sdiff_subset (hYsub hxY)))
            have hmw : monomialWeight z ({x'.1} ∪ Y) = monomialWeight z' ({x'.1} ∪ Y) := by
              refine monomialWeight_congr fun u hu ↦ ?_
              have hux : u ≠ x := fun hEq ↦ hx_not_ins (hEq ▸ hu)
              exact (Function.update_of_ne hux 0 z).symm
            rw [hmw]
          · refine Finset.sum_congr rfl fun S hS ↦ ?_
            rw [hz_congr S (Finset.mem_powerset.mp hS)]
        refine ⟨?_, ?_⟩
        · rw [hZ_eq]
          exact (ih hcrit').1 Λ' hcardΛ' |>.2.2
        · rw [hzhat_eq]
          exact (ih hcrit').2 x'.1 Λ' hx'Λ' hcardΛ'
      have hcond : z x * W {x} ≠ 0 →
          ∀ X ∈ relevantBonds W x Λ, ∀ x' : {y : 𝕏 // y ∈ X.1.erase x},
            condPartitionFunction z (interpInteraction W x ord X) (Λ.erase x'.1)
                (strictPrefix (X.1.erase x) (ordX X) x') ≠ 0 ∧
              effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                (strictPrefix (X.1.erase x) (ordX X) x') ≠ -1 := by
        intro _ X hX x'
        obtain ⟨hZ', hnorm'⟩ := hrec_bound X hX x'
        refine ⟨hZ', fun hneg1 ↦ ?_⟩
        have h1 : (1 : ℝ) ≤ r x'.1 := by
          have hnorm1 : ‖(-1 : ℂ)‖ = 1 := norm_neg (1 : ℂ) ▸ norm_one
          rw [hneg1, hnorm1] at hnorm'
          exact hnorm'
        linarith [(hr x'.1).2]
      rw [effectiveActivity_recursion z W ord ordX hx hZΛ hcond]
      let x0 : {S : Finset 𝕏 // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
      rw [← Finset.mul_prod_erase (volumeBonds x Λ) _ (singleton_mem_volumeBonds x Λ)]
      have hx0_term :
          1 + (W x0.1 - 1) *
              ∏ x' ∈ (x0.1.erase x).attach,
                (effectiveActivity z (interpInteraction W x ord x0) x'.1 (Λ.erase x'.1)
                  (strictPrefix (x0.1.erase x) (ordX x0) x') /
                (1 + effectiveActivity z (interpInteraction W x ord x0) x'.1 (Λ.erase x'.1)
                  (strictPrefix (x0.1.erase x) (ordX x0) x'))) = W {x} := by
        have hemp : x0.1.erase x = ∅ := by simp [x0]
        have hprod1 :
            ∏ x' ∈ (x0.1.erase x).attach,
              (effectiveActivity z (interpInteraction W x ord x0) x'.1 (Λ.erase x'.1)
                (strictPrefix (x0.1.erase x) (ordX x0) x') /
              (1 + effectiveActivity z (interpInteraction W x ord x0) x'.1 (Λ.erase x'.1)
                (strictPrefix (x0.1.erase x) (ordX x0) x'))) = 1 := by
          refine Finset.prod_eq_one fun x' _ ↦ ?_
          have hx' : x'.1 ∈ (∅ : Finset 𝕏) := hemp ▸ x'.2
          exact (Finset.notMem_empty _ hx').elim
        rw [hprod1]
        simp [x0]
      rw [hx0_term, norm_mul, norm_mul, norm_prod]
      have hprod_le :
          ∏ X ∈ (volumeBonds x Λ).erase x0,
              ‖1 + (W X.1 - 1) *
                ∏ x' ∈ (X.1.erase x).attach,
                  (effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                    (strictPrefix (X.1.erase x) (ordX X) x') /
                  (1 + effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                    (strictPrefix (X.1.erase x) (ordX X) x')))‖ ≤
            ∏ X ∈ (volumeBonds x Λ).erase x0, dobrushinFactor W (alphaOfRadius r) x X.1 := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun X hX ↦ ?_
        by_cases hW1 : W X.1 = 1
        · simp [hW1, dobrushinFactor_def, dobrushinFactorOn_of_eq_one]
        · have hXrel : X ∈ relevantBonds W x Λ :=
            mem_relevantBonds.mpr ⟨hW1, mem_volumeBonds.mp (Finset.mem_of_mem_erase hX)⟩
          have hXne : X.1 ≠ {x} := fun hEq ↦ (Finset.mem_erase.mp hX).1 (Subtype.ext hEq)
          have hX'ne : (X.1.erase x).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have := Finset.insert_erase X.2
            rw [hemp] at this
            exact hXne this.symm
          have hinner :
              ‖∏ x' ∈ (X.1.erase x).attach,
                (effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                  (strictPrefix (X.1.erase x) (ordX X) x') /
                (1 + effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                  (strictPrefix (X.1.erase x) (ordX X) x')))‖ ≤
                monomialWeight (alphaOfRadius r) (X.1.erase x) := by
            rw [norm_prod, monomialWeight_def, ← Finset.prod_attach (X.1.erase x) _]
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun x' _ ↦ ?_
            exact norm_div_one_add_le_alpha (hr x'.1).2 (hrec_bound X hXrel x').2
          calc ‖1 + (W X.1 - 1) *
                ∏ x' ∈ (X.1.erase x).attach,
                  (effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                    (strictPrefix (X.1.erase x) (ordX X) x') /
                  (1 + effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                    (strictPrefix (X.1.erase x) (ordX X) x')))‖
              ≤ ‖(1 : ℂ)‖ + ‖W X.1 - 1‖ *
                  ‖∏ x' ∈ (X.1.erase x).attach,
                    (effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                      (strictPrefix (X.1.erase x) (ordX X) x') /
                    (1 + effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                      (strictPrefix (X.1.erase x) (ordX X) x')))‖ := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_mul]
            _ ≤ 1 + ‖W X.1 - 1‖ * monomialWeight (alphaOfRadius r) (X.1.erase x) := by
                rw [norm_one]
                gcongr
            _ ≤ dobrushinFactor W (alphaOfRadius r) x X.1 := by
                rw [dobrushinFactor_def]
                exact one_add_norm_sub_one_mul_le_dobrushinFactorOn W (alphaOfRadius r) X.1
                  (X.1.erase x) Subset.rfl hX'ne
      have hreal_le :
          ‖z x‖ * (‖W {x}‖ *
              ∏ X ∈ (volumeBonds x Λ).erase x0,
                ‖1 + (W X.1 - 1) *
                  ∏ x' ∈ (X.1.erase x).attach,
                    (effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                      (strictPrefix (X.1.erase x) (ordX X) x') /
                    (1 + effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                      (strictPrefix (X.1.erase x) (ordX X) x')))‖) ≤
            ‖z x‖ * (‖W {x}‖ *
              ∏ X ∈ (volumeBonds x Λ).erase x0, dobrushinFactor W (alphaOfRadius r) x X.1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)) (norm_nonneg _)
      have henn_le :
          ENNReal.ofReal (‖z x‖ * (‖W {x}‖ *
              ∏ X ∈ (volumeBonds x Λ).erase x0, dobrushinFactor W (alphaOfRadius r) x X.1)) ≤
            ENNReal.ofReal (r x) := by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
          ENNReal.ofReal_prod_of_nonneg fun X _ ↦ dobrushinFactor_nonneg W _ x X.1]
        have hf1 : ∀ X ≠ x0,
            1 ≤ ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x X.1) := fun X hX ↦ by
          have hne : X.1 ≠ {x} := fun hEq ↦ hX (Subtype.ext hEq)
          simpa using ENNReal.ofReal_le_ofReal
            (one_le_dobrushinFactor_of_ne_singleton W hα hne)
        have hfin_dom :
            ENNReal.ofReal ‖W {x}‖ *
                ∏ X ∈ (volumeBonds x Λ).erase x0,
                  ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x X.1) ≤
              dobrushinProd W (alphaOfRadius r) x := by
          have hmem : x0 ∈ volumeBonds x Λ := singleton_mem_volumeBonds x Λ
          have heq :
              ENNReal.ofReal ‖W {x}‖ *
                  ∏ X ∈ (volumeBonds x Λ).erase x0,
                    ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x X.1) =
                ∏ X ∈ volumeBonds x Λ,
                  ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x X.1) := by
            rw [← Finset.mul_prod_erase (volumeBonds x Λ) _ hmem]
            simp [x0, dobrushinFactor_singleton]
          rw [heq, dobrushinProd_def]
          exact ennreal_finset_prod_le_tprod_of_mem x0 hf1 hmem
        calc ENNReal.ofReal ‖z x‖ *
              (ENNReal.ofReal ‖W {x}‖ *
                ∏ X ∈ (volumeBonds x Λ).erase x0,
                  ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x X.1))
            ≤ ENNReal.ofReal ‖z x‖ * dobrushinProd W (alphaOfRadius r) x :=
              mul_le_mul_right hfin_dom _
          _ ≤ ENNReal.ofReal (r x) := hbound x
      exact hreal_le.trans ((ENNReal.ofReal_le_ofReal_iff (hr x).1).mp henn_le)

/-- **Uniform effective-activity bound** (`\label{thm:dobrushin-Z-non-zero-finite}`, first
claim): under `DobrushinSokalCriterion z W r`, for every $x \in \mathbb{X}$ and
$\Lambda \Subset \mathbb{X} \setminus \{x\}$, $|\widehat{z}(x, \Lambda)| \le r(x) < 1$. -/
theorem effectiveActivity_norm_le {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ}
    (hcrit : DobrushinSokalCriterion z W r) {x : 𝕏} {Λ : Finset 𝕏} (hx : x ∉ Λ) :
    ‖effectiveActivity z W x Λ ∅‖ ≤ r x :=
  (dobrushin_induction #Λ hcrit).2 x Λ hx le_rfl

/-- **Lower bound on the grand partition function** (`\label{thm:dobrushin-Z-non-zero-finite}`,
second claim, lower inequality): under `DobrushinSokalCriterion z W r`, for every
$\Lambda \Subset \mathbb{X}$, $0 < (1 - r)^\Lambda \le |Z(\Lambda)|$. -/
theorem partitionFunction_lower_bound {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ}
    (hcrit : DobrushinSokalCriterion z W r) (Λ : Finset 𝕏) :
    0 < monomialWeight (fun x ↦ 1 - r x) Λ ∧
      monomialWeight (fun x ↦ 1 - r x) Λ ≤ ‖partitionFunction z W Λ‖ :=
  ⟨monomialWeight_pos fun x _ ↦ sub_pos.mpr (((dobrushinSokalCriterion_def z W r).mp hcrit).1 x).2,
    (dobrushin_induction #Λ hcrit).1 Λ le_rfl |>.1⟩

/-- **Upper bound on the grand partition function** (`\label{thm:dobrushin-Z-non-zero-finite}`,
second claim, upper inequality): under `DobrushinSokalCriterion z W r`, for every
$\Lambda \Subset \mathbb{X}$, $|Z(\Lambda)| \le (1 + r)^\Lambda$. -/
theorem partitionFunction_upper_bound {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ}
    (hcrit : DobrushinSokalCriterion z W r) (Λ : Finset 𝕏) :
    ‖partitionFunction z W Λ‖ ≤ monomialWeight (fun x ↦ 1 + r x) Λ :=
  (dobrushin_induction #Λ hcrit).1 Λ le_rfl |>.2.1

/-- **Zero-freeness of the grand partition function**:
under `DobrushinSokalCriterion z W r`, $Z(\Lambda) \neq 0$ for every finite reference volume
$\Lambda \Subset \mathbb{X}$. -/
theorem partitionFunction_ne_zero {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ}
    (hcrit : DobrushinSokalCriterion z W r) (Λ : Finset 𝕏) :
    partitionFunction z W Λ ≠ 0 :=
  (dobrushin_induction #Λ hcrit).1 Λ le_rfl |>.2.2

end MainTheorem

end Papers.arxiv_2508_12078
