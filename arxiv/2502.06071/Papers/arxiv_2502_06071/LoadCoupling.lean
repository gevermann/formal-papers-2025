module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06071.ChainDefs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Occupancy–Vacancy Alignment Coupling for the Load Profile Chain

This module formalizes Lemma `Lem:coupling` and the Figure 1 occupancy–vacancy alignment coupling
for the load profile Markov chain on `LoadSpace Q n κ`:

* `loadCouplingMatrix`, `isStochasticMatrix_loadCouplingMatrix`, `loadCouplingKernel`,
  `instIsMarkovKernelLoadCouplingKernel`, `loadCouplingKernel_apply_singleton`.
* Marginal preservation and diagonal absorption: `loadCouplingMatrix_fst_marginal`,
  `loadCouplingMatrix_snd_marginal`, `loadCouplingKernel_isCoupling`,
  `loadCouplingMatrix_diag_absorbing`, `loadCouplingMatrix_step_discrepancy_le_two`.
* Unconditional Figure 1 block-size bounds (`loadGoodSet_ceil_bounds`) and one-step jump, drift,
  and variance inequalities (`loadCoupling_jump_ge_and_drift_nonpos`).
* Path-space conditional drift, conditional variance, conditional jump probability, bounded step,
  and coalescence persistence (`loadCoupling_condExp_nonpos`, `loadCoupling_condVar_ge`,
  `loadCoupling_condProb_jump_ge`, `loadCoupling_ae_eq_of_hit`,
  `loadCoupling_ae_step_discrepancy_le_two`).

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
* `\label{Lem:coupling}` and Figure 1, lines 603–851.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability

namespace Papers.arxiv_2502_06071

/-! ### Single-Move Operator and Slot Representation of `loadMatrix` -/

private def applyLoadMove {Q n κ : ℕ} (ξ : LoadSpace Q n κ) (v w : Fin Q) : LoadSpace Q n κ :=
  if h : v ≠ w ∧ 0 < ξ.1 v ∧ ξ.1 w < κ then
    (⟨fun u ↦ if u = v then ξ.1 v - 1 else if u = w then ξ.1 w + 1 else ξ.1 u,
     ⟨fun u ↦ by dsimp only; split_ifs <;> [have := ξ.2.1 v; skip; exact ξ.2.1 u] <;> omega,
      by
        let g : Fin Q → ℕ :=
          fun u ↦ if u = v then ξ.1 v - 1 else if u = w then ξ.1 w + 1 else ξ.1 u
        have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ v)
        have hw : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨h.1.symm, Finset.mem_univ w⟩
        have h2 := Finset.add_sum_erase (Finset.univ.erase v) g hw
        have h3 := Finset.add_sum_erase Finset.univ ξ.1 (Finset.mem_univ v)
        have h4 := Finset.add_sum_erase (Finset.univ.erase v) ξ.1 hw
        have hrest : ∑ u ∈ (Finset.univ.erase v).erase w, g u =
            ∑ u ∈ (Finset.univ.erase v).erase w, ξ.1 u := Finset.sum_congr rfl fun u hu ↦ by
          simp [g, (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1]
        have hgv : g v = ξ.1 v - 1 := by simp [g]
        have hgw : g w = ξ.1 w + 1 := by simp [g, h.1.symm]
        have hsum : ∑ u : Fin Q, ξ.1 u = n := ξ.2.2; change ∑ u : Fin Q, g u = n; omega⟩⟩ :
      LoadSpace Q n κ)
  else ξ

private lemma applyLoadMove_self {Q n κ : ℕ} (ξ : LoadSpace Q n κ) (v : Fin Q) :
    applyLoadMove ξ v v = ξ := by simp [applyLoadMove]

private lemma applyLoadMove_val_of_cond {Q n κ : ℕ} {ξ : LoadSpace Q n κ} {v w : Fin Q}
    (hvw : v ≠ w) (hv : 0 < ξ.1 v) (hw : ξ.1 w < κ) (u : Fin Q) :
    (applyLoadMove ξ v w).1 u =
      if u = v then ξ.1 v - 1 else if u = w then ξ.1 w + 1 else ξ.1 u := by
  simp [applyLoadMove, hvw, hv, hw]

private lemma isLoadStep_applyLoadMove {Q n κ : ℕ} {ξ : LoadSpace Q n κ} {v w : Fin Q}
    (hvw : v ≠ w) (hv : 0 < ξ.1 v) (hw : ξ.1 w < κ) :
    IsLoadStep ξ.1 (applyLoadMove ξ v w).1 v w := by
  refine ⟨hvw, ?_, ?_, fun u huv huw ↦ ?_⟩
  · rw [applyLoadMove_val_of_cond hvw hv hw]; simp; omega
  · rw [applyLoadMove_val_of_cond hvw hv hw]; simp [hvw.symm]
  · rw [applyLoadMove_val_of_cond hvw hv hw]; simp [huv, huw]

private lemma applyLoadMove_eq_self_iff {Q n κ : ℕ} {ξ : LoadSpace Q n κ} {v w : Fin Q}
    (hv : 0 < ξ.1 v) (hw : ξ.1 w < κ) : applyLoadMove ξ v w = ξ ↔ v = w := by
  refine ⟨fun heq ↦ by_contra fun hvw ↦ ?_, fun h ↦ h ▸ applyLoadMove_self ξ v⟩
  have := (isLoadStep_applyLoadMove hvw hv hw).2.1
  have := congrFun (congrArg Subtype.val heq) v; omega

private lemma applyLoadMove_eq_of_isLoadStep {Q n κ : ℕ} {ξ ξ' : LoadSpace Q n κ} {v w : Fin Q}
    (hstep : IsLoadStep ξ.1 ξ'.1 v w) : applyLoadMove ξ v w = ξ' := by
  have hv : 0 < ξ.1 v := by have := hstep.2.1; omega
  have hw : ξ.1 w < κ := by have := hstep.2.2.1; have := ξ'.2.1 w; omega
  refine LoadSpace.ext (funext fun u ↦ ?_)
  rw [applyLoadMove_val_of_cond hstep.1 hv hw]
  split_ifs with huv huw
  · subst huv; have := hstep.2.1; omega
  · subst huw; exact hstep.2.2.1.symm
  · exact (hstep.2.2.2 u huv huw).symm

private lemma applyLoadMove_val_real {Q n κ : ℕ} {ξ : LoadSpace Q n κ} {v w : Fin Q}
    (hv : 0 < ξ.1 v) (hw : ξ.1 w < κ) (u : Fin Q) :
    ((applyLoadMove ξ v w).1 u : ℝ) =
      (ξ.1 u : ℝ) + (if u = w then (1 : ℝ) else 0) - (if u = v then (1 : ℝ) else 0) := by
  by_cases hvw : v = w
  · subst hvw; simp [applyLoadMove_self]
  · rw [applyLoadMove_val_of_cond hvw hv hw]
    by_cases huv : u = v
    · subst huv; simp [hvw, Nat.cast_sub (show 1 ≤ ξ.1 u from hv)]
    · by_cases huw : u = w
      · subst huw; simp [huv]
      · simp [huv, huw]

private def occSet {Q n κ : ℕ} (ξ : LoadSpace Q n κ) : Finset (Fin Q × Fin κ) :=
  Finset.univ.filter fun p : Fin Q × Fin κ ↦ p.2.1 < ξ.1 p.1
private def vacSet {Q n κ : ℕ} (ξ : LoadSpace Q n κ) : Finset (Fin Q × Fin κ) :=
  Finset.univ.filter fun p : Fin Q × Fin κ ↦ ξ.1 p.1 ≤ p.2.1
private lemma mem_occSet {Q n κ : ℕ} {ξ : LoadSpace Q n κ} {p : Fin Q × Fin κ} :
    p ∈ occSet ξ ↔ p.2.1 < ξ.1 p.1 := by simp [occSet]
private lemma mem_vacSet {Q n κ : ℕ} {ξ : LoadSpace Q n κ} {p : Fin Q × Fin κ} :
    p ∈ vacSet ξ ↔ ξ.1 p.1 ≤ p.2.1 := by simp [vacSet]
private lemma notMem_vacSet_iff {Q n κ : ℕ} {ξ : LoadSpace Q n κ} {p : Fin Q × Fin κ} :
    p ∉ vacSet ξ ↔ p ∈ occSet ξ := by simp [mem_vacSet, mem_occSet]
private lemma notMem_occSet_iff {Q n κ : ℕ} {ξ : LoadSpace Q n κ} {p : Fin Q × Fin κ} :
    p ∉ occSet ξ ↔ p ∈ vacSet ξ := by simp [mem_vacSet, mem_occSet]
private lemma pos_of_mem_occSet {Q n κ : ℕ} {ξ : LoadSpace Q n κ} {a : Fin Q × Fin κ}
    (ha : a ∈ occSet ξ) : 0 < ξ.1 a.1 := by have := mem_occSet.mp ha; omega
private lemma lt_cap_of_mem_vacSet {Q n κ : ℕ} {ξ : LoadSpace Q n κ} {b : Fin Q × Fin κ}
    (hb : b ∈ vacSet ξ) : ξ.1 b.1 < κ := lt_of_le_of_lt (mem_vacSet.mp hb) b.2.2

private lemma card_filter_fin_lt {κ m : ℕ} (hm : m ≤ κ) :
    (Finset.univ.filter fun j : Fin κ ↦ j.1 < m).card = m := by
  trans (Finset.range m).card
  · refine Finset.card_bij (fun j _ ↦ j.1)
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
    have hkm : k < m := Finset.mem_range.mp hk
    exact ⟨⟨k, lt_of_lt_of_le hkm hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
  · exact Finset.card_range m

private lemma card_filter_fin_le {κ m : ℕ} (hm : m ≤ κ) :
    (Finset.univ.filter fun j : Fin κ ↦ m ≤ j.1).card = κ - m := by
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin κ)))
    (p := fun j : Fin κ ↦ j.1 < m)
  rw [card_filter_fin_lt hm, Finset.card_univ, Fintype.card_fin] at htot
  simpa [not_lt] using show (Finset.univ.filter fun j : Fin κ ↦ ¬ j.1 < m).card = κ - m by omega

private lemma card_prod_filter_fst_eq {Q κ : ℕ} (v : Fin Q) (P : Fin κ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun p : Fin Q × Fin κ ↦ p.1 = v ∧ P p.2).card =
      (Finset.univ.filter P).card :=
  Finset.card_bij (fun p _ ↦ p.2)
    (fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩)
    (fun _ hp₁ _ hp₂ h ↦
      Prod.ext ((Finset.mem_filter.mp hp₁).2.1.trans (Finset.mem_filter.mp hp₂).2.1.symm) h)
    (fun j hj ↦ ⟨(v, j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hj).2⟩, rfl⟩)

private lemma card_occSet_filter_fst {Q n κ : ℕ} (ξ : LoadSpace Q n κ) (v : Fin Q) :
    ((occSet ξ).filter fun p ↦ p.1 = v).card = ξ.1 v := by
  rw [show (occSet ξ).filter (fun p ↦ p.1 = v) =
      Finset.univ.filter fun p : Fin Q × Fin κ ↦ p.1 = v ∧ p.2.1 < ξ.1 v by
    ext p; simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and]; aesop]
  exact (card_prod_filter_fst_eq v (fun j : Fin κ ↦ j.1 < ξ.1 v)).trans
    (card_filter_fin_lt (ξ.2.1 v))

private lemma card_vacSet_filter_fst {Q n κ : ℕ} (ξ : LoadSpace Q n κ) (w : Fin Q) :
    ((vacSet ξ).filter fun p ↦ p.1 = w).card = κ - ξ.1 w := by
  rw [show (vacSet ξ).filter (fun p ↦ p.1 = w) =
      Finset.univ.filter fun p : Fin Q × Fin κ ↦ p.1 = w ∧ ξ.1 w ≤ p.2.1 by
    ext p; simp only [vacSet, Finset.mem_filter, Finset.mem_univ, true_and]; aesop]
  exact (card_prod_filter_fst_eq w (fun j : Fin κ ↦ ξ.1 w ≤ j.1)).trans
    (card_filter_fin_le (ξ.2.1 w))

private lemma card_occSet {Q n κ : ℕ} (ξ : LoadSpace Q n κ) : (occSet ξ).card = n := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := occSet ξ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [card_occSet_filter_fst]; exact ξ.2.2

private lemma sum_sub_cap_eq {Q n κ : ℕ} (ξ : LoadSpace Q n κ) :
    ∑ v : Fin Q, (κ - ξ.1 v) = κ * Q - n := by
  have hadd : (∑ v : Fin Q, (κ - ξ.1 v)) + ∑ v : Fin Q, ξ.1 v = κ * Q := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v : Fin Q, (κ - ξ.1 v + ξ.1 v) = ∑ _ : Fin Q, κ :=
          Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (ξ.2.1 v)
      _ = κ * Q := by simp [Nat.mul_comm]
  rw [ξ.2.2] at hadd; omega

private lemma sum_occSet_vacSet_fst {Q n κ : ℕ} (ξ : LoadSpace Q n κ) (g : Fin Q → Fin Q → ℝ) :
    ∑ p ∈ occSet ξ ×ˢ vacSet ξ, g p.1.1 p.2.1 =
      ∑ v : Fin Q, ∑ w : Fin Q, (ξ.1 v : ℝ) * ((κ - ξ.1 w : ℕ) : ℝ) * g v w := by
  rw [Finset.sum_product, ← Finset.sum_fiberwise_of_maps_to (s := occSet ξ) (t := Finset.univ)
    (g := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hinner : ∀ a ∈ (occSet ξ).filter (fun p ↦ p.1 = v),
      ∑ b ∈ vacSet ξ, g a.1 b.1 = ∑ w : Fin Q, ((κ - ξ.1 w : ℕ) : ℝ) * g v w := fun a ha ↦ by
    rw [(Finset.mem_filter.mp ha).2, ← Finset.sum_fiberwise_of_maps_to (s := vacSet ξ)
      (t := Finset.univ) (g := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2],
      Finset.sum_const, card_vacSet_filter_fst, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_occSet_filter_fst, nsmul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by ring

private lemma loadMove_term_eq_zero {Q n κ : ℕ} {ξ ξ' : LoadSpace Q n κ} {v w : Fin Q}
    (h : 0 < ξ.1 v → ξ.1 w < κ → applyLoadMove ξ v w ≠ ξ') :
    (ξ.1 v : ℝ) * ((κ - ξ.1 w : ℕ) : ℝ) *
      (if applyLoadMove ξ v w = ξ' then (1 : ℝ) else 0) = 0 := by
  by_cases hv0 : ξ.1 v = 0
  · simp [hv0]
  · by_cases hwcap : ξ.1 w = κ
    · simp [hwcap]
    · simp [h (Nat.pos_of_ne_zero hv0) (lt_of_le_of_ne (ξ.2.1 w) hwcap)]

private lemma loadMatrix_eq_occ_vac_sum {Q n κ : ℕ} (hn : 0 < n) (hnN : n < κ * Q)
    (ξ ξ' : LoadSpace Q n κ) :
    loadMatrix Q n κ ξ ξ' =
      (if ξ' = ξ then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0) +
      (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) *
        ∑ p ∈ occSet ξ ×ˢ vacSet ξ, if applyLoadMove ξ p.1.1 p.2.1 = ξ' then (1 : ℝ) else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN_gt : (n : ℝ) < (κ * Q : ℝ) := by exact_mod_cast hnN
  have hden_pos : (0 : ℝ) < 1 + (κ * Q : ℝ) - (n : ℝ) := by linarith
  rw [sum_occSet_vacSet_fst ξ (fun v w ↦ if applyLoadMove ξ v w = ξ' then (1 : ℝ) else 0)]
  by_cases hdiag : ξ' = ξ
  · subst ξ'; rw [ite_eq_left rfl, loadMatrix_apply_diag hn ξ]
    have hsum_diag : ∑ v : Fin Q, ∑ w : Fin Q, (ξ.1 v : ℝ) * ((κ - ξ.1 w : ℕ) : ℝ) *
          (if applyLoadMove ξ v w = ξ then (1 : ℝ) else 0) =
        ∑ v : Fin Q, (ξ.1 v : ℝ) * ((κ : ℝ) - (ξ.1 v : ℝ)) :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [Finset.sum_eq_single v (fun w _ hwv ↦ loadMove_term_eq_zero fun hv hw ↦
            mt (applyLoadMove_eq_self_iff hv hw).mp (Ne.symm hwv))
          (fun hv ↦ absurd (Finset.mem_univ v) hv)]
        simp [applyLoadMove_self, Nat.cast_sub (ξ.2.1 v)]
    have hsum_n : (∑ v : Fin Q, (ξ.1 v : ℝ)) = (n : ℝ) := by exact_mod_cast ξ.2.2
    have hhold : 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) =
        (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) * ∑ v : Fin Q, (ξ.1 v : ℝ) := by
      rw [hsum_n]; field_simp [hn_pos.ne', hden_pos.ne']
    rw [hsum_diag, hhold, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by field_simp [hn_pos.ne', hden_pos.ne']; ring
  · rw [ite_eq_right hdiag, zero_add]
    by_cases hex : ∃ v w : Fin Q, IsLoadStep ξ.1 ξ'.1 v w
    · obtain ⟨v₀, w₀, hstep⟩ := hex
      rw [loadMatrix_apply_of_isLoadStep hstep]
      have hterm : ∑ v : Fin Q, ∑ w : Fin Q, (ξ.1 v : ℝ) * ((κ - ξ.1 w : ℕ) : ℝ) *
            (if applyLoadMove ξ v w = ξ' then (1 : ℝ) else 0) =
          (ξ.1 v₀ : ℝ) * ((κ - ξ.1 w₀ : ℕ) : ℝ) := by
        rw [Finset.sum_eq_single v₀
          (fun v _ hvv₀ ↦ Finset.sum_eq_zero fun w _ ↦ loadMove_term_eq_zero fun hv hw heq ↦ by
            by_cases hvw : v = w
            · rw [hvw, applyLoadMove_self] at heq; exact hdiag heq.symm
            · exact hvv₀ ((heq ▸ isLoadStep_applyLoadMove hvw hv hw).unique hstep).1)
          (fun hv ↦ absurd (Finset.mem_univ v₀) hv),
          Finset.sum_eq_single w₀
            (fun w _ hww₀ ↦ loadMove_term_eq_zero fun hv hw heq ↦ by
              by_cases hvw : v₀ = w
              · rw [hvw, applyLoadMove_self] at heq; exact hdiag heq.symm
              · exact hww₀ ((heq ▸ isLoadStep_applyLoadMove hvw hv hw).unique hstep).2)
            (fun hw ↦ absurd (Finset.mem_univ w₀) hw)]
        simp [applyLoadMove_eq_of_isLoadStep hstep]
      rw [hterm]; field_simp [hn_pos.ne', hden_pos.ne']
    · push Not at hex
      rw [loadMatrix_apply_of_not_isLoadStep (Ne.symm hdiag) hex,
        Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w _ ↦
          loadMove_term_eq_zero fun hv hw heq ↦ by
            by_cases hvw : v = w
            · rw [hvw, applyLoadMove_self] at heq; exact hdiag heq.symm
            · exact hex v w (heq ▸ isLoadStep_applyLoadMove hvw hv hw), mul_zero]

/-! ### Figure 1 Alignment Sets, Bijection, and Coupling Matrix -/

private noncomputable def occCoreSize (Q n : ℕ) : ℕ := ⌈(n : ℝ) / (2 * (Q : ℝ))⌉₊
private noncomputable def vacCoreSize (Q n κ : ℕ) : ℕ :=
  ⌈(((κ * Q - n : ℕ) : ℝ)) / (2 * (Q : ℝ))⌉₊

private def LoadCouplingActive (Q n κ : ℕ) (ρ δ : ℝ) (ξ η : LoadSpace Q n κ) : Prop :=
  ξ ≠ η ∧ ξ ∈ loadGoodSet Q n κ ρ (2 * δ) ∧ η ∈ loadGoodSet Q n κ ρ (2 * δ) ∧
  0 < n ∧ n < κ * Q ∧
  ∀ v : Fin Q, occCoreSize Q n ≤ min (ξ.1 v) (η.1 v) ∧ vacCoreSize Q n κ ≤ κ - max (ξ.1 v) (η.1 v)

private def surplusOcc {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) : Finset (Fin Q × Fin κ) :=
  occSet ξ ∩ vacSet η
private def surplusVac {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) : Finset (Fin Q × Fin κ) :=
  vacSet ξ ∩ occSet η
private lemma surplusOcc_symm {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) :
    surplusOcc η ξ = surplusVac ξ η := Finset.inter_comm _ _

private lemma card_surplusOcc_eq_card_surplusVac {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) :
    (surplusOcc ξ η).card = (surplusVac ξ η).card := by
  have h1 : (occSet ξ ∩ occSet η).card + (surplusOcc ξ η).card = (occSet ξ).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp [surplusOcc, mem_occSet, mem_vacSet]; omega
    · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := mem_occSet.mp (Finset.mem_inter.mp h1).2
        have := mem_vacSet.mp (Finset.mem_inter.mp h2).2; omega
  have h2 : (occSet ξ ∩ occSet η).card + (surplusVac ξ η).card = (occSet η).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp [surplusVac, mem_occSet, mem_vacSet]; omega
    · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := mem_occSet.mp (Finset.mem_inter.mp h1).1
        have := mem_vacSet.mp (Finset.mem_inter.mp h2).1; omega
  rw [card_occSet ξ] at h1; rw [card_occSet η] at h2; omega

private noncomputable def surplusEquiv {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) :
    {p // p ∈ surplusOcc ξ η} ≃ {p // p ∈ surplusVac ξ η} :=
  Fintype.equivOfCardEq (by simp [card_surplusOcc_eq_card_surplusVac])

private lemma exists_lt_and_gt_of_ne {Q n κ : ℕ} {ξ η : LoadSpace Q n κ} (hne : ξ ≠ η) :
    ∃ v₀ v₁ : Fin Q, ξ.1 v₀ < η.1 v₀ ∧ η.1 v₁ < ξ.1 v₁ := by
  have h1 : ∃ v₀ : Fin Q, ξ.1 v₀ < η.1 v₀ := by
    by_contra! hle
    exact hne (LoadSpace.ext (funext fun v ↦
      ((Finset.sum_eq_sum_iff_of_le (fun u _ ↦ hle u)).mp (η.2.2.trans ξ.2.2.symm)
        v (Finset.mem_univ v)).symm))
  have h2 : ∃ v₁ : Fin Q, η.1 v₁ < ξ.1 v₁ := by
    by_contra! hle
    exact hne (LoadSpace.ext (funext fun v ↦
      (Finset.sum_eq_sum_iff_of_le (fun u _ ↦ hle u)).mp (ξ.2.2.trans η.2.2.symm)
        v (Finset.mem_univ v)))
  obtain ⟨v₀, hv₀⟩ := h1; obtain ⟨v₁, hv₁⟩ := h2; exact ⟨v₀, v₁, hv₀, hv₁⟩

private noncomputable def pivotDeficit {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) (hne : ξ ≠ η) :
    Fin Q := (exists_lt_and_gt_of_ne hne).choose
private noncomputable def pivotSurplus {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) (hne : ξ ≠ η) :
    Fin Q := (exists_lt_and_gt_of_ne hne).choose_spec.choose
private lemma pivotDeficit_lt {Q n κ : ℕ} {ξ η : LoadSpace Q n κ} (hne : ξ ≠ η) :
    ξ.1 (pivotDeficit ξ η hne) < η.1 (pivotDeficit ξ η hne) :=
  (exists_lt_and_gt_of_ne hne).choose_spec.choose_spec.1
private lemma pivotSurplus_gt {Q n κ : ℕ} {ξ η : LoadSpace Q n κ} (hne : ξ ≠ η) :
    η.1 (pivotSurplus ξ η hne) < ξ.1 (pivotSurplus ξ η hne) :=
  (exists_lt_and_gt_of_ne hne).choose_spec.choose_spec.2
private lemma pivotDeficit_ne_pivotSurplus {Q n κ : ℕ} {ξ η : LoadSpace Q n κ} (hne : ξ ≠ η) :
    pivotDeficit ξ η hne ≠ pivotSurplus ξ η hne := fun heq ↦ by
  have h1 := pivotDeficit_lt hne; have h2 := pivotSurplus_gt hne; rw [heq] at h1; omega

private def swapPair {Q : ℕ} (v₀ v₁ u : Fin Q) : Fin Q :=
  if u = v₀ then v₁ else if u = v₁ then v₀ else u

private lemma swapPair_swapPair {Q : ℕ} (v₀ v₁ u : Fin Q) :
    swapPair v₀ v₁ (swapPair v₀ v₁ u) = u := by
  unfold swapPair; split_ifs <;> simp_all

private lemma swapPair_mem_pair {Q : ℕ} {v₀ v₁ u : Fin Q} (hu : u = v₀ ∨ u = v₁) :
    swapPair v₀ v₁ u = v₀ ∨ swapPair v₀ v₁ u = v₁ := by
  unfold swapPair; rcases hu with rfl | rfl <;> split_ifs <;> simp_all

private def inSwapRegion {Q n κ : ℕ} (v₀ v₁ : Fin Q) (a b : Fin Q × Fin κ) : Prop :=
  (a.1 = v₀ ∨ a.1 = v₁) ∧ a.2.1 < occCoreSize Q n ∧
  (b.1 = v₀ ∨ b.1 = v₁) ∧ κ - vacCoreSize Q n κ ≤ b.2.1

private noncomputable def fig1Transform {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) (v₀ v₁ : Fin Q)
    (e : {p // p ∈ surplusOcc ξ η} ≃ {p // p ∈ surplusVac ξ η})
    (a b : Fin Q × Fin κ) : (Fin Q × Fin κ) × (Fin Q × Fin κ) := by
  classical
  exact if ha : a ∈ occSet η then
    if hb : b ∈ vacSet η then
      if inSwapRegion (n := n) (κ := κ) v₀ v₁ a b then (a, (swapPair v₀ v₁ b.1, b.2)) else (a, b)
    else if hbs : b ∈ surplusVac ξ η then (a, (e.symm ⟨b, hbs⟩).1) else (a, b)
  else if hb : b ∈ vacSet η then
    if has : a ∈ surplusOcc ξ η then ((e ⟨a, has⟩).1, b) else (a, b)
  else (b, a)

private lemma vacCore_mem_both {Q n κ : ℕ} {ξ η : LoadSpace Q n κ}
    (hbounds : ∀ v : Fin Q,
      occCoreSize Q n ≤ min (ξ.1 v) (η.1 v) ∧ vacCoreSize Q n κ ≤ κ - max (ξ.1 v) (η.1 v))
    (u : Fin Q) (j : Fin κ) (hj : κ - vacCoreSize Q n κ ≤ j.1) :
    (u, j) ∈ vacSet ξ ∧ (u, j) ∈ vacSet η := by
  have := (hbounds u).2; have := ξ.2.1 u; have := η.2.1 u
  constructor <;> rw [mem_vacSet] <;> dsimp only <;> omega

private lemma occCore_mem_both {Q n κ : ℕ} {ξ η : LoadSpace Q n κ}
    (hbounds : ∀ v : Fin Q,
      occCoreSize Q n ≤ min (ξ.1 v) (η.1 v) ∧ vacCoreSize Q n κ ≤ κ - max (ξ.1 v) (η.1 v))
    (u : Fin Q) (i : Fin κ) (hi : i.1 < occCoreSize Q n) :
    (u, i) ∈ occSet ξ ∧ (u, i) ∈ occSet η := by
  have := (hbounds u).1
  constructor <;> rw [mem_occSet] <;> dsimp only <;> omega

private lemma fig1Transform_mem {Q n κ : ℕ} {ξ η : LoadSpace Q n κ} {v₀ v₁ : Fin Q}
    (e : {p // p ∈ surplusOcc ξ η} ≃ {p // p ∈ surplusVac ξ η})
    (hbounds : ∀ v : Fin Q,
      occCoreSize Q n ≤ min (ξ.1 v) (η.1 v) ∧ vacCoreSize Q n κ ≤ κ - max (ξ.1 v) (η.1 v))
    {a b : Fin Q × Fin κ} (ha : a ∈ occSet ξ) (hb : b ∈ vacSet ξ) :
    fig1Transform ξ η v₀ v₁ e a b ∈ occSet η ×ˢ vacSet η := by
  classical
  rw [Finset.mem_product]
  by_cases haη : a ∈ occSet η <;> by_cases hbη : b ∈ vacSet η
  · by_cases hsw : inSwapRegion (n := n) (κ := κ) v₀ v₁ a b
    · rw [show fig1Transform ξ η v₀ v₁ e a b = (a, (swapPair v₀ v₁ b.1, b.2)) by
        simp [fig1Transform, haη, hbη, hsw]]
      exact ⟨haη, (vacCore_mem_both hbounds _ b.2 hsw.2.2.2).2⟩
    · rw [show fig1Transform ξ η v₀ v₁ e a b = (a, b) by simp [fig1Transform, haη, hbη, hsw]]
      exact ⟨haη, hbη⟩
  · have hbs : b ∈ surplusVac ξ η := Finset.mem_inter.mpr ⟨hb, notMem_vacSet_iff.mp hbη⟩
    rw [show fig1Transform ξ η v₀ v₁ e a b = (a, (e.symm ⟨b, hbs⟩).1) by
      simp [fig1Transform, haη, hbη, hbs]]
    exact ⟨haη, (Finset.mem_inter.mp (e.symm ⟨b, hbs⟩).2).2⟩
  · have has : a ∈ surplusOcc ξ η := Finset.mem_inter.mpr ⟨ha, notMem_occSet_iff.mp haη⟩
    rw [show fig1Transform ξ η v₀ v₁ e a b = ((e ⟨a, has⟩).1, b) by
      simp [fig1Transform, haη, hbη, has]]
    exact ⟨(Finset.mem_inter.mp (e ⟨a, has⟩).2).2, hbη⟩
  · rw [show fig1Transform ξ η v₀ v₁ e a b = (b, a) by simp [fig1Transform, haη, hbη]]
    exact ⟨notMem_vacSet_iff.mp hbη, notMem_occSet_iff.mp haη⟩

private def equivCastSurplus {Q n κ : ℕ} {ξ η : LoadSpace Q n κ}
    (e : {p // p ∈ surplusOcc ξ η} ≃ {p // p ∈ surplusVac ξ η}) :
    {p // p ∈ surplusOcc η ξ} ≃ {p // p ∈ surplusVac η ξ} :=
  (Equiv.subtypeEquivRight fun p ↦ by rw [surplusOcc_symm]).trans
    (e.symm.trans (Equiv.subtypeEquivRight fun p ↦ by rw [surplusOcc_symm]))

private lemma fig1Transform_inv_left {Q n κ : ℕ} {ξ η : LoadSpace Q n κ} {v₀ v₁ : Fin Q}
    (e : {p // p ∈ surplusOcc ξ η} ≃ {p // p ∈ surplusVac ξ η})
    (hbounds : ∀ v : Fin Q,
      occCoreSize Q n ≤ min (ξ.1 v) (η.1 v) ∧ vacCoreSize Q n κ ≤ κ - max (ξ.1 v) (η.1 v))
    {a b : Fin Q × Fin κ} (ha : a ∈ occSet ξ) (hb : b ∈ vacSet ξ) :
    let q := fig1Transform ξ η v₀ v₁ e a b
    fig1Transform η ξ v₀ v₁ (equivCastSurplus e) q.1 q.2 = (a, b) := by
  classical
  dsimp only
  by_cases haη : a ∈ occSet η <;> by_cases hbη : b ∈ vacSet η
  · by_cases hsw : inSwapRegion (n := n) (κ := κ) v₀ v₁ a b
    · have hmem := (vacCore_mem_both hbounds (swapPair v₀ v₁ b.1) b.2 hsw.2.2.2).1
      have hsw' : inSwapRegion (n := n) (κ := κ) v₀ v₁ a (swapPair v₀ v₁ b.1, b.2) :=
        ⟨hsw.1, hsw.2.1, swapPair_mem_pair hsw.2.2.1, hsw.2.2.2⟩
      rw [show fig1Transform ξ η v₀ v₁ e a b = (a, (swapPair v₀ v₁ b.1, b.2)) by
        simp [fig1Transform, haη, hbη, hsw]]
      simp [fig1Transform, ha, hmem, hsw', swapPair_swapPair]
    · rw [show fig1Transform ξ η v₀ v₁ e a b = (a, b) by simp [fig1Transform, haη, hbη, hsw]]
      simp [fig1Transform, ha, hb, hsw]
  · have hbs : b ∈ surplusVac ξ η := Finset.mem_inter.mpr ⟨hb, notMem_vacSet_iff.mp hbη⟩
    have hmem : (e.symm ⟨b, hbs⟩).1 ∈ surplusVac η ξ := by
      rw [← surplusOcc_symm]; exact (e.symm ⟨b, hbs⟩).2
    have hnv : (e.symm ⟨b, hbs⟩).1 ∉ vacSet ξ :=
      notMem_vacSet_iff.mpr (Finset.mem_inter.mp (e.symm ⟨b, hbs⟩).2).1
    rw [show fig1Transform ξ η v₀ v₁ e a b = (a, (e.symm ⟨b, hbs⟩).1) by
      simp [fig1Transform, haη, hbη, hbs]]
    simp only [fig1Transform, ha, hnv, hmem, ↓reduceDIte]
    exact Prod.ext rfl (congrArg Subtype.val (e.apply_symm_apply ⟨b, hbs⟩))
  · have has : a ∈ surplusOcc ξ η := Finset.mem_inter.mpr ⟨ha, notMem_occSet_iff.mp haη⟩
    have hmem : (e ⟨a, has⟩).1 ∈ surplusOcc η ξ := by rw [surplusOcc_symm]; exact (e ⟨a, has⟩).2
    have hno : (e ⟨a, has⟩).1 ∉ occSet ξ :=
      notMem_occSet_iff.mpr (Finset.mem_inter.mp (e ⟨a, has⟩).2).1
    rw [show fig1Transform ξ η v₀ v₁ e a b = ((e ⟨a, has⟩).1, b) by
      simp [fig1Transform, haη, hbη, has]]
    simp only [fig1Transform, hno, hb, hmem, ↓reduceDIte]
    exact Prod.ext (congrArg Subtype.val (e.symm_apply_apply ⟨a, has⟩)) rfl
  · rw [show fig1Transform ξ η v₀ v₁ e a b = (b, a) by simp [fig1Transform, haη, hbη]]
    simp [fig1Transform, notMem_occSet_iff.mpr hb, notMem_vacSet_iff.mpr ha]

private noncomputable def fig1Map {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) (hne : ξ ≠ η)
    (a b : Fin Q × Fin κ) : (Fin Q × Fin κ) × (Fin Q × Fin κ) :=
  fig1Transform ξ η (pivotDeficit ξ η hne) (pivotSurplus ξ η hne) (surplusEquiv ξ η) a b

private noncomputable def fig1Step {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) (hne : ξ ≠ η)
    (a b : Fin Q × Fin κ) : LoadSpace Q n κ × LoadSpace Q n κ :=
  let ab' := fig1Map ξ η hne a b
  (applyLoadMove ξ a.1 b.1, applyLoadMove η ab'.1.1 ab'.2.1)

/-- Transition matrix of the Figure 1 occupancy–vacancy alignment coupling for the load profile
chain on `LoadSpace Q n κ × LoadSpace Q n κ` (Lemma `Lem:coupling`). On the diagonal it performs
common transitions; on distinct profiles in $\Xi(2\delta)$ satisfying the Figure 1 core-block size
bounds it runs the aligned slot coupling; elsewhere it runs independent copies. -/
noncomputable def loadCouplingMatrix (Q n κ : ℕ) (ρ δ : ℝ) :
    Matrix (LoadSpace Q n κ × LoadSpace Q n κ) (LoadSpace Q n κ × LoadSpace Q n κ) ℝ := by
  classical
  exact Matrix.of fun p q ↦
    if p.1 = p.2 then if q.1 = q.2 then loadMatrix Q n κ p.1 q.1 else 0
    else if hact : LoadCouplingActive Q n κ ρ δ p.1 p.2 then
      (if q = p then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0) +
      (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) *
        ∑ s ∈ occSet p.1 ×ˢ vacSet p.1,
          if fig1Step p.1 p.2 hact.1 s.1 s.2 = q then (1 : ℝ) else 0
    else loadMatrix Q n κ p.1 q.1 * loadMatrix Q n κ p.2 q.2

/-- Diagonal states $(\xi, \xi)$ are absorbing under `loadCouplingMatrix` and evolve via common
transitions of `loadMatrix`. -/
theorem loadCouplingMatrix_diag_absorbing (Q n κ : ℕ) (ρ δ : ℝ) (ξ ξ' η' : LoadSpace Q n κ) :
    loadCouplingMatrix Q n κ ρ δ (ξ, ξ) (ξ', η') =
      if ξ' = η' then loadMatrix Q n κ ξ ξ' else 0 := by simp [loadCouplingMatrix]

private lemma loadCouplingMatrix_active_apply {Q n κ : ℕ} {ρ δ : ℝ}
    {ξ η : LoadSpace Q n κ} (hact : LoadCouplingActive Q n κ ρ δ ξ η)
    (q : LoadSpace Q n κ × LoadSpace Q n κ) :
    loadCouplingMatrix Q n κ ρ δ (ξ, η) q =
      (if q = (ξ, η) then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0) +
      (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) *
        ∑ s ∈ occSet ξ ×ˢ vacSet ξ,
          if fig1Step ξ η hact.1 s.1 s.2 = q then (1 : ℝ) else 0 := by
  classical
  simp [loadCouplingMatrix, hact.1, hact]

private lemma loadCouplingMatrix_nonneg (Q n κ : ℕ) (ρ δ : ℝ)
    (p q : LoadSpace Q n κ × LoadSpace Q n κ) : 0 ≤ loadCouplingMatrix Q n κ ρ δ p q := by
  classical
  by_cases heq : p.1 = p.2
  · simp only [loadCouplingMatrix, Matrix.of_apply, heq, ↓reduceIte]
    split_ifs
    · exact (isStochasticMatrix_loadMatrix Q n κ).nonneg p.2 q.1
    · exact le_rfl
  · by_cases hact : LoadCouplingActive Q n κ ρ δ p.1 p.2
    · rw [show p = (p.1, p.2) from rfl, loadCouplingMatrix_active_apply hact]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hact.2.2.2.1
      have hN_gt : (n : ℝ) < (κ * Q : ℝ) := by exact_mod_cast hact.2.2.2.2.1
      have hden_pos : (0 : ℝ) < 1 + (κ * Q : ℝ) - (n : ℝ) := by linarith
      exact add_nonneg (by split_ifs <;> positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
    · simp only [loadCouplingMatrix, Matrix.of_apply, heq, hact, ↓reduceIte, ↓reduceDIte]
      exact mul_nonneg ((isStochasticMatrix_loadMatrix Q n κ).nonneg p.1 q.1)
        ((isStochasticMatrix_loadMatrix Q n κ).nonneg p.2 q.2)

/-- First marginal of `loadCouplingMatrix` equals `loadMatrix`. -/
theorem loadCouplingMatrix_fst_marginal (Q n κ : ℕ) (ρ δ : ℝ) (ξ η ξ' : LoadSpace Q n κ) :
    ∑ η' : LoadSpace Q n κ, loadCouplingMatrix Q n κ ρ δ (ξ, η) (ξ', η') =
      loadMatrix Q n κ ξ ξ' := by
  classical
  by_cases heq : ξ = η
  · subst heq; simp_rw [loadCouplingMatrix_diag_absorbing]
    rw [Finset.sum_eq_single ξ' (fun _ _ h ↦ by simp [h.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · by_cases hact : LoadCouplingActive Q n κ ρ δ ξ η
    · simp_rw [loadCouplingMatrix_active_apply hact]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      have hhold : (∑ η' : LoadSpace Q n κ,
            if (ξ', η') = (ξ, η) then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0) =
          if ξ' = ξ then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0 := by
        rw [Finset.sum_eq_single η (fun _ _ h ↦ by simp [h])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      have hmove : (∑ s ∈ occSet ξ ×ˢ vacSet ξ, ∑ η' : LoadSpace Q n κ,
            if fig1Step ξ η hact.1 s.1 s.2 = (ξ', η') then (1 : ℝ) else 0) =
          ∑ s ∈ occSet ξ ×ˢ vacSet ξ,
            if applyLoadMove ξ s.1.1 s.2.1 = ξ' then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [Finset.sum_eq_single (fig1Step ξ η hact.1 s.1 s.2).2
            (fun _ _ hne ↦ ite_eq_right fun hp ↦ hne (congrArg Prod.snd hp).symm)
            (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [fig1Step]
      rw [hhold, hmove, ← loadMatrix_eq_occ_vac_sum hact.2.2.2.1 hact.2.2.2.2.1 ξ ξ']
    · have hind : ∀ η', loadCouplingMatrix Q n κ ρ δ (ξ, η) (ξ', η') =
          loadMatrix Q n κ ξ ξ' * loadMatrix Q n κ η η' := fun _ ↦ by
        simp [loadCouplingMatrix, heq, hact]
      simp_rw [hind, ← Finset.mul_sum, (isStochasticMatrix_loadMatrix Q n κ).row_sum η, mul_one]

/-- Second marginal of `loadCouplingMatrix` equals `loadMatrix`. -/
theorem loadCouplingMatrix_snd_marginal (Q n κ : ℕ) (ρ δ : ℝ) (ξ η η' : LoadSpace Q n κ) :
    ∑ ξ' : LoadSpace Q n κ, loadCouplingMatrix Q n κ ρ δ (ξ, η) (ξ', η') =
      loadMatrix Q n κ η η' := by
  classical
  by_cases heq : ξ = η
  · subst heq; simp_rw [loadCouplingMatrix_diag_absorbing]
    rw [Finset.sum_eq_single η' (fun _ _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · by_cases hact : LoadCouplingActive Q n κ ρ δ ξ η
    · simp_rw [loadCouplingMatrix_active_apply hact]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      have hhold : (∑ ξ' : LoadSpace Q n κ,
            if (ξ', η') = (ξ, η) then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0) =
          if η' = η then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0 := by
        rw [Finset.sum_eq_single ξ (fun _ _ h ↦ by simp [h])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      have hcollapse : (∑ s ∈ occSet ξ ×ˢ vacSet ξ, ∑ ξ' : LoadSpace Q n κ,
            if fig1Step ξ η hact.1 s.1 s.2 = (ξ', η') then (1 : ℝ) else 0) =
          ∑ s ∈ occSet ξ ×ˢ vacSet ξ,
            if applyLoadMove η (fig1Map ξ η hact.1 s.1 s.2).1.1
                (fig1Map ξ η hact.1 s.1 s.2).2.1 = η' then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [Finset.sum_eq_single (fig1Step ξ η hact.1 s.1 s.2).1
            (fun _ _ hne ↦ ite_eq_right fun hp ↦ hne (congrArg Prod.fst hp).symm)
            (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [fig1Step]
      have hbounds := hact.2.2.2.2.2
      have hbounds_sym : ∀ v, occCoreSize Q n ≤ min (η.1 v) (ξ.1 v) ∧
          vacCoreSize Q n κ ≤ κ - max (η.1 v) (ξ.1 v) :=
        fun v ↦ by simpa [min_comm, max_comm] using hbounds v
      let e := surplusEquiv ξ η
      let v₀ := pivotDeficit ξ η hact.1; let v₁ := pivotSurplus ξ η hact.1
      have hbij : (∑ s ∈ occSet ξ ×ˢ vacSet ξ,
            if applyLoadMove η (fig1Map ξ η hact.1 s.1 s.2).1.1
                (fig1Map ξ η hact.1 s.1 s.2).2.1 = η' then (1 : ℝ) else 0) =
          ∑ t ∈ occSet η ×ˢ vacSet η,
            if applyLoadMove η t.1.1 t.2.1 = η' then (1 : ℝ) else 0 :=
        Finset.sum_bij (fun s _ ↦ fig1Map ξ η hact.1 s.1 s.2)
          (fun _ hs ↦ fig1Transform_mem e hbounds
            (Finset.mem_product.mp hs).1 (Finset.mem_product.mp hs).2)
          (fun _ hs₁ _ hs₂ hEq ↦ by
            have h1 := fig1Transform_inv_left (v₀ := v₀) (v₁ := v₁) e hbounds
              (Finset.mem_product.mp hs₁).1 (Finset.mem_product.mp hs₁).2
            have h2 := fig1Transform_inv_left (v₀ := v₀) (v₁ := v₁) e hbounds
              (Finset.mem_product.mp hs₂).1 (Finset.mem_product.mp hs₂).2
            change fig1Transform η ξ v₀ v₁ (equivCastSurplus e) (fig1Map ξ η hact.1 _ _).1
              (fig1Map ξ η hact.1 _ _).2 = _ at h1 h2
            rw [hEq] at h1; exact h1.symm.trans h2)
          (fun t ht ↦ by
            refine ⟨fig1Transform η ξ v₀ v₁ (equivCastSurplus e) t.1 t.2,
              fig1Transform_mem (equivCastSurplus e) hbounds_sym
                (Finset.mem_product.mp ht).1 (Finset.mem_product.mp ht).2, ?_⟩
            have hinv := fig1Transform_inv_left (v₀ := v₀) (v₁ := v₁) (equivCastSurplus e)
              hbounds_sym (Finset.mem_product.mp ht).1 (Finset.mem_product.mp ht).2
            simpa [fig1Map, v₀, v₁, e, show equivCastSurplus (equivCastSurplus e) = e from
              Equiv.ext fun _ ↦ Subtype.ext rfl] using hinv)
          (fun _ _ ↦ rfl)
      rw [hhold, hcollapse, hbij, ← loadMatrix_eq_occ_vac_sum hact.2.2.2.1 hact.2.2.2.2.1 η η']
    · simp_rw [show ∀ ξ', loadCouplingMatrix Q n κ ρ δ (ξ, η) (ξ', η') =
        loadMatrix Q n κ ξ ξ' * loadMatrix Q n κ η η' from fun _ ↦ by
          simp [loadCouplingMatrix, heq, hact],
        ← Finset.sum_mul, (isStochasticMatrix_loadMatrix Q n κ).row_sum ξ, one_mul]

/-- `loadCouplingMatrix Q n κ ρ δ` is a row-stochastic matrix. -/
theorem isStochasticMatrix_loadCouplingMatrix (Q n κ : ℕ) (ρ δ : ℝ) :
    IsStochasticMatrix (loadCouplingMatrix Q n κ ρ δ) := by
  refine ⟨loadCouplingMatrix_nonneg Q n κ ρ δ, fun p ↦ ?_⟩
  rw [Fintype.sum_prod_type]; simp_rw [loadCouplingMatrix_fst_marginal]
  exact (isStochasticMatrix_loadMatrix Q n κ).row_sum p.1

/-- Finite Markov kernel associated to `loadCouplingMatrix Q n κ ρ δ`. -/
noncomputable def loadCouplingKernel (Q n κ : ℕ) (ρ δ : ℝ) :
    Kernel (LoadSpace Q n κ × LoadSpace Q n κ) (LoadSpace Q n κ × LoadSpace Q n κ) :=
  stochasticToKernel (isStochasticMatrix_loadCouplingMatrix Q n κ ρ δ)

/-- `loadCouplingKernel` is a Markov kernel. -/
instance instIsMarkovKernelLoadCouplingKernel (Q n κ : ℕ) (ρ δ : ℝ) :
    IsMarkovKernel (loadCouplingKernel Q n κ ρ δ) := by unfold loadCouplingKernel; infer_instance

/-- Singleton transition probability of `loadCouplingKernel`. -/
lemma loadCouplingKernel_apply_singleton (Q n κ : ℕ) (ρ δ : ℝ)
    (p q : LoadSpace Q n κ × LoadSpace Q n κ) :
    loadCouplingKernel Q n κ ρ δ p {q} = ENNReal.ofReal (loadCouplingMatrix Q n κ ρ δ p q) :=
  stochasticToKernel_apply_singleton (isStochasticMatrix_loadCouplingMatrix Q n κ ρ δ) p q

/-- Every transition `loadCouplingKernel Q n κ ρ δ p` is a coupling of `loadKernel Q n κ p.1` and
`loadKernel Q n κ p.2`. -/
theorem loadCouplingKernel_isCoupling (Q n κ : ℕ) (ρ δ : ℝ)
    (p : LoadSpace Q n κ × LoadSpace Q n κ) :
    IsCoupling (loadCouplingKernel Q n κ ρ δ p) (loadKernel Q n κ p.1) (loadKernel Q n κ p.2) := by
  refine ⟨Measure.ext_of_singleton fun ξ' ↦ ?_, Measure.ext_of_singleton fun η' ↦ ?_⟩
  · rw [Measure.fst_apply (measurableSet_singleton ξ'), loadKernel_apply_singleton,
      show (Prod.fst ⁻¹' ({ξ'} : Set (LoadSpace Q n κ)) :
          Set (LoadSpace Q n κ × LoadSpace Q n κ)) =
          ⋃ η' ∈ (Finset.univ : Finset (LoadSpace Q n κ)), {(ξ', η')} by
        ext q; simp [Prod.ext_iff, eq_comm],
      measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr fun e ↦
        h (congrArg Prod.snd e)) (fun _ _ ↦ measurableSet_singleton _)]
    simp_rw [loadCouplingKernel_apply_singleton]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun η' _ ↦ loadCouplingMatrix_nonneg Q n κ ρ δ p (ξ', η')),
      loadCouplingMatrix_fst_marginal]
  · rw [Measure.snd_apply (measurableSet_singleton η'), loadKernel_apply_singleton,
      show (Prod.snd ⁻¹' ({η'} : Set (LoadSpace Q n κ)) :
          Set (LoadSpace Q n κ × LoadSpace Q n κ)) =
          ⋃ ξ' ∈ (Finset.univ : Finset (LoadSpace Q n κ)), {(ξ', η')} by
        ext q; simp [Prod.ext_iff, eq_comm],
      measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr fun e ↦
        h (congrArg Prod.fst e)) (fun _ _ ↦ measurableSet_singleton _)]
    simp_rw [loadCouplingKernel_apply_singleton]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ξ' _ ↦ loadCouplingMatrix_nonneg Q n κ ρ δ p (ξ', η')),
      loadCouplingMatrix_snd_marginal]

private lemma sum_abs_sub_le_two_of_loadMatrix_ne_zero {Q n κ : ℕ} {ξ ξ' : LoadSpace Q n κ}
    (hne : loadMatrix Q n κ ξ ξ' ≠ 0) : ∑ u : Fin Q, |(ξ'.1 u : ℝ) - (ξ.1 u : ℝ)| ≤ 2 := by
  by_cases hdiag : ξ = ξ'
  · subst hdiag; simp
  · have hex : ∃ v w : Fin Q, IsLoadStep ξ.1 ξ'.1 v w := by
      by_contra! hnot; exact hne (loadMatrix_apply_of_not_isLoadStep hdiag hnot)
    obtain ⟨v, w, hstep⟩ := hex
    have hterm : ∀ u : Fin Q, |(ξ'.1 u : ℝ) - (ξ.1 u : ℝ)| =
        (if u = v then (1 : ℝ) else 0) + (if u = w then (1 : ℝ) else 0) := fun u ↦ by
      by_cases huv : u = v
      · subst huv
        have : (ξ'.1 u : ℝ) + 1 = (ξ.1 u : ℝ) := by exact_mod_cast hstep.2.1
        rw [show (ξ'.1 u : ℝ) - (ξ.1 u : ℝ) = -1 by linarith]; simp [hstep.1]
      · by_cases huw : u = w
        · subst huw
          have : (ξ'.1 u : ℝ) = (ξ.1 u : ℝ) + 1 := by exact_mod_cast hstep.2.2.1
          rw [show (ξ'.1 u : ℝ) - (ξ.1 u : ℝ) = 1 by linarith]; simp [huv]
        · rw [hstep.2.2.2 u huv huw]; simp [huv, huw]
    simp [hterm, Finset.sum_add_distrib]; norm_num

/-- Every transition with positive probability under `loadCouplingMatrix` changes the load
discrepancy $D(\xi, \tilde\xi)$ by at most $2$. -/
theorem loadCouplingMatrix_step_discrepancy_le_two {Q n κ : ℕ} {ρ δ : ℝ}
    {p q : LoadSpace Q n κ × LoadSpace Q n κ} (hpq : loadCouplingMatrix Q n κ ρ δ p q ≠ 0) :
    |loadDiscrepancy q.1 q.2 - loadDiscrepancy p.1 p.2| ≤ 2 := by
  have hpos : 0 < loadCouplingMatrix Q n κ ρ δ p q :=
    lt_of_le_of_ne (loadCouplingMatrix_nonneg Q n κ ρ δ p q) (Ne.symm hpq)
  have h1 := sum_abs_sub_le_two_of_loadMatrix_ne_zero (ξ := p.1) (ξ' := q.1) <| by
    have : loadCouplingMatrix Q n κ ρ δ p q ≤ loadMatrix Q n κ p.1 q.1 := by
      rw [← loadCouplingMatrix_fst_marginal Q n κ ρ δ p.1 p.2 q.1]
      exact Finset.single_le_sum
        (fun η' _ ↦ loadCouplingMatrix_nonneg Q n κ ρ δ (p.1, p.2) (q.1, η')) (Finset.mem_univ q.2)
    linarith
  have h2 := sum_abs_sub_le_two_of_loadMatrix_ne_zero (ξ := p.2) (ξ' := q.2) <| by
    have : loadCouplingMatrix Q n κ ρ δ p q ≤ loadMatrix Q n κ p.2 q.2 := by
      rw [← loadCouplingMatrix_snd_marginal Q n κ ρ δ p.1 p.2 q.2]
      exact Finset.single_le_sum
        (fun ξ' _ ↦ loadCouplingMatrix_nonneg Q n κ ρ δ (p.1, p.2) (ξ', q.2)) (Finset.mem_univ q.1)
    linarith
  rw [loadDiscrepancy_def, loadDiscrepancy_def, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Finset.sum_sub_distrib]
  have htri : |∑ u : Fin Q, (|(q.1.1 u : ℝ) - (q.2.1 u : ℝ)| -
        |(p.1.1 u : ℝ) - (p.2.1 u : ℝ)|)| ≤
      ∑ u : Fin Q, (|(q.1.1 u : ℝ) - (p.1.1 u : ℝ)| + |(q.2.1 u : ℝ) - (p.2.1 u : ℝ)|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦
      calc |(|(q.1.1 u : ℝ) - (q.2.1 u : ℝ)| - |(p.1.1 u : ℝ) - (p.2.1 u : ℝ)|)|
          ≤ |((q.1.1 u : ℝ) - (q.2.1 u : ℝ)) - ((p.1.1 u : ℝ) - (p.2.1 u : ℝ))| :=
            abs_abs_sub_abs_le _ _
        _ = |((q.1.1 u : ℝ) - (p.1.1 u : ℝ)) - ((q.2.1 u : ℝ) - (p.2.1 u : ℝ))| := by ring_nf
        _ ≤ |(q.1.1 u : ℝ) - (p.1.1 u : ℝ)| + |(q.2.1 u : ℝ) - (p.2.1 u : ℝ)| := abs_sub _ _)
  rw [Finset.sum_add_distrib] at htri; linarith

/-! ### Ceiling Bounds and Discrepancy Analysis for Cases (i)–(iii) -/

/-- Unconditional Figure 1 block-size inequalities for load profiles in $\Xi(2\delta)$ when
$0 < \delta < \min\{\rho, 1 - \rho\} / (4Q)$ and $n = \lfloor \rho \kappa Q \rfloor$. -/
theorem loadGoodSet_ceil_bounds {Q n κ : ℕ} {ρ δ : ℝ} (hQ : 0 < Q) (hκ : 0 < κ)
    (hδ0 : 0 < δ) (hδ : δ < min ρ (1 - ρ) / (4 * (Q : ℝ)))
    (hn : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊) {ξ η : LoadSpace Q n κ}
    (hξ : ξ ∈ loadGoodSet Q n κ ρ (2 * δ)) (hη : η ∈ loadGoodSet Q n κ ρ (2 * δ)) :
    0 < n ∧ n < κ * Q ∧
      ∀ v : Fin Q,
        ⌈(n : ℝ) / (2 * (Q : ℝ))⌉₊ ≤ min (ξ.1 v) (η.1 v) ∧
        ⌈(((κ * Q - n : ℕ) : ℝ)) / (2 * (Q : ℝ))⌉₊ ≤ κ - max (ξ.1 v) (η.1 v) := by
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hκr : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hNr : (0 : ℝ) < ((κ * Q : ℕ) : ℝ) := by positivity
  have h2δ : 2 * δ < min ρ (1 - ρ) / (2 * (Q : ℝ)) := by
    linarith [show 2 * (min ρ (1 - ρ) / (4 * (Q : ℝ))) = min ρ (1 - ρ) / (2 * (Q : ℝ)) by ring]
  have hmin_pos : 0 < min ρ (1 - ρ) :=
    (div_pos_iff_of_pos_right (by positivity)).mp (lt_trans hδ0 hδ)
  have hρ0 : 0 < ρ := lt_of_lt_of_le hmin_pos (min_le_left _ _)
  have hρ1 : ρ < 1 := by linarith [lt_of_lt_of_le hmin_pos (min_le_right _ _)]
  have h2δ_ρ : 2 * δ < ρ / (2 * (Q : ℝ)) :=
    lt_of_lt_of_le h2δ (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
  have h2δ_1ρ : 2 * δ < (1 - ρ) / (2 * (Q : ℝ)) :=
    lt_of_lt_of_le h2δ (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
  have hcoord : ∀ ζ ∈ loadGoodSet Q n κ ρ (2 * δ), ∀ v : Fin Q,
      |(ζ.1 v : ℝ) / ((κ * Q : ℕ) : ℝ) - ρ / (Q : ℝ)| ≤ 2 * δ := fun ζ hζ v ↦ by
    have hle := PiLp.norm_apply_le (loadDelta Q n κ ρ ζ) v
    rw [Real.norm_eq_abs, loadDelta_apply] at hle; exact hle.trans (mem_loadGoodSet_iff.mp hζ)
  have hlow : ∀ ζ ∈ loadGoodSet Q n κ ρ (2 * δ), ∀ v : Fin Q,
      ρ * ((κ * Q : ℕ) : ℝ) / (2 * (Q : ℝ)) < (ζ.1 v : ℝ) := fun ζ hζ v ↦ by
    have hc := (abs_le.mp (hcoord ζ hζ v)).1
    have hmul := (lt_div_iff₀ hNr).mp (show ρ / (2 * (Q : ℝ)) <
      (ζ.1 v : ℝ) / ((κ * Q : ℕ) : ℝ) by
        linarith [show ρ / (Q : ℝ) - ρ / (2 * (Q : ℝ)) = ρ / (2 * (Q : ℝ)) by ring])
    linarith [show ρ / (2 * (Q : ℝ)) * ((κ * Q : ℕ) : ℝ) =
      ρ * ((κ * Q : ℕ) : ℝ) / (2 * (Q : ℝ)) by ring]
  have hhigh : ∀ ζ ∈ loadGoodSet Q n κ ρ (2 * δ), ∀ v : Fin Q,
      (1 - ρ) * ((κ * Q : ℕ) : ℝ) / (2 * (Q : ℝ)) < ((κ - ζ.1 v : ℕ) : ℝ) := fun ζ hζ v ↦ by
    have hc := (abs_le.mp (hcoord ζ hζ v)).2
    have hmul := (div_lt_iff₀ hNr).mp (show (ζ.1 v : ℝ) / ((κ * Q : ℕ) : ℝ) <
      ρ / (Q : ℝ) + (1 - ρ) / (2 * (Q : ℝ)) by linarith)
    have hκQ : (κ : ℝ) = ((κ * Q : ℕ) : ℝ) / (Q : ℝ) := by push_cast; field_simp [hQr.ne']
    rw [Nat.cast_sub (ζ.2.1 v)]
    linarith [show (ρ / (Q : ℝ) + (1 - ρ) / (2 * (Q : ℝ))) * ((κ * Q : ℕ) : ℝ) =
      (κ : ℝ) - (1 - ρ) * ((κ * Q : ℕ) : ℝ) / (2 * (Q : ℝ)) by rw [hκQ]; ring]
  have hv₀ : Fin Q := ⟨0, hQ⟩
  have hn_pos : 0 < n := by
    have h2 : 0 < ξ.1 hv₀ := Nat.cast_pos.mp (lt_trans (by positivity) (hlow ξ hξ hv₀))
    have hle := Finset.single_le_sum (f := fun v ↦ ξ.1 v) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ hv₀); rw [ξ.2.2] at hle; omega
  have hn_lt : n < κ * Q := by
    have h2 : 0 < κ - ξ.1 hv₀ := Nat.cast_pos.mp (lt_trans (by positivity) (hhigh ξ hξ hv₀))
    have hle := Finset.single_le_sum (f := fun v ↦ κ - ξ.1 v) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ hv₀); rw [sum_sub_cap_eq ξ] at hle; omega
  refine ⟨hn_pos, hn_lt, fun v ↦ ⟨?_, ?_⟩⟩
  · have hceil : ∀ ζ ∈ loadGoodSet Q n κ ρ (2 * δ), ⌈(n : ℝ) / (2 * (Q : ℝ))⌉₊ ≤ ζ.1 v :=
      fun ζ hζ ↦ Nat.ceil_le.mpr <| le_of_lt (lt_of_le_of_lt (div_le_div_of_nonneg_right
        (hn ▸ Nat.floor_le (by positivity)) (by positivity)) (hlow ζ hζ v))
    exact le_min (hceil ξ hξ) (hceil η hη)
  · have hceil : ∀ ζ ∈ loadGoodSet Q n κ ρ (2 * δ),
        ⌈(((κ * Q - n : ℕ) : ℝ)) / (2 * (Q : ℝ))⌉₊ ≤ κ - ζ.1 v := fun ζ hζ ↦ Nat.ceil_le.mpr <| by
      have hmul := (div_lt_iff₀ (show (0 : ℝ) < 2 * (Q : ℝ) by positivity)).mp (hhigh ζ hζ v)
      have hlt_fl : ρ * ((κ * Q : ℕ) : ℝ) < (n : ℝ) + 1 := hn ▸ Nat.lt_floor_add_one _
      have hnat_gt : (((κ * Q - n : ℕ) : ℝ)) - 1 < ((2 * Q * (κ - ζ.1 v) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn_lt.le]; push_cast at hmul hlt_fl ⊢; linarith
      have hnat_le : κ * Q - n ≤ 2 * Q * (κ - ζ.1 v) := by
        by_contra! hlt
        have : ((2 * Q * (κ - ζ.1 v) : ℕ) : ℝ) + 1 ≤ (((κ * Q - n : ℕ) : ℝ)) := by
          exact_mod_cast (show 2 * Q * (κ - ζ.1 v) + 1 ≤ κ * Q - n from hlt)
        linarith
      rw [div_le_iff₀ (show (0 : ℝ) < 2 * (Q : ℝ) by positivity)]
      have hcast : (((κ * Q - n : ℕ) : ℝ)) ≤ ((2 * Q * (κ - ζ.1 v) : ℕ) : ℝ) := by
        exact_mod_cast hnat_le
      push_cast at hcast; linarith
    rw [show κ - max (ξ.1 v) (η.1 v) = min (κ - ξ.1 v) (κ - η.1 v) by omega]
    exact le_min (hceil ξ hξ) (hceil η hη)

private lemma loadDiscrepancy_sub_of_two_site {Q n κ : ℕ} (ξ η ξ' η' : LoadSpace Q n κ)
    {a b : Fin Q} (hab : a ≠ b)
    (hdiff : ∀ u : Fin Q, ((ξ'.1 u : ℝ) - (η'.1 u : ℝ)) = ((ξ.1 u : ℝ) - (η.1 u : ℝ)) +
        (if u = a then (1 : ℝ) else 0) - (if u = b then (1 : ℝ) else 0)) :
    (ξ.1 a < η.1 a → η.1 b < ξ.1 b → loadDiscrepancy ξ' η' - loadDiscrepancy ξ η = -1) ∧
    (η.1 a < ξ.1 a → ξ.1 b < η.1 b → loadDiscrepancy ξ' η' - loadDiscrepancy ξ η = 1) := by
  have hsum : ∀ (c₁ c₂ : ℝ),
      (|((ξ.1 a : ℝ) - (η.1 a : ℝ)) + 1| - |(ξ.1 a : ℝ) - (η.1 a : ℝ)| = c₁) →
      (|((ξ.1 b : ℝ) - (η.1 b : ℝ)) - 1| - |(ξ.1 b : ℝ) - (η.1 b : ℝ)| = c₂) →
      loadDiscrepancy ξ' η' - loadDiscrepancy ξ η = (1 / 2 : ℝ) * (c₁ + c₂) := by
    intro c₁ c₂ hca hcb
    rw [loadDiscrepancy_def, loadDiscrepancy_def, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    have hpt : ∀ u : Fin Q, |(ξ'.1 u : ℝ) - (η'.1 u : ℝ)| - |(ξ.1 u : ℝ) - (η.1 u : ℝ)| =
        (if u = a then c₁ else 0) + (if u = b then c₂ else 0) := fun u ↦ by
      rw [hdiff u]
      by_cases hua : u = a
      · subst hua; simp [hab, hca]
      · by_cases hub : u = b
        · subst hub; simp [hua, hcb]
        · simp [hua, hub]
    simp [hpt, Finset.sum_add_distrib]
  refine ⟨fun ha hb ↦ ?_, fun ha hb ↦ ?_⟩
  · have : (ξ.1 a : ℝ) + 1 ≤ (η.1 a : ℝ) := by exact_mod_cast ha
    have : (η.1 b : ℝ) + 1 ≤ (ξ.1 b : ℝ) := by exact_mod_cast hb
    rw [hsum (-1) (-1) (by rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; ring)
      (by rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]; ring)]; ring
  · have : (η.1 a : ℝ) + 1 ≤ (ξ.1 a : ℝ) := by exact_mod_cast ha
    have : (ξ.1 b : ℝ) + 1 ≤ (η.1 b : ℝ) := by exact_mod_cast hb
    rw [hsum 1 1 (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring)
      (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring)]; ring

private lemma loadDiscrepancy_case_iii_le {Q n κ : ℕ} {ξ η : LoadSpace Q n κ} {v w : Fin Q}
    (hvξ : 0 < ξ.1 v) (hwξ : ξ.1 w < κ) (hwη : 0 < η.1 w) (hvη : η.1 v < κ)
    (hv_gt : η.1 v < ξ.1 v) (hw_lt : ξ.1 w < η.1 w) :
    loadDiscrepancy (applyLoadMove ξ v w) (applyLoadMove η w v) - loadDiscrepancy ξ η ≤ 0 := by
  have hvw : v ≠ w := fun h ↦ by rw [h] at hv_gt; omega
  rw [loadDiscrepancy_def, loadDiscrepancy_def, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun u _ ↦ ?_)
  rw [applyLoadMove_val_real hvξ hwξ u, applyLoadMove_val_real hwη hvη u]
  by_cases huv : u = v
  · subst huv; have : (η.1 u : ℝ) + 1 ≤ (ξ.1 u : ℝ) := by exact_mod_cast hv_gt
    rw [show (ξ.1 u : ℝ) + (if u = w then (1 : ℝ) else 0) - (if u = u then 1 else 0) -
        ((η.1 u : ℝ) + (if u = u then 1 else 0) - (if u = w then 1 else 0)) =
        ((ξ.1 u : ℝ) - (η.1 u : ℝ)) - 2 by simp [hvw]; ring,
      abs_of_pos (by linarith : (0 : ℝ) < (ξ.1 u : ℝ) - (η.1 u : ℝ)), sub_nonpos, abs_le]
    exact ⟨by linarith, by linarith⟩
  · by_cases huw : u = w
    · subst huw; have : (ξ.1 u : ℝ) + 1 ≤ (η.1 u : ℝ) := by exact_mod_cast hw_lt
      rw [show (ξ.1 u : ℝ) + (if u = u then (1 : ℝ) else 0) - (if u = v then 1 else 0) -
          ((η.1 u : ℝ) + (if u = v then 1 else 0) - (if u = u then 1 else 0)) =
          ((ξ.1 u : ℝ) - (η.1 u : ℝ)) + 2 by simp [huv]; ring,
        abs_of_neg (by linarith : (ξ.1 u : ℝ) - (η.1 u : ℝ) < 0), sub_nonpos, abs_le]
      exact ⟨by linarith, by linarith⟩
    · simp [huv, huw]

private lemma fig1Step_discrepancy_swap {Q n κ : ℕ} {ξ η : LoadSpace Q n κ} (hne : ξ ≠ η)
    (hbounds : ∀ v : Fin Q,
      occCoreSize Q n ≤ min (ξ.1 v) (η.1 v) ∧ vacCoreSize Q n κ ≤ κ - max (ξ.1 v) (η.1 v))
    {a b : Fin Q × Fin κ}
    (hsw : inSwapRegion (n := n) (κ := κ) (pivotDeficit ξ η hne) (pivotSurplus ξ η hne) a b) :
    let q := fig1Step ξ η hne a b
    loadDiscrepancy q.1 q.2 - loadDiscrepancy ξ η =
      if b.1 = pivotSurplus ξ η hne then (1 : ℝ) else -1 := by
  classical
  set v₀ := pivotDeficit ξ η hne; set v₁ := pivotSurplus ξ η hne
  have hv01 : v₀ ≠ v₁ := pivotDeficit_ne_pivotSurplus hne
  have ha_both := occCore_mem_both hbounds a.1 a.2 hsw.2.1
  have hb_both := vacCore_mem_both hbounds b.1 b.2 hsw.2.2.2
  have hb'_both := vacCore_mem_both hbounds (swapPair v₀ v₁ b.1) b.2 hsw.2.2.2
  have hmap : fig1Map ξ η hne a b = (a, (swapPair v₀ v₁ b.1, b.2)) := by
    unfold fig1Map fig1Transform; simp only [ha_both.2, hb_both.2, ↓reduceDIte]
    rw [ite_eq_left hsw]
  change loadDiscrepancy (applyLoadMove ξ a.1 b.1)
      (applyLoadMove η (fig1Map ξ η hne a b).1.1 (fig1Map ξ η hne a b).2.1) -
      loadDiscrepancy ξ η = _
  rw [hmap]; dsimp only
  have hvξ := pos_of_mem_occSet ha_both.1; have hwξ := lt_cap_of_mem_vacSet hb_both.1
  have hvη := pos_of_mem_occSet ha_both.2; have hwη := lt_cap_of_mem_vacSet hb'_both.2
  rcases hsw.2.2.1 with hb0 | hb1
  · have hswb : swapPair v₀ v₁ b.1 = v₁ := by simp [swapPair, hb0]
    rw [hswb, hb0, ite_eq_right hv01]
    refine (loadDiscrepancy_sub_of_two_site ξ η (applyLoadMove ξ a.1 v₀) (applyLoadMove η a.1 v₁)
      hv01 fun u ↦ ?_).1 (pivotDeficit_lt hne) (pivotSurplus_gt hne)
    rw [applyLoadMove_val_real hvξ (hb0 ▸ hwξ) u,
      applyLoadMove_val_real hvη (hswb ▸ hwη) u]; ring
  · have hswb : swapPair v₀ v₁ b.1 = v₀ := by simp [swapPair, hb1, hv01.symm]
    rw [hswb, hb1, ite_eq_left rfl]
    refine (loadDiscrepancy_sub_of_two_site ξ η (applyLoadMove ξ a.1 v₁) (applyLoadMove η a.1 v₀)
      hv01.symm fun u ↦ ?_).2 (pivotSurplus_gt hne) (pivotDeficit_lt hne)
    rw [applyLoadMove_val_real hvξ (hb1 ▸ hwξ) u,
      applyLoadMove_val_real hvη (hswb ▸ hwη) u]; ring

private lemma fig1Step_discrepancy_nonpos_of_not_swap {Q n κ : ℕ} {ξ η : LoadSpace Q n κ}
    (hne : ξ ≠ η) {a b : Fin Q × Fin κ} (ha : a ∈ occSet ξ) (hb : b ∈ vacSet ξ)
    (hnsw : ¬ inSwapRegion (n := n) (κ := κ) (pivotDeficit ξ η hne) (pivotSurplus ξ η hne) a b) :
    let q := fig1Step ξ η hne a b
    loadDiscrepancy q.1 q.2 - loadDiscrepancy ξ η ≤ 0 := by
  classical
  have hvξ := pos_of_mem_occSet ha; have hwξ := lt_cap_of_mem_vacSet hb
  change loadDiscrepancy (applyLoadMove ξ a.1 b.1)
    (applyLoadMove η (fig1Map ξ η hne a b).1.1 (fig1Map ξ η hne a b).2.1) -
    loadDiscrepancy ξ η ≤ 0
  by_cases haη : a ∈ occSet η <;> by_cases hbη : b ∈ vacSet η
  · rw [show fig1Map ξ η hne a b = (a, b) by simp [fig1Map, fig1Transform, haη, hbη, hnsw],
      loadDiscrepancy_def, loadDiscrepancy_def, ← mul_sub, ← Finset.sum_sub_distrib]
    refine le_of_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ ↦ ?_))
    rw [applyLoadMove_val_real hvξ hwξ u,
      applyLoadMove_val_real (pos_of_mem_occSet haη) (lt_cap_of_mem_vacSet hbη) u,
      show ((ξ.1 u : ℝ) + (if u = b.1 then (1 : ℝ) else 0) - (if u = a.1 then 1 else 0)) -
        ((η.1 u : ℝ) + (if u = b.1 then 1 else 0) - (if u = a.1 then 1 else 0)) =
        (ξ.1 u : ℝ) - (η.1 u : ℝ) by ring, sub_self]
  · have hbs : b ∈ surplusVac ξ η := Finset.mem_inter.mpr ⟨hb, notMem_vacSet_iff.mp hbη⟩
    set b' := ((surplusEquiv ξ η).symm ⟨b, hbs⟩)
    rw [show fig1Map ξ η hne a b = (a, b'.1) by simp [fig1Map, fig1Transform, haη, hbη, hbs, b']]
    have hw_lt : ξ.1 b.1 < η.1 b.1 := by
      have := mem_vacSet.mp hb; have := mem_occSet.mp (notMem_vacSet_iff.mp hbη); omega
    have hw'_gt : η.1 b'.1.1 < ξ.1 b'.1.1 := by
      have := mem_occSet.mp (Finset.mem_inter.mp b'.2).1
      have := mem_vacSet.mp (Finset.mem_inter.mp b'.2).2; omega
    have hdec := (loadDiscrepancy_sub_of_two_site ξ η (applyLoadMove ξ a.1 b.1)
      (applyLoadMove η a.1 b'.1.1) (fun h ↦ by rw [h] at hw_lt; omega) fun u ↦ by
        rw [applyLoadMove_val_real hvξ hwξ u, applyLoadMove_val_real (pos_of_mem_occSet haη)
          (lt_cap_of_mem_vacSet (Finset.mem_inter.mp b'.2).2) u]; ring).1 hw_lt hw'_gt
    dsimp only; linarith
  · have has : a ∈ surplusOcc ξ η := Finset.mem_inter.mpr ⟨ha, notMem_occSet_iff.mp haη⟩
    set a' := (surplusEquiv ξ η ⟨a, has⟩)
    rw [show fig1Map ξ η hne a b = (a'.1, b) by simp [fig1Map, fig1Transform, haη, hbη, has, a']]
    have hv_gt : η.1 a.1 < ξ.1 a.1 := by
      have := mem_occSet.mp ha; have := mem_vacSet.mp (notMem_occSet_iff.mp haη); omega
    have hv'_lt : ξ.1 a'.1.1 < η.1 a'.1.1 := by
      have := mem_vacSet.mp (Finset.mem_inter.mp a'.2).1
      have := mem_occSet.mp (Finset.mem_inter.mp a'.2).2; omega
    have hdec := (loadDiscrepancy_sub_of_two_site ξ η (applyLoadMove ξ a.1 b.1)
      (applyLoadMove η a'.1.1 b.1) (fun h ↦ by rw [h] at hv'_lt; omega) fun u ↦ by
        rw [applyLoadMove_val_real hvξ hwξ u, applyLoadMove_val_real
          (pos_of_mem_occSet (Finset.mem_inter.mp a'.2).2) (lt_cap_of_mem_vacSet hbη) u]; ring).1
      hv'_lt hv_gt
    dsimp only; linarith
  · rw [show fig1Map ξ η hne a b = (b, a) by simp [fig1Map, fig1Transform, haη, hbη]]
    have ha_vacη := notMem_occSet_iff.mp haη; have hb_occη := notMem_vacSet_iff.mp hbη
    exact loadDiscrepancy_case_iii_le hvξ hwξ (pos_of_mem_occSet hb_occη)
      (lt_cap_of_mem_vacSet ha_vacη)
      (by have := mem_occSet.mp ha; have := mem_vacSet.mp ha_vacη; omega)
      (by have := mem_vacSet.mp hb; have := mem_occSet.mp hb_occη; omega)

private lemma sum_loadCouplingMatrix_active {Q n κ : ℕ} {ρ δ : ℝ} {ξ η : LoadSpace Q n κ}
    (hact : LoadCouplingActive Q n κ ρ δ ξ η) (f : LoadSpace Q n κ × LoadSpace Q n κ → ℝ) :
    ∑ q : LoadSpace Q n κ × LoadSpace Q n κ, loadCouplingMatrix Q n κ ρ δ (ξ, η) q * f q =
      (1 / (1 + (κ * Q : ℝ) - (n : ℝ))) * f (ξ, η) +
      (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) *
        ∑ s ∈ occSet ξ ×ˢ vacSet ξ, f (fig1Step ξ η hact.1 s.1 s.2) := by
  classical
  simp_rw [loadCouplingMatrix_active_apply hact, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (ξ, η) (fun _ _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (fig1Step ξ η hact.1 s.1 s.2) (fun _ _ h ↦ by simp [h.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma card_swapCore_occ {Q n κ : ℕ} {v₀ v₁ : Fin Q} (hv01 : v₀ ≠ v₁)
    (ha₀ : occCoreSize Q n ≤ κ) :
    (Finset.univ.filter fun a : Fin Q × Fin κ ↦
      (a.1 = v₀ ∨ a.1 = v₁) ∧ a.2.1 < occCoreSize Q n).card = 2 * occCoreSize Q n := by
  have hsplit : (Finset.univ.filter fun a : Fin Q × Fin κ ↦
      (a.1 = v₀ ∨ a.1 = v₁) ∧ a.2.1 < occCoreSize Q n) =
      (Finset.univ.filter fun a : Fin Q × Fin κ ↦ a.1 = v₀ ∧ a.2.1 < occCoreSize Q n) ∪
      (Finset.univ.filter fun a : Fin Q × Fin κ ↦ a.1 = v₁ ∧ a.2.1 < occCoreSize Q n) := by
    ext a; simp [or_and_right]
  have hdisj : Disjoint
      (Finset.univ.filter fun a : Fin Q × Fin κ ↦ a.1 = v₀ ∧ a.2.1 < occCoreSize Q n)
      (Finset.univ.filter fun a : Fin Q × Fin κ ↦ a.1 = v₁ ∧ a.2.1 < occCoreSize Q n) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hv01 ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    card_prod_filter_fst_eq v₀ (fun j : Fin κ ↦ j.1 < occCoreSize Q n),
    card_prod_filter_fst_eq v₁ (fun j : Fin κ ↦ j.1 < occCoreSize Q n),
    card_filter_fin_lt ha₀]; ring

private lemma card_swapCore_vac {Q n κ : ℕ} (v : Fin Q) (hb₀ : vacCoreSize Q n κ ≤ κ) :
    (Finset.univ.filter fun b : Fin Q × Fin κ ↦
      b.1 = v ∧ κ - vacCoreSize Q n κ ≤ b.2.1).card = vacCoreSize Q n κ := by
  rw [card_prod_filter_fst_eq v (fun j : Fin κ ↦ κ - vacCoreSize Q n κ ≤ j.1),
    card_filter_fin_le (Nat.sub_le κ (vacCoreSize Q n κ))]; omega

private lemma var_ge_two_mul_of_pm_one {S : Type*} [Fintype S] {P Δ : S → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hP_nn : ∀ q, 0 ≤ P q) (hP_sum : ∑ q, P q = 1)
    (hp1 : c ≤ ∑ q, if Δ q = 1 then P q else 0) (hp2 : c ≤ ∑ q, if Δ q = -1 then P q else 0) :
    2 * c ≤ (∑ q, P q * (Δ q) ^ 2) - (∑ q, P q * Δ q) ^ 2 := by
  classical
  let μ : ℝ := ∑ q, P q * Δ q
  have hvar_eq : (∑ q, P q * (Δ q) ^ 2) - μ ^ 2 = ∑ q, P q * (Δ q - μ) ^ 2 := by
    have hpt : ∀ q, P q * (Δ q - μ) ^ 2 =
        P q * (Δ q) ^ 2 - (2 * μ) * (P q * Δ q) + μ ^ 2 * P q := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP_sum]
    dsimp only [μ]; ring
  rw [show (∑ q, P q * (Δ q) ^ 2) - (∑ q, P q * Δ q) ^ 2 = ∑ q, P q * (Δ q - μ) ^ 2 from hvar_eq]
  let E₁ := Finset.univ.filter fun q : S ↦ Δ q = 1
  let E₂ := Finset.univ.filter fun q : S ↦ Δ q = -1
  have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
  have hle : ∑ q ∈ E₁ ∪ E₂, P q * (Δ q - μ) ^ 2 ≤ ∑ q, P q * (Δ q - μ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun q _ _ ↦ mul_nonneg (hP_nn q) (sq_nonneg _)
  have hE₁ : ∑ q ∈ E₁, P q * (Δ q - μ) ^ 2 = (∑ q ∈ E₁, P q) * (1 - μ) ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
  have hE₂ : ∑ q ∈ E₂, P q * (Δ q - μ) ^ 2 = (∑ q ∈ E₂, P q) * (-1 - μ) ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
  rw [Finset.sum_union hdisj, hE₁, hE₂] at hle
  have hp1' : c ≤ ∑ q ∈ E₁, P q := by simpa [E₁, Finset.sum_filter] using hp1
  have hp2' : c ≤ ∑ q ∈ E₂, P q := by simpa [E₂, Finset.sum_filter] using hp2
  have hquad : 2 ≤ (1 - μ) ^ 2 + (-1 - μ) ^ 2 := by nlinarith [sq_nonneg μ]
  calc 2 * c = c * 2 := by ring
    _ ≤ c * ((1 - μ) ^ 2 + (-1 - μ) ^ 2) := mul_le_mul_of_nonneg_left hquad hc
    _ = c * (1 - μ) ^ 2 + c * (-1 - μ) ^ 2 := by ring
    _ ≤ (∑ q ∈ E₁, P q) * (1 - μ) ^ 2 + (∑ q ∈ E₂, P q) * (-1 - μ) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hp1' (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hp2' (sq_nonneg _))
    _ ≤ _ := hle

/-- One-step jump probabilities, nonpositive expected drift, and conditional variance lower bound
for `loadCouplingMatrix` (Lemma `Lem:coupling`). For distinct load profiles $\xi, \tilde\xi \in
\Xi(2\delta)$ with $0 < \delta < \min\{\rho, 1 - \rho\} / (4Q)$ and $n = \lfloor \rho \kappa Q
\rfloor$, the discrepancy increment $\Delta D = D(\xi', \tilde\xi') - D(\xi, \tilde\xi)$ satisfies
$\mathbb{P}(\Delta D = 1) \ge \frac{1}{4 Q^2}$, $\mathbb{P}(\Delta D = -1) \ge \frac{1}{4 Q^2}$,
$\mathbb{E}[\Delta D] \le 0$, and $\mathrm{Var}(\Delta D) \ge \frac{1}{2 Q^2}$. -/
theorem loadCoupling_jump_ge_and_drift_nonpos {Q n κ : ℕ} {ρ δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < min ρ (1 - ρ) / (4 * (Q : ℝ)))
    (hn : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊) {ξ η : LoadSpace Q n κ}
    (hξ : ξ ∈ loadGoodSet Q n κ ρ (2 * δ)) (hη : η ∈ loadGoodSet Q n κ ρ (2 * δ))
    (hD : 0 < loadDiscrepancy ξ η) :
    (1 / (4 * (Q : ℝ) ^ 2) ≤ ∑ q : LoadSpace Q n κ × LoadSpace Q n κ,
        if loadDiscrepancy q.1 q.2 - loadDiscrepancy ξ η = 1 then
          loadCouplingMatrix Q n κ ρ δ (ξ, η) q else 0) ∧
    (1 / (4 * (Q : ℝ) ^ 2) ≤ ∑ q : LoadSpace Q n κ × LoadSpace Q n κ,
        if loadDiscrepancy q.1 q.2 - loadDiscrepancy ξ η = -1 then
          loadCouplingMatrix Q n κ ρ δ (ξ, η) q else 0) ∧
    (∑ q : LoadSpace Q n κ × LoadSpace Q n κ, loadCouplingMatrix Q n κ ρ δ (ξ, η) q *
          (loadDiscrepancy q.1 q.2 - loadDiscrepancy ξ η) ≤ 0) ∧
    (1 / (2 * (Q : ℝ) ^ 2) ≤
      (∑ q : LoadSpace Q n κ × LoadSpace Q n κ, loadCouplingMatrix Q n κ ρ δ (ξ, η) q *
          (loadDiscrepancy q.1 q.2 - loadDiscrepancy ξ η) ^ 2) -
      (∑ q : LoadSpace Q n κ × LoadSpace Q n κ, loadCouplingMatrix Q n κ ρ δ (ξ, η) q *
          (loadDiscrepancy q.1 q.2 - loadDiscrepancy ξ η)) ^ 2) := by
  classical
  have hne : ξ ≠ η := fun h ↦ by linarith [loadDiscrepancy_eq_zero_iff.mpr h]
  obtain ⟨v₀, _, hv₀_lt, _⟩ := exists_lt_and_gt_of_ne hne
  have hQ : 0 < Q := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 v₀
  have hκ : 0 < κ := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hv₀_lt (η.2.1 v₀))
  obtain ⟨hn_pos, hn_lt, hbounds⟩ := loadGoodSet_ceil_bounds hQ hκ hδ0 hδ hn hξ hη
  have hact : LoadCouplingActive Q n κ ρ δ ξ η := ⟨hne, hξ, hη, hn_pos, hn_lt, hbounds⟩
  set w₀ := pivotDeficit ξ η hact.1; set w₁ := pivotSurplus ξ η hact.1
  have hw01 : w₀ ≠ w₁ := pivotDeficit_ne_pivotSurplus hact.1
  have ha₀_le : occCoreSize Q n ≤ κ := (hbounds w₀).1.trans ((min_le_left _ _).trans (ξ.2.1 w₀))
  have hb₀_le : vacCoreSize Q n κ ≤ κ := (hbounds w₀).2.trans (Nat.sub_le κ _)
  let A := Finset.univ.filter fun a : Fin Q × Fin κ ↦
    (a.1 = w₀ ∨ a.1 = w₁) ∧ a.2.1 < occCoreSize Q n
  let B₀ := Finset.univ.filter fun b : Fin Q × Fin κ ↦ b.1 = w₀ ∧ κ - vacCoreSize Q n κ ≤ b.2.1
  let B₁ := Finset.univ.filter fun b : Fin Q × Fin κ ↦ b.1 = w₁ ∧ κ - vacCoreSize Q n κ ≤ b.2.1
  have hsub_A : A ⊆ occSet ξ := fun a ha ↦
    (occCore_mem_both hbounds a.1 a.2 (Finset.mem_filter.mp ha).2.2).1
  have hplus_sub : A ×ˢ B₁ ⊆ occSet ξ ×ˢ vacSet ξ := Finset.product_subset_product hsub_A
    fun b hb ↦ (vacCore_mem_both hbounds b.1 b.2 (Finset.mem_filter.mp hb).2.2).1
  have hminus_sub : A ×ˢ B₀ ⊆ occSet ξ ×ˢ vacSet ξ := Finset.product_subset_product hsub_A
    fun b hb ↦ (vacCore_mem_both hbounds b.1 b.2 (Finset.mem_filter.mp hb).2.2).1
  have hcard_plus : (A ×ˢ B₁).card = 2 * occCoreSize Q n * vacCoreSize Q n κ := by
    rw [Finset.card_product, card_swapCore_occ hw01 ha₀_le, card_swapCore_vac w₁ hb₀_le]
  have hcard_minus : (A ×ˢ B₀).card = 2 * occCoreSize Q n * vacCoreSize Q n κ := by
    rw [Finset.card_product, card_swapCore_occ hw01 ha₀_le, card_swapCore_vac w₀ hb₀_le]
  have hval_plus : ∀ s ∈ A ×ˢ B₁, loadDiscrepancy (fig1Step ξ η hact.1 s.1 s.2).1
      (fig1Step ξ η hact.1 s.1 s.2).2 - loadDiscrepancy ξ η = 1 := fun _ hs ↦ by
    have ha := (Finset.mem_filter.mp (Finset.mem_product.mp hs).1).2
    have hb := (Finset.mem_filter.mp (Finset.mem_product.mp hs).2).2
    have hd := fig1Step_discrepancy_swap hact.1 hbounds ⟨ha.1, ha.2, Or.inr hb.1, hb.2⟩
    dsimp only at hd; rw [hd, hb.1, ite_eq_left rfl]
  have hval_minus : ∀ s ∈ A ×ˢ B₀, loadDiscrepancy (fig1Step ξ η hact.1 s.1 s.2).1
      (fig1Step ξ η hact.1 s.1 s.2).2 - loadDiscrepancy ξ η = -1 := fun _ hs ↦ by
    have ha := (Finset.mem_filter.mp (Finset.mem_product.mp hs).1).2
    have hb := (Finset.mem_filter.mp (Finset.mem_product.mp hs).2).2
    have hd := fig1Step_discrepancy_swap hact.1 hbounds ⟨ha.1, ha.2, Or.inl hb.1, hb.2⟩
    dsimp only at hd; rw [hd, hb.1, ite_eq_right hw01]
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hNmn : (1 : ℝ) ≤ ((κ * Q - n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ κ * Q - n by omega)
  have hNmn_eq : ((κ * Q - n : ℕ) : ℝ) = (κ * Q : ℝ) - (n : ℝ) := by
    rw [Nat.cast_sub hn_lt.le]; push_cast; rfl
  have hden_pos : (0 : ℝ) < 1 + (κ * Q : ℝ) - (n : ℝ) := by linarith
  have hcore_lb : 1 / (4 * (Q : ℝ) ^ 2) ≤ (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) *
      ((2 * occCoreSize Q n * vacCoreSize Q n κ : ℕ) : ℝ) := by
    have hprod_ge : ((n : ℝ) * ((κ * Q - n : ℕ) : ℝ)) / (2 * (Q : ℝ) ^ 2) ≤
        ((2 * occCoreSize Q n * vacCoreSize Q n κ : ℕ) : ℝ) := by
      push_cast
      have ha_ge : (n : ℝ) / (2 * (Q : ℝ)) ≤ (occCoreSize Q n : ℝ) := Nat.le_ceil _
      have hb_ge : ((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ)) ≤ (vacCoreSize Q n κ : ℝ) := Nat.le_ceil _
      have hmul := mul_le_mul ha_ge hb_ge (by positivity) (by positivity)
      calc ((n : ℝ) * ((κ * Q - n : ℕ) : ℝ)) / (2 * (Q : ℝ) ^ 2)
          = 2 * ((n : ℝ) / (2 * (Q : ℝ)) * (((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ)))) := by
            field_simp [hQr.ne']
        _ ≤ 2 * ((occCoreSize Q n : ℝ) * (vacCoreSize Q n κ : ℝ)) := by linarith
        _ = 2 * (occCoreSize Q n : ℝ) * (vacCoreSize Q n κ : ℝ) := by ring
    have hfrac : 1 / (4 * (Q : ℝ) ^ 2) ≤ (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) *
        (((n : ℝ) * ((κ * Q - n : ℕ) : ℝ)) / (2 * (Q : ℝ) ^ 2)) := by
      rw [show 1 / (4 * (Q : ℝ) ^ 2) = (1 / ((n : ℝ) * (2 * ((κ * Q - n : ℕ) : ℝ)))) *
          (((n : ℝ) * ((κ * Q - n : ℕ) : ℝ)) / (2 * (Q : ℝ) ^ 2)) by
        field_simp [hQr.ne', hnr.ne', (show ((κ * Q - n : ℕ) : ℝ) ≠ 0 by linarith)]; norm_num]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hnr.le)) (by positivity)
    exact hfrac.trans (mul_le_mul_of_nonneg_left hprod_ge (by positivity))
  have hjump : ∀ (r : ℝ) (_ : r ≠ 0) (E : Finset ((Fin Q × Fin κ) × Fin Q × Fin κ)),
      E ⊆ occSet ξ ×ˢ vacSet ξ → E.card = 2 * occCoreSize Q n * vacCoreSize Q n κ →
      (∀ s ∈ E, loadDiscrepancy (fig1Step ξ η hact.1 s.1 s.2).1
        (fig1Step ξ η hact.1 s.1 s.2).2 - loadDiscrepancy ξ η = r) →
      1 / (4 * (Q : ℝ) ^ 2) ≤ ∑ q : LoadSpace Q n κ × LoadSpace Q n κ,
        if loadDiscrepancy q.1 q.2 - loadDiscrepancy ξ η = r then
          loadCouplingMatrix Q n κ ρ δ (ξ, η) q else 0 := fun r hr0 E hEsub hEcard hEval ↦ by
    rw [show (∑ q : LoadSpace Q n κ × LoadSpace Q n κ,
        if loadDiscrepancy q.1 q.2 - loadDiscrepancy ξ η = r then
          loadCouplingMatrix Q n κ ρ δ (ξ, η) q else 0) =
        ∑ q : LoadSpace Q n κ × LoadSpace Q n κ, loadCouplingMatrix Q n κ ρ δ (ξ, η) q *
          (if loadDiscrepancy q.1 q.2 - loadDiscrepancy ξ η = r then (1 : ℝ) else 0) from
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp, sum_loadCouplingMatrix_active hact]
    simp only [sub_self, hr0.symm, ↓reduceIte, mul_zero, zero_add]
    refine hcore_lb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ((2 * occCoreSize Q n * vacCoreSize Q n κ : ℕ) : ℝ)
        = ∑ _s ∈ E, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hEcard]
      _ = ∑ s ∈ E, if loadDiscrepancy (fig1Step ξ η hact.1 s.1 s.2).1
              (fig1Step ξ η hact.1 s.1 s.2).2 - loadDiscrepancy ξ η = r then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun s hs ↦ by rw [hEval s hs, ite_eq_left rfl]
      _ ≤ ∑ s ∈ occSet ξ ×ˢ vacSet ξ, if loadDiscrepancy (fig1Step ξ η hact.1 s.1 s.2).1
              (fig1Step ξ η hact.1 s.1 s.2).2 - loadDiscrepancy ξ η = r then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hEsub fun _ _ _ ↦ by split_ifs <;> norm_num
  have hp_plus := hjump 1 one_ne_zero (A ×ˢ B₁) hplus_sub hcard_plus hval_plus
  have hp_minus := hjump (-1) (by norm_num) (A ×ˢ B₀) hminus_sub hcard_minus hval_minus
  have hdrift : ∑ q : LoadSpace Q n κ × LoadSpace Q n κ, loadCouplingMatrix Q n κ ρ δ (ξ, η) q *
        (loadDiscrepancy q.1 q.2 - loadDiscrepancy ξ η) ≤ 0 := by
    rw [sum_loadCouplingMatrix_active hact]; simp only [sub_self, mul_zero, zero_add]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rw [← Finset.sum_filter_add_sum_filter_not (occSet ξ ×ˢ vacSet ξ)
      (fun s ↦ inSwapRegion (n := n) (κ := κ) w₀ w₁ s.1 s.2)]
    have hsw_eq : (occSet ξ ×ˢ vacSet ξ).filter
        (fun s ↦ inSwapRegion (n := n) (κ := κ) w₀ w₁ s.1 s.2) = (A ×ˢ B₁) ∪ (A ×ˢ B₀) := by
      ext ⟨a, b⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_product,
        Finset.mem_product]
      dsimp only [A, B₀, B₁, inSwapRegion]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, ha1, ha2, hb1, hb2⟩ ↦ hb1.elim (fun h ↦ Or.inr ⟨⟨ha1, ha2⟩, h, hb2⟩)
          (fun h ↦ Or.inl ⟨⟨ha1, ha2⟩, h, hb2⟩), fun h ↦ ?_⟩
      rcases h with ⟨⟨ha1, ha2⟩, hb1, hb2⟩ | ⟨⟨ha1, ha2⟩, hb1, hb2⟩
      · exact ⟨⟨(occCore_mem_both hbounds _ _ ha2).1, (vacCore_mem_both hbounds _ _ hb2).1⟩,
          ha1, ha2, Or.inr hb1, hb2⟩
      · exact ⟨⟨(occCore_mem_both hbounds _ _ ha2).1, (vacCore_mem_both hbounds _ _ hb2).1⟩,
          ha1, ha2, Or.inl hb1, hb2⟩
    have hdisj : Disjoint (A ×ˢ B₁) (A ×ˢ B₀) := Finset.disjoint_left.mpr fun _ hs1 hs0 ↦
      hw01 ((Finset.mem_filter.mp (Finset.mem_product.mp hs0).2).2.1.symm.trans
        (Finset.mem_filter.mp (Finset.mem_product.mp hs1).2).2.1)
    have hsw_zero : ∑ s ∈ (occSet ξ ×ˢ vacSet ξ).filter
          (fun s ↦ inSwapRegion (n := n) (κ := κ) w₀ w₁ s.1 s.2),
          (loadDiscrepancy (fig1Step ξ η hact.1 s.1 s.2).1
            (fig1Step ξ η hact.1 s.1 s.2).2 - loadDiscrepancy ξ η) = 0 := by
      rw [hsw_eq, Finset.sum_union hdisj, Finset.sum_congr rfl hval_plus,
        Finset.sum_congr rfl hval_minus, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
        nsmul_eq_mul, hcard_plus, hcard_minus]; ring
    have hrest_nonpos : ∑ s ∈ (occSet ξ ×ˢ vacSet ξ).filter
          (fun s ↦ ¬ inSwapRegion (n := n) (κ := κ) w₀ w₁ s.1 s.2),
          (loadDiscrepancy (fig1Step ξ η hact.1 s.1 s.2).1
            (fig1Step ξ η hact.1 s.1 s.2).2 - loadDiscrepancy ξ η) ≤ 0 :=
      Finset.sum_nonpos fun _ hs ↦ fig1Step_discrepancy_nonpos_of_not_swap hact.1
        (Finset.mem_product.mp (Finset.mem_filter.mp hs).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp hs).1).2 (Finset.mem_filter.mp hs).2
    linarith
  have hvar := var_ge_two_mul_of_pm_one (c := 1 / (4 * (Q : ℝ) ^ 2)) (by positivity)
    (fun q ↦ loadCouplingMatrix_nonneg Q n κ ρ δ (ξ, η) q)
    ((isStochasticMatrix_loadCouplingMatrix Q n κ ρ δ).row_sum (ξ, η)) hp_plus hp_minus
  rw [show 2 * (1 / (4 * (Q : ℝ) ^ 2)) = 1 / (2 * (Q : ℝ) ^ 2) by ring] at hvar
  exact ⟨hp_plus, hp_minus, hdrift, hvar⟩

/-! ### Path-Space Conditional Drift, Variance, Jump Bounds, and Coalescence -/

/-- Path-space conditional expectation bound for `loadCouplingKernel` (Lemma `Lem:coupling`):
whenever $\xi(t), \tilde\xi(t) \in \Xi(2\delta)$ and $D_t > 0$, almost surely
$\mathbb{E}[D_{t+1} - D_t \mid \mathcal{F}_t] \le 0$. -/
theorem loadCoupling_condExp_nonpos {Q n κ : ℕ} {ρ δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < min ρ (1 - ρ) / (4 * (Q : ℝ)))
    (hn : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    (ν : Measure (LoadSpace Q n κ × LoadSpace Q n κ)) [IsFiniteMeasure ν] (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (loadCouplingKernel Q n κ ρ δ)),
      (ω t).1 ∈ loadGoodSet Q n κ ρ (2 * δ) → (ω t).2 ∈ loadGoodSet Q n κ ρ (2 * δ) →
      0 < loadDiscrepancy (ω t).1 (ω t).2 →
      (markovChainLaw ν (loadCouplingKernel Q n κ ρ δ))[
          fun ω' ↦ loadDiscrepancy (ω' (t + 1)).1 (ω' (t + 1)).2 -
            loadDiscrepancy (ω' t).1 (ω' t).2 | Filtration.piLE t] ω ≤ 0 := by
  have hce := condExp_diff_eval_markovChainLaw (isStochasticMatrix_loadCouplingMatrix Q n κ ρ δ)
    (loadCouplingKernel_apply_singleton Q n κ ρ δ) ν t
    (fun p : LoadSpace Q n κ × LoadSpace Q n κ ↦ loadDiscrepancy p.1 p.2)
  filter_upwards [hce] with ω hω h1 h2 hD
  rw [hω]; exact (loadCoupling_jump_ge_and_drift_nonpos hδ0 hδ hn h1 h2 hD).2.2.1

/-- Path-space conditional variance lower bound for `loadCouplingKernel` (Lemma `Lem:coupling`):
whenever $\xi(t), \tilde\xi(t) \in \Xi(2\delta)$ and $D_t > 0$, almost surely
$\mathrm{Var}(D_{t+1} - D_t \mid \mathcal{F}_t) \ge \frac{1}{2 Q^2}$. -/
theorem loadCoupling_condVar_ge {Q n κ : ℕ} {ρ δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < min ρ (1 - ρ) / (4 * (Q : ℝ)))
    (hn : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    (ν : Measure (LoadSpace Q n κ × LoadSpace Q n κ)) [IsFiniteMeasure ν] (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (loadCouplingKernel Q n κ ρ δ)),
      (ω t).1 ∈ loadGoodSet Q n κ ρ (2 * δ) → (ω t).2 ∈ loadGoodSet Q n κ ρ (2 * δ) →
      0 < loadDiscrepancy (ω t).1 (ω t).2 →
      1 / (2 * (Q : ℝ) ^ 2) ≤
        (markovChainLaw ν (loadCouplingKernel Q n κ ρ δ))[
            fun ω' ↦ (loadDiscrepancy (ω' (t + 1)).1 (ω' (t + 1)).2 -
              loadDiscrepancy (ω' t).1 (ω' t).2) ^ 2 | Filtration.piLE t] ω -
          ((markovChainLaw ν (loadCouplingKernel Q n κ ρ δ))[
            fun ω' ↦ loadDiscrepancy (ω' (t + 1)).1 (ω' (t + 1)).2 -
              loadDiscrepancy (ω' t).1 (ω' t).2 | Filtration.piLE t] ω) ^ 2 := by
  have hce1 := condExp_diff_eval_markovChainLaw (isStochasticMatrix_loadCouplingMatrix Q n κ ρ δ)
    (loadCouplingKernel_apply_singleton Q n κ ρ δ) ν t
    (fun p : LoadSpace Q n κ × LoadSpace Q n κ ↦ loadDiscrepancy p.1 p.2)
  have hce2 := condExp_sq_diff_eval_markovChainLaw (isStochasticMatrix_loadCouplingMatrix Q n κ ρ δ)
    (loadCouplingKernel_apply_singleton Q n κ ρ δ) ν t
    (fun p : LoadSpace Q n κ × LoadSpace Q n κ ↦ loadDiscrepancy p.1 p.2)
  filter_upwards [hce1, hce2] with ω hω1 hω2 h1 h2 hD
  rw [hω1, hω2]; exact (loadCoupling_jump_ge_and_drift_nonpos hδ0 hδ hn h1 h2 hD).2.2.2

private lemma condExp_sum_ae {Ω ι : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (∑ i ∈ s, f i) μ ∧ μ[∑ i ∈ s, f i | m] =ᵐ[μ] ∑ i ∈ s, μ[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp [condExp_zero]⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hint, hae⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨hfa.add hint, ?_⟩
    filter_upwards [condExp_add hfa hint m, hae] with ω h1 h2
    simp only [Pi.add_apply] at h1 ⊢; rw [h1, h2]

/-- Path-space conditional jump probability lower bound for `loadCouplingKernel` (Lemma
`Lem:coupling`): for $r \in \{1, -1\}$, whenever $\xi(t), \tilde\xi(t) \in \Xi(2\delta)$ and
$D_t > 0$, almost surely $\mathbb{P}(D_{t+1} - D_t = r \mid \mathcal{F}_t) \ge \frac{1}{4 Q^2}$. -/
theorem loadCoupling_condProb_jump_ge {Q n κ : ℕ} {ρ δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < min ρ (1 - ρ) / (4 * (Q : ℝ)))
    (hn : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    (ν : Measure (LoadSpace Q n κ × LoadSpace Q n κ)) [IsFiniteMeasure ν] (t : ℕ)
    {r : ℝ} (hr : r = 1 ∨ r = -1) :
    ∀ᵐ ω ∂(markovChainLaw ν (loadCouplingKernel Q n κ ρ δ)),
      (ω t).1 ∈ loadGoodSet Q n κ ρ (2 * δ) → (ω t).2 ∈ loadGoodSet Q n κ ρ (2 * δ) →
      0 < loadDiscrepancy (ω t).1 (ω t).2 →
      1 / (4 * (Q : ℝ) ^ 2) ≤ (markovChainLaw ν (loadCouplingKernel Q n κ ρ δ))[
          fun ω' ↦ if loadDiscrepancy (ω' (t + 1)).1 (ω' (t + 1)).2 -
            loadDiscrepancy (ω' t).1 (ω' t).2 = r then (1 : ℝ) else 0 | Filtration.piLE t] ω := by
  classical
  let S := LoadSpace Q n κ × LoadSpace Q n κ
  let μ := markovChainLaw ν (loadCouplingKernel Q n κ ρ δ)
  let g : S → (ℕ → S) → ℝ := fun p ω' ↦ if ω' t = p then (1 : ℝ) else 0
  let h : S → (ℕ → S) → ℝ := fun p ω' ↦
    if loadDiscrepancy (ω' (t + 1)).1 (ω' (t + 1)).2 - loadDiscrepancy p.1 p.2 = r then 1 else 0
  have hdecomp : (fun ω' : ℕ → S ↦ if loadDiscrepancy (ω' (t + 1)).1 (ω' (t + 1)).2 -
        loadDiscrepancy (ω' t).1 (ω' t).2 = r then (1 : ℝ) else 0) = ∑ p : S, g p * h p := by
    ext ω'; rw [Finset.sum_apply, Finset.sum_eq_single (ω' t) (fun _ _ hp ↦ by simp [g, Ne.symm hp])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [g, h]
  have hsm_g : ∀ p : S, StronglyMeasurable[Filtration.piLE t] (g p) := fun p ↦
    (Measurable.of_discrete (f := fun q : S ↦ if q = p then (1 : ℝ) else 0)).stronglyMeasurable
      |>.comp_measurable (Filtration.adapted_piLE t)
  have hint_h : ∀ p : S, Integrable (h p) μ := fun p ↦
    integrable_eval_markovChainLaw (loadCouplingKernel Q n κ ρ δ) ν (t + 1)
      (fun q : S ↦ if loadDiscrepancy q.1 q.2 - loadDiscrepancy p.1 p.2 = r then (1 : ℝ) else 0)
  have hint_gh : ∀ p : S, Integrable (g p * h p) μ := fun p ↦
    (hint_h p).bdd_mul (c := 1) ((hsm_g p).mono (Filtration.le _ t)).aestronglyMeasurable
      (Eventually.of_forall fun ω' ↦ by dsimp only [g]; split_ifs <;> norm_num)
  have hsum_ce := (condExp_sum_ae (m := Filtration.piLE t) (μ := μ)
    (s := (Finset.univ : Finset S)) (f := fun p ↦ g p * h p) fun p _ ↦ hint_gh p).2
  have hall_pull : ∀ᵐ ω ∂μ, ∀ p ∈ (Finset.univ : Finset S),
      μ[g p * h p | Filtration.piLE t] ω = g p ω * μ[h p | Filtration.piLE t] ω :=
    (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun p _ ↦
      condExp_mul_of_stronglyMeasurable_left (hsm_g p) (hint_gh p) (hint_h p)
  have hall_ev : ∀ᵐ ω ∂μ, ∀ p ∈ (Finset.univ : Finset S), μ[h p | Filtration.piLE t] ω =
      ∑ q : S, loadCouplingMatrix Q n κ ρ δ (ω t) q *
        (if loadDiscrepancy q.1 q.2 - loadDiscrepancy p.1 p.2 = r then (1 : ℝ) else 0) :=
    (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun p _ ↦
      condExp_eval_succ_markovChainLaw (isStochasticMatrix_loadCouplingMatrix Q n κ ρ δ)
        (loadCouplingKernel_apply_singleton Q n κ ρ δ) ν t
        (fun q : S ↦ if loadDiscrepancy q.1 q.2 - loadDiscrepancy p.1 p.2 = r then (1 : ℝ) else 0)
  rw [hdecomp]
  filter_upwards [hsum_ce, hall_pull, hall_ev] with ω hsc hpl hev h1 h2 hD
  rw [hsc, Finset.sum_apply, Finset.sum_eq_single (ω t)]
  · rw [hpl (ω t) (Finset.mem_univ _), hev (ω t) (Finset.mem_univ _)]
    simp only [g, ↓reduceIte, one_mul]
    rw [show (∑ q : S, loadCouplingMatrix Q n κ ρ δ (ω t) q *
        if loadDiscrepancy q.1 q.2 - loadDiscrepancy (ω t).1 (ω t).2 = r then (1 : ℝ) else 0) =
        ∑ q : S, if loadDiscrepancy q.1 q.2 - loadDiscrepancy (ω t).1 (ω t).2 = r then
          loadCouplingMatrix Q n κ ρ δ (ω t) q else 0 from
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp]
    have hmain := loadCoupling_jump_ge_and_drift_nonpos hδ0 hδ hn h1 h2 hD
    rcases hr with rfl | rfl
    · exact hmain.1
    · exact hmain.2.1
  · intro p _ hp; rw [hpl p (Finset.mem_univ _)]; simp [g, Ne.symm hp]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma ae_step_of_coupling_eq_zero {Q n κ : ℕ} {ρ δ : ℝ}
    (ν : Measure (LoadSpace Q n κ × LoadSpace Q n κ)) (t : ℕ)
    (P : LoadSpace Q n κ × LoadSpace Q n κ → LoadSpace Q n κ × LoadSpace Q n κ → Prop)
    (hP : ∀ p q, loadCouplingMatrix Q n κ ρ δ p q ≠ 0 → P p q) :
    ∀ᵐ ω ∂(markovChainLaw ν (loadCouplingKernel Q n κ ρ δ)), P (ω t) (ω (t + 1)) := by
  classical
  let S := LoadSpace Q n κ × LoadSpace Q n κ
  let κc := loadCouplingKernel Q n κ ρ δ; let μ := markovChainLaw ν κc
  have hper : ∀ p : S, ∀ᵐ ω ∂μ, ω t = p → P p (ω (t + 1)) := fun p ↦ by
    let B : Set (ℕ → S) := {ω | ω t = p}; let C : Set S := {q | ¬ P p q}
    have hB : MeasurableSet[Filtration.piLE t] B :=
      (measurableSet_singleton p).preimage (Filtration.adapted_piLE t)
    have hC : MeasurableSet C := DiscreteMeasurableSpace.forall_measurableSet C
    have hnull : μ (B ∩ (fun ω : ℕ → S ↦ ω (t + 1)) ⁻¹' C) = 0 := by
      rw [Measure.markovChainLaw_inter_preimage_eval_succ ν κc t hB hC]
      refine setLIntegral_eq_zero (Filtration.le _ t _ hB) fun ω hω ↦ ?_
      have hCeq : C = ⋃ q ∈ Finset.univ.filter (fun q : S ↦ ¬ P p q), {q} := by ext q; simp [C]
      rw [hCeq, measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [hω, loadCouplingKernel_apply_singleton,
        show loadCouplingMatrix Q n κ ρ δ p q = 0 from
          by_contra fun hne ↦ (Finset.mem_filter.mp hq).2 (hP p q hne), ENNReal.ofReal_zero]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω htp
    by_contra hbad; exact hω ⟨htp, hbad⟩
  have hall : ∀ᵐ ω ∂μ, ∀ p ∈ (Finset.univ : Finset S), ω t = p → P p (ω (t + 1)) :=
    (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun p _ ↦ hper p
  filter_upwards [hall] with ω hω; exact hω (ω t) (Finset.mem_univ _) rfl

/-- Almost sure persistence of coalescence under `loadCouplingKernel`: once the two coordinates
agree at some time $s \le t$, they remain equal at time $t$. -/
theorem loadCoupling_ae_eq_of_hit (Q n κ : ℕ) (ρ δ : ℝ)
    (ν : Measure (LoadSpace Q n κ × LoadSpace Q n κ)) (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (loadCouplingKernel Q n κ ρ δ)),
      (∃ s ≤ t, (ω s).1 = (ω s).2) → (ω t).1 = (ω t).2 := by
  have hstep : ∀ k : ℕ, ∀ᵐ ω ∂(markovChainLaw ν (loadCouplingKernel Q n κ ρ δ)),
      (ω k).1 = (ω k).2 → (ω (k + 1)).1 = (ω (k + 1)).2 := fun k ↦
    ae_step_of_coupling_eq_zero ν k (fun p q ↦ p.1 = p.2 → q.1 = q.2) fun p q hpq hp ↦ by
      by_contra hq
      rw [show p = (p.1, p.1) from Prod.ext rfl hp.symm, loadCouplingMatrix_diag_absorbing,
        ite_eq_right hq] at hpq; exact hpq rfl
  induction t with
  | zero => exact Eventually.of_forall fun ω ⟨s, hs, hseq⟩ ↦ by rwa [Nat.le_zero.mp hs] at hseq
  | succ t ih =>
    filter_upwards [ih, hstep t] with ω hih hst ⟨s, hs, hseq⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hs) with hlt | rfl
    · exact hst (hih ⟨s, Nat.lt_succ_iff.mp hlt, hseq⟩)
    · exact hseq

/-- Almost surely under `loadCouplingKernel`, the discrepancy changes by at most $2$ at step $t$. -/
theorem loadCoupling_ae_step_discrepancy_le_two (Q n κ : ℕ) (ρ δ : ℝ)
    (ν : Measure (LoadSpace Q n κ × LoadSpace Q n κ)) (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (loadCouplingKernel Q n κ ρ δ)),
      |loadDiscrepancy (ω (t + 1)).1 (ω (t + 1)).2 -
        loadDiscrepancy (ω t).1 (ω t).2| ≤ 2 :=
  ae_step_of_coupling_eq_zero ν t
    (fun p q ↦ |loadDiscrepancy q.1 q.2 - loadDiscrepancy p.1 p.2| ≤ 2)
    fun _ _ hpq ↦ loadCouplingMatrix_step_discrepancy_le_two hpq

end Papers.arxiv_2502_06071
