module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.NoGo

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Monoid

/-!
# Greedy Box Replacement, Proposition 4.2, and Theorem B (Section 4.1)

This module completes Section 4.1 of Chazottes--Kucherenko--Quas (`arXiv:2504.20881`), combining
Theorem 4.1 from `NoGo.lean` with a finitary greedy box-replacement argument to establish
Proposition 4.2 and Theorem B.

## Main declarations

* `boxCylinder_null_on_zdMaximizingMeasures_of_gain`: reusable finitary greedy box-replacement
  criterion showing that a uniform positive Birkhoff-sum gain forces `η([W]) = 0` for all
  `η ∈ MM(φ)`.
* `exists_le_integral_of_continuous`: every continuous observable on the compact shift space
  attains a value at most its integral under any probability measure.
* `exists_boxCylinder_null_on_zdMaximizingMeasures`: Proposition 4.2 (`prop:notfullsupp`) — if `φ`
  satisfies `∑ n^{d-1} var_n(φ) < ∞` and does not have constant integral across shift-invariant
  measures, then some cylinder set has zero measure under every `η ∈ MM(φ)`.
* `not_hasFreezingPhaseTransition_of_const_integral`: degenerate constant-integral case ruling out
  freezing phase transitions via affinity of the pressure function.
* `no_freezing_of_summable_var`: Theorem B (`thm:full_support`) — no continuous potential with
  `∑ n^{d-1} var_n(φ) < ∞` can exhibit a freezing phase transition.

## Source correspondence

* Theorem B (`thm:full_support`) and Proposition 4.2 (`prop:notfullsupp`) in Section 2.1 and
  Section 4.1 of `arXiv:2504.20881`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### Greedy Box Replacement, Proposition 4.2 (`prop:notfullsupp`), and Theorem B -/

section ReplacementAndTheoremB

variable {A : Type*} {d : ℕ}

private def spliceErgBox {ℓ : ℕ} (u : Fin d → ℤ) (W' : ergBox d ℓ → A)
    (y : (Fin d → ℤ) → A) : (Fin d → ℤ) → A :=
  fun v ↦ if h : v - u ∈ ergBox d ℓ then W' ⟨v - u, h⟩ else y v

private def replaceStep {ℓ : ℕ} [DecidableEq A] (W W' : ergBox d ℓ → A) (u : Fin d → ℤ)
    (st : ((Fin d → ℤ) → A) × Finset (Fin d → ℤ)) :
    ((Fin d → ℤ) → A) × Finset (Fin d → ℤ) :=
  if ∀ j : ergBox d ℓ, st.1 (u + j.1) = W j then (spliceErgBox u W' st.1, insert u st.2) else st

private def greedyReplaceList {ℓ : ℕ} [DecidableEq A] (W W' : ergBox d ℓ → A)
    (L : List (Fin d → ℤ)) (x : (Fin d → ℤ) → A) :
    ((Fin d → ℤ) → A) × Finset (Fin d → ℤ) :=
  L.foldl (fun st u ↦ replaceStep W W' u st) (x, ∅)

private lemma continuous_greedyReplaceList_fst [TopologicalSpace A] [DiscreteTopology A]
    [DecidableEq A] {ℓ : ℕ} (W W' : ergBox d ℓ → A) (L : List (Fin d → ℤ)) :
    Continuous (fun x : (Fin d → ℤ) → A ↦ (greedyReplaceList W W' L x).1) := by
  have hfold : ∀ (st : ((Fin d → ℤ) → A) × Finset (Fin d → ℤ)),
      (L.foldl (fun s u ↦ replaceStep W W' u s) st).1 =
        L.foldl (fun y u ↦ (replaceStep W W' u (y, ∅)).1) st.1 := by
    induction L with
    | nil => intro _; rfl
    | cons u us ih =>
      intro st; simp only [List.foldl_cons, ih]; congr 1
      simp only [replaceStep]; split_ifs <;> rfl
  rw [show (fun x ↦ (greedyReplaceList W W' L x).1) =
      fun x ↦ L.foldl (fun y u ↦ (replaceStep W W' u (y, ∅)).1) x from funext fun x ↦ hfold (x, ∅)]
  clear hfold
  induction L using List.reverseRecOn with
  | nil => exact continuous_id
  | append_singleton us u ih =>
    have hstep : Continuous (fun y : (Fin d → ℤ) → A ↦ (replaceStep W W' u (y, ∅)).1) := by
      classical
      refine continuous_pi fun v ↦ ?_
      let U : Set ((Fin d → ℤ) → A) := shift u ⁻¹' boxCylinder (ergBox d ℓ) W
      have hU : IsClopen U :=
        (SymbolicDynamics.FullShift.isClopen_boxCylinder (ergBox d ℓ) W).preimage
          (continuous_zdShift u)
      have hfn : (fun y ↦ (replaceStep W W' u (y, ∅)).1 v) =
          fun y ↦ if y ∈ U then spliceErgBox u W' y v else y v := funext fun y ↦ by
        have hiff : (∀ j : ergBox d ℓ, y (u + j.1) = W j) ↔ y ∈ U := by
          simp [U, mem_boxCylinder, shift_apply]
        simp only [replaceStep, hiff]; split_ifs <;> rfl
      rw [hfn]
      exact Continuous.if (fun x hx ↦ absurd hx (by
          change x ∉ frontier U; rw [hU.frontier_eq]; exact Set.notMem_empty x))
        (by
          dsimp only [spliceErgBox]
          split_ifs
          · exact continuous_const
          · exact continuous_apply v)
        (continuous_apply v)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hstep.comp ih

private lemma greedyReplaceList_spec [DecidableEq A] {ℓ : ℕ}
    {φ : ((Fin d → ℤ) → A) → ℝ} {W W' : ergBox d ℓ → A} {γ : ℝ}
    (hgain : ∀ (S : Finset (Fin d → ℤ)), ergBox d ℓ ⊆ S →
      ∀ (x x' : (Fin d → ℤ) → A), (∀ v ∉ ergBox d ℓ, x' v = x v) →
        (∀ v : ergBox d ℓ, x v.1 = W v) → (∀ v : ergBox d ℓ, x' v.1 = W' v) →
        γ ≤ ∑ j ∈ S, (φ (shift j x') - φ (shift j x)))
    {N : ℕ} {L : List (Fin d → ℤ)}
    (hL_sub : ∀ u ∈ L, ∀ j ∈ ergBox d ℓ, u + j ∈ ergBox d N)
    (hL_nodup : L.Nodup) (x : (Fin d → ℤ) → A) :
    let res := greedyReplaceList W W' L x
    (∑ j ∈ ergBox d N, φ (shift j x)) + (res.2.card : ℝ) * γ ≤
        ∑ j ∈ ergBox d N, φ (shift j res.1) ∧
      ∀ u ∈ L, (∀ j : ergBox d ℓ, x (u + j.1) = W j) →
        ∃ v ∈ res.2, u - v ∈ statBox d (ℓ - 1) := by
  have hR_mono : ∀ (l : List (Fin d → ℤ)) (st : ((Fin d → ℤ) → A) × Finset (Fin d → ℤ)),
      st.2 ⊆ (l.foldl (fun s v ↦ replaceStep W W' v s) st).2 := by
    intro l; induction l with
    | nil => intro _; exact Finset.Subset.rfl
    | cons a as iha =>
      intro st; simp only [List.foldl_cons]; refine Finset.Subset.trans ?_ (iha _)
      dsimp only [replaceStep]; split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl
  suffices h : ∀ (L : List (Fin d → ℤ)) (y : (Fin d → ℤ) → A) (R : Finset (Fin d → ℤ)),
      (∀ u ∈ L, ∀ j ∈ ergBox d ℓ, u + j ∈ ergBox d N) →
      L.Nodup → (∀ u ∈ L, u ∉ R) →
      (∀ u ∈ L, ∀ w ∈ ergBox d ℓ, y (u + w) ≠ x (u + w) →
        ∃ v ∈ R, u - v ∈ statBox d (ℓ - 1)) →
      let res := L.foldl (fun st u ↦ replaceStep W W' u st) (y, R)
      (∑ j ∈ ergBox d N, φ (shift j y)) + ((res.2.card - R.card : ℕ) : ℝ) * γ ≤
          ∑ j ∈ ergBox d N, φ (shift j res.1) ∧ R.card ≤ res.2.card ∧
        ∀ u ∈ L, (∀ j : ergBox d ℓ, x (u + j.1) = W j) →
          ∃ v ∈ res.2, u - v ∈ statBox d (ℓ - 1) by
    have h0 := h L x ∅ hL_sub hL_nodup (fun _ _ ↦ Finset.notMem_empty _)
      (fun _ _ _ _ hne ↦ absurd rfl hne)
    exact ⟨by simpa [greedyReplaceList] using h0.1, h0.2.2⟩
  intro L; induction L with
  | nil => intro y R _ _ _ _; simp
  | cons u us ih =>
    intro y R hsub hnd hdisj hdiff
    obtain ⟨hu_not_us, hus_nd⟩ := List.nodup_cons.mp hnd
    simp only [List.foldl_cons]
    by_cases hmatch : ∀ j : ergBox d ℓ, y (u + j.1) = W j
    · let y' := spliceErgBox u W' y; let R' := insert u R
      rw [show replaceStep W W' u (y, R) = (y', R') by unfold replaceStep; exact ite_eq_left hmatch]
      have hstep_gain : γ ≤ ∑ j ∈ ergBox d N, (φ (shift j y') - φ (shift j y)) := by
        let S : Finset (Fin d → ℤ) := (ergBox d N).image (· + (-u))
        have h1 := hgain S
          (fun j hj ↦ Finset.mem_image.mpr ⟨u + j, hsub u (.head us) j hj, by abel⟩)
          (shift u y) (shift u y') (fun v hv ↦ by simp [y', spliceErgBox, shift_apply, hv])
          (fun v ↦ by simpa [shift_apply] using hmatch v)
          (fun v ↦ by simp [y', spliceErgBox, shift_apply, v.2])
        rw [Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h)] at h1
        refine h1.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        have hsh : ∀ z : (Fin d → ℤ) → A, shift (j + -u) (shift u z) = shift j z := fun z ↦ by
          ext k; simp only [shift_apply]; congr 1; abel
        rw [hsh y', hsh y]
      have hih := ih y' R' (fun v hv ↦ hsub v (.tail u hv)) hus_nd
        (fun v hv hvR' ↦ (Finset.mem_insert.mp hvR').elim (fun h ↦ hu_not_us (h ▸ hv))
          (hdisj v (.tail u hv)))
        (fun a ha w hw hne ↦ by
          by_cases hmod : (a + w) - u ∈ ergBox d ℓ
          · exact ⟨u, Finset.mem_insert_self u R, mem_statBox.mpr fun i ↦ by
              have := (mem_ergBox.mp hw) i; have := (mem_ergBox.mp hmod) i
              simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; omega⟩
          · rw [show y' (a + w) = y (a + w) by simp [y', spliceErgBox, hmod]] at hne
            obtain ⟨v, hvR, hvbox⟩ := hdiff a (.tail u ha) w hw hne
            exact ⟨v, Finset.mem_insert_of_mem hvR, hvbox⟩)
      have hR'_card : R'.card = R.card + 1 := Finset.card_insert_of_notMem (hdisj u (.head us))
      have hcard_le : R.card ≤ (us.foldl (fun st v ↦ replaceStep W W' v st) (y', R')).2.card := by
        have := hih.2.1; omega
      have hsub_cast :
          (((us.foldl (fun st v ↦ replaceStep W W' v st) (y', R')).2.card - R.card : ℕ) : ℝ) =
          (((us.foldl (fun st v ↦ replaceStep W W' v st) (y', R')).2.card - R'.card : ℕ) : ℝ) +
            1 := by
        have := hih.2.1
        rw [show (us.foldl (fun st v ↦ replaceStep W W' v st) (y', R')).2.card - R.card =
          ((us.foldl (fun st v ↦ replaceStep W W' v st) (y', R')).2.card - R'.card) + 1 by omega,
          Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_sub_distrib] at hstep_gain
      refine ⟨by rw [hsub_cast]; linarith [hih.1], hcard_le, fun a ha hax ↦ ?_⟩
      rcases List.mem_cons.mp ha with hau | haus
      · subst hau
        exact ⟨a, hR_mono us (y', R') (Finset.mem_insert_self a R), by
          rw [sub_self]; exact zero_mem_statBox d (ℓ - 1)⟩
      · exact hih.2.2 a haus hax
    · rw [show replaceStep W W' u (y, R) = (y, R) by unfold replaceStep; exact ite_eq_right hmatch]
      have hih := ih y R (fun v hv ↦ hsub v (.tail u hv)) hus_nd
        (fun v hv ↦ hdisj v (.tail u hv)) (fun a ha ↦ hdiff a (.tail u ha))
      refine ⟨hih.1, hih.2.1, fun a ha hax ↦ ?_⟩
      rcases List.mem_cons.mp ha with hau | haus
      · subst hau; push Not at hmatch; obtain ⟨j, hj⟩ := hmatch
        obtain ⟨v, hvR, hvbox⟩ := hdiff a (.head us) j.1 j.2 (fun heq ↦ hj (heq.trans (hax j)))
        exact ⟨v, hR_mono us (y, R) hvR, hvbox⟩
      · exact hih.2.2 a haus hax

/-- **Reusable greedy box-replacement criterion**: if replacing pattern `W` by `W'` on `ergBox d ℓ`
strictly increases the Birkhoff sum of `φ` over every enclosing finite set `S ⊇ ergBox d ℓ` by at
least `γ > 0`, then every maximizing measure `η ∈ MM(φ)` assigns measure `0` to `[W]`. -/
theorem boxCylinder_null_on_zdMaximizingMeasures_of_gain
    [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (W W' : ergBox d ℓ → A) {γ : ℝ} (hγ : 0 < γ)
    (hgain : ∀ (S : Finset (Fin d → ℤ)), ergBox d ℓ ⊆ S →
      ∀ (x x' : (Fin d → ℤ) → A), (∀ v ∉ ergBox d ℓ, x' v = x v) →
        (∀ v : ergBox d ℓ, x v.1 = W v) → (∀ v : ergBox d ℓ, x' v.1 = W' v) →
        γ ≤ ∑ j ∈ S, (φ (shift j x') - φ (shift j x))) :
    ∀ η ∈ zdMaximizingMeasures φ,
      (η : Measure ((Fin d → ℤ) → A)) (boxCylinder (ergBox d ℓ) W) = 0 := by
  classical
  intro η hη
  have hη_inv : η ∈ zdInvariantProb A d := (mem_zdMaximizingMeasures_iff.mp hη).1
  have hη_max : ∫ x, φ x ∂(η : Measure _) = zdMaxIntegral φ :=
    (mem_zdMaximizingMeasures_iff.mp hη).2
  by_contra hne
  have hc_pos : 0 < (η : Measure _).real (boxCylinder (ergBox d ℓ) W) :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  let K : ℕ := (statBox d (ℓ - 1)).card
  have hK_pos : (0 : ℝ) < K := by simp only [K, card_statBox]; positivity
  let L_of : ℕ → List (Fin d → ℤ) := fun N ↦ (ergBox d (N - (ℓ - 1))).toList
  let R_map : ℕ → ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A) :=
    fun N x ↦ (greedyReplaceList W W' (L_of N) x).1
  have hR_meas : ∀ N, Measurable (R_map N) := fun N ↦
    (continuous_greedyReplaceList_fst W W' (L_of N)).measurable
  let σ : ℕ → ProbabilityMeasure ((Fin d → ℤ) → A) := fun N ↦
    ⟨(η : Measure _).map (R_map N),
      (Measure.isProbabilityMeasure_map_iff (hR_meas N).aemeasurable).mpr inferInstance⟩
  let μSeq : ℕ → ProbabilityMeasure ((Fin d → ℤ) → A) := fun N ↦ zdBoxAvgMeasure (σ N) N
  have hint_lb : ∀ N ≥ ℓ,
      ∫ x, φ x ∂(η : Measure _) +
          (((N - (ℓ - 1) : ℕ) : ℝ) / (N : ℝ)) ^ d *
            ((η : Measure _).real (boxCylinder (ergBox d ℓ) W) * γ / (K : ℝ)) ≤
        ∫ x, φ x ∂(μSeq N : Measure _) := by
    intro N hN
    have hNd_pos : (0 : ℝ) < (N ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
    have hL_sub : ∀ u ∈ L_of N, ∀ j ∈ ergBox d ℓ, u + j ∈ ergBox d N := fun u hu j hj ↦ by
      rw [Finset.mem_toList, mem_ergBox] at hu; rw [mem_ergBox] at hj ⊢; intro i
      have := hu i; have := hj i; simp only [Pi.add_apply]; omega
    have hpt : ∀ x, (∑ j ∈ ergBox d N, φ (shift j x)) +
        ((∑ u ∈ ergBox d (N - (ℓ - 1)),
          (shift u ⁻¹' boxCylinder (ergBox d ℓ) W).indicator (fun _ ↦ (1 : ℝ)) x) / (K : ℝ)) * γ ≤
        ∑ j ∈ ergBox d N, φ (shift j (R_map N x)) := fun x ↦ by
      obtain ⟨hsum_gain, hcov⟩ := greedyReplaceList_spec hgain hL_sub (Finset.nodup_toList _) x
      set Rset := (greedyReplaceList W W' (L_of N) x).2
      let hits := (ergBox d (N - (ℓ - 1))).filter fun u ↦ shift u x ∈ boxCylinder (ergBox d ℓ) W
      have hhits_card : hits.card ≤ Rset.card * K := by
        have hsub : hits ⊆ Rset.biUnion fun v ↦ (statBox d (ℓ - 1)).image (· + v) := fun u hu ↦ by
          obtain ⟨hu_box, hu_W⟩ := Finset.mem_filter.mp hu
          obtain ⟨v, hvR, hvbox⟩ := hcov u (Finset.mem_toList.mpr hu_box) fun j ↦ by
            simpa [shift_apply] using mem_boxCylinder.mp hu_W j
          exact Finset.mem_biUnion.mpr ⟨v, hvR,
            Finset.mem_image.mpr ⟨u - v, hvbox, sub_add_cancel u v⟩⟩
        calc hits.card ≤ (Rset.biUnion fun v ↦ (statBox d (ℓ - 1)).image (· + v)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ v ∈ Rset, ((statBox d (ℓ - 1)).image (· + v)).card := Finset.card_biUnion_le
          _ = Rset.card * K := by
            rw [Finset.sum_congr rfl fun v _ ↦ Finset.card_image_of_injective _
              (add_left_injective v), Finset.sum_const, smul_eq_mul]
      have hhits_sum : (hits.card : ℝ) = ∑ u ∈ ergBox d (N - (ℓ - 1)),
          (shift u ⁻¹' boxCylinder (ergBox d ℓ) W).indicator (fun _ ↦ (1 : ℝ)) x := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by
          by_cases hm : shift u x ∈ boxCylinder (ergBox d ℓ) W <;> simp [hm]
      rw [← hhits_sum]
      have hdiv : (hits.card : ℝ) / (K : ℝ) ≤ (Rset.card : ℝ) :=
        (div_le_iff₀ hK_pos).mpr (by exact_mod_cast hhits_card)
      nlinarith
    have hi1 : Integrable (fun x ↦ ∑ j ∈ ergBox d N, φ (shift j x)) (η : Measure _) :=
      integrable_finsetSum _ fun j _ ↦
        integrable_of_continuous_zd (hφ.comp (continuous_zdShift j)) _
    have hi2 : Integrable (fun x ↦ ((∑ u ∈ ergBox d (N - (ℓ - 1)),
        (shift u ⁻¹' boxCylinder (ergBox d ℓ) W).indicator (fun _ ↦ (1 : ℝ)) x) / (K : ℝ)) * γ)
        (η : Measure _) :=
      ((integrable_finsetSum _ fun u _ ↦ (integrable_const (1 : ℝ)).indicator
        ((measurableSet_boxCylinder _ _).preimage (measurable_zdShift u))).div_const _).mul_const _
    have hi3 : Integrable (fun x ↦ ∑ j ∈ ergBox d N, φ (shift j (R_map N x))) (η : Measure _) :=
      integrable_finsetSum _ fun j _ ↦ integrable_of_continuous_zd
        ((hφ.comp (continuous_zdShift j)).comp (continuous_greedyReplaceList_fst W W' (L_of N))) _
    have hm := integral_mono (f := fun x ↦ (∑ j ∈ ergBox d N, φ (shift j x)) +
        ((∑ u ∈ ergBox d (N - (ℓ - 1)),
          (shift u ⁻¹' boxCylinder (ergBox d ℓ) W).indicator (fun _ ↦ (1 : ℝ)) x) / (K : ℝ)) * γ)
      (g := fun x ↦ ∑ j ∈ ergBox d N, φ (shift j (R_map N x))) (hi1.add hi2) hi3 hpt
    rw [integral_add hi1 hi2] at hm
    have hI1 := integral_sum_shift_ergBox hφ hη_inv N
    have hI2 : ∫ x, ((∑ u ∈ ergBox d (N - (ℓ - 1)),
          (shift u ⁻¹' boxCylinder (ergBox d ℓ) W).indicator (fun _ ↦ (1 : ℝ)) x) / (K : ℝ)) * γ
          ∂(η : Measure _) =
        (((N - (ℓ - 1) : ℕ) ^ d : ℝ)) *
          ((η : Measure _).real (boxCylinder (ergBox d ℓ) W) * γ / (K : ℝ)) := by
      rw [integral_mul_const, integral_div,
        MeasureTheory.integral_finsetSum _ fun u _ ↦ (integrable_const (1 : ℝ)).indicator
          ((measurableSet_boxCylinder _ _).preimage (measurable_zdShift u))]
      have hterm : ∀ u ∈ ergBox d (N - (ℓ - 1)),
          ∫ x, (shift u ⁻¹' boxCylinder (ergBox d ℓ) W).indicator (fun _ ↦ (1 : ℝ)) x
            ∂(η : Measure _) = (η : Measure _).real (boxCylinder (ergBox d ℓ) W) := fun u _ ↦ by
        rw [integral_indicator_const _
            ((measurableSet_boxCylinder _ _).preimage (measurable_zdShift u)),
          smul_eq_mul, mul_one, measureReal_def,
          ((isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hη_inv)) u).measure_preimage
            (measurableSet_boxCylinder _ _).nullMeasurableSet, ← measureReal_def]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_ergBox, nsmul_eq_mul, Nat.cast_pow]
      ring
    have hI3 : ∫ x, (∑ j ∈ ergBox d N, φ (shift j (R_map N x))) ∂(η : Measure _) =
        (N ^ d : ℝ) * ∫ x, φ x ∂(μSeq N : Measure _) := by
      have havg := integral_zdBoxAvgMeasure (σ N) (n := N) (by omega)
        (BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩)
      change ∫ x, φ x ∂(μSeq N : Measure _) =
        ((N ^ d : ℝ)⁻¹) * ∑ j ∈ ergBox d N, ∫ x, φ (shift j x) ∂((η : Measure _).map (R_map N))
        at havg
      rw [havg, ← mul_assoc, mul_inv_cancel₀ hNd_pos.ne', one_mul,
        MeasureTheory.integral_finsetSum (f := fun j x ↦ φ (shift j (R_map N x))) _ fun j _ ↦
          integrable_of_continuous_zd ((hφ.comp (continuous_zdShift j)).comp
            (continuous_greedyReplaceList_fst W W' (L_of N))) _]
      exact Finset.sum_congr rfl fun j _ ↦ (integral_map (hR_meas N).aemeasurable
        (hφ.comp (continuous_zdShift j)).measurable.aestronglyMeasurable).symm
    rw [hI1, hI2, hI3] at hm
    have hdiv := div_le_div_of_nonneg_right hm hNd_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hNd_pos.ne', mul_div_cancel_left₀ _ hNd_pos.ne',
      mul_div_right_comm, ← div_pow] at hdiv
    exact hdiv
  obtain ⟨η', -, hclust⟩ := isCompact_univ.exists_clusterPt (f := Filter.map μSeq atTop) (by simp)
  have hη'_inv : η' ∈ zdInvariantProb A d :=
    mem_zdInvariantProb_of_mapClusterPt_zdBoxAvgMeasure hclust
  let l : Filter ℕ := atTop ⊓ Filter.comap μSeq (𝓝 η')
  have hl_ne : l.NeBot := Filter.inf_neBot_iff.mpr fun U hU V hV ↦ by
    obtain ⟨W₀, hW₀, hsub⟩ := Filter.mem_comap.mp hV
    obtain ⟨y, hy, n, hnU, rfl⟩ :=
      hclust.nonempty_of_mem (Filter.inter_mem_inf hW₀ (Filter.image_mem_map hU))
    exact ⟨n, hnU, hsub hy⟩
  have hL : Tendsto (fun N : ℕ ↦ ∫ x, φ x ∂(η : Measure _) +
        (((N - (ℓ - 1) : ℕ) : ℝ) / (N : ℝ)) ^ d *
          ((η : Measure _).real (boxCylinder (ergBox d ℓ) W) * γ / (K : ℝ)))
      l (𝓝 (∫ x, φ x ∂(η : Measure _) +
        (η : Measure _).real (boxCylinder (ergBox d ℓ) W) * γ / (K : ℝ))) := by
    simpa using
      (tendsto_const_nhds.add (((tendsto_sub_div_one (ℓ - 1)).pow d).mul_const _)).mono_left
        (inf_le_left : l ≤ atTop)
  have hR : Tendsto (fun N : ℕ ↦ ∫ x, φ x ∂(μSeq N : Measure _))
      l (𝓝 (∫ x, φ x ∂(η' : Measure _))) :=
    ((continuous_integral_of_continuous hφ).tendsto η').comp
      (tendsto_comap.mono_left (inf_le_right : l ≤ Filter.comap μSeq (𝓝 η')))
  have hge := le_of_tendsto_of_tendsto hL hR
    ((inf_le_left : l ≤ atTop) ((eventually_ge_atTop ℓ).mono hint_lb))
  have hgap : 0 < (η : Measure _).real (boxCylinder (ergBox d ℓ) W) * γ / (K : ℝ) := by positivity
  linarith [integral_le_zdMaxIntegral hφ hη'_inv]

private lemma card_piFinset_boundary_le (d : ℕ) (s : Finset ℤ) (a b : ℤ) :
    ((Fintype.piFinset fun _ : Fin d ↦ s).filter fun j ↦ ∃ i : Fin d, j i = a ∨ j i = b).card ≤
      2 * d * s.card ^ (d - 1) := by
  classical
  let face : Fin d → Bool → Finset (Fin d → ℤ) := fun i flag ↦
    (Fintype.piFinset fun _ : Fin d ↦ s).filter fun j ↦ j i = if flag then a else b
  have hsub : ((Fintype.piFinset fun _ : Fin d ↦ s).filter fun j ↦
      ∃ i : Fin d, j i = a ∨ j i = b) ⊆
      Finset.univ.biUnion fun p : Fin d × Bool ↦ face p.1 p.2 := fun j hj ↦ by
    obtain ⟨hj_box, i, hi⟩ := Finset.mem_filter.mp hj
    rcases hi with hia | hib
    · exact Finset.mem_biUnion.mpr ⟨(i, true), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hj_box, hia⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(i, false), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hj_box, hib⟩⟩
  have hfc : ∀ (i : Fin d) (flag : Bool), (face i flag).card ≤ s.card ^ (d - 1) := fun i flag ↦ by
    let f : (Fin d → ℤ) → ({k : Fin d // k ≠ i} → ℤ) := fun j k ↦ j k.1
    have hinj : Set.InjOn f (face i flag : Set (Fin d → ℤ)) := fun j₁ hj₁ j₂ hj₂ heq ↦
      funext fun k ↦ if hki : k = i then
        hki ▸ ((Finset.mem_filter.mp hj₁).2).trans ((Finset.mem_filter.mp hj₂).2).symm
      else congrFun heq ⟨k, hki⟩
    have himg : (face i flag).image f ⊆ Fintype.piFinset fun _ : {k : Fin d // k ≠ i} ↦ s := by
      intro g hg; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
      exact Fintype.mem_piFinset.mpr fun k ↦ Fintype.mem_piFinset.mp (Finset.mem_filter.mp hj).1 k.1
    calc (face i flag).card = ((face i flag).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Fintype.piFinset fun _ : {k : Fin d // k ≠ i} ↦ s).card := Finset.card_le_card himg
      _ = s.card ^ (d - 1) := by
        rw [Fintype.card_piFinset, Finset.prod_const]; simp [Fintype.card_subtype_compl]
  calc _ ≤ (Finset.univ.biUnion fun p : Fin d × Bool ↦ face p.1 p.2).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p : Fin d × Bool, (face p.1 p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin d × Bool, s.card ^ (d - 1) := Finset.sum_le_sum fun p _ ↦ hfc p.1 p.2
    _ = 2 * d * s.card ^ (d - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, smul_eq_mul]; ring

private lemma sum_abs_sub_eq_on_ergBox_le [Finite A] [Nonempty A] [TopologicalSpace A]
    (hd : 0 < d) {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (hvar : Summable fun n : ℕ ↦ (n : ℝ) ^ (d - 1) * shiftVar φ n)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x x' : (Fin d → ℤ) → A}
    (heq : ∀ v ∈ ergBox d ℓ, x v = x' v) :
    ∑ j ∈ ergBox d ℓ, |φ (shift j x) - φ (shift j x')| ≤
      2 * (d : ℝ) * (ℓ : ℝ) ^ (d - 1) *
        (shiftVar φ 0 + ∑' n : ℕ, (n : ℝ) ^ (d - 1) * shiftVar φ n) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let bdist : (Fin d → ℤ) → ℕ := fun j ↦
    Finset.univ.inf' Finset.univ_nonempty fun i : Fin d ↦ min (j i).toNat ((ℓ - 1 : ℤ) - j i).toNat
  have hvar_j : ∀ j ∈ ergBox d ℓ, |φ (shift j x) - φ (shift j x')| ≤ shiftVar φ (bdist j) :=
    fun j hj ↦ abs_sub_le_shiftVar hφ fun u hu ↦ heq (j + u) (mem_ergBox.mpr fun i ↦ by
      have hle : bdist j ≤ min (j i).toNat ((ℓ - 1 : ℤ) - j i).toNat :=
        Finset.inf'_le (f := fun k : Fin d ↦ min (j k).toNat ((ℓ - 1 : ℤ) - j k).toNat)
          (Finset.mem_univ i)
      have := (mem_ergBox.mp hj) i; have := (mem_statBox.mp hu) i; simp only [Pi.add_apply]; omega)
  have hcard_r : ∀ r < ℓ, ((ergBox d ℓ).filter fun j ↦ bdist j = r).card ≤ 2 * d * ℓ ^ (d - 1) := by
    intro r hr
    have hsub : ((ergBox d ℓ).filter fun j ↦ bdist j = r) ⊆
        (Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) ℓ).filter
          fun j ↦ ∃ i : Fin d, j i = (r : ℤ) ∨ j i = (ℓ - 1 : ℤ) - r := fun j hj ↦ by
      obtain ⟨hj_box, hbr⟩ := Finset.mem_filter.mp hj
      obtain ⟨i, -, hi_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun k : Fin d ↦ min (j k).toNat ((ℓ - 1 : ℤ) - j k).toNat)
      have := (mem_ergBox.mp hj_box) i
      have hmin : min (j i).toNat ((ℓ - 1 : ℤ) - j i).toNat = r := hi_eq.symm.trans hbr
      refine Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_Ico.mpr (mem_ergBox.mp hj_box k), i, ?_⟩
      rcases min_cases (j i).toNat ((ℓ - 1 : ℤ) - j i).toNat with ⟨_, _⟩ | ⟨_, _⟩ <;>
        [left; right] <;> omega
    exact (Finset.card_le_card hsub).trans (by
      simpa [Int.card_Ico] using
        card_piFinset_boundary_le d (Finset.Ico (0 : ℤ) ℓ) r ((ℓ - 1 : ℤ) - r))
  calc ∑ j ∈ ergBox d ℓ, |φ (shift j x) - φ (shift j x')|
      ≤ ∑ j ∈ ergBox d ℓ, shiftVar φ (bdist j) := Finset.sum_le_sum hvar_j
    _ = ∑ r ∈ Finset.range ℓ,
          (((ergBox d ℓ).filter fun j ↦ bdist j = r).card : ℝ) * shiftVar φ r := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := bdist) fun j hj ↦ Finset.mem_range.mpr <|
        lt_of_le_of_lt ((Finset.inf'_le (f := fun i : Fin d ↦
          min (j i).toNat ((ℓ - 1 : ℤ) - j i).toNat) (Finset.mem_univ ⟨0, hd⟩)).trans
            (min_le_left _ _)) ((Int.toNat_lt ((mem_ergBox.mp hj) ⟨0, hd⟩).1).mpr
              ((mem_ergBox.mp hj) ⟨0, hd⟩).2)]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (d : ℝ) * (ℓ : ℝ) ^ (d - 1)) * ∑ r ∈ Finset.range ℓ, shiftVar φ r := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right ?_
        (shiftVar_nonneg φ r)
      exact_mod_cast hcard_r r (Finset.mem_range.mp hr)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (Finset.sum_le_sum fun r _ ↦ by
        rcases r with _ | m
        · simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte]
          have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (d - 1) :=
            one_le_pow₀ (by exact_mod_cast Nat.succ_pos m)
          nlinarith [shiftVar_nonneg φ (m + 1)]).trans (sum_ite_shiftVar_le hvar ℓ)

private lemma sum_abs_sub_eq_outside_ergBox_le [Finite A] [Nonempty A] [TopologicalSpace A]
    (hd : 0 < d) {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (hvar : Summable fun n : ℕ ↦ (n : ℝ) ^ (d - 1) * shiftVar φ n)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {S : Finset (Fin d → ℤ)} (hdisj : Disjoint S (ergBox d ℓ))
    {x x' : (Fin d → ℤ) → A} (heq : ∀ v ∉ ergBox d ℓ, x v = x' v) :
    ∑ j ∈ S, |φ (shift j x) - φ (shift j x')| ≤
      2 * (d : ℝ) * (5 : ℝ) ^ (d - 1) * (ℓ : ℝ) ^ (d - 1) *
        (shiftVar φ 0 + ∑' n : ℕ, (n : ℝ) ^ (d - 1) * shiftVar φ n) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let odist : (Fin d → ℤ) → ℕ := fun j ↦
    Finset.univ.sup fun i : Fin d ↦ max (-j i).toNat (j i - (ℓ - 1 : ℤ)).toNat
  have hodist_pos : ∀ j ∈ S, 1 ≤ odist j := fun j hj ↦ by
    have hnot := Finset.disjoint_left.mp hdisj hj; rw [mem_ergBox] at hnot; push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hle : max (-j i).toNat (j i - (ℓ - 1 : ℤ)).toNat ≤ odist j :=
      Finset.le_sup (f := fun k : Fin d ↦ max (-j k).toNat (j k - (ℓ - 1 : ℤ)).toNat)
        (Finset.mem_univ i)
    by_cases h0 : 0 ≤ j i
    · have := hi h0; omega
    · omega
  have hvar_j : ∀ j ∈ S, |φ (shift j x) - φ (shift j x')| ≤ shiftVar φ (odist j - 1) :=
    fun j hj ↦ by
      have hpos := hodist_pos j hj
      obtain ⟨i, -, hi_eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun k : Fin d ↦ max (-j k).toNat (j k - (ℓ - 1 : ℤ)).toNat)
      refine abs_sub_le_shiftVar hφ fun u hu ↦ heq (j + u) fun hmem ↦ ?_
      have hju := (mem_ergBox.mp hmem) i; have hui := (mem_statBox.mp hu) i
      simp only [Pi.add_apply] at hju
      have hmax : max (-j i).toNat (j i - (ℓ - 1 : ℤ)).toNat = odist j := hi_eq.symm
      rcases max_cases (-j i).toNat (j i - (ℓ - 1 : ℤ)).toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let M : ℕ := S.sup odist
  have hcard_k : ∀ k : ℕ, (S.filter fun j ↦ odist j - 1 = k).card ≤
      2 * d * (ℓ + 2 * k + 2) ^ (d - 1) := fun k ↦ by
    let seg : Finset ℤ := Finset.Icc (-(k + 1 : ℤ)) (ℓ + k : ℤ)
    have hsub : (S.filter fun j ↦ odist j - 1 = k) ⊆
        (Fintype.piFinset fun _ : Fin d ↦ seg).filter
          fun j ↦ ∃ i : Fin d, j i = -(k + 1 : ℤ) ∨ j i = (ℓ + k : ℤ) := fun j hj ↦ by
      obtain ⟨hjS, hdk⟩ := Finset.mem_filter.mp hj
      have hpos := hodist_pos j hjS; have hdeq : odist j = k + 1 := by omega
      have hj_box : j ∈ Fintype.piFinset fun _ : Fin d ↦ seg := Fintype.mem_piFinset.mpr fun i ↦ by
        have hle : max (-j i).toNat (j i - (ℓ - 1 : ℤ)).toNat ≤ k + 1 := by
          rw [← hdeq]; exact Finset.le_sup (f := fun t : Fin d ↦
            max (-j t).toNat (j t - (ℓ - 1 : ℤ)).toNat) (Finset.mem_univ i)
        rw [Finset.mem_Icc]; omega
      obtain ⟨i, -, hi_eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun t : Fin d ↦ max (-j t).toNat (j t - (ℓ - 1 : ℤ)).toNat)
      have hmax : max (-j i).toNat (j i - (ℓ - 1 : ℤ)).toNat = k + 1 := hi_eq.symm.trans hdeq
      refine Finset.mem_filter.mpr ⟨hj_box, i, ?_⟩
      rcases max_cases (-j i).toNat (j i - (ℓ - 1 : ℤ)).toNat with ⟨_, _⟩ | ⟨_, _⟩ <;>
        [left; right] <;> omega
    have hseg : seg.card = ℓ + 2 * k + 2 := by rw [Int.card_Icc]; omega
    exact (Finset.card_le_card hsub).trans
      (by simpa [hseg] using card_piFinset_boundary_le d seg (-(k + 1 : ℤ)) (ℓ + k : ℤ))
  calc ∑ j ∈ S, |φ (shift j x) - φ (shift j x')|
      ≤ ∑ j ∈ S, shiftVar φ (odist j - 1) := Finset.sum_le_sum hvar_j
    _ = ∑ k ∈ Finset.range (M + 1),
          ((S.filter fun j ↦ odist j - 1 = k).card : ℝ) * shiftVar φ k := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun j ↦ odist j - 1) fun j hj ↦
        Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Finset.le_sup (f := odist) hj)))]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (d : ℝ) * (5 : ℝ) ^ (d - 1) * (ℓ : ℝ) ^ (d - 1)) * ∑ k ∈ Finset.range (M + 1),
          (if k = 0 then shiftVar φ 0 else (k : ℝ) ^ (d - 1) * shiftVar φ k) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1' : ((S.filter fun j ↦ odist j - 1 = k).card : ℝ) * shiftVar φ k ≤
          (2 * (d : ℝ) * ((ℓ + 2 * k + 2 : ℕ) ^ (d - 1) : ℝ)) * shiftVar φ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_k k) (shiftVar_nonneg φ k)
      rcases k with _ | m
      · simp only [↓reduceIte, mul_zero, add_zero] at h1' ⊢
        have hp : ((ℓ + 2 : ℕ) ^ (d - 1) : ℝ) ≤ (5 : ℝ) ^ (d - 1) * (ℓ : ℝ) ^ (d - 1) := by
          have := Nat.pow_le_pow_left (show ℓ + 2 ≤ 5 * ℓ by omega) (d - 1)
          rw [Nat.mul_pow] at this; exact_mod_cast this
        have hnn : 0 ≤ 2 * (d : ℝ) * shiftVar φ 0 :=
          mul_nonneg (by positivity) (shiftVar_nonneg φ 0)
        nlinarith
      · simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hp : ((ℓ + 2 * (m + 1) + 2 : ℕ) ^ (d - 1) : ℝ) ≤
            (5 : ℝ) ^ (d - 1) * (ℓ : ℝ) ^ (d - 1) * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by
          have := Nat.pow_le_pow_left
            (show ℓ + 2 * (m + 1) + 2 ≤ 5 * ℓ * (m + 1) by nlinarith) (d - 1)
          rw [Nat.mul_pow, Nat.mul_pow] at this; exact_mod_cast this
        have hnn : 0 ≤ 2 * (d : ℝ) * shiftVar φ (m + 1) :=
          mul_nonneg (by positivity) (shiftVar_nonneg φ (m + 1))
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_ite_shiftVar_le hvar (M + 1)) (by positivity)

/-- A continuous function on the compact shift space attains a value `≤ ∫ f dμ`. -/
theorem exists_le_integral_of_continuous [Finite A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {f : ((Fin d → ℤ) → A) → ℝ} (hf : Continuous f)
    (μ : Measure ((Fin d → ℤ) → A)) [IsProbabilityMeasure μ] :
    ∃ x : (Fin d → ℤ) → A, f x ≤ ∫ y, f y ∂μ := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  refine ⟨x₀, ?_⟩
  calc f x₀ = ∫ _y, f x₀ ∂μ := by simp
    _ ≤ ∫ y, f y ∂μ :=
      integral_mono (integrable_const _) (integrable_of_continuous_zd hf μ) fun y ↦ hx₀ trivial

/-- **Proposition 4.2 (`prop:notfullsupp`)**: if `d ≥ 1`, `φ : A^(ℤ^d) → ℝ` is continuous with
`∑ n^{d-1} var_n(φ) < ∞`, and `∫ φ` is not constant across shift-invariant probability measures,
then there exists a box cylinder `[w]` with `η([w]) = 0` for all maximizing measures `η ∈ MM(φ)`. -/
theorem exists_boxCylinder_null_on_zdMaximizingMeasures
    [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (hd : 0 < d) {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (hvar : Summable fun n : ℕ ↦ (n : ℝ) ^ (d - 1) * shiftVar φ n)
    (hnonconst : ∃ μ₁ ∈ zdInvariantProb A d, ∃ μ₂ ∈ zdInvariantProb A d,
      ∫ x, φ x ∂(μ₁ : Measure _) ≠ ∫ x, φ x ∂(μ₂ : Measure _)) :
    ∃ (Λ : Finset (Fin d → ℤ)) (w : Λ → A),
      ∀ η ∈ zdMaximizingMeasures φ, (η : Measure ((Fin d → ℤ) → A)) (boxCylinder Λ w) = 0 := by
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hne⟩ := hnonconst
  have ⟨ν₁, hν₁, ν₂, hν₂, hlt⟩ : ∃ ν₁ ∈ zdInvariantProb A d, ∃ ν₂ ∈ zdInvariantProb A d,
      ∫ x, φ x ∂(ν₁ : Measure _) < ∫ x, φ x ∂(ν₂ : Measure _) :=
    (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨μ₁, hμ₁, μ₂, hμ₂, h⟩) (fun h ↦ ⟨μ₂, hμ₂, μ₁, hμ₁, h⟩)
  set δ : ℝ := ∫ x, φ x ∂(ν₂ : Measure _) - ∫ x, φ x ∂(ν₁ : Measure _)
  have hδ : 0 < δ := sub_pos.mpr hlt
  let Bvar : ℝ := shiftVar φ 0 + ∑' n : ℕ, (n : ℝ) ^ (d - 1) * shiftVar φ n
  let C : ℝ := (4 * (d : ℝ) + 2 * (d : ℝ) * (5 : ℝ) ^ (d - 1)) * Bvar
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_gt ((C + 1) / δ)
  let ℓ : ℕ := max 1 ℓ₀; have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hℓ_ineq : 1 ≤ δ * (ℓ : ℝ) ^ d - C * (ℓ : ℝ) ^ (d - 1) := by
    have h1 : C + 1 < (ℓ : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hℓ₀ (by exact_mod_cast le_max_right 1 ℓ₀))
    have hpow : (ℓ : ℝ) ^ d = (ℓ : ℝ) * (ℓ : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      ring
    have hge1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast hℓ)
    rw [hpow]; nlinarith
  have hsum_cont : Continuous fun x : (Fin d → ℤ) → A ↦ ∑ j ∈ ergBox d ℓ, φ (shift j x) :=
    continuous_finsetSum _ fun j _ ↦ hφ.comp (continuous_zdShift j)
  obtain ⟨u, hu⟩ := exists_le_integral_of_continuous hsum_cont (ν₁ : Measure _)
  obtain ⟨u', hu'⟩ := exists_le_integral_of_continuous hsum_cont.neg (ν₂ : Measure _)
  rw [integral_sum_shift_ergBox hφ hν₁ ℓ] at hu; dsimp only [Pi.neg_apply] at hu'
  rw [integral_neg, integral_sum_shift_ergBox hφ hν₂ ℓ] at hu'
  refine ⟨ergBox d ℓ, fun j ↦ u j.1, boxCylinder_null_on_zdMaximizingMeasures_of_gain hφ hℓ
    (fun j ↦ u j.1) (fun j ↦ u' j.1) zero_lt_one fun S hS x x' hout hxW hx'W' ↦ ?_⟩
  rw [← Finset.sum_sdiff hS]
  have hout_le := sum_abs_sub_eq_outside_ergBox_le hd hφ hvar hℓ (S := S \ ergBox d ℓ)
    Finset.sdiff_disjoint (fun v hv ↦ (hout v hv).symm)
  have hin_x := sum_abs_sub_eq_on_ergBox_le hd hφ hvar hℓ (x := x) (x' := u)
    fun v hv ↦ hxW ⟨v, hv⟩
  have hin_x' := sum_abs_sub_eq_on_ergBox_le hd hφ hvar hℓ (x := x') (x' := u')
    fun v hv ↦ hx'W' ⟨v, hv⟩
  have h1 : -(∑ j ∈ S \ ergBox d ℓ, |φ (shift j x) - φ (shift j x')|) ≤
      ∑ j ∈ S \ ergBox d ℓ, (φ (shift j x') - φ (shift j x)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      linarith [(abs_le.mp (le_refl |φ (shift j x) - φ (shift j x')|)).2]
  have h2 : (∑ j ∈ ergBox d ℓ, (φ (shift j u') - φ (shift j u))) -
        (∑ j ∈ ergBox d ℓ, |φ (shift j x') - φ (shift j u')|) -
        (∑ j ∈ ergBox d ℓ, |φ (shift j x) - φ (shift j u)|) ≤
      ∑ j ∈ ergBox d ℓ, (φ (shift j x') - φ (shift j x)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      have ha := (abs_le.mp (le_refl |φ (shift j x') - φ (shift j u')|)).1
      have hb := (abs_le.mp (le_refl |φ (shift j x) - φ (shift j u)|)).2
      linarith
  have hgain_uu' : δ * (ℓ : ℝ) ^ d ≤ ∑ j ∈ ergBox d ℓ, (φ (shift j u') - φ (shift j u)) := by
    rw [Finset.sum_sub_distrib]; dsimp only [δ]; linarith
  dsimp only [C, Bvar] at hℓ_ineq; linarith

/-- Degenerate case of Theorems B and B': if `∫ φ dμ` is identical for all shift-invariant
probability measures `μ`, then the pressure `β ↦ p_φ(β)` is affine on all of `ℝ`, so `φ` has no
freezing phase transition. -/
theorem not_hasFreezingPhaseTransition_of_const_integral
    [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (hconst : ∀ μ₁ ∈ zdInvariantProb A d, ∀ μ₂ ∈ zdInvariantProb A d,
      ∫ x, φ x ∂(μ₁ : Measure _) = ∫ x, φ x ∂(μ₂ : Measure _))
    (βc : ℝ) :
    ¬ HasFreezingPhaseTransition φ βc := by
  intro hfreeze
  have hnot_aff := ((prop_freezing_iff_slant_asymptote hφ βc).mp hfreeze).2 (βc - 1) (by linarith)
  let c : ℝ := ∫ x, φ x ∂(zdUniformMeasure A d)
  refine hnot_aff (isAffineOn_iff.mpr ⟨c, Real.log (Fintype.card A), fun β _ ↦ ?_⟩)
  rw [zdPressureFn_def]
  refine le_antisymm ?_ ?_
  · rw [zdPressure_def]
    refine csSup_le ((zdInvariantProb_nonempty A d).image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩; dsimp only
    rw [integral_const_mul, hconst μ hμ (zdUniformProbMeasure A d)
      (zdUniformProbMeasure_mem_zdInvariantProb A d), coe_zdUniformProbMeasure]
    linarith [zdMeasureEntropy_le_log_card (μ : Measure ((Fin d → ℤ) → A))]
  · have hle := le_zdPressure (φ := fun x ↦ β * φ x) (continuous_const.mul hφ)
      (zdUniformProbMeasure_mem_zdInvariantProb A d)
    rw [coe_zdUniformProbMeasure, zdMeasureEntropy_zdUniformMeasure, integral_const_mul] at hle
    dsimp only [c]; linarith

/-- **Theorem B (`thm:full_support`)**: if `d ≥ 1` and `φ : A^(ℤ^d) → ℝ` is continuous with
`∑ n^{d-1} var_n(φ) < ∞`, then `φ` cannot exhibit a freezing phase transition at any `βc : ℝ`. -/
theorem no_freezing_of_summable_var
    [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (hd : 0 < d) {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (hvar : Summable fun n : ℕ ↦ (n : ℝ) ^ (d - 1) * shiftVar φ n)
    (βc : ℝ) :
    ¬ HasFreezingPhaseTransition φ βc := by
  by_cases hnonconst : ∃ μ₁ ∈ zdInvariantProb A d, ∃ μ₂ ∈ zdInvariantProb A d,
      ∫ x, φ x ∂(μ₁ : Measure _) ≠ ∫ x, φ x ∂(μ₂ : Measure _)
  · intro hfreeze
    obtain ⟨Λ, w, hnull⟩ := exists_boxCylinder_null_on_zdMaximizingMeasures hd hφ hvar hnonconst
    obtain ⟨μ, hμ_zta⟩ := zdZeroTempAccum_nonempty hφ
    have hμ_zero := hnull μ (zdZeroTempAccum_subset_zdMaximizingMeasures hφ hμ_zta)
    have hμ_es : μ ∈ zdEquilibriumStates (fun x ↦ (βc + 1) * φ x) := by
      rw [zdEquilibriumStates_eq_zdZeroTempAccum_of_eq_above hφ
        (hasFreezingPhaseTransition_iff.mp hfreeze).1 (by linarith)]
      exact hμ_zta
    have hvar' : Summable fun n : ℕ ↦ (n : ℝ) ^ (d - 1) * shiftVar (fun x ↦ (βc + 1) * φ x) n :=
      (hvar.mul_left |βc + 1|).congr fun n ↦ by rw [shiftVar_smul hφ (βc + 1) n]; ring
    exact (hasFullSupport_iff.mp
      (hasFullSupport_of_mem_zdEquilibriumStates hd (continuous_const.mul hφ) hvar' hμ_es)
      Λ w).ne' hμ_zero
  · push Not at hnonconst
    exact not_hasFreezingPhaseTransition_of_const_integral hφ hnonconst βc

end ReplacementAndTheoremB

end Papers.arxiv_2504_20881
