module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Gehnen, Kübra Güven, Moritz
   Stocker, "Stealing From the Dragon's Hoard: Online Unbounded Knapsack With Removal",
   arXiv:2509.19914, https://arxiv.org/abs/2509.19914, DOI:
   https://doi.org/10.4230/LIPICS.STACS.2026.43. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19914.Defs
public import Papers.arxiv_2509_19914.ProportionalDet
public import Papers.arxiv_2509_19914.Sylvester
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Online Unbounded Knapsack with Removal

Formalization of Section 3 (`main.tex:404-581`) and the non-strict remark (`main.tex:183`) of
Gehnen, Güven, and Stocker (`arXiv:2509.19914`): the deterministic algorithm `Focus`
(Algorithm 3), the densest-item bound (Lemma 7), the upper bound `S_∞ < 1.69104` (Theorem 2),
and the matching deterministic lower bound `S_∞` (Theorem 3, both strict and non-strict).

## Main definitions

* `Papers.arxiv_2509_19914.focusAlg`: Algorithm 3 (`alg:genalg`, `main.tex:416-429`).

## Main results

* `Papers.arxiv_2509_19914.focusAlg_isPropCompetitive`: `3 / 2`-competitiveness of `Focus` in
  the proportional setting (`main.tex:414`).
* `Papers.arxiv_2509_19914.focusAlg_ge_of_densest`: Lemma 7 (`lemma:densestitem`,
  `main.tex:495-507`).
* `Papers.arxiv_2509_19914.focusAlg_isCompetitive` and `focusAlg_isCompetitive_and_lt`:
  Theorem 2 (`thm:genupper`, `main.tex:509-555`).
* `Papers.arxiv_2509_19914.gen_det_lower_bound` and `gen_det_lower_bound_nonStrict`:
  Theorem 3 (`thm:genlower`, `main.tex:559-581`) and the non-strict extension (`main.tex:183`).
* `Papers.arxiv_2509_19914.focusAlg_competitiveRatio_eq`: exact competitive ratio `S_∞`.
-/

public section

namespace Papers.arxiv_2509_19914

open Filter Topology
open scoped ENNReal

/-! ### Algorithm 3 (`Focus`, `alg:genalg`, `main.tex:416-429`) -/

/-- Single-step transition of Algorithm 3 (`Focus`): pack `fill(x)` if the knapsack is empty or
if `v*(x)` strictly exceeds the current gain; otherwise keep the current knapsack. -/
noncomputable def focusStep (_ : List Item) (K : Multiset Item) (x : Item) : Multiset Item := by
  classical
  exact if K = 0 ∨ totalValue K < x.cumValue then x.fill else K

/-- **Algorithm 3** (`Focus`, `alg:genalg`, `main.tex:416-429`): keeps copies of a single item of
maximal cumulative value `v*(x) = v(x) · ⌊1 / w(x)⌋`. -/
noncomputable def focusAlg : DetAlg where
  step := focusStep
  step_subset _ K x := by
    classical
    unfold focusStep
    split_ifs
    · exact ⟨x.maxCopies, by rw [Item.fill_eq]; exact le_add_of_nonneg_left (Multiset.zero_le K)⟩
    · exact ⟨0, by simp⟩
  step_weight_le _ K x hK := by
    classical
    unfold focusStep
    split_ifs
    · rw [totalWeight_fill]; exact x.cumWeight_le_one
    · exact hK

private theorem focusStep_ge (hist : List Item) (K : Multiset Item) (x : Item) :
    totalValue K ≤ totalValue (focusAlg.step hist K x) ∧
      x.cumValue ≤ totalValue (focusAlg.step hist K x) := by
  classical
  change totalValue K ≤ totalValue (focusStep hist K x) ∧
    x.cumValue ≤ totalValue (focusStep hist K x)
  unfold focusStep
  split_ifs with h
  · rw [totalValue_fill]
    refine ⟨?_, le_rfl⟩
    rcases h with rfl | hlt
    · rw [totalValue_zero]; exact x.cumValue_pos.le
    · exact hlt.le
  · push Not at h
    exact ⟨le_rfl, h.2⟩

private theorem focusAlg_runFrom_ge (hist : List Item) (K : Multiset Item) (I : List Item) :
    totalValue K ≤ totalValue (focusAlg.runFrom hist K I) ∧
      ∀ x ∈ I, x.cumValue ≤ totalValue (focusAlg.runFrom hist K I) := by
  induction I generalizing hist K with
  | nil =>
    rw [DetAlg.runFrom_nil]
    exact ⟨le_rfl, fun _ hx => (List.not_mem_nil hx).elim⟩
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons]
    obtain ⟨hK_step, hx_step⟩ := focusStep_ge hist K x
    obtain ⟨hstep_rec, hxs_rec⟩ := ih (hist ++ [x]) (focusAlg.step hist K x)
    refine ⟨hK_step.trans hstep_rec, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hys
    · exact hx_step.trans hstep_rec
    · exact hxs_rec y hys

/-- `Focus` achieves gain at least the cumulative value `v*(x)` of every item `x ∈ I`. -/
theorem focusAlg_ge_cumValue (I : List Item) {x : Item} (hx : x ∈ I) :
    x.cumValue ≤ totalValue (focusAlg.run I) := by
  rw [DetAlg.run_eq_runFrom]
  exact (focusAlg_runFrom_ge [] 0 I).2 x hx

/-- Remark (`main.tex:414`): on proportional instances, `Focus` achieves at least the gain of
`Simple` and is therefore `3 / 2`-competitive. -/
theorem focusAlg_isPropCompetitive : focusAlg.IsPropCompetitive (3 / 2) := by
  rw [DetAlg.isPropCompetitive_iff]
  refine ⟨by norm_num, fun I hI => ?_⟩
  have hsimple := simpleAlg_isPropCompetitive.bound hI
  have hge : totalValue (simpleAlg.run I) ≤ totalValue (focusAlg.run I) := by
    rcases simpleAlg_run_eq_zero_or_fill I with h0 | ⟨x, hxI, hfill⟩
    · rw [h0, totalValue_zero]
      exact focusAlg.totalValue_run_nonneg I
    · rw [hfill, totalValue_fill]
      exact focusAlg_ge_cumValue I hxI
  linarith

/-! ### Lemma 7 (`lemma:densestitem`, `main.tex:495-507`) -/

/-- **Lemma 7** (`lemma:densestitem`, `main.tex:495-507`): if `A` is a multiset of items in `I`
with total weight at most `1` and `x_d ∈ A` has maximal density in `A`, then `Focus` achieves
gain at least `v(A) · (⌊1 / w(x_d)⌋ / (1 / w(x_d)))` on `I`. -/
theorem focusAlg_ge_of_densest {I : List Item} {A : Multiset Item} {xd : Item}
    (hA_mem : ∀ x ∈ A, x ∈ I) (hA_w : totalWeight A ≤ 1)
    (hxd_mem : xd ∈ A) (hxd_max : ∀ x ∈ A, x.density ≤ xd.density) :
    totalValue A * ((xd.maxCopies : ℝ) / (1 / xd.weight)) ≤ totalValue (focusAlg.run I) := by
  have hvA : totalValue A ≤ xd.density :=
    (totalValue_le_density_mul_totalWeight hxd_max).trans
      (by nlinarith [xd.density_pos])
  have hcum : totalValue A * ((xd.maxCopies : ℝ) / (1 / xd.weight)) ≤ xd.cumValue := by
    rw [← xd.cumWeight_eq_div, xd.cumValue_eq_density_mul_cumWeight]
    exact mul_le_mul_of_nonneg_right hvA xd.cumWeight_pos.le
  exact hcum.trans (focusAlg_ge_cumValue I (hA_mem xd hxd_mem))

/-! ### Theorem 2 (`thm:genupper`, `main.tex:509-555`) -/

private theorem mem_nsmul_iff {α : Type*} {n : ℕ} (hn : n ≠ 0) {S : Multiset α} {x : α} :
    x ∈ n • S ↔ x ∈ S := by
  induction n with
  | zero => exact (hn rfl).elim
  | succ k ih =>
    rw [succ_nsmul, Multiset.mem_add]
    cases k with
    | zero => simp
    | succ j =>
      rw [ih (Nat.succ_ne_zero j)]
      exact or_self_iff

/-- Finite-`N` approximation bound in the proof of Theorem 2 (`main.tex:521-555`): for every
`N ≥ 1` and every instance `I`, `v(Opt(I)) ≤ T_N · v(Focus(I))`. -/
theorem focusAlg_bound_sylvesterApprox (I : List Item) {N : ℕ} (hN : 1 ≤ N) :
    optValue I ≤ sylvesterApprox N * totalValue (focusAlg.run I) := by
  classical
  by_cases hI : I = []
  · subst hI; simp
  obtain ⟨opt, hopt_valid, hopt_val⟩ := exists_optSolution I
  let V : ℝ := optValue I
  have hV_pos : 0 < V := optValue_pos_of_ne_nil hI
  have hTN_pos : 0 < sylvesterApprox N := sylvesterApprox_pos hN
  by_contra hlt
  push Not at hlt
  have halg_lt : totalValue (focusAlg.run I) < V * (sylvesterApprox N)⁻¹ := by
    have hmul := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hTN_pos)
    rwa [mul_comm (sylvesterApprox N), mul_assoc, mul_inv_cancel₀ hTN_pos.ne', mul_one] at hmul
  -- Inductively construct residual multisets `R_m ≤ opt` for `m < N`.
  have hres : ∀ m : ℕ, m < N →
      ∃ R : Multiset Item, R ≤ opt ∧
        V * (1 - sylvesterPartialSum m / sylvesterApprox N) ≤ totalValue R ∧
        totalWeight R ≤ 1 / ((sylvester (m + 1) : ℝ) - 1) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨opt, le_rfl, ?_, ?_⟩
      · simp [hopt_val, V]
      · simp only [zero_add, sylvester_one]
        norm_num
        exact hopt_valid.weight_le_one
    | succ j ih =>
      obtain ⟨R, hR_le, hR_val, hR_w⟩ := ih (by omega)
      have hj1 : 1 ≤ j + 1 := by omega
      have hjN : j + 1 ≤ N := by omega
      have ha_pos : (0 : ℝ) < sylvester (j + 1) := sylvester_pos hj1
      have ha_sub : (0 : ℝ) < (sylvester (j + 1) : ℝ) - 1 := sylvester_sub_one_pos hj1
      have ha_ge2 : 2 ≤ sylvester (j + 1) := sylvester_ge_two hj1
      have hprop2 := sylvesterApprox_prop_two hj1 hjN
      simp only [Nat.add_sub_cancel] at hprop2
      have hfac_pos : 0 < 1 - sylvesterPartialSum j / sylvesterApprox N := by
        by_contra hle
        push Not at hle
        have hcoeff_nn : 0 ≤ (sylvester (j + 1) : ℝ) * ((sylvester (j + 1) : ℝ) - 1) /
            ((sylvester (j + 1) : ℝ) + 1) := by positivity
        have hprod_le : (sylvester (j + 1) : ℝ) * ((sylvester (j + 1) : ℝ) - 1) /
            ((sylvester (j + 1) : ℝ) + 1) *
            (1 - sylvesterPartialSum j / sylvesterApprox N) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hle
        have hinv_pos : 0 < (sylvesterApprox N)⁻¹ := inv_pos.mpr hTN_pos
        linarith
      have hR_ne : R ≠ 0 := by
        intro h0
        rw [h0, totalValue_zero] at hR_val
        have : 0 < V * (1 - sylvesterPartialSum j / sylvesterApprox N) :=
          mul_pos hV_pos hfac_pos
        linarith
      have hR_fin_ne : R.toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hR_ne
        exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
      obtain ⟨y, hy_fin, hy_max⟩ := Finset.exists_max_image R.toFinset Item.density hR_fin_ne
      have hy_mem : y ∈ R := Multiset.mem_toFinset.mp hy_fin
      have hy_w_le : y.weight ≤ 1 / ((sylvester (j + 1) : ℝ) - 1) :=
        (totalWeight_le_of_mem hy_mem).trans hR_w
      -- Build `A = (a_{j+1} - 1) • R` and apply Lemma 7.
      let mult : ℕ := sylvester (j + 1) - 1
      have hmult_ne : mult ≠ 0 := by omega
      have hmult_cast : (mult : ℝ) = (sylvester (j + 1) : ℝ) - 1 := by
        simp only [mult, Nat.cast_sub (show 1 ≤ sylvester (j + 1) by omega), Nat.cast_one]
      let A : Multiset Item := mult • R
      have hA_mem : ∀ x ∈ A, x ∈ I := fun x hx =>
        hopt_valid.mem (Multiset.mem_of_le hR_le ((mem_nsmul_iff hmult_ne).mp hx))
      have hA_w : totalWeight A ≤ 1 := by
        rw [totalWeight_nsmul, hmult_cast]
        have hmul := mul_le_mul_of_nonneg_left hR_w ha_sub.le
        rwa [mul_one_div_cancel ha_sub.ne'] at hmul
      have hyA : y ∈ A := (mem_nsmul_iff hmult_ne).mpr hy_mem
      have hyA_max : ∀ x ∈ A, x.density ≤ y.density := fun x hx =>
        hy_max x (Multiset.mem_toFinset.mpr ((mem_nsmul_iff hmult_ne).mp hx))
      have hdens := focusAlg_ge_of_densest hA_mem hA_w hyA hyA_max
      have hA_val : ((sylvester (j + 1) : ℝ) - 1) *
          (V * (1 - sylvesterPartialSum j / sylvesterApprox N)) ≤ totalValue A := by
        rw [totalValue_nsmul, hmult_cast]
        exact mul_le_mul_of_nonneg_left hR_val ha_sub.le
      -- Show `y.weight > 1 / a_{j+1}`.
      have hy_w_gt : 1 / (sylvester (j + 1) : ℝ) < y.weight := by
        by_contra hle
        push Not at hle
        have hmult_lem : (sylvester (j + 1) : ℝ) / ((sylvester (j + 1) : ℝ) + 1) ≤
            (y.maxCopies : ℝ) / (1 / y.weight) := by
          rw [Item.maxCopies_eq]
          exact div_inv_floor_inv_ge y.weight_pos hle (by omega)
        have hA_nn : 0 ≤ ((sylvester (j + 1) : ℝ) - 1) *
            (V * (1 - sylvesterPartialSum j / sylvesterApprox N)) := by positivity
        have hcomb : ((sylvester (j + 1) : ℝ) - 1) *
            (V * (1 - sylvesterPartialSum j / sylvesterApprox N)) *
            ((sylvester (j + 1) : ℝ) / ((sylvester (j + 1) : ℝ) + 1)) ≤
            totalValue (focusAlg.run I) := by
          calc ((sylvester (j + 1) : ℝ) - 1) *
                (V * (1 - sylvesterPartialSum j / sylvesterApprox N)) *
                ((sylvester (j + 1) : ℝ) / ((sylvester (j + 1) : ℝ) + 1))
              ≤ totalValue A * ((y.maxCopies : ℝ) / (1 / y.weight)) :=
                mul_le_mul hA_val hmult_lem (by positivity) (totalValue_nonneg A)
            _ ≤ totalValue (focusAlg.run I) := hdens
        have heq_lhs : ((sylvester (j + 1) : ℝ) - 1) *
            (V * (1 - sylvesterPartialSum j / sylvesterApprox N)) *
            ((sylvester (j + 1) : ℝ) / ((sylvester (j + 1) : ℝ) + 1)) =
            V * ((sylvester (j + 1) : ℝ) * ((sylvester (j + 1) : ℝ) - 1) /
              ((sylvester (j + 1) : ℝ) + 1) *
              (1 - sylvesterPartialSum j / sylvesterApprox N)) := by ring
        rw [heq_lhs] at hcomb
        have hstrict := mul_lt_mul_of_pos_left hprop2 hV_pos
        linarith
      -- Show `y.value < V / (T_N · (a_{j+1} - 1))`.
      have hy_val_lt : y.value < V * (sylvesterApprox N)⁻¹ * ((sylvester (j + 1) : ℝ) - 1)⁻¹ := by
        have hcopies : mult ≤ y.maxCopies := by
          rw [y.le_maxCopies_iff, hmult_cast]
          have hmul := mul_le_mul_of_nonneg_left hy_w_le ha_sub.le
          rwa [mul_one_div_cancel ha_sub.ne'] at hmul
        have hcopies_cast : ((sylvester (j + 1) : ℝ) - 1) ≤ y.maxCopies := by
          rw [← hmult_cast]; exact Nat.cast_le.mpr hcopies
        have hcum_ge : ((sylvester (j + 1) : ℝ) - 1) * y.value ≤ y.cumValue := by
          rw [Item.cumValue_eq, mul_comm y.value]
          exact mul_le_mul_of_nonneg_right hcopies_cast y.value_pos.le
        have hcum_lt : ((sylvester (j + 1) : ℝ) - 1) * y.value < V * (sylvesterApprox N)⁻¹ := by
          have hyI := hopt_valid.mem (Multiset.mem_of_le hR_le hy_mem)
          exact hcum_ge.trans_lt ((focusAlg_ge_cumValue I hyI).trans_lt halg_lt)
        have hmul := mul_lt_mul_of_pos_right hcum_lt (inv_pos.mpr ha_sub)
        rwa [mul_comm ((sylvester (j + 1) : ℝ) - 1), mul_assoc,
          mul_inv_cancel₀ ha_sub.ne', mul_one] at hmul
      -- Peel `y` from `R` to obtain `R'`.
      obtain ⟨R', hRR'⟩ := Multiset.exists_cons_of_mem hy_mem
      refine ⟨R', (Multiset.le_cons_self R' y).trans (hRR' ▸ hR_le), ?_, ?_⟩
      · have hval_eq : totalValue R' = totalValue R - y.value := by
          rw [hRR', totalValue_cons]; ring
        rw [hval_eq, sylvesterPartialSum_succ]
        have hsub_eq : V * (1 - (sylvesterPartialSum j + ((sylvester (j + 1) : ℝ) - 1)⁻¹) /
            sylvesterApprox N) =
            V * (1 - sylvesterPartialSum j / sylvesterApprox N) -
              V * (sylvesterApprox N)⁻¹ * ((sylvester (j + 1) : ℝ) - 1)⁻¹ := by
          rw [add_div, div_eq_mul_inv ((sylvester (j + 1) : ℝ) - 1)⁻¹]
          ring
        linarith
      · have hw_eq : totalWeight R' = totalWeight R - y.weight := by
          rw [hRR', totalWeight_cons]; ring
        rw [hw_eq, sylvester_succ_sub_one_cast hj1]
        have hfrac : 1 / ((sylvester (j + 1) : ℝ) - 1) - 1 / (sylvester (j + 1) : ℝ) =
            1 / ((sylvester (j + 1) : ℝ) * ((sylvester (j + 1) : ℝ) - 1)) := by
          field_simp [ha_pos.ne', ha_sub.ne']
          ring
        linarith
  -- Apply `m = N - 1` to derive the contradiction with Lemma 6(i).
  obtain ⟨R, hR_le, hR_val, hR_w⟩ := hres (N - 1) (by omega)
  have hN1 : N - 1 + 1 = N := by omega
  rw [hN1] at hR_w
  have ha_pos : (0 : ℝ) < sylvester N := sylvester_pos hN
  have ha_sub : (0 : ℝ) < (sylvester N : ℝ) - 1 := sylvester_sub_one_pos hN
  have ha_ge2 : 2 ≤ sylvester N := sylvester_ge_two hN
  have hprop1 := sylvesterApprox_prop_one hN
  have hfac_pos : 0 < 1 - sylvesterPartialSum (N - 1) / sylvesterApprox N := by
    by_contra hle
    push Not at hle
    have hcoeff_nn : 0 ≤ ((sylvester N : ℝ) - 1) ^ 2 / (sylvester N : ℝ) := by positivity
    have hprod_le : ((sylvester N : ℝ) - 1) ^ 2 / (sylvester N : ℝ) *
        (1 - sylvesterPartialSum (N - 1) / sylvesterApprox N) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hle
    have hinv_pos : 0 < (sylvesterApprox N)⁻¹ := inv_pos.mpr hTN_pos
    linarith
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, totalValue_zero] at hR_val
    have : 0 < V * (1 - sylvesterPartialSum (N - 1) / sylvesterApprox N) :=
      mul_pos hV_pos hfac_pos
    linarith
  have hR_fin_ne : R.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hR_ne
    exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
  obtain ⟨yN, hyN_fin, hyN_max⟩ := Finset.exists_max_image R.toFinset Item.density hR_fin_ne
  have hyN_mem : yN ∈ R := Multiset.mem_toFinset.mp hyN_fin
  have hyN_w_le : yN.weight ≤ 1 / ((sylvester N : ℝ) - 1) :=
    (totalWeight_le_of_mem hyN_mem).trans hR_w
  let mult : ℕ := sylvester N - 1
  have hmult_ne : mult ≠ 0 := by omega
  have hmult_cast : (mult : ℝ) = (sylvester N : ℝ) - 1 := by
    simp only [mult, Nat.cast_sub (show 1 ≤ sylvester N by omega), Nat.cast_one]
  let A : Multiset Item := mult • R
  have hA_mem : ∀ x ∈ A, x ∈ I := fun x hx =>
    hopt_valid.mem (Multiset.mem_of_le hR_le ((mem_nsmul_iff hmult_ne).mp hx))
  have hA_w : totalWeight A ≤ 1 := by
    rw [totalWeight_nsmul, hmult_cast]
    have hmul := mul_le_mul_of_nonneg_left hR_w ha_sub.le
    rwa [mul_one_div_cancel ha_sub.ne'] at hmul
  have hyNA : yN ∈ A := (mem_nsmul_iff hmult_ne).mpr hyN_mem
  have hyNA_max : ∀ x ∈ A, x.density ≤ yN.density := fun x hx =>
    hyN_max x (Multiset.mem_toFinset.mpr ((mem_nsmul_iff hmult_ne).mp hx))
  have hdens := focusAlg_ge_of_densest hA_mem hA_w hyNA hyNA_max
  have hA_val : ((sylvester N : ℝ) - 1) *
      (V * (1 - sylvesterPartialSum (N - 1) / sylvesterApprox N)) ≤ totalValue A := by
    rw [totalValue_nsmul, hmult_cast]
    exact mul_le_mul_of_nonneg_left hR_val ha_sub.le
  have hmult_lem : ((sylvester N : ℝ) - 1) / (sylvester N : ℝ) ≤
      (yN.maxCopies : ℝ) / (1 / yN.weight) := by
    rw [Item.maxCopies_eq]
    have h := div_inv_floor_inv_ge yN.weight_pos (n := mult)
      (by rwa [hmult_cast]) (by omega)
    rw [hmult_cast] at h
    have hadd : ((sylvester N : ℝ) - 1) + 1 = (sylvester N : ℝ) := by ring
    rwa [hadd] at h
  have hcomb : ((sylvester N : ℝ) - 1) *
      (V * (1 - sylvesterPartialSum (N - 1) / sylvesterApprox N)) *
      (((sylvester N : ℝ) - 1) / (sylvester N : ℝ)) ≤ totalValue (focusAlg.run I) := by
    calc ((sylvester N : ℝ) - 1) *
          (V * (1 - sylvesterPartialSum (N - 1) / sylvesterApprox N)) *
          (((sylvester N : ℝ) - 1) / (sylvester N : ℝ))
        ≤ totalValue A * ((yN.maxCopies : ℝ) / (1 / yN.weight)) :=
          mul_le_mul hA_val hmult_lem (by positivity) (totalValue_nonneg A)
      _ ≤ totalValue (focusAlg.run I) := hdens
  have heq_lhs : ((sylvester N : ℝ) - 1) *
      (V * (1 - sylvesterPartialSum (N - 1) / sylvesterApprox N)) *
      (((sylvester N : ℝ) - 1) / (sylvester N : ℝ)) =
      V * (((sylvester N : ℝ) - 1) ^ 2 / (sylvester N : ℝ) *
        (1 - sylvesterPartialSum (N - 1) / sylvesterApprox N)) := by ring
  rw [heq_lhs, hprop1] at hcomb
  linarith

/-- **Theorem 2** (`thm:genupper`, `main.tex:509-555`): `Focus` is `S_∞`-competitive for the
general online unbounded knapsack problem with removal. -/
theorem focusAlg_isCompetitive : focusAlg.IsCompetitive sylvesterSeries := by
  rw [DetAlg.isCompetitive_iff]
  refine ⟨one_le_sylvesterSeries, fun I => ?_⟩
  have htend : Tendsto (fun N : ℕ => sylvesterApprox N * totalValue (focusAlg.run I)) atTop
      (𝓝 (sylvesterSeries * totalValue (focusAlg.run I))) :=
    tendsto_sylvesterApprox.mul_const (totalValue (focusAlg.run I))
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact focusAlg_bound_sylvesterApprox I hN

/-- Combined form of **Theorem 2** (`thm:genupper`, `main.tex:509-511`): `Focus` is
`S_∞`-competitive with `S_∞ < 1.69104`. -/
theorem focusAlg_isCompetitive_and_lt :
    focusAlg.IsCompetitive sylvesterSeries ∧ sylvesterSeries < 1.69104 :=
  ⟨focusAlg_isCompetitive, sylvesterSeries_lt⟩

/-- Competitive ratio form of Theorem 2 (`thm:genupper`, `main.tex:509-555`). -/
theorem focusAlg_competitiveRatio_le :
    focusAlg.competitiveRatio ≤ ENNReal.ofReal sylvesterSeries :=
  DetAlg.competitiveRatio_le_of_isCompetitive focusAlg_isCompetitive

/-- General randomized upper bound of `S_∞` noted in Table 1 (`main.tex:147, 161`), realized
by the deterministic algorithm `Focus` viewed as a point-mass randomized algorithm. -/
theorem focusAlg_rand_isCompetitive :
    RandAlg.IsCompetitive (PMF.pure focusAlg) sylvesterSeries :=
  (RandAlg.isCompetitive_pure_iff focusAlg sylvesterSeries).mpr focusAlg_isCompetitive

/-! ### Theorem 3 (`thm:genlower`, `main.tex:559-581`) and non-strict extension (`main.tex:183`) -/

private theorem list_sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

private theorem exists_first_drop (P : ℕ → Prop) {n : ℕ} (h0 : P 0) (hn : ¬P n) :
    ∃ k < n, P k ∧ ¬P (k + 1) := by
  induction n with
  | zero => exact (hn h0).elim
  | succ m ih =>
    by_cases hm : P m
    · exact ⟨m, Nat.lt_succ_self m, hm, hn⟩
    · obtain ⟨k, hkm, hk, hk1⟩ := ih hm
      exact ⟨k, Nat.lt_trans hkm (Nat.lt_succ_self m), hk, hk1⟩

private theorem multiset_eq_singleton_of_weight_one {S : Multiset Item} {x₀ : Item}
    (hS : totalWeight S ≤ 1) (hx₀ : x₀ ∈ S) (hw : x₀.weight = 1) : S = {x₀} := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx₀
  have hT0 : T = 0 := by
    by_contra hne
    have hTpos : 0 < totalWeight T := totalWeight_pos_of_ne_zero hne
    rw [totalWeight_cons, hw] at hS
    linarith
  simp [hT0]

/-- **Theorem 3 (non-strict version)** (`main.tex:183, 559-581`): no deterministic algorithm for
the general online unbounded knapsack problem with removal can be non-strictly `(c, α)`-competitive
for any `c < S_∞` and `α ≥ 0`. -/
theorem gen_det_lower_bound_nonStrict (A : DetAlg) {c α : ℝ}
    (hc : A.IsNonStrictCompetitive c α) : sylvesterSeries ≤ c := by
  classical
  have hc_ge1 : 1 ≤ c := hc.one_le
  have hα_nn : 0 ≤ α := hc.alpha_nonneg
  suffices h : ∀ ε : ℝ, 0 < ε → sylvesterSeries - ε ≤ c by
    by_contra hlt
    push Not at hlt
    have := h ((sylvesterSeries - c) / 2) (by linarith)
    linarith
  intro ε hε
  -- Step 1: Choose `N ≥ 1` such that `S_∞ - ε / 4 < S_N`.
  have hN_ex : ∃ N : ℕ, 1 ≤ N ∧ sylvesterSeries - ε / 4 < sylvesterPartialSum N := by
    have hev := tendsto_sylvesterPartialSum.eventually
      (Ioi_mem_nhds (show sylvesterSeries - ε / 4 < sylvesterSeries by linarith))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    exact ⟨max 1 N₀, le_max_left _ _, hN₀ (max 1 N₀) (le_max_right _ _)⟩
  obtain ⟨N, hN1, hSN_gt⟩ := hN_ex
  have hSN_ge1 : 1 ≤ sylvesterPartialSum N := one_le_sylvesterPartialSum hN1
  have hSN_pos : 0 < sylvesterPartialSum N := by linarith
  -- Step 2: Choose `δ > 0` such that `S_N / (1 + δ) > S_N - ε / 4`.
  let δ : ℝ := min 1 (ε / (8 * sylvesterPartialSum N))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ_le : δ ≤ ε / (8 * sylvesterPartialSum N) := min_le_right _ _
  have hSN_div : sylvesterSeries - ε / 2 < sylvesterPartialSum N / (1 + δ) := by
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hdiff : sylvesterPartialSum N - sylvesterPartialSum N / (1 + δ) =
        sylvesterPartialSum N * δ / (1 + δ) := by
      field_simp [h1δ_pos.ne']
      ring
    have hbound1 : sylvesterPartialSum N * δ ≤ ε / 8 := by
      have hmul := mul_le_mul_of_nonneg_left hδ_le hSN_pos.le
      have heq : sylvesterPartialSum N * (ε / (8 * sylvesterPartialSum N)) = ε / 8 := by
        field_simp [hSN_pos.ne']
      linarith
    have hbound2 : sylvesterPartialSum N * δ / (1 + δ) ≤ sylvesterPartialSum N * δ :=
      div_le_self (by positivity) (by linarith)
    linarith
  -- Step 3: Choose `M ≥ 1` such that `(1 + δ)^M > S_∞ - ε / 2`.
  let M : ℕ := ⌊sylvesterSeries / δ⌋₊ + 1
  have hM1 : 1 ≤ M := by omega
  have hpowM : sylvesterSeries - ε / 2 < (1 + δ) ^ M := by
    have hbern : 1 + (M : ℝ) * δ ≤ (1 + δ) ^ M := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith) M
      linarith
    have hM_gt : sylvesterSeries / δ < (M : ℝ) := by
      simp only [M, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (sylvesterSeries / δ)
    have hMδ : sylvesterSeries < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM_gt
    linarith
  -- Step 4: Scale values by `L > α` with `α / L ≤ ε / 4`.
  let L : ℝ := max (α + 1) (4 * (α + 1) / ε)
  have hL_gt_α : α + 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  have hα_div_L : α / L ≤ ε / 4 := by
    have hL_ge : 4 * (α + 1) / ε ≤ L := le_max_right _ _
    rw [div_le_iff₀ hL_pos]
    have hmul := mul_le_mul_of_nonneg_left hL_ge (show 0 ≤ ε / 4 by linarith)
    have heq : ε / 4 * (4 * (α + 1) / ε) = α + 1 := by field_simp [hε.ne']
    linarith
  -- Step 5: Define `ε' > 0` and construct the items `x₀` and `x_{i, j}`.
  have haN1_sub : (0 : ℝ) < (sylvester (N + 1) : ℝ) - 1 := sylvester_sub_one_pos (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ε' : ℝ := 1 / ((N : ℝ) * ((sylvester (N + 1) : ℝ) - 1))
  have hε'_pos : 0 < ε' := by positivity
  have hweight_sum : ∑ i ∈ Finset.range N, (1 / (sylvester (i + 1) : ℝ) + ε') = 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_inv : ∑ i ∈ Finset.range N, 1 / (sylvester (i + 1) : ℝ) =
        ∑ k ∈ Finset.Ico 1 (N + 1), (sylvester k : ℝ)⁻¹ := by
      have hbij : Finset.Ico 1 (N + 1) = (Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩ := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨hk1, hkN⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hbij, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [one_div]
    rw [hsum_inv]
    have hrem := inv_sylvester_sub_one_eq (n := N + 1) (by omega)
    have hNε' : (N : ℝ) * ε' = ((sylvester (N + 1) : ℝ) - 1)⁻¹ := by
      simp only [ε']
      field_simp [hN_pos.ne', haN1_sub.ne']
    linarith
  let x₀ : Item := ⟨1, L * sylvesterPartialSum N, zero_lt_one, le_rfl, mul_pos hL_pos hSN_pos⟩
  let xItem : ℕ → ℕ → Item := fun i j =>
    if hi : i < N then
      { weight := 1 / (sylvester (i + 1) : ℝ) + ε'
        value := L * (1 + δ) ^ j / ((sylvester (i + 1) : ℝ) - 1)
        weight_pos := by
          have := sylvester_pos (show 1 ≤ i + 1 by omega)
          positivity
        weight_le_one := by
          have hmem : i ∈ Finset.range N := Finset.mem_range.mpr hi
          have hle := Finset.single_le_sum (s := Finset.range N)
            (f := fun k => 1 / (sylvester (k + 1) : ℝ) + ε')
            (fun k _ => by have := sylvester_pos (show 1 ≤ k + 1 by omega); positivity) hmem
          linarith
        value_pos := by
          have h1δ : 0 < 1 + δ := by linarith
          have hsub := sylvester_sub_one_pos (show 1 ≤ i + 1 by omega)
          positivity }
    else x₀
  let block : ℕ → List Item := fun j => (List.range N).map (fun i => xItem i j)
  let blocksBefore : ℕ → List Item := fun m => ((List.range m).map (fun r => block (r + 1))).flatten
  have hblocksBefore_zero : blocksBefore 0 = [] := by simp [blocksBefore]
  have hblocksBefore_succ : ∀ m : ℕ, blocksBefore (m + 1) = blocksBefore m ++ block (m + 1) := by
    intro m
    simp [blocksBefore, List.range_succ]
  have hblock_w : ∀ j : ℕ, totalWeight (block j : Multiset Item) = 1 := by
    intro j
    rw [totalWeight_ofList, List.map_map, list_sum_map_range]
    have hsum : ∑ i ∈ Finset.range N, (Item.weight ∘ fun i => xItem i j) i =
        ∑ i ∈ Finset.range N, (1 / (sylvester (i + 1) : ℝ) + ε') := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i < N := Finset.mem_range.mp hi
      simp [xItem, hiN]
    rw [hsum, hweight_sum]
  have hblock_v : ∀ j : ℕ,
      totalValue (block j : Multiset Item) = L * (1 + δ) ^ j * sylvesterPartialSum N := by
    intro j
    rw [totalValue_ofList, List.map_map, list_sum_map_range,
      sylvesterPartialSum_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i < N := Finset.mem_range.mp hi
    simp [xItem, hiN, div_eq_mul_inv]
  have hblock_opt : ∀ (I : List Item) (j : ℕ), (∀ y ∈ block j, y ∈ I) →
      L * (1 + δ) ^ j * sylvesterPartialSum N ≤ optValue I := by
    intro I j hsub
    have hvalid : IsValidSolution I (block j : Multiset Item) := by
      rw [isValidSolution_iff]
      exact ⟨fun y hy => hsub y (Multiset.mem_coe.mp hy), (hblock_w j).le⟩
    rw [← hblock_v j]
    exact totalValue_le_optValue hvalid
  -- Step 6: `A` must pack `x₀` on `[x₀]`.
  have hx0_init : x₀ ∈ A.run [x₀] := by
    by_contra hnot
    have hvalid := A.isValidSolution_run [x₀]
    have hrun0 : A.run [x₀] = 0 := by
      by_contra hne
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
      have hy_eq : y = x₀ := List.mem_singleton.mp (hvalid.mem hy)
      exact hnot (hy_eq ▸ hy)
    have hbound := hc.bound [x₀]
    rw [hrun0, totalValue_zero, mul_zero, zero_add] at hbound
    have hopt0 : L * sylvesterPartialSum N ≤ optValue [x₀] := by
      simpa [x₀] using totalValue_le_optValue (I := [x₀])
        (isValidSolution_singleton List.mem_cons_self)
    nlinarith
  -- Step 7: Case split on whether `A` still holds `x₀` after all `M` blocks.
  by_cases hkeep : x₀ ∈ A.run (x₀ :: blocksBefore M)
  · -- Case A: `A` never removes `x₀`.
    have hrun_eq : A.run (x₀ :: blocksBefore M) = {x₀} :=
      multiset_eq_singleton_of_weight_one (A.isValidSolution_run _).weight_le_one hkeep rfl
    have hM_sub : ∀ y ∈ block M, y ∈ x₀ :: blocksBefore M := by
      intro y hy
      have hM_eq : M = (M - 1) + 1 := by omega
      rw [hM_eq, hblocksBefore_succ]
      exact List.mem_cons_of_mem x₀ (List.mem_append_right _ hy)
    have hopt_M := hblock_opt (x₀ :: blocksBefore M) M hM_sub
    have hcomp := hc.bound (x₀ :: blocksBefore M)
    rw [hrun_eq, totalValue_singleton] at hcomp
    have hcomp' : L * (1 + δ) ^ M * sylvesterPartialSum N ≤
        c * (L * sylvesterPartialSum N) + α := hopt_M.trans hcomp
    have hLSN_pos : 0 < L * sylvesterPartialSum N := mul_pos hL_pos hSN_pos
    have hdiv : (1 + δ) ^ M ≤ c + α / (L * sylvesterPartialSum N) := by
      have hmul := mul_le_mul_of_nonneg_right hcomp' (inv_pos.mpr hLSN_pos).le
      have hl : L * (1 + δ) ^ M * sylvesterPartialSum N * (L * sylvesterPartialSum N)⁻¹ =
          (1 + δ) ^ M := by field_simp [hL_pos.ne', hSN_pos.ne']
      have hr : (c * (L * sylvesterPartialSum N) + α) * (L * sylvesterPartialSum N)⁻¹ =
          c + α / (L * sylvesterPartialSum N) := by field_simp [hL_pos.ne', hSN_pos.ne']
      linarith
    have hα_le : α / (L * sylvesterPartialSum N) ≤ α / L :=
      div_le_div_of_nonneg_left hα_nn hL_pos (by nlinarith)
    linarith
  · -- Case B: `A` removes `x₀` at some block `j + 1` (`0 ≤ j < M`) and item `i` (`0 ≤ i < N`).
    obtain ⟨j, hjM, hj_in, hj_out⟩ :=
      exists_first_drop (fun m => x₀ ∈ A.run (x₀ :: blocksBefore m))
        (by simpa [hblocksBefore_zero] using hx0_init) hkeep
    let P : List Item := x₀ :: blocksBefore j
    have hP_next : x₀ :: blocksBefore (j + 1) = P ++ block (j + 1) := by
      simp [P, hblocksBefore_succ]
    rw [hP_next] at hj_out
    have hlen_block : (block (j + 1)).length = N := by simp [block]
    obtain ⟨i, hiN, hi_in, hi_out⟩ :=
      exists_first_drop (fun r => x₀ ∈ A.run (P ++ (block (j + 1)).take r)) (n := N)
        (by simpa using hj_in)
        (by rwa [← hlen_block, List.take_length])
    let Q : List Item := P ++ (block (j + 1)).take i
    have hi_lt_len : i < (block (j + 1)).length := by omega
    let y : Item := xItem i (j + 1)
    have hget : (block (j + 1))[i]'hi_lt_len = y := by
      simp [block, y]
    have hQ_step : P ++ (block (j + 1)).take (i + 1) = Q ++ [y] := by
      rw [List.take_succ_eq_append_getElem hi_lt_len, hget, ← List.append_assoc]
    rw [hQ_step] at hi_out
    have hQ_eq : A.run Q = {x₀} :=
      multiset_eq_singleton_of_weight_one (A.isValidSolution_run Q).weight_le_one hi_in rfl
    -- Bound `A`'s gain on `Q ++ [y]` by `L · (1 + δ)^(j + 1)`.
    have hQy_run : A.run (Q ++ [y]) = A.step Q {x₀} y := by
      rw [DetAlg.run_append_singleton, hQ_eq]
    obtain ⟨k, hk⟩ := A.step_subset Q {x₀} y
    have hS'_le_rep : A.run (Q ++ [y]) ≤ Multiset.replicate k y := by
      rw [hQy_run]
      have hnot : x₀ ∉ A.step Q {x₀} y := by rwa [← hQy_run]
      rw [Multiset.le_iff_count]
      intro z
      by_cases hzx : z = x₀
      · subst hzx
        rw [Multiset.count_eq_zero.mpr hnot]
        exact Nat.zero_le _
      · have hle_cnt := Multiset.le_iff_count.mp hk z
        rw [Multiset.count_add, Multiset.count_singleton] at hle_cnt
        simpa only [hzx, ↓reduceIte, zero_add] using hle_cnt
    have hS'_val_le_cum : totalValue (A.run (Q ++ [y])) ≤ y.cumValue := by
      have hcard_le : (A.run (Q ++ [y])).card ≤ y.maxCopies := by
        have honly_y : ∀ z ∈ A.run (Q ++ [y]), z = y := fun z hz =>
          (Multiset.mem_replicate.mp (Multiset.mem_of_le hS'_le_rep hz)).2
        have hcard_w : ((A.run (Q ++ [y])).card : ℝ) * y.weight ≤ 1 :=
          (card_mul_le_totalWeight (fun z hz => by rw [honly_y z hz])).trans
            (A.isValidSolution_run (Q ++ [y])).weight_le_one
        exact y.le_maxCopies_iff.mpr hcard_w
      have hval_card : totalValue (A.run (Q ++ [y])) ≤ ((A.run (Q ++ [y])).card : ℝ) * y.value :=
        totalValue_le_card_mul fun z hz => by
          rw [(Multiset.mem_replicate.mp (Multiset.mem_of_le hS'_le_rep hz)).2]
      rw [Item.cumValue_eq, mul_comm y.value]
      exact hval_card.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) y.value_pos.le)
    have hy_maxCopies_le : y.maxCopies ≤ sylvester (i + 1) - 1 := by
      have hlt : y.maxCopies < sylvester (i + 1) := by
        refine y.maxCopies_lt_of_inv_lt_weight
          (Nat.lt_of_lt_of_le (by omega : 0 < 2) (sylvester_ge_two (by omega))) ?_
        simp only [y, xItem, hiN, ↓reduceDIte]
        linarith
      omega
    have hy_cum_le : y.cumValue ≤ L * (1 + δ) ^ (j + 1) := by
      rw [Item.cumValue_eq]
      have hsub_pos := sylvester_sub_one_pos (show 1 ≤ i + 1 by omega)
      have hcast : (y.maxCopies : ℝ) ≤ (sylvester (i + 1) : ℝ) - 1 := by
        have h1 : 1 ≤ sylvester (i + 1) := le_trans (by omega) (sylvester_ge_two (by omega))
        have hc' : (y.maxCopies : ℝ) ≤ ((sylvester (i + 1) - 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hy_maxCopies_le
        rwa [Nat.cast_sub h1, Nat.cast_one] at hc'
      have hy_val : y.value = L * (1 + δ) ^ (j + 1) / ((sylvester (i + 1) : ℝ) - 1) := by
        simp [y, xItem, hiN]
      rw [hy_val]
      have h1δ : 0 < 1 + δ := by linarith
      calc L * (1 + δ) ^ (j + 1) / ((sylvester (i + 1) : ℝ) - 1) * (y.maxCopies : ℝ)
          ≤ L * (1 + δ) ^ (j + 1) / ((sylvester (i + 1) : ℝ) - 1) *
              ((sylvester (i + 1) : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hcast (by positivity)
        _ = L * (1 + δ) ^ (j + 1) := div_mul_cancel₀ _ hsub_pos.ne'
    have hA_gain_le : totalValue (A.run (Q ++ [y])) ≤ L * (1 + δ) ^ (j + 1) :=
      hS'_val_le_cum.trans hy_cum_le
    -- Lower-bound `optValue (Q ++ [y])` by `L · (1 + δ)^j · S_N`.
    have hopt_ge : L * (1 + δ) ^ j * sylvesterPartialSum N ≤ optValue (Q ++ [y]) := by
      cases j with
      | zero =>
        simp only [pow_zero, mul_one]
        have hx0_mem : x₀ ∈ Q ++ [y] :=
          List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
        simpa [x₀] using totalValue_le_optValue (I := Q ++ [y])
          (isValidSolution_singleton hx0_mem)
      | succ j' =>
        refine hblock_opt (Q ++ [y]) (j' + 1) fun z hz => ?_
        apply List.mem_append_left [y]
        apply List.mem_append_left ((block (j' + 1 + 1)).take i)
        simp only [P, hblocksBefore_succ]
        exact List.mem_cons_of_mem x₀ (List.mem_append_right _ hz)
    have hcomp := hc.bound (Q ++ [y])
    have hcomp' : L * (1 + δ) ^ j * sylvesterPartialSum N ≤
        c * (L * (1 + δ) ^ (j + 1)) + α :=
      hopt_ge.trans (hcomp.trans (by
        linarith [mul_le_mul_of_nonneg_left hA_gain_le (by linarith : 0 ≤ c)]))
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hpow_ge1 : (1 : ℝ) ≤ (1 + δ) ^ (j + 1) := one_le_pow₀ (by linarith)
    have hdenom_pos : 0 < L * (1 + δ) ^ (j + 1) := by positivity
    have hdiv : sylvesterPartialSum N / (1 + δ) ≤ c + α / (L * (1 + δ) ^ (j + 1)) := by
      have hmul := mul_le_mul_of_nonneg_right hcomp' (inv_pos.mpr hdenom_pos).le
      have hl : L * (1 + δ) ^ j * sylvesterPartialSum N * (L * (1 + δ) ^ (j + 1))⁻¹ =
          sylvesterPartialSum N / (1 + δ) := by
        rw [pow_succ]
        field_simp [hL_pos.ne', h1δ_pos.ne']
      have hr : (c * (L * (1 + δ) ^ (j + 1)) + α) * (L * (1 + δ) ^ (j + 1))⁻¹ =
          c + α / (L * (1 + δ) ^ (j + 1)) := by
        field_simp [hL_pos.ne', h1δ_pos.ne']
      linarith
    have hα_le : α / (L * (1 + δ) ^ (j + 1)) ≤ α / L :=
      div_le_div_of_nonneg_left hα_nn hL_pos (by nlinarith)
    linarith

/-- **Theorem 3** (`thm:genlower`, `main.tex:559-581`): no deterministic algorithm for the
general online unbounded knapsack problem with removal can be `c`-competitive for `c < S_∞`. -/
theorem gen_det_lower_bound (A : DetAlg) {c : ℝ} (hc : A.IsCompetitive c) :
    sylvesterSeries ≤ c :=
  gen_det_lower_bound_nonStrict A hc.toIsNonStrictCompetitive

/-- Competitive ratio form of Theorem 3 (`thm:genlower`, `main.tex:559-581`). -/
theorem gen_det_competitiveRatio_ge (A : DetAlg) :
    ENNReal.ofReal sylvesterSeries ≤ A.competitiveRatio :=
  DetAlg.le_competitiveRatio_of_forall fun _ hc => gen_det_lower_bound A hc

/-- Exact competitive ratio of `Focus` in the general setting: `S_∞`. -/
theorem focusAlg_competitiveRatio_eq :
    focusAlg.competitiveRatio = ENNReal.ofReal sylvesterSeries :=
  le_antisymm focusAlg_competitiveRatio_le (gen_det_competitiveRatio_ge focusAlg)

/-! ### Non-vacuity witness on a non-degenerate general instance -/

/-- Non-vacuity witness confirming the general knapsack model and `Focus` are jointly inhabited
on a non-proportional multi-item instance with distinct densities. -/
theorem nonvacuity_general :
    ∃ I : List Item, I.length = 2 ∧ (∃ x ∈ I, ¬x.IsProportional) ∧
      3 ≤ optValue I ∧ 0 < totalValue (focusAlg.run I) := by
  let x₁ : Item := ⟨2 / 3, 3, by norm_num, by norm_num, by norm_num⟩
  let x₂ : Item := ⟨1 / 3, 2, by norm_num, by norm_num, by norm_num⟩
  refine ⟨[x₁, x₂], rfl, ⟨x₁, List.mem_cons_self, ?_⟩, ?_, ?_⟩
  · rw [Item.isProportional_iff]
    norm_num [x₁]
  · have hvalid : IsValidSolution [x₁, x₂] {x₁} := isValidSolution_singleton List.mem_cons_self
    simpa [x₁] using totalValue_le_optValue hvalid
  · have hge := focusAlg_ge_cumValue [x₁, x₂] (x := x₁) List.mem_cons_self
    exact x₁.cumValue_pos.trans_le hge

end Papers.arxiv_2509_19914
