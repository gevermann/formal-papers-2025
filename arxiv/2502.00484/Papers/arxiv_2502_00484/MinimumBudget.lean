module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Gourvès, Michael Lampis, Nikolaos
   Melissinos, Aris Pagourtzis, "Satisfactory Budget Division", arXiv:2502.00484,
   https://arxiv.org/abs/2502.00484. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00484.Defs
public import Papers.arxiv_2502_00484.GuaranteedFraction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Minimum Universal Total Budget Bounds and Tightness

This module formalizes the universal total-budget upper bounds and asymptotic/exact tightness
constructions from Section 5 (`\label{sec:min_tot_bud}`, `techreport.tex:1166-1425`, Table 4) of
Gourvès, Lampis, Melissinos, and Pagourtzis (`arXiv:2502.00484`):

* **Theorem 8** (`techreport.tex:1288-1348`): `uniformTwoDiv_satisfiesAll_half`,
  `exists_tight_instance_minBudget_half_ge`, and `minBudget_half_universal_and_lower` — when
  `τ = m / 2`, the uniform solution `x_j = 2 / m` (total budget `2`) satisfies all agents of every
  instance, and for every `m ≥ 1` there exists a tight instance with `m` projects whose minimum
  total budget to satisfy all agents is at least `2 - 6 / m`.
* **Theorem 10** (`techreport.tex:1377-1393`): `uniformHalf_satisfiesAll_allButOne`,
  `exists_tight_instance_minBudget_allButOne_ge`, and `minBudget_allButOne_universal_and_lower` —
  when `τ = m - 1`, the uniform solution `x_j = 1 / 2` (total budget `m / 2`) satisfies all agents
  of every instance, and for every `m ≥ 1` there exists a tight instance with `m` projects whose
  minimum total budget to satisfy all agents is at least `m / 2 - 1 / (2m)`.
* **Section 5.3 Extreme Values** (`techreport.tex:1417-1425`, Table 4):
  `exists_tight_instance_not_satisfiesAll_one_of_budget_lt_one` (tightness of universal budget `1`
  when `τ = 1`), `colMaxAlloc_optimal_all` (exact minimum-budget solution `x_j = max_i d^i_j` for
  a single instance when `τ = m`), and `minBudget_all_universal_and_tight` (universal solution
  `x_j = 1` of total budget `m` and tight `m`-agent instance requiring total budget `m`).

The single-instance NP-hardness and polynomial-time complexity results of Section 5 (Theorems 7, 9,
11, and `τ = m` polynomial-time computability) are formalized in `Hardness.lean`.
-/

public section

namespace Papers.arxiv_2502_00484

/-! ### Section 5.1: Theorem 8 (`τ = m / 2`, universal budget `2` and `2 - 6 / m` lower bound) -/

/-- The uniform allocation `x_j = 2 / m` for all `j ∈ Fin m` (`techreport.tex:1288`). -/
noncomputable def uniformTwoDivAlloc (m : ℕ) : Fin m → ℝ :=
  fun _ => (2 : ℝ) / (m : ℝ)

/-- **Theorem 8 (upper bound)** (`techreport.tex:1288-1298`): when `τ = m / 2` and `m ≥ 1`, the
uniform allocation `x_j = 2 / m` is nonnegative, has total budget `2`, and satisfies all agents of
every instance `I : BudgetDivisionInstance n m`. -/
theorem uniformTwoDiv_satisfiesAll_half {n m : ℕ} (hm : 0 < m) (I : BudgetDivisionInstance n m) :
    IsAllocation (uniformTwoDivAlloc m) ∧
      totalBudget (uniformTwoDivAlloc m) = 2 ∧
      I.SatisfiesAll ((m : ℝ) / 2) (uniformTwoDivAlloc m) := by
  classical
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨fun _ => by unfold uniformTwoDivAlloc; positivity, ?_, fun i => ?_⟩
  · rw [totalBudget_eq_sum]
    simp [uniformTwoDivAlloc]
    field_simp
  · by_contra hunsat
    rw [BudgetDivisionInstance.satisfies_iff_covers, covers_iff] at hunsat
    push Not at hunsat
    let U := Finset.univ.filter fun j : Fin m => uniformTwoDivAlloc m j < I.demand i j
    have hpart := coverCount_add_card_lt (uniformTwoDivAlloc m) (I.demand i)
    have hU_gt : (m : ℝ) / 2 < (U.card : ℝ) := by
      have hpart_r : (coverCount (uniformTwoDivAlloc m) (I.demand i) : ℝ) + (U.card : ℝ) = m := by
        exact_mod_cast hpart
      linarith
    have hU_ne : U.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (U.card : ℝ) := by linarith
      exact_mod_cast this)
    have hsum_gt : 1 < ∑ j : Fin m, I.demand i j := by
      calc
        (1 : ℝ) = ((m : ℝ) / 2) * (2 / (m : ℝ)) := by field_simp
        _ < (U.card : ℝ) * (2 / (m : ℝ)) :=
          mul_lt_mul_of_pos_right hU_gt (by positivity)
        _ = ∑ _j ∈ U, uniformTwoDivAlloc m ⟨0, hm⟩ := by simp [uniformTwoDivAlloc]
        _ < ∑ j ∈ U, I.demand i j :=
          Finset.sum_lt_sum_of_nonempty hU_ne fun j hj => (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin m, I.demand i j :=
          Finset.sum_le_univ_sum_of_nonneg fun j => I.demand_nonneg i j
    linarith [I.sum_demand_le_one i]

/-- Core even-`m` grid construction for Theorem 8 (`techreport.tex:1313-1347`): for `m = 2k` with
`k ≥ 2`, the tight instance containing every discretized demand vector `(d_1 / m^2, ..., d_m / m^2)`
with `d_j ∈ ℕ` and `∑ j, d_j = m^2` forces every satisfying allocation to spend more than
`2 - 5 / m` (and at least `19 / 16` when `k = 2`, i.e. `m = 4`). -/
private lemma exists_even_grid_instance_lower (k : ℕ) (hk : 2 ≤ k) :
    ∃ (n : ℕ) (I : BudgetDivisionInstance n (2 * k)),
      0 < n ∧ I.IsTight ∧
      ∀ x : Fin (2 * k) → ℝ, IsAllocation x →
        I.SatisfiesAll (((2 * k : ℕ) : ℝ) / 2) x →
          (2 : ℝ) - 5 / ((2 * k : ℕ) : ℝ) ≤ totalBudget x ∧
            (k = 2 → (19 : ℝ) / 16 ≤ totalBudget x) := by
  classical
  let m : ℕ := 2 * k
  have hm_def : m = 2 * k := rfl
  have hm_pos : 0 < m := by omega
  have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by positivity
  let S : Finset (Fin m → Fin (m ^ 2 + 1)) :=
    Finset.univ.filter fun d => (∑ j : Fin m, (d j).val) = m ^ 2
  let d₀ : Fin m → Fin (m ^ 2 + 1) :=
    fun j => if j = ⟨0, hm_pos⟩ then ⟨m ^ 2, Nat.lt_succ_self _⟩ else ⟨0, Nat.zero_lt_succ _⟩
  have hd₀ : d₀ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hrew : ∀ j : Fin m, (d₀ j).val = if j = ⟨0, hm_pos⟩ then m ^ 2 else 0 := by
      intro j
      dsimp [d₀]
      split_ifs <;> rfl
    simp [hrew]
  let n : ℕ := S.card
  have hn_pos : 0 < n := Finset.card_pos.mpr ⟨d₀, hd₀⟩
  let enum : Fin n ≃ {d // d ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let I : BudgetDivisionInstance n m :=
    { demand := fun i j => (((enum i).1 j).val : ℝ) / ((m ^ 2 : ℕ) : ℝ)
      demand_nonneg := fun _ _ => by positivity
      sum_demand_le_one := fun i => by
        rw [← Finset.sum_div]
        have hsum : (∑ j : Fin m, ((enum i).1 j).val) = m ^ 2 :=
          (Finset.mem_filter.mp (enum i).2).2
        have hsum_r : (∑ j : Fin m, (((enum i).1 j).val : ℝ)) = ((m ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hsum
        rw [hsum_r, div_self hm2_pos.ne'] }
  have htight : I.IsTight := by
    intro i
    dsimp [I]
    rw [← Finset.sum_div]
    have hsum : (∑ j : Fin m, ((enum i).1 j).val) = m ^ 2 :=
      (Finset.mem_filter.mp (enum i).2).2
    have hsum_r : (∑ j : Fin m, (((enum i).1 j).val : ℝ)) = ((m ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hsum
    rw [hsum_r, div_self hm2_pos.ne']
  refine ⟨n, I, hn_pos, htight, ?_⟩
  intro x hx hsat
  -- Step 1: Round `x` down to `z = I.roundToDemands x`, so each `z j = c j / m^2` with `c j ∈ ℕ`.
  let z := I.roundToDemands x
  have hz_le : totalBudget z ≤ totalBudget x := I.totalBudget_roundToDemands_le hx
  have hz_sat : I.SatisfiesAll ((m : ℝ) / 2) z :=
    fun i => (I.satisfies_roundToDemands_iff hx i).mpr (hsat i)
  have hgrid : ∀ j : Fin m, ∃ c : ℕ, c ≤ m ^ 2 ∧ z j = (c : ℝ) / ((m ^ 2 : ℕ) : ℝ) := by
    intro j
    rcases I.roundToDemands_isDemandOrZero x j with h0 | ⟨i, hi⟩
    · exact ⟨0, Nat.zero_le _, by simp [z, h0]⟩
    · refine ⟨((enum i).1 j).val, Nat.le_of_lt_succ ((enum i).1 j).isLt, hi⟩
  choose c hc_le hzc using hgrid
  -- Step 2: Sort `c : Fin m → ℕ` in nondecreasing order via `Tuple.sort c : Equiv.Perm (Fin m)`.
  let σ : Equiv.Perm (Fin m) := Tuple.sort c
  let a : Fin m → ℕ := c ∘ σ
  have ha_mono : Monotone a := Tuple.monotone_sort c
  have hbudget_z : totalBudget z = ((∑ t : Fin m, a t : ℕ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) := by
    rw [totalBudget_eq_sum, ← Equiv.sum_comp σ]
    simp only [hzc, ← Finset.sum_div, a, Function.comp_apply, Nat.cast_sum]
  -- Step 3: The sum of the `k + 1` smallest coordinates `a 0, ..., a k` is at least `m^2 - k`.
  let first : Finset (Fin m) := Finset.univ.filter fun t : Fin m => t.val ≤ k
  have hfirst_card : first.card = k + 1 := by
    have hbij : first.card = (Finset.range (k + 1)).card := by
      refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht
        have := (Finset.mem_filter.mp ht).2
        exact Finset.mem_range.mpr (by omega)
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro r hr
        have hr_lt : r < k + 1 := Finset.mem_range.mp hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    simpa using hbij
  have hfirst_sum : m ^ 2 - k ≤ ∑ t ∈ first, a t := by
    by_contra hlt
    push Not at hlt
    have hle : (∑ t ∈ first, a t) + (k + 1) ≤ m ^ 2 := by
      have hk_le : k + 1 ≤ m ^ 2 := by dsimp [m]; nlinarith
      omega
    let rem : ℕ := m ^ 2 - ((∑ t ∈ first, a t) + (k + 1))
    let tk : Fin m := ⟨k, by omega⟩
    let d_sorted : Fin m → ℕ := fun t =>
      if t.val < k then a t + 1
      else if t = tk then a t + 1 + rem
      else 0
    have hd_sum_sorted : ∑ t : Fin m, d_sorted t = m ^ 2 := by
      have htk_mem : tk ∈ first := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      have hzero : ∀ t : Fin m, t ∉ first → d_sorted t = 0 := by
        intro t ht
        have hgt : k < t.val := by
          simp only [first, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
          exact ht
        have hne : t ≠ tk := fun h => by subst h; simp [tk] at hgt
        simp [d_sorted, show ¬ t.val < k by omega, hne]
      rw [← Finset.sum_subset (Finset.subset_univ first) (fun t _ ht => hzero t ht),
        ← Finset.add_sum_erase _ _ htk_mem]
      have herase :
          ∑ t ∈ first.erase tk, d_sorted t = ∑ t ∈ first.erase tk, (a t + 1) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : t ≠ tk := (Finset.mem_erase.mp ht).1
        have hle_k : t.val ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2
        have hlt_k : t.val < k := Nat.lt_of_le_of_ne hle_k fun hv => hne (Fin.ext hv)
        simp [d_sorted, hlt_k]
      have htk_val : d_sorted tk = a tk + 1 + rem := by simp [d_sorted, tk]
      rw [htk_val, herase]
      have hcard_er : (first.erase tk).card = k := by
        rw [Finset.card_erase_of_mem htk_mem, hfirst_card]
        simp
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcard_er]
      have hsum_a : a tk + ∑ t ∈ first.erase tk, a t = ∑ t ∈ first, a t :=
        Finset.add_sum_erase first a htk_mem
      omega
    let d_orig : Fin m → ℕ := d_sorted ∘ σ.symm
    have hd_sum : ∑ j : Fin m, d_orig j = m ^ 2 := by
      dsimp [d_orig]
      rw [Equiv.sum_comp σ.symm]
      exact hd_sum_sorted
    have hd_le : ∀ j : Fin m, d_orig j ≤ m ^ 2 :=
      fun j => hd_sum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    let dfin : Fin m → Fin (m ^ 2 + 1) := fun j => ⟨d_orig j, Nat.lt_succ_of_le (hd_le j)⟩
    have hdfin : dfin ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_sum⟩
    let idx : Fin n := enum.symm ⟨dfin, hdfin⟩
    have hidx_eq : (enum idx).1 = dfin := congrArg Subtype.val (enum.apply_symm_apply ⟨dfin, hdfin⟩)
    -- Agent `idx` fails on all `k + 1` projects `σ '' first`.
    have hsat_idx := hz_sat idx
    rw [BudgetDivisionInstance.satisfies_iff_covers, covers_half_iff] at hsat_idx
    have hpart := coverCount_add_card_lt z (I.demand idx)
    have hbad :
        (first.map σ.toEmbedding) ⊆
          Finset.univ.filter (fun j : Fin m => z j < I.demand idx j) := by
      intro j hj
      rcases Finset.mem_map.mp hj with ⟨t, ht, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change z (σ t) < I.demand idx (σ t)
      rw [hzc (σ t)]
      dsimp [I]
      rw [hidx_eq]
      refine div_lt_div_of_pos_right ?_ hm2_pos
      change (a t : ℝ) < ((d_sorted (σ.symm (σ t)) : ℕ) : ℝ)
      rw [Equiv.symm_apply_apply]
      refine Nat.cast_lt.mpr ?_
      have htle : t.val ≤ k := (Finset.mem_filter.mp ht).2
      dsimp [d_sorted]
      by_cases hlt_k : t.val < k
      · simp [hlt_k]
      · have heq : t = tk := Fin.ext (by dsimp [tk]; omega)
        rw [ite_eq_right hlt_k, ite_eq_left heq]
        omega
    have hbad_card : k + 1 ≤ (Finset.univ.filter fun j : Fin m => z j < I.demand idx j).card := by
      calc
        k + 1 = (first.map σ.toEmbedding).card := by rw [Finset.card_map, hfirst_card]
        _ ≤ _ := Finset.card_le_card hbad
    omega
  -- Step 4: Deduce both `k = 2 → 19 / 16 ≤ totalBudget x` and `2 - 5 / m ≤ totalBudget x`.
  let zr : Fin m → ℝ := fun t => (a t : ℝ) / ((m ^ 2 : ℕ) : ℝ)
  have hzr_mono : Monotone zr :=
    fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr (ha_mono h)) hm2_pos.le
  have hsum_zr : ∑ t : Fin m, zr t = totalBudget z := by
    simp only [zr, ← Finset.sum_div, hbudget_z, Nat.cast_sum]
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hfirst_zr : (1 : ℝ) - 1 / (2 * (m : ℝ)) ≤ ∑ t ∈ first, zr t := by
    have hnat : ((m ^ 2 - k : ℕ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) ≤ ∑ t ∈ first, zr t := by
      simp only [zr, ← Finset.sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hfirst_sum) hm2_pos.le
    refine le_trans ?_ hnat
    have hk_le : k ≤ m ^ 2 := by dsimp [m]; nlinarith
    rw [Nat.cast_sub hk_le]
    have hm_eq : (m : ℝ) = 2 * (k : ℝ) := by dsimp [m]; push_cast; ring
    have hcalc : (1 : ℝ) - 1 / (2 * (m : ℝ)) =
        (((m ^ 2 : ℕ) : ℝ) - (k : ℝ)) / ((m ^ 2 : ℕ) : ℝ) := by
      push_cast
      rw [hm_eq]
      have hkr : (k : ℝ) ≠ 0 := by positivity
      field_simp
    exact hcalc.le
  refine ⟨?_, ?_⟩
  · -- General bound `2 - 5 / m ≤ totalBudget x` (`techreport.tex:1339-1347`).
    refine le_trans ?_ hz_le
    by_contra hlt
    push Not at hlt
    have hinv_pos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hmr
    have h12m : 1 / (2 * (m : ℝ)) = (1 / 2) * (m : ℝ)⁻¹ := by ring
    have h2m : 2 / (m : ℝ) = 2 * (m : ℝ)⁻¹ := by ring
    have h4m : 4 / (m : ℝ) = 4 * (m : ℝ)⁻¹ := by ring
    have h5m : 5 / (m : ℝ) = 5 * (m : ℝ)⁻¹ := by ring
    let tail : Finset (Fin m) := Finset.univ.filter fun t : Fin m => k + 1 ≤ t.val
    have hdisj : Disjoint first tail := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : first ∪ tail = Finset.univ := by
      ext t
      simp only [first, tail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    have hsplit1 : (∑ t ∈ first, zr t) + (∑ t ∈ tail, zr t) = totalBudget z := by
      rw [← Finset.sum_union hdisj, hunion, hsum_zr]
    have htail_lt : ∑ t ∈ tail, zr t < 1 - 2 / (m : ℝ) := by
      linarith
    have htail_card : tail.card = k - 1 := by
      have h := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hfirst_card, Finset.card_univ, Fintype.card_fin] at h
      omega
    let t1 : Fin m := ⟨k - 1, by omega⟩
    let t2 : Fin m := ⟨k, by omega⟩
    have htail_ge1 : (tail.card : ℝ) * zr t1 ≤ ∑ t ∈ tail, zr t := by
      calc
        (tail.card : ℝ) * zr t1 = ∑ _t ∈ tail, zr t1 := by simp
        _ ≤ ∑ t ∈ tail, zr t := Finset.sum_le_sum fun t ht => by
          have := (Finset.mem_filter.mp ht).2
          exact hzr_mono (show t1 ≤ t from Fin.le_def.mpr (by dsimp [t1]; omega))
    have htail_ge2 : (tail.card : ℝ) * zr t2 ≤ ∑ t ∈ tail, zr t := by
      calc
        (tail.card : ℝ) * zr t2 = ∑ _t ∈ tail, zr t2 := by simp
        _ ≤ ∑ t ∈ tail, zr t := Finset.sum_le_sum fun t ht => by
          have := (Finset.mem_filter.mp ht).2
          exact hzr_mono (show t2 ≤ t from Fin.le_def.mpr (by dsimp [t2]; omega))
    have hmid_lt : zr t1 + zr t2 < 4 / (m : ℝ) := by
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < k - 1 by omega)
      have hmul : ((k - 1 : ℕ) : ℝ) * (zr t1 + zr t2) < ((k - 1 : ℕ) : ℝ) * (4 / (m : ℝ)) := by
        have h1 : ((k - 1 : ℕ) : ℝ) * (zr t1 + zr t2) ≤ 2 * ∑ t ∈ tail, zr t := by
          rw [← htail_card]
          linarith
        have heq : 2 * (1 - 2 / (m : ℝ)) = ((k - 1 : ℕ) : ℝ) * (4 / (m : ℝ)) := by
          have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
          have hm_eq : (m : ℝ) = 2 * (k : ℝ) := by dsimp [m]; push_cast; ring
          rw [hk1, hm_eq]
          have hkr : (k : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        linarith
      exact lt_of_mul_lt_mul_left hmul hkm1_pos.le
    let upper : Finset (Fin m) := Finset.univ.filter fun t : Fin m => k - 1 ≤ t.val
    have hsecond_ge : ∑ t ∈ first, zr t ≤ ∑ t ∈ upper, zr t := by
      let shift : Fin m → Fin m := fun t => ⟨min (t.val + (k - 1)) (m - 1), by omega⟩
      have hmap : first.image shift = upper := by
        ext u
        simp only [Finset.mem_image, first, upper, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, ht, rfl⟩
          dsimp [shift]
          omega
        · intro hu
          have hult := u.isLt
          refine ⟨⟨u.val - (k - 1), by omega⟩, by dsimp; omega, ?_⟩
          apply Fin.ext
          dsimp [shift]
          omega
      have hinj : Set.InjOn shift (first : Set (Fin m)) := by
        intro u hu v hv heq
        have hu' : u.val ≤ k := (Finset.mem_filter.mp hu).2
        have hv' : v.val ≤ k := (Finset.mem_filter.mp hv).2
        have hval := congrArg Fin.val heq
        dsimp [shift] at hval
        apply Fin.ext
        omega
      rw [← hmap, Finset.sum_image hinj]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht' : t.val ≤ k := (Finset.mem_filter.mp ht).2
      exact hzr_mono (Fin.le_def.mpr (by dsimp [shift]; omega))
    have hinter : first ∩ upper = {t1, t2} := by
      ext t
      simp only [first, upper, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, t1, t2]
      omega
    have hunion2 : first ∪ upper = Finset.univ := by
      ext t
      simp only [first, upper, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    have ht12_ne : t1 ≠ t2 := fun h => by
      have := congrArg Fin.val h
      dsimp [t1, t2] at this
      omega
    have hsplit2 :
        totalBudget z = (∑ t ∈ first, zr t) + (∑ t ∈ upper, zr t) - (zr t1 + zr t2) := by
      have hiu : (∑ t ∈ first ∪ upper, zr t) + (∑ t ∈ first ∩ upper, zr t) =
          (∑ t ∈ first, zr t) + (∑ t ∈ upper, zr t) := Finset.sum_union_inter
      rw [hunion2, hinter, Finset.sum_pair ht12_ne, hsum_zr] at hiu
      linarith
    linarith
  · -- Sharp `k = 2` (`m = 4`) bound: `a 0 + a 1 + a 2 ≥ 14` forces `a 2 ≥ 5`, so `a 3 ≥ 5` and
    -- `∑ a ≥ 19`, giving `totalBudget z ≥ 19 / 16`.
    intro hk2
    refine le_trans ?_ hz_le
    have h012 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ = ∑ t ∈ first, a t := by
      have hf : first = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext t
        simp only [first, hk2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hf]
      have h01 : (⟨0, by omega⟩ : Fin m) ∉ ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin m)) := by
        simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      rw [Finset.sum_insert h01, Finset.sum_pair h12]
      ring
    have ha02 : a ⟨0, by omega⟩ ≤ a ⟨2, by omega⟩ := ha_mono (Fin.le_def.mpr (by simp))
    have ha12 : a ⟨1, by omega⟩ ≤ a ⟨2, by omega⟩ := ha_mono (Fin.le_def.mpr (by simp))
    have ha23 : a ⟨2, by omega⟩ ≤ a ⟨3, by omega⟩ := ha_mono (Fin.le_def.mpr (by simp))
    have hm4 : m = 4 := by omega
    have hsum14 : 14 ≤ a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ := by
      have hfs : m ^ 2 - k ≤ a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ :=
        h012.symm ▸ hfirst_sum
      have h14 : m ^ 2 - k = 14 := by rw [hm4, hk2]; norm_num
      omega
    have hall4 : 19 ≤ ∑ t : Fin m, a t := by
      have huniv :
          (Finset.univ : Finset (Fin m)) =
            insert ⟨3, by omega⟩ first := by
        ext t
        simp only [Finset.mem_univ, Finset.mem_insert, first, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]
        have := t.isLt
        omega
      have hnot : (⟨3, by omega⟩ : Fin m) ∉ first := by simp [first, hk2]
      rw [huniv, Finset.sum_insert hnot, ← h012]
      omega
    rw [hbudget_z]
    have hm2_16 : ((m ^ 2 : ℕ) : ℝ) = 16 := by rw [hm4]; norm_num
    rw [hm2_16]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact_mod_cast hall4

/-- **Theorem 8 (lower bound)** (`techreport.tex:1288-1348`): for every positive number of projects
`m`, there exists a tight instance with `m` projects (and at least one agent) such that every
nonnegative allocation satisfying all agents at threshold `τ = m / 2` has total budget at least
`2 - 6 / m`. -/
theorem exists_tight_instance_minBudget_half_ge (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (I : BudgetDivisionInstance n m),
      0 < n ∧ I.IsTight ∧
      ∀ x : Fin m → ℝ, IsAllocation x → I.SatisfiesAll ((m : ℝ) / 2) x →
        (2 : ℝ) - 6 / (m : ℝ) ≤ totalBudget x := by
  by_cases hm3 : m ≤ 3
  · -- For `m ∈ {1, 2, 3}`, `2 - 6 / m ≤ 0 ≤ totalBudget x` for any tight 1-agent instance.
    let I : BudgetDivisionInstance 1 m :=
      { demand := fun _ j => if j = ⟨0, hm⟩ then 1 else 0
        demand_nonneg := fun _ _ => by split_ifs <;> norm_num
        sum_demand_le_one := fun _ => by simp }
    refine ⟨1, I, Nat.one_pos, fun _ => by simp [I], fun x hx _ => ?_⟩
    have hnonpos : (2 : ℝ) - 6 / (m : ℝ) ≤ 0 := by
      have hmr : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
      have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [sub_nonpos, le_div_iff₀ hmp]
      linarith
    exact hnonpos.trans (totalBudget_nonneg hx)
  · rcases Nat.even_or_odd m with ⟨k, hk_eq⟩ | ⟨k, hk_eq⟩
    · -- Even `m = 2k ≥ 4` (`k ≥ 2`).
      have hm2k : m = 2 * k := by omega
      subst hm2k
      obtain ⟨n, I, hn, htight, hlow⟩ := exists_even_grid_instance_lower k (by omega)
      refine ⟨n, I, hn, htight, fun x hx hsat => ?_⟩
      have h5 := (hlow x hx hsat).1
      have hle : (2 : ℝ) - 6 / ((2 * k : ℕ) : ℝ) ≤ 2 - 5 / ((2 * k : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
        have : 5 / ((2 * k : ℕ) : ℝ) ≤ 6 / ((2 * k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hpos.le
        linarith
      exact hle.trans h5
    · -- Odd `m = 2k + 1 ≥ 5` (`k ≥ 2`): pad the `2k`-project instance with one zero-demand project
      -- (`techreport.tex:1307-1312`).
      subst hk_eq
      have hk2 : 2 ≤ k := by omega
      obtain ⟨n, I₀, hn, htight₀, hlow₀⟩ := exists_even_grid_instance_lower k hk2
      let I : BudgetDivisionInstance n (2 * k + 1) :=
        { demand := fun i j => if hj : j.val < 2 * k then I₀.demand i ⟨j.val, hj⟩ else 0
          demand_nonneg := fun i j => by
            split_ifs with hj
            · exact I₀.demand_nonneg i ⟨j.val, hj⟩
            · exact le_rfl
          sum_demand_le_one := fun i => by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
              lt_self_iff_false, add_zero]
            exact (htight₀ i).le }
      have htight : I.IsTight := by
        intro i
        dsimp [I]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
          lt_self_iff_false, add_zero]
        exact htight₀ i
      refine ⟨n, I, hn, htight, fun x hx hsat => ?_⟩
      let x₀ : Fin (2 * k) → ℝ := fun j => x j.castSucc
      have hx₀ : IsAllocation x₀ := fun j => hx j.castSucc
      have hbud : totalBudget x₀ ≤ totalBudget x := by
        rw [totalBudget_eq_sum, totalBudget_eq_sum, Fin.sum_univ_castSucc]
        linarith [hx (Fin.last (2 * k))]
      have hsat₀ : I₀.SatisfiesAll (((2 * k : ℕ) : ℝ) / 2) x₀ := by
        classical
        intro i
        have hi := hsat i
        rw [BudgetDivisionInstance.satisfies_iff_covers, covers_half_iff,
          coverCount_eq_card_filter] at hi ⊢
        have hcard :
            (Finset.univ.filter fun j : Fin (2 * k + 1) => I.demand i j ≤ x j).card ≤
              (Finset.univ.filter fun j : Fin (2 * k) => I₀.demand i j ≤ x₀ j).card + 1 := by
          have hsub :
              (Finset.univ.filter fun j : Fin (2 * k + 1) => I.demand i j ≤ x j) ⊆
                insert (Fin.last (2 * k))
                  ((Finset.univ.filter fun j : Fin (2 * k) => I₀.demand i j ≤ x₀ j).map
                    Fin.castSuccEmb) := by
            intro j hj
            have hle := (Finset.mem_filter.mp hj).2
            refine Fin.lastCases (motive := fun j =>
              I.demand i j ≤ x j → j ∈ insert (Fin.last (2 * k))
                ((Finset.univ.filter fun j' : Fin (2 * k) => I₀.demand i j' ≤ x₀ j').map
                  Fin.castSuccEmb))
              (fun _ => Finset.mem_insert_self _ _)
              (fun j' hj' => Finset.mem_insert_of_mem (Finset.mem_map.mpr
                ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [I, x₀, j'.isLt] using hj'⟩,
                  rfl⟩))
              j hle
          calc
            _ ≤ _ := Finset.card_le_card hsub
            _ ≤ ((Finset.univ.filter fun j : Fin (2 * k) => I₀.demand i j ≤ x₀ j).map
                  Fin.castSuccEmb).card + 1 := Finset.card_insert_le _ _
            _ = _ := by rw [Finset.card_map]
        omega
      have ⟨h5, hk2_19⟩ := hlow₀ x₀ hx₀ hsat₀
      by_cases heq2 : k = 2
      · have h19 := hk2_19 heq2
        subst heq2
        norm_num at hbud h19 ⊢
        linarith
      · have hk3 : 3 ≤ k := by omega
        have hcomp :
            (2 : ℝ) - 6 / ((2 * k + 1 : ℕ) : ℝ) ≤ 2 - 5 / ((2 * k : ℕ) : ℝ) := by
          have h56 : 5 / ((2 * k : ℕ) : ℝ) ≤ 6 / ((2 * k + 1 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
            push_cast
            linarith
          linarith
        linarith

/-- **Theorem 8** (`techreport.tex:1288-1291`): combined headline theorem for `τ = m / 2` — setting
`x_j = 2 / m` for all `j` has total budget `2` and satisfies all agents of every instance, and for
every `m ≥ 1` there exists a tight instance whose `minTotalBudget (m / 2)` is at least
`2 - 6 / m`. -/
theorem minBudget_half_universal_and_lower (m : ℕ) (hm : 0 < m) :
    (IsAllocation (uniformTwoDivAlloc m) ∧
      totalBudget (uniformTwoDivAlloc m) = 2 ∧
      ∀ (n : ℕ) (I : BudgetDivisionInstance n m),
        I.SatisfiesAll ((m : ℝ) / 2) (uniformTwoDivAlloc m)) ∧
    (∃ (n : ℕ) (I : BudgetDivisionInstance n m),
      0 < n ∧ I.IsTight ∧ (2 : ℝ) - 6 / (m : ℝ) ≤ I.minTotalBudget ((m : ℝ) / 2)) := by
  refine ⟨⟨fun _ => by unfold uniformTwoDivAlloc; positivity, ?_,
      fun n I => (uniformTwoDiv_satisfiesAll_half hm I).2.2⟩, ?_⟩
  · have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [totalBudget_eq_sum]
    simp [uniformTwoDivAlloc]
    field_simp
  · obtain ⟨n, I, hn, htight, hlow⟩ := exists_tight_instance_minBudget_half_ge m hm
    obtain ⟨z, hz_alloc, hz_sat, _, hz_eq⟩ :=
      I.exists_attains_minTotalBudget (τ := (m : ℝ) / 2) (by linarith)
    exact ⟨n, I, hn, htight, hz_eq ▸ hlow z hz_alloc hz_sat⟩

/-! ### Section 5.2: Theorem 10 (`τ = m - 1`, universal budget `m / 2` and `m/2 - 1/(2m)` lower) -/

/-- The uniform allocation `x_j = 1 / 2` for all `j ∈ Fin m` (`techreport.tex:1377`). -/
noncomputable def uniformHalfAlloc (m : ℕ) : Fin m → ℝ :=
  fun _ => (1 : ℝ) / 2

/-- **Theorem 10 (upper bound)** (`techreport.tex:1377-1382`): when `τ = m - 1`, the uniform
allocation `x_j = 1 / 2` has total budget `m / 2` and satisfies all agents of every instance. -/
theorem uniformHalf_satisfiesAll_allButOne {n m : ℕ} (I : BudgetDivisionInstance n m) :
    IsAllocation (uniformHalfAlloc m) ∧
      totalBudget (uniformHalfAlloc m) = (m : ℝ) / 2 ∧
      I.SatisfiesAll ((m : ℝ) - 1) (uniformHalfAlloc m) := by
  classical
  refine ⟨fun _ => by unfold uniformHalfAlloc; norm_num, ?_, fun i => ?_⟩
  · simp [totalBudget_eq_sum, uniformHalfAlloc, div_eq_mul_inv]
  · rw [BudgetDivisionInstance.satisfies_iff_covers, covers_allButOne_iff]
    by_contra hgt
    have h2 : 2 ≤ (Finset.univ.filter fun j : Fin m => (1 : ℝ) / 2 < I.demand i j).card := by
      simpa [uniformHalfAlloc] using Nat.succ_le_of_lt (not_le.mp hgt)
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq h2
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_gt : 1 < ∑ j : Fin m, I.demand i j := by
      calc
        (1 : ℝ) = ∑ _j ∈ T, ((1 : ℝ) / 2) := by simp [hT_card]
        _ < ∑ j ∈ T, I.demand i j :=
          Finset.sum_lt_sum_of_nonempty hT_ne fun j hj => (Finset.mem_filter.mp (hT_sub hj)).2
        _ ≤ ∑ j : Fin m, I.demand i j :=
          Finset.sum_le_univ_sum_of_nonneg fun j => I.demand_nonneg i j
    linarith [I.sum_demand_le_one i]

/-- **Theorem 10 (lower bound)** (`techreport.tex:1378-1393`): for every positive `m`, there exists
a tight instance with `m` projects such that every nonnegative allocation satisfying all agents at
threshold `τ = m - 1` has total budget at least `m / 2 - 1 / (2m)`. -/
theorem exists_tight_instance_minBudget_allButOne_ge (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (I : BudgetDivisionInstance n m),
      0 < n ∧ I.IsTight ∧
      ∀ x : Fin m → ℝ, IsAllocation x → I.SatisfiesAll ((m : ℝ) - 1) x →
        (m : ℝ) / 2 - 1 / (2 * (m : ℝ)) ≤ totalBudget x := by
  classical
  by_cases hm1 : m = 1
  · subst hm1
    let I : BudgetDivisionInstance 1 1 :=
      { demand := fun _ _ => 1
        demand_nonneg := fun _ _ => by norm_num
        sum_demand_le_one := fun _ => by norm_num }
    refine ⟨1, I, Nat.one_pos, fun _ => by simp [I], fun x hx _ => ?_⟩
    have := totalBudget_nonneg hx
    norm_num at this ⊢
    linarith
  · have hm2 : 2 ≤ m := by omega
    have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let ε : ℝ := 1 / 2 - 1 / (2 * (m : ℝ))
    have hε_pos : 0 < ε := by
      have : 1 / (2 * (m : ℝ)) ≤ 1 / 4 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      dsimp [ε]
      linarith
    have hε_lt : ε < 1 / 2 := by
      have : 0 < 1 / (2 * (m : ℝ)) := by positivity
      dsimp [ε]
      linarith
    -- Ordered pairs of distinct projects, two agents per pair (`Bool = false` for `(1/2, 1/2)` and
    -- `Bool = true` for `(ε, 1 - ε)`).
    let P : Finset (Bool × Fin m × Fin m) := Finset.univ.filter fun p => p.2.1 ≠ p.2.2
    have hP_ne : P.Nonempty :=
      ⟨(false, ⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
    let n : ℕ := P.card
    let enum : Fin n ≃ {p // p ∈ P} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
    let pairDemand : Bool → Fin m → Fin m → Fin m → ℝ := fun b j₁ j₂ k =>
      if b then (if k = j₁ then ε else if k = j₂ then 1 - ε else 0)
      else (if k = j₁ ∨ k = j₂ then 1 / 2 else 0)
    have hpair_sum : ∀ b (j₁ j₂ : Fin m), j₁ ≠ j₂ → ∑ k : Fin m, pairDemand b j₁ j₂ k = 1 := by
      intro b j₁ j₂ hne
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
      have h0 : ∑ k ∈ (Finset.univ.erase j₁).erase j₂, pairDemand b j₁ j₂ k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk2 : k ≠ j₂ := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        cases b <;> simp [pairDemand, hk1, hk2]
      rw [h0]
      cases b
      · norm_num [pairDemand, hne, hne.symm]
      · simp [pairDemand, hne.symm]
    let I : BudgetDivisionInstance n m :=
      { demand := fun i =>
          let p := (enum i).1
          pairDemand p.1 p.2.1 p.2.2
        demand_nonneg := fun i k => by
          dsimp [pairDemand]
          split_ifs <;> linarith
        sum_demand_le_one := fun i =>
          (hpair_sum _ _ _ (Finset.mem_filter.mp (enum i).2).2).le }
    refine ⟨n, I, Finset.card_pos.mpr hP_ne,
      fun i => hpair_sum _ _ _ (Finset.mem_filter.mp (enum i).2).2, ?_⟩
    intro x hx hsat
    have hagent : ∀ (b : Bool) (j₁ j₂ : Fin m), j₁ ≠ j₂ →
        ¬ (x j₁ < pairDemand b j₁ j₂ j₁ ∧ x j₂ < pairDemand b j₁ j₂ j₂) := by
      intro b j₁ j₂ hne ⟨h1, h2⟩
      let p : Bool × Fin m × Fin m := (b, j₁, j₂)
      have hp : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      let i : Fin n := enum.symm ⟨p, hp⟩
      have hi_eq : (enum i).1 = p := congrArg Subtype.val (enum.apply_symm_apply ⟨p, hp⟩)
      have hsi := hsat i
      rw [BudgetDivisionInstance.satisfies_iff_covers, covers_allButOne_iff] at hsi
      have hsub : ({j₁, j₂} : Finset (Fin m)) ⊆
          Finset.univ.filter (fun k : Fin m => x k < I.demand i k) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [I, hi_eq, p] using ‹_›⟩
      have hc := (Finset.card_le_card hsub).trans hsi
      rw [Finset.card_pair hne] at hc
      omega
    by_cases hex : ∃ j₀ : Fin m, x j₀ < 1 / 2
    · rcases hex with ⟨j₀, hj₀⟩
      have hother_half : ∀ j : Fin m, j ≠ j₀ → (1 : ℝ) / 2 ≤ x j := by
        intro j hne
        by_contra hlt
        push Not at hlt
        refine hagent false j₀ j hne.symm
          ⟨by simpa [pairDemand] using hj₀, by simpa [pairDemand] using hlt⟩
      rw [totalBudget_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hcard_er : (Finset.univ.erase j₀).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      have hcard_r : ((Finset.univ.erase j₀).card : ℝ) = (m : ℝ) - 1 := by
        rw [hcard_er, Nat.cast_sub hm, Nat.cast_one]
      by_cases hxε : ε ≤ x j₀
      · have hrest : ((m : ℝ) - 1) * (1 / 2) ≤ ∑ j ∈ Finset.univ.erase j₀, x j := by
          calc
            ((m : ℝ) - 1) * (1 / 2) = ∑ _j ∈ Finset.univ.erase j₀, ((1 : ℝ) / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_r]
            _ ≤ ∑ j ∈ Finset.univ.erase j₀, x j :=
              Finset.sum_le_sum fun j hj => hother_half j (Finset.mem_erase.mp hj).1
        dsimp [ε] at hxε
        linarith
      · push Not at hxε
        have hother_one_sub : ∀ j : Fin m, j ≠ j₀ → 1 - ε ≤ x j := by
          intro j hne
          by_contra hlt
          push Not at hlt
          refine hagent true j₀ j hne.symm
            ⟨by simpa [pairDemand] using hxε, by simpa [pairDemand, hne] using hlt⟩
        have hrest : ((m : ℝ) - 1) * (1 - ε) ≤ ∑ j ∈ Finset.univ.erase j₀, x j := by
          calc
            ((m : ℝ) - 1) * (1 - ε) = ∑ _j ∈ Finset.univ.erase j₀, (1 - ε) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_r]
            _ ≤ ∑ j ∈ Finset.univ.erase j₀, x j :=
              Finset.sum_le_sum fun j hj => hother_one_sub j (Finset.mem_erase.mp hj).1
        have heq : ((m : ℝ) - 1) * (1 - ε) = (m : ℝ) / 2 - 1 / (2 * (m : ℝ)) := by
          dsimp [ε]
          field_simp
          ring
        linarith [hx j₀]
    · push Not at hex
      have hge : (m : ℝ) / 2 ≤ totalBudget x := by
        calc
          (m : ℝ) / 2 = ∑ _j : Fin m, ((1 : ℝ) / 2) := by simp [div_eq_mul_inv]
          _ ≤ ∑ j : Fin m, x j := Finset.sum_le_sum fun j _ => hex j
          _ = totalBudget x := (totalBudget_eq_sum x).symm
      have hpos : 0 < 1 / (2 * (m : ℝ)) := by positivity
      linarith

/-- **Theorem 10** (`techreport.tex:1377-1380`): combined headline theorem for `τ = m - 1` — setting
`x_j = 1 / 2` for all `j` has total budget `m / 2` and satisfies all agents of every instance, and
for every `m ≥ 1` there exists a tight instance whose `minTotalBudget (m - 1)` is at least
`m / 2 - 1 / (2m)`. -/
theorem minBudget_allButOne_universal_and_lower (m : ℕ) (hm : 0 < m) :
    (IsAllocation (uniformHalfAlloc m) ∧
      totalBudget (uniformHalfAlloc m) = (m : ℝ) / 2 ∧
      ∀ (n : ℕ) (I : BudgetDivisionInstance n m),
        I.SatisfiesAll ((m : ℝ) - 1) (uniformHalfAlloc m)) ∧
    (∃ (n : ℕ) (I : BudgetDivisionInstance n m),
      0 < n ∧ I.IsTight ∧
      (m : ℝ) / 2 - 1 / (2 * (m : ℝ)) ≤ I.minTotalBudget ((m : ℝ) - 1)) := by
  refine ⟨⟨fun _ => by unfold uniformHalfAlloc; norm_num,
      by simp [totalBudget_eq_sum, uniformHalfAlloc, div_eq_mul_inv],
      fun n I => (uniformHalf_satisfiesAll_allButOne I).2.2⟩, ?_⟩
  obtain ⟨n, I, hn, htight, hlow⟩ := exists_tight_instance_minBudget_allButOne_ge m hm
  obtain ⟨z, hz_alloc, hz_sat, _, hz_eq⟩ :=
    I.exists_attains_minTotalBudget (τ := (m : ℝ) - 1) (by linarith)
  exact ⟨n, I, hn, htight, hz_eq ▸ hlow z hz_alloc hz_sat⟩

/-! ### Section 5.3: Extreme Threshold Universal Budgets (`τ = 1` and `τ = m`) -/

/-- Section 5.3 tightness of universal budget `1` for `τ = 1` (`techreport.tex:1417-1418`,
Table 4): no nonnegative allocation `y : Fin m → ℝ` (`m ≥ 1`) with `∑ j, y j < 1` satisfies all
agents across all `m`-project tight instances (witnessed by `d_j = y_j + (1 - ∑ y) / m`). -/
theorem exists_tight_instance_not_satisfiesAll_one_of_budget_lt_one {m : ℕ} (hm : 0 < m)
    {y : Fin m → ℝ} (hy : IsAllocation y) (hlt : totalBudget y < 1) :
    ∃ I : BudgetDivisionInstance 1 m, I.IsTight ∧ ¬ I.SatisfiesAll 1 y := by
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let δ : ℝ := 1 - totalBudget y
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsum : ∑ j : Fin m, (y j + δ / (m : ℝ)) = 1 := by
    rw [Finset.sum_add_distrib, ← totalBudget_eq_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hmr.ne']
    dsimp [δ]
    ring
  let I : BudgetDivisionInstance 1 m :=
    { demand := fun _ j => y j + δ / (m : ℝ)
      demand_nonneg := fun _ j => add_nonneg (hy j) (by positivity)
      sum_demand_le_one := fun _ => hsum.le }
  refine ⟨I, fun _ => hsum, fun hsat => ?_⟩
  obtain ⟨j, hj⟩ := covers_one_iff.mp (hsat 0)
  have hpos : 0 < δ / (m : ℝ) := by positivity
  dsimp [I] at hj
  linarith

/-- The coordinatewise maximum demand allocation `x_j = max_{i ∈ N} d^i_j` (with `0` when `n = 0`)
for the threshold `τ = m` (`techreport.tex:831, 1424`). -/
noncomputable def colMaxAlloc {n m : ℕ} (I : BudgetDivisionInstance n m) (j : Fin m) : ℝ :=
  if hn : 0 < n then
    (Finset.univ.image fun i : Fin n => I.demand i j).max'
      ⟨I.demand ⟨0, hn⟩ j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  else 0

/-- Exact single-instance optimality of `colMaxAlloc` for `τ = m` (`techreport.tex:830-832, 1424`):
`colMaxAlloc I` is a nonnegative allocation satisfying all agents at threshold `τ = m`, has minimum
total budget (`totalBudget (colMaxAlloc I) = I.minTotalBudget m`), and `I.AllAgentsSat m` holds iff
`∑ j, colMaxAlloc I j ≤ 1`. -/
theorem colMaxAlloc_optimal_all {n m : ℕ} (I : BudgetDivisionInstance n m) :
    IsAllocation (colMaxAlloc I) ∧
      I.SatisfiesAll (m : ℝ) (colMaxAlloc I) ∧
      totalBudget (colMaxAlloc I) = I.minTotalBudget (m : ℝ) ∧
      (I.AllAgentsSat (m : ℝ) ↔ totalBudget (colMaxAlloc I) ≤ 1) := by
  have halloc : IsAllocation (colMaxAlloc I) := by
    intro j
    unfold colMaxAlloc
    split_ifs with hn
    · exact (I.demand_nonneg ⟨0, hn⟩ j).trans
        (Finset.le_max' (Finset.univ.image fun i : Fin n => I.demand i j) _
          (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hn⟩)))
    · exact le_rfl
  have hge : ∀ (i : Fin n) (j : Fin m), I.demand i j ≤ colMaxAlloc I j := by
    intro i j
    unfold colMaxAlloc
    rw [dite_eq_left (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))]
    exact Finset.le_max' (Finset.univ.image fun i' : Fin n => I.demand i' j) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hsat : I.SatisfiesAll (m : ℝ) (colMaxAlloc I) :=
    fun i => covers_all_iff.mpr fun j => hge i j
  have hle_any : ∀ x : Fin m → ℝ, IsAllocation x → I.SatisfiesAll (m : ℝ) x →
      ∀ j, colMaxAlloc I j ≤ x j := by
    intro x hx hxs j
    unfold colMaxAlloc
    split_ifs with hn
    · refine Finset.max'_le (Finset.univ.image fun i : Fin n => I.demand i j) _ _ fun v hv => ?_
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact covers_all_iff.mp (hxs i) j
    · exact hx j
  have hmin : totalBudget (colMaxAlloc I) = I.minTotalBudget (m : ℝ) := by
    obtain ⟨z, hz_a, hz_s, _, hz_eq⟩ := I.exists_attains_minTotalBudget (τ := (m : ℝ)) le_rfl
    apply le_antisymm
    · rw [← hz_eq, totalBudget_eq_sum, totalBudget_eq_sum]
      exact Finset.sum_le_sum fun j _ => hle_any z hz_a hz_s j
    · exact (I.minTotalBudget_le_iff le_rfl).mpr ⟨colMaxAlloc I, halloc, le_rfl, hsat⟩
  refine ⟨halloc, hsat, hmin, ?_⟩
  constructor
  · rintro ⟨x, ⟨hxa, hxb⟩, hxs⟩
    have hle : totalBudget (colMaxAlloc I) ≤ totalBudget x := by
      rw [totalBudget_eq_sum, totalBudget_eq_sum]
      exact Finset.sum_le_sum fun j _ => hle_any x hxa hxs j
    exact hle.trans hxb
  · intro hle
    exact ⟨colMaxAlloc I, ⟨halloc, hle⟩, hsat⟩

/-- Section 5.3 universal budget `m` and exact tightness for `τ = m` (`techreport.tex:1424-1425`,
Table 4): the all-ones solution `x_j = 1` has total budget `m` and satisfies every agent of every
instance, and the `m × m` identity-matrix tight instance requires total budget at least `m`. -/
theorem minBudget_all_universal_and_tight (m : ℕ) :
    (IsAllocation (fun _ : Fin m => (1 : ℝ)) ∧
      totalBudget (fun _ : Fin m => (1 : ℝ)) = (m : ℝ) ∧
      ∀ (n : ℕ) (I : BudgetDivisionInstance n m),
        I.SatisfiesAll (m : ℝ) (fun _ : Fin m => (1 : ℝ))) ∧
    (∃ I : BudgetDivisionInstance m m,
      I.IsTight ∧ I.minTotalBudget (m : ℝ) = (m : ℝ)) := by
  refine ⟨⟨fun _ => by norm_num, by simp [totalBudget_eq_sum],
      fun n I i => covers_all_iff.mpr fun j => I.demand_le_one i j⟩, ?_⟩
  let I : BudgetDivisionInstance m m :=
    { demand := fun i j => if i = j then 1 else 0
      demand_nonneg := fun _ _ => by split_ifs <;> norm_num
      sum_demand_le_one := fun i => by simp }
  refine ⟨I, fun i => by simp [I], ?_⟩
  obtain ⟨z, hz_a, hz_s, _, hz_eq⟩ := I.exists_attains_minTotalBudget (τ := (m : ℝ)) le_rfl
  rw [← hz_eq]
  apply le_antisymm
  · rw [hz_eq]
    have h1 : I.minTotalBudget (m : ℝ) ≤ totalBudget (fun _ : Fin m => (1 : ℝ)) :=
      (I.minTotalBudget_le_iff le_rfl).mpr
        ⟨fun _ => 1, fun _ => by norm_num, le_rfl,
          fun i => covers_all_iff.mpr fun j => I.demand_le_one i j⟩
    simpa [totalBudget_eq_sum] using h1
  · calc
      (m : ℝ) = ∑ j : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ j : Fin m, z j := Finset.sum_le_sum fun j _ => by
        simpa [I] using covers_all_iff.mp (hz_s j) j
      _ = totalBudget z := (totalBudget_eq_sum z).symm

end Papers.arxiv_2502_00484
