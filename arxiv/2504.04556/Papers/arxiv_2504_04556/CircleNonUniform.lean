module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumaiya Malik, Reyan Ahmed, Md. Manzurul
   Hasan, "Online Facility Assignments on Polygons", arXiv:2504.04556,
   https://arxiv.org/abs/2504.04556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Papers.arxiv_2504_04556.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Uniform Circular Facility Assignments: Linear and Exponential Gaps (Section 6, Cases 3–4)

This module formalizes the non-uniform spacing analyses in Section 6 (Cases 3 and 4,
`main.tex:48, 65, 670-712, 722`) of *Online Facility Assignments on Polygons* (`arXiv:2504.04556`)
on the canonical intrinsic arc-length circle `AddCircle L`.

## Main definitions

- `Papers.arxiv_2504_04556.linearGapCircleInstance`: `n` unit-capacity facilities on a circle
  of circumference `d * (1 + n * (n - 1) / 2)` with linearly varying consecutive arc gaps
  `d, 2d, ..., (n - 1)d` and closing gap `d`.
- `Papers.arxiv_2504_04556.exponentialGapCircleInstance`: `n` unit-capacity facilities on a
  circle of circumference `d * 2 ^ (n - 1)` with exponentially varying consecutive arc gaps
  `d, 2d, ..., 2 ^ (n - 2) * d` and closing gap `d`.

## Main results

- `Papers.arxiv_2504_04556.circle_case3_linear_gap_lower_bound` and
  `Papers.arxiv_2504_04556.circle_case3_linear_gap_lower_bound_strict`: Case 3
  (`main.tex:48, 670-688`), proving the `n^2 - n + 1` competitive ratio lower bound for linearly
  varying gaps (both exact and tie-breaking-independent).
- `Papers.arxiv_2504_04556.circle_case4_exponential_gap_lower_bound`,
  `Papers.arxiv_2504_04556.circle_case4_exponential_gap_lower_bound_strict`,
  `Papers.arxiv_2504_04556.circle_case4_exponential_gap_upper_bound`, and
  `Papers.arxiv_2504_04556.circle_case4_competitive_ratio_eq_two_pow_sub_one`: Case 4
  (`main.tex:48, 65, 691-712, 722`), proving the exact competitive ratio `2^n - 1` (matching the
  universal Kalyanasundaram–Pruhs upper bound) for exponentially varying gaps.
-/

public section

namespace Papers.arxiv_2504_04556

/-! ### Non-Uniform Circular Facility Configurations on `AddCircle` -/

/-- `n` unit-capacity facilities on a circle of circumference `d * (1 + n * (n - 1) / 2)` with
linearly increasing consecutive arc gaps `d, 2d, ..., (n - 1)d` and closing gap `d`. -/
noncomputable def linearGapCircleInstance (d : ℝ) (n : ℕ) :
    FacilityInstance (AddCircle (d * (1 + (n : ℝ) * ((n : ℝ) - 1) / 2))) n where
  pos := fun k ↦
    ((d * ((k.1 : ℝ) * ((k.1 : ℝ) + 1) / 2) : ℝ) :
      AddCircle (d * (1 + (n : ℝ) * ((n : ℝ) - 1) / 2)))
  cap := fun _ ↦ 1
  domain := Set.univ

/-- `n` unit-capacity facilities on a circle of circumference `d * 2 ^ (n - 1)` with exponentially
increasing consecutive arc gaps `d, 2d, 4d, ..., 2 ^ (n - 2) * d` and closing gap `d`. -/
noncomputable def exponentialGapCircleInstance (d : ℝ) (n : ℕ) :
    FacilityInstance (AddCircle (d * (2 : ℝ) ^ (n - 1))) n where
  pos := fun k ↦
    ((d * ((2 : ℝ) ^ k.1 - 1) : ℝ) : AddCircle (d * (2 : ℝ) ^ (n - 1)))
  cap := fun _ ↦ 1
  domain := Set.univ

/-! ### Case 3: Linearly Varying Gaps (`n^2 - n + 1`, `main.tex:48, 670-688`) -/

private lemma shift_pred_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun i : Fin n ↦
      if i.1 = 0 then (⟨n - 1, by omega⟩ : Fin n) else ⟨i.1 - 1, by omega⟩) := by
  intro a b hab
  by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
  · exact Fin.ext (ha.trans hb.symm)
  · simp only [ha, hb, ↓reduceIte] at hab
    have hv := congrArg Fin.val hab; dsimp at hv; omega
  · simp only [ha, hb, ↓reduceIte] at hab
    have hv := congrArg Fin.val hab; dsimp at hv; omega
  · simp only [ha, hb, ↓reduceIte] at hab
    have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)

private lemma linearGap_L_pos {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 2 ≤ n) :
    0 < d * (1 + (n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < 1 + (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith
  exact mul_pos hd h1

private lemma linearGap_pos_nonneg {d : ℝ} (hd : 0 < d) (k : ℕ) :
    0 ≤ d * ((k : ℝ) * ((k : ℝ) + 1) / 2) := by
  positivity

private lemma linearGap_pos_mono {d : ℝ} (hd : 0 < d) {a b : ℕ} (hab : a ≤ b) :
    d * ((a : ℝ) * ((a : ℝ) + 1) / 2) ≤ d * ((b : ℝ) * ((b : ℝ) + 1) / 2) := by
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  apply mul_le_mul_of_nonneg_left _ hd.le
  nlinarith [Nat.cast_nonneg (α := ℝ) a]

private lemma linearGap_pos_le_last {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    d * ((k.1 : ℝ) * ((k.1 : ℝ) + 1) / 2) ≤ d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have hk : k.1 ≤ n - 1 := by omega
  have h1 := linearGap_pos_mono hd hk
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  rw [hcast] at h1
  have hEq : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 = (n : ℝ) * ((n : ℝ) - 1) / 2 := by ring
  rwa [hEq] at h1

/-- Case 3 (`main.tex:48, 670-688`, Linearly Varying Gaps): for `n ≥ 2` unit-capacity facilities
on a circle with linearly varying consecutive arc gaps `d, 2d, ..., (n - 1)d` and closing gap `d`,
the greedy algorithm has competitive ratio at least `n^2 - n + 1` (achieved exactly by a valid
`n`-customer input sequence). -/
theorem circle_case3_linear_gap_lower_bound {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    let inst := linearGapCircleInstance d n
    let L := d * (1 + (n : ℝ) * ((n : ℝ) - 1) / 2)
    ∃ (cust : Fin n → AddCircle L) (g : Fin n → Fin n),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = d / 2 ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = ((n : ℝ) ^ 2 - (n : ℝ) + 1) * optCost inst cust ∧
      assignmentCost inst cust g / optCost inst cust = (n : ℝ) ^ 2 - (n : ℝ) + 1 := by
  intro inst L
  have hL : 0 < L := linearGap_L_pos hd hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htri_ge1 : (1 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith only [hn2]
  have hd_tri_ge : d ≤ d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by nlinarith only [hd, htri_ge1]
  let zeroV : Fin n := ⟨0, by omega⟩
  let lastV : Fin n := ⟨n - 1, by omega⟩
  let pCoord : Fin n → ℝ := fun k ↦ d * ((k.1 : ℝ) * ((k.1 : ℝ) + 1) / 2)
  let M : AddCircle L := ((L - d / 2 : ℝ) : AddCircle L)
  have hM_dist : ∀ f : Fin n,
      dist M (inst.pos f) = min ((L - d / 2) - pCoord f) (pCoord f + d / 2) := by
    intro f
    have hfle := linearGap_pos_le_last hd hn f
    have h0 : 0 ≤ (L - d / 2) - pCoord f := by
      dsimp only [L, pCoord]; linarith
    have hle : (L - d / 2) - pCoord f ≤ L := by
      have hp0 : 0 ≤ pCoord f := linearGap_pos_nonneg hd f.1
      linarith
    dsimp only [M, inst, linearGapCircleInstance]
    rw [addCircle_dist_coe_eq_min hL h0 hle]
    have h2 : L - ((L - d / 2) - pCoord f) = pCoord f + d / 2 := by ring
    rw [h2]
  have hM0 : dist M (inst.pos zeroV) = d / 2 := by
    rw [hM_dist zeroV]
    have hp0 : pCoord zeroV = 0 := by simp [pCoord, zeroV]
    rw [hp0, sub_zero, zero_add]
    exact min_eq_right (by dsimp only [L]; linarith)
  have hMlast : dist M (inst.pos lastV) = d / 2 := by
    rw [hM_dist lastV]
    have hplast : pCoord lastV = d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      dsimp only [pCoord, lastV]
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]; ring
    rw [hplast]
    have h1 : (L - d / 2) - d * ((n : ℝ) * ((n : ℝ) - 1) / 2) = d / 2 := by
      dsimp only [L]; ring
    rw [h1]
    exact min_eq_left (by linarith)
  have hMge : ∀ f : Fin n, d / 2 ≤ dist M (inst.pos f) := by
    intro f
    rw [hM_dist f]
    have hfle := linearGap_pos_le_last hd hn f
    have hp0 : 0 ≤ pCoord f := linearGap_pos_nonneg hd f.1
    exact le_min (by dsimp only [L, pCoord] at *; linarith) (by linarith)
  have hdist_pos : ∀ a b : Fin n, a.1 ≤ b.1 →
      dist (inst.pos a) (inst.pos b) = min (pCoord b - pCoord a) (L - (pCoord b - pCoord a)) := by
    intro a b hab
    rw [dist_comm]
    have h0 : 0 ≤ pCoord b - pCoord a := sub_nonneg.mpr (linearGap_pos_mono hd hab)
    have hle : pCoord b - pCoord a ≤ L := by
      have hbl := linearGap_pos_le_last hd hn b
      have ha0 : 0 ≤ pCoord a := linearGap_pos_nonneg hd a.1
      dsimp only [L, pCoord] at *; linarith
    dsimp only [inst, linearGapCircleInstance]
    exact addCircle_dist_coe_eq_min hL h0 hle
  have hstep_dist : ∀ i : Fin n, 1 ≤ i.1 →
      dist (inst.pos ⟨i.1 - 1, by omega⟩) (inst.pos i) = (i.1 : ℝ) * d := by
    intro i hi
    rw [hdist_pos ⟨i.1 - 1, by omega⟩ i (by dsimp; omega)]
    have hdiff : pCoord i - pCoord ⟨i.1 - 1, by omega⟩ = (i.1 : ℝ) * d := by
      dsimp only [pCoord]
      rw [Nat.cast_sub hi, Nat.cast_one]; ring
    rw [hdiff]
    have hi_le : (i.1 : ℝ) ≤ (n : ℝ) - 1 := by
      have h' : (i.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 ≤ n - 1 by omega)
      rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
    have h2i : 2 * (i.1 : ℝ) ≤ 1 + (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hquad : 0 ≤ ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
        rcases eq_or_lt_of_le hn with rfl | hgt
        · norm_num
        · have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
          nlinarith
      nlinarith
    exact min_eq_left (by dsimp only [L]; nlinarith)
  let cust : Fin n → AddCircle L := fun i ↦
    if i.1 = 0 then M else inst.pos ⟨i.1 - 1, by omega⟩
  let g : Fin n → Fin n := id
  let o : Fin n → Fin n := fun i ↦ if i.1 = 0 then lastV else ⟨i.1 - 1, by omega⟩
  have hval : IsValidInput inst cust :=
    IsValidInput.mk (fun _ ↦ Set.mem_univ _) (by simp [inst, linearGapCircleInstance])
  have hg_feas : IsFeasibleAssignment inst g :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) g).mpr Function.injective_id
  have hg : IsGreedyAssignment inst cust g := by
    refine IsGreedyAssignment.mk hg_feas (fun i f hf ↦ ?_)
    have hprev := (isAvailableBefore_iff_of_cap_one (fun _ ↦ rfl) g i f).mp hf
    by_cases h0 : i.1 = 0
    · have hi0 : i = zeroV := Fin.ext h0
      rw [hi0]
      simp only [cust, g, id_eq, zeroV, ↓reduceIte, hM0]
      exact hMge f
    · have hf_ge : i.1 ≤ f.1 := by
        by_contra hlt
        push Not at hlt
        exact hprev f (Fin.lt_def.mpr hlt) rfl
      simp only [cust, g, id_eq, h0, ↓reduceIte]
      rw [hstep_dist i (by omega), hdist_pos ⟨i.1 - 1, by omega⟩ f (by dsimp; omega)]
      have hcw : (i.1 : ℝ) * d ≤ pCoord f - pCoord ⟨i.1 - 1, by omega⟩ := by
        have h1 := linearGap_pos_mono hd hf_ge
        have h2 : pCoord i - pCoord ⟨i.1 - 1, by omega⟩ = (i.1 : ℝ) * d := by
          dsimp only [pCoord]; rw [Nat.cast_sub (show 1 ≤ i.1 by omega), Nat.cast_one]; ring
        dsimp only [pCoord] at *; linarith
      have hccw : (i.1 : ℝ) * d ≤ L - (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) := by
        have hfl := linearGap_pos_le_last hd hn f
        have hprev_eq : pCoord ⟨i.1 - 1, by omega⟩ = d * (((i.1 : ℝ) - 1) * (i.1 : ℝ) / 2) := by
          dsimp only [pCoord]; rw [Nat.cast_sub (show 1 ≤ i.1 by omega), Nat.cast_one]; ring
        have hquad : (0 : ℝ) ≤ ((i.1 : ℝ) - 1) * ((i.1 : ℝ) - 2) := by
          rcases eq_or_lt_of_le (show 1 ≤ i.1 by omega) with hi1 | hgt
          · rw [← hi1]; norm_num
          · have : (2 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hgt
            nlinarith
        have hi_le : (i.1 : ℝ) ≤ 1 + ((i.1 : ℝ) - 1) * (i.1 : ℝ) / 2 := by linarith
        have hstep_ccw : (i.1 : ℝ) * d ≤ d + d * (((i.1 : ℝ) - 1) * (i.1 : ℝ) / 2) := by
          nlinarith [hd, hi_le]
        have hL_eq : L = d + d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by dsimp only [L]; ring
        have hfl' : pCoord f ≤ d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := hfl
        linarith
      exact le_min hcw hccw
  have ho_inj : Function.Injective o := shift_pred_injective (by omega)
  have ho_feas : IsFeasibleAssignment inst o :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) o).mpr ho_inj
  have hcost_o : assignmentCost inst cust o = d / 2 := by
    rw [assignmentCost_eq_sum]
    rw [Finset.sum_eq_single zeroV]
    · simp only [cust, o, zeroV, ↓reduceIte, hMlast]
    · intro i _ hne
      have h0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp only [cust, o, h0, ↓reduceIte, dist_self]
    · intro h; exact absurd (Finset.mem_univ zeroV) h
  have hopt_eq : optCost inst cust = d / 2 := by
    apply le_antisymm
    · rw [← hcost_o]; exact optCost_le ho_feas
    · apply le_optCost hval.le_totalCap
      intro o' _
      rw [assignmentCost_eq_sum]
      calc d / 2 ≤ dist (cust zeroV) (inst.pos (o' zeroV)) := by
            simp only [cust, zeroV, ↓reduceIte]; exact hMge (o' zeroV)
        _ ≤ ∑ i : Fin n, dist (cust i) (inst.pos (o' i)) :=
            Finset.single_le_sum (f := fun i : Fin n ↦ dist (cust i) (inst.pos (o' i)))
              (fun _ _ ↦ dist_nonneg) (Finset.mem_univ zeroV)
  have hsum_fin : (∑ i : Fin n, (i.1 : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hnat : 2 * ∑ i : Fin n, i.1 = n * (n - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n, mul_comm]
      exact Finset.sum_range_id_mul_two n
    have hreal : (2 : ℝ) * ∑ i : Fin n, (i.1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hcast : ((2 * ∑ i : Fin n, i.1 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hcast
      exact hcast
    linarith
  have hcost_g : assignmentCost inst cust g = ((n : ℝ) ^ 2 - (n : ℝ) + 1) * (d / 2) := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin n,
        dist (cust i) (inst.pos (g i)) = (i.1 : ℝ) * d + if i = zeroV then d / 2 else 0 := by
      intro i
      by_cases h0 : i = zeroV
      · subst h0
        simp only [cust, g, id_eq, zeroV, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add, hM0]
      · have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        simp only [cust, g, id_eq, h0, h0', ↓reduceIte, add_zero]
        exact hstep_dist i (by omega)
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_fin, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨cust, g, hval, hg, hopt_eq, by rw [hopt_eq]; positivity, by rw [hcost_g, hopt_eq], ?_⟩
  rw [hcost_g, hopt_eq]
  have hne : d / 2 ≠ 0 := by positivity
  field_simp [hne]

/-- Tie-breaking-independent strengthening of Case 3 (`main.tex:48, 670-688`): for every `n ≥ 2`,
`d > 0`, and `ε > 0`, there exists a valid `n`-customer sequence on `linearGapCircleInstance d n`
whose **unique** (strict) greedy assignment satisfies
`((n ^ 2 - n + 1) - ε) * optCost < assignmentCost`. -/
theorem circle_case3_linear_gap_lower_bound_strict {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) :
    let inst := linearGapCircleInstance d n
    let L := d * (1 + (n : ℝ) * ((n : ℝ) - 1) / 2)
    ∃ (cust : Fin n → AddCircle L) (g : Fin n → Fin n),
      IsValidInput inst cust ∧
      IsStrictGreedyAssignment inst cust g ∧
      0 < optCost inst cust ∧
      (((n : ℝ) ^ 2 - (n : ℝ) + 1) - ε) * optCost inst cust < assignmentCost inst cust g := by
  intro inst L
  have hL : 0 < L := linearGap_L_pos hd hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htri_ge1 : (1 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith only [hn2]
  have hd_tri_ge : d ≤ d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by nlinarith only [hd, htri_ge1]
  let Rbound : ℝ := 4 * ((n : ℝ) ^ 2 + 2) * (n : ℝ)
  have hRbound_pos : 0 < Rbound := by positivity
  let δ : ℝ := min (d / 8) (ε * d / Rbound)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_d8 : δ ≤ d / 8 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε * d / Rbound := min_le_right _ _
  let zeroV : Fin n := ⟨0, by omega⟩
  let lastV : Fin n := ⟨n - 1, by omega⟩
  let pCoord : Fin n → ℝ := fun k ↦ d * ((k.1 : ℝ) * ((k.1 : ℝ) + 1) / 2)
  let p₀ : AddCircle L := ((L - d / 2 + δ : ℝ) : AddCircle L)
  let cust : Fin n → AddCircle L := fun i ↦
    if i.1 = 0 then p₀ else ((pCoord ⟨i.1 - 1, by omega⟩ + δ : ℝ) : AddCircle L)
  let g : Fin n → Fin n := id
  let o : Fin n → Fin n := fun i ↦ if i.1 = 0 then lastV else ⟨i.1 - 1, by omega⟩
  have hp₀_dist : ∀ f : Fin n,
      dist p₀ (inst.pos f) = min ((L - d / 2 + δ) - pCoord f) (pCoord f + d / 2 - δ) := by
    intro f
    have hfl := linearGap_pos_le_last hd hn f
    have hp0 : 0 ≤ pCoord f := linearGap_pos_nonneg hd f.1
    have h0 : 0 ≤ (L - d / 2 + δ) - pCoord f := by dsimp only [L, pCoord] at *; linarith
    have hle : (L - d / 2 + δ) - pCoord f ≤ L := by linarith
    dsimp only [p₀, inst, linearGapCircleInstance]
    rw [addCircle_dist_coe_eq_min hL h0 hle]
    have h2 : L - ((L - d / 2 + δ) - pCoord f) = pCoord f + d / 2 - δ := by ring
    rw [h2]
  have hd_p₀_0 : dist p₀ (inst.pos zeroV) = d / 2 - δ := by
    rw [hp₀_dist zeroV]
    have hp0 : pCoord zeroV = 0 := by simp [pCoord, zeroV]
    rw [hp0, sub_zero, zero_add]
    exact min_eq_right (by dsimp only [L]; linarith)
  have hd_p₀_last : dist p₀ (inst.pos lastV) = d / 2 + δ := by
    rw [hp₀_dist lastV]
    have hplast : pCoord lastV = d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      dsimp only [pCoord, lastV]
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]; ring
    rw [hplast]
    have h1 : (L - d / 2 + δ) - d * ((n : ℝ) * ((n : ℝ) - 1) / 2) = d / 2 + δ := by
      dsimp only [L]; ring
    rw [h1]
    exact min_eq_left (by linarith)
  have hd_p₀_other : ∀ f : Fin n, f ≠ zeroV → f ≠ lastV → d / 2 - δ < dist p₀ (inst.pos f) := by
    intro f hf0 hfl
    have hf1 : (1 : ℝ) ≤ (f.1 : ℝ) := by
      have : f.1 ≠ 0 := fun h ↦ hf0 (Fin.ext h)
      exact_mod_cast (show 1 ≤ f.1 by omega)
    have hpf_ge : d ≤ pCoord f := by
      have htri : (1 : ℝ) ≤ (f.1 : ℝ) * ((f.1 : ℝ) + 1) / 2 := by nlinarith only [hf1]
      dsimp only [pCoord]; nlinarith only [hd, htri]
    have hfl' := linearGap_pos_le_last hd hn f
    rw [hp₀_dist f]
    exact lt_min (by dsimp only [L, pCoord] at *; linarith) (by linarith)
  have hd_shift_ge : ∀ (i f : Fin n), 1 ≤ i.1 → i.1 ≤ f.1 →
      dist ((pCoord ⟨i.1 - 1, by omega⟩ + δ : ℝ) : AddCircle L) (inst.pos f) =
        min ((pCoord f - pCoord ⟨i.1 - 1, by omega⟩) - δ)
            (L - (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) + δ) := by
    intro i f hi hif
    have hdiff_ge : (i.1 : ℝ) * d ≤ pCoord f - pCoord ⟨i.1 - 1, by omega⟩ := by
      have h1 := linearGap_pos_mono hd hif
      have h2 : pCoord i - pCoord ⟨i.1 - 1, by omega⟩ = (i.1 : ℝ) * d := by
        dsimp only [pCoord]; rw [Nat.cast_sub hi, Nat.cast_one]; ring
      dsimp only [pCoord] at *; linarith
    have hi1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi
    have h0 : 0 ≤ pCoord f - (pCoord ⟨i.1 - 1, by omega⟩ + δ) := by nlinarith
    have hle : pCoord f - (pCoord ⟨i.1 - 1, by omega⟩ + δ) ≤ L := by
      have hfl := linearGap_pos_le_last hd hn f
      have hp0 : 0 ≤ pCoord ⟨i.1 - 1, by omega⟩ := linearGap_pos_nonneg hd (i.1 - 1)
      dsimp only [L, pCoord] at *; linarith
    rw [dist_comm]
    dsimp only [inst, linearGapCircleInstance]
    rw [addCircle_dist_coe_eq_min hL h0 hle]
    have h1 : pCoord f - (pCoord ⟨i.1 - 1, by omega⟩ + δ) =
        (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) - δ := by ring
    have h2 : L - (pCoord f - (pCoord ⟨i.1 - 1, by omega⟩ + δ)) =
        L - (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) + δ := by ring
    rw [h2, h1]
  have hd_shift_step : ∀ i : Fin n, 1 ≤ i.1 →
      dist ((pCoord ⟨i.1 - 1, by omega⟩ + δ : ℝ) : AddCircle L) (inst.pos i) =
        (i.1 : ℝ) * d - δ := by
    intro i hi
    rw [hd_shift_ge i i hi le_rfl]
    have hdiff : pCoord i - pCoord ⟨i.1 - 1, by omega⟩ = (i.1 : ℝ) * d := by
      dsimp only [pCoord]; rw [Nat.cast_sub hi, Nat.cast_one]; ring
    rw [hdiff]
    have hi_le : (i.1 : ℝ) ≤ (n : ℝ) - 1 := by
      have h' : (i.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 ≤ n - 1 by omega)
      rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
    have h2i : 2 * (i.1 : ℝ) ≤ 1 + (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hquad : 0 ≤ ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
        rcases eq_or_lt_of_le hn with rfl | hgt
        · norm_num
        · have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
          nlinarith
      nlinarith
    exact min_eq_left (by dsimp only [L]; nlinarith)
  have hval : IsValidInput inst cust :=
    IsValidInput.mk (fun _ ↦ Set.mem_univ _) (by simp [inst, linearGapCircleInstance])
  have hg_feas : IsFeasibleAssignment inst g :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) g).mpr Function.injective_id
  have hsg : IsStrictGreedyAssignment inst cust g := by
    refine IsStrictGreedyAssignment.mk hg_feas (fun i f hf hne ↦ ?_)
    have hprev := (isAvailableBefore_iff_of_cap_one (fun _ ↦ rfl) g i f).mp hf
    by_cases h0 : i.1 = 0
    · have hi0 : i = zeroV := Fin.ext h0
      rw [hi0] at hne ⊢
      simp only [cust, g, id_eq, zeroV, ↓reduceIte, hd_p₀_0]
      by_cases hfl : f = lastV
      · rw [hfl, hd_p₀_last]; linarith
      · exact hd_p₀_other f hne hfl
    · have hf_gt : i.1 < f.1 := by
        by_contra hle
        push Not at hle
        exact hprev f (lt_of_le_of_ne (Fin.le_def.mpr hle) hne) rfl
      simp only [cust, g, id_eq, h0, ↓reduceIte]
      rw [hd_shift_step i (by omega), hd_shift_ge i f (by omega) hf_gt.le]
      have hcw : (i.1 : ℝ) * d - δ < (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) - δ := by
        have h1 : (i.1 : ℝ) + 1 ≤ (f.1 : ℝ) := by exact_mod_cast hf_gt
        have h2 : pCoord i - pCoord ⟨i.1 - 1, by omega⟩ = (i.1 : ℝ) * d := by
          dsimp only [pCoord]; rw [Nat.cast_sub (show 1 ≤ i.1 by omega), Nat.cast_one]; ring
        have hlt_tri : (i.1 : ℝ) * ((i.1 : ℝ) + 1) / 2 < (f.1 : ℝ) * ((f.1 : ℝ) + 1) / 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
        have hlt_p : pCoord i < pCoord f := by
          dsimp only [pCoord]; exact mul_lt_mul_of_pos_left hlt_tri hd
        linarith
      have hccw : (i.1 : ℝ) * d - δ < L - (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) + δ := by
        have hfl := linearGap_pos_le_last hd hn f
        have hprev_eq : pCoord ⟨i.1 - 1, by omega⟩ = d * (((i.1 : ℝ) - 1) * (i.1 : ℝ) / 2) := by
          dsimp only [pCoord]; rw [Nat.cast_sub (show 1 ≤ i.1 by omega), Nat.cast_one]; ring
        have hquad : (0 : ℝ) ≤ ((i.1 : ℝ) - 1) * ((i.1 : ℝ) - 2) := by
          rcases eq_or_lt_of_le (show 1 ≤ i.1 by omega) with hi1 | hgt
          · rw [← hi1]; norm_num
          · have : (2 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hgt
            nlinarith
        have hi_le : (i.1 : ℝ) ≤ 1 + ((i.1 : ℝ) - 1) * (i.1 : ℝ) / 2 := by linarith
        have hstep_ccw : (i.1 : ℝ) * d ≤ d + d * (((i.1 : ℝ) - 1) * (i.1 : ℝ) / 2) := by
          nlinarith [hd, hi_le]
        have hL_eq : L = d + d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by dsimp only [L]; ring
        have hfl' : pCoord f ≤ d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := hfl
        linarith
      exact lt_min hcw hccw
  have ho_inj : Function.Injective o := shift_pred_injective (by omega)
  have ho_feas : IsFeasibleAssignment inst o :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) o).mpr ho_inj
  have hcost_o : assignmentCost inst cust o = d / 2 + (n : ℝ) * δ := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin n,
        dist (cust i) (inst.pos (o i)) = δ + if i = zeroV then d / 2 else 0 := by
      intro i
      by_cases h0 : i = zeroV
      · subst h0
        simp only [cust, o, zeroV, ↓reduceIte, hd_p₀_last]; ring
      · have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        simp only [cust, o, h0, h0', ↓reduceIte, add_zero]
        dsimp only [inst, linearGapCircleInstance]
        have hsub : (pCoord ⟨i.1 - 1, by omega⟩ + δ) - pCoord ⟨i.1 - 1, by omega⟩ = δ := by ring
        rw [addCircle_dist_coe_eq_abs hL (by
          rw [hsub, abs_of_pos hδ_pos]; dsimp only [L]; linarith), hsub, abs_of_pos hδ_pos]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hsum_fin : (∑ i : Fin n, (i.1 : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hnat : 2 * ∑ i : Fin n, i.1 = n * (n - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n, mul_comm]
      exact Finset.sum_range_id_mul_two n
    have hreal : (2 : ℝ) * ∑ i : Fin n, (i.1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hcast : ((2 * ∑ i : Fin n, i.1 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hcast
      exact hcast
    linarith
  have hcost_g : assignmentCost inst cust g =
      ((n : ℝ) ^ 2 - (n : ℝ) + 1) * (d / 2) - (n : ℝ) * δ := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin n,
        dist (cust i) (inst.pos (g i)) =
          ((i.1 : ℝ) * d - δ) + if i = zeroV then d / 2 else 0 := by
      intro i
      by_cases h0 : i = zeroV
      · subst h0
        simp only [cust, g, id_eq, zeroV, ↓reduceIte, Nat.cast_zero, zero_mul, hd_p₀_0]; ring
      · have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        simp only [cust, g, id_eq, h0, h0', ↓reduceIte, add_zero]
        exact hd_shift_step i (by omega)
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hopt_ge : d / 2 - δ ≤ optCost inst cust := by
    apply le_optCost hval.le_totalCap
    intro o' _
    rw [assignmentCost_eq_sum]
    calc d / 2 - δ ≤ dist (cust zeroV) (inst.pos (o' zeroV)) := by
          simp only [cust, zeroV, ↓reduceIte]
          by_cases hf0 : o' zeroV = zeroV
          · rw [hf0, hd_p₀_0]
          · by_cases hfl : o' zeroV = lastV
            · rw [hfl, hd_p₀_last]; linarith
            · exact (hd_p₀_other (o' zeroV) hf0 hfl).le
      _ ≤ ∑ i : Fin n, dist (cust i) (inst.pos (o' i)) :=
          Finset.single_le_sum (f := fun i : Fin n ↦ dist (cust i) (inst.pos (o' i)))
            (fun _ _ ↦ dist_nonneg) (Finset.mem_univ zeroV)
  have hopt_pos : 0 < optCost inst cust := by linarith only [hopt_ge, hd, hδ_le_d8]
  have hopt_le : optCost inst cust ≤ d / 2 + (n : ℝ) * δ := by
    rw [← hcost_o]; exact optCost_le ho_feas
  refine ⟨cust, g, hval, hsg, hopt_pos, ?_⟩
  rw [hcost_g]
  by_cases hpos : 0 ≤ ((n : ℝ) ^ 2 - (n : ℝ) + 1) - ε
  · have hmul :
        (((n : ℝ) ^ 2 - (n : ℝ) + 1) - ε) * optCost inst cust ≤
          (((n : ℝ) ^ 2 - (n : ℝ) + 1) - ε) * (d / 2 + (n : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left hopt_le hpos
    have hδ_bound : ((n : ℝ) ^ 2 + 2) * (n : ℝ) * δ ≤ ε * d / 4 := by
      have h1 : δ * Rbound ≤ ε * d := (le_div_iff₀ hRbound_pos).mp hδ_le_eps
      have h2 : Rbound = 4 * (((n : ℝ) ^ 2 + 2) * (n : ℝ)) := by simp only [Rbound]; ring
      nlinarith only [h1, h2]
    have hgap : (((n : ℝ) ^ 2 - (n : ℝ) + 1) - ε) * (d / 2 + (n : ℝ) * δ) <
        ((n : ℝ) ^ 2 - (n : ℝ) + 1) * (d / 2) - (n : ℝ) * δ := by
      have hexp : (((n : ℝ) ^ 2 - (n : ℝ) + 1) - ε) * (d / 2 + (n : ℝ) * δ) =
          ((n : ℝ) ^ 2 - (n : ℝ) + 1) * (d / 2) +
            ((n : ℝ) ^ 2 - (n : ℝ) + 1) * ((n : ℝ) * δ) - ε * (d / 2) - ε * ((n : ℝ) * δ) := by
        ring
      have h1 : (((n : ℝ) ^ 2 - (n : ℝ) + 1) + 1) * ((n : ℝ) * δ) ≤
          ((n : ℝ) ^ 2 + 2) * (n : ℝ) * δ := by nlinarith only [hn2, hδ_pos]
      have h1' : ((n : ℝ) ^ 2 - (n : ℝ) + 1) * ((n : ℝ) * δ) + (n : ℝ) * δ ≤
          ((n : ℝ) ^ 2 + 2) * (n : ℝ) * δ := by linarith only [h1]
      have h2 : 0 ≤ ε * ((n : ℝ) * δ) := by positivity
      have h3 : 0 < ε * d := mul_pos hε hd
      linarith only [hexp, h1', h2, h3, hδ_bound]
    linarith only [hmul, hgap]
  · push Not at hpos
    have hneg : (((n : ℝ) ^ 2 - (n : ℝ) + 1) - ε) * optCost inst cust < 0 :=
      mul_neg_of_neg_of_pos hpos hopt_pos
    have hpos_g : 0 < ((n : ℝ) ^ 2 - (n : ℝ) + 1) * (d / 2) - (n : ℝ) * δ := by
      have h1 : (n : ℝ) * δ ≤ (n : ℝ) * (d / 8) := by nlinarith only [hn2, hδ_le_d8]
      have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 - (n : ℝ) + 1 := by nlinarith only [hn2]
      nlinarith only [h1, hnn, hn2, hd]
    linarith only [hneg, hpos_g]

/-! ### Case 4: Exponentially Varying Gaps (`2^n - 1`, `main.tex:48, 65, 691-712, 722`) -/

private lemma expGap_pow_mono {a b : ℕ} (hab : a ≤ b) :
    ((2 : ℝ) ^ a : ℝ) ≤ (2 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hab

private lemma expGap_pow_lt {a b : ℕ} (hab : a < b) :
    ((2 : ℝ) ^ a : ℝ) < (2 : ℝ) ^ b :=
  pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hab

private lemma expGap_sum_pow (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≠ 0), (2 : ℝ) ^ (i.1 - 1)) =
      (2 : ℝ) ^ (n - 1) - 1 := by
  have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, (2 : ℝ) ^ k) = (2 : ℝ) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Fin.val_succ,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, Nat.add_sub_cancel]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ) ^ k) m]
  exact hgeom m

/-- Case 4 (`main.tex:48, 65, 691-712, 722`, Exponentially Varying Gaps): for `n ≥ 2` unit-capacity
facilities on a circle with exponentially varying consecutive arc gaps `d, 2d, ..., 2 ^ (n - 2) * d`
and closing gap `d`, the greedy algorithm achieves exact ratio `2 ^ n - 1` (and hence strictly
exceeds `2 ^ (n - 1)` from the display typo at `main.tex:707`). -/
theorem circle_case4_exponential_gap_lower_bound {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    let inst := exponentialGapCircleInstance d n
    let L := d * (2 : ℝ) ^ (n - 1)
    ∃ (cust : Fin n → AddCircle L) (g : Fin n → Fin n),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = d / 2 ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = ((2 : ℝ) ^ n - 1) * optCost inst cust ∧
      assignmentCost inst cust g / optCost inst cust = (2 : ℝ) ^ n - 1 ∧
      (2 : ℝ) ^ (n - 1) < assignmentCost inst cust g / optCost inst cust := by
  intro inst L
  have hL : 0 < L := by positivity
  have h2n1_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    have := expGap_pow_mono (show 1 ≤ n - 1 by omega)
    simpa using this
  let zeroV : Fin n := ⟨0, by omega⟩
  let lastV : Fin n := ⟨n - 1, by omega⟩
  let pCoord : Fin n → ℝ := fun k ↦ d * ((2 : ℝ) ^ k.1 - 1)
  let M : AddCircle L := ((L - d / 2 : ℝ) : AddCircle L)
  have hp_le_last : ∀ k : Fin n, pCoord k ≤ d * ((2 : ℝ) ^ (n - 1) - 1) := by
    intro k
    have hpow := expGap_pow_mono (show k.1 ≤ n - 1 by omega)
    dsimp only [pCoord]; nlinarith
  have hp_nonneg : ∀ k : Fin n, 0 ≤ pCoord k := by
    intro k
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k.1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    dsimp only [pCoord]; nlinarith
  have hM_dist : ∀ f : Fin n,
      dist M (inst.pos f) = min ((L - d / 2) - pCoord f) (pCoord f + d / 2) := by
    intro f
    have hfl := hp_le_last f
    have h0 : 0 ≤ (L - d / 2) - pCoord f := by dsimp only [L] at *; linarith
    have hle : (L - d / 2) - pCoord f ≤ L := by linarith [hp_nonneg f]
    dsimp only [M, inst, exponentialGapCircleInstance]
    rw [addCircle_dist_coe_eq_min hL h0 hle]
    have h2 : L - ((L - d / 2) - pCoord f) = pCoord f + d / 2 := by ring
    rw [h2]
  have hM0 : dist M (inst.pos zeroV) = d / 2 := by
    rw [hM_dist zeroV]
    have hp0 : pCoord zeroV = 0 := by simp [pCoord, zeroV]
    rw [hp0, sub_zero, zero_add]
    exact min_eq_right (by dsimp only [L]; nlinarith)
  have hMlast : dist M (inst.pos lastV) = d / 2 := by
    rw [hM_dist lastV]
    have hplast : pCoord lastV = d * ((2 : ℝ) ^ (n - 1) - 1) := by simp [pCoord, lastV]
    rw [hplast]
    have h1 : (L - d / 2) - d * ((2 : ℝ) ^ (n - 1) - 1) = d / 2 := by dsimp only [L]; ring
    rw [h1]
    exact min_eq_left (by nlinarith)
  have hMge : ∀ f : Fin n, d / 2 ≤ dist M (inst.pos f) := by
    intro f
    rw [hM_dist f]
    have hfl := hp_le_last f
    exact le_min (by dsimp only [L] at *; linarith) (by linarith [hp_nonneg f])
  have hdist_pos : ∀ a b : Fin n, a.1 ≤ b.1 →
      dist (inst.pos a) (inst.pos b) = min (pCoord b - pCoord a) (L - (pCoord b - pCoord a)) := by
    intro a b hab
    rw [dist_comm]
    have hpow := expGap_pow_mono hab
    have h0 : 0 ≤ pCoord b - pCoord a := by dsimp only [pCoord]; nlinarith
    have hle : pCoord b - pCoord a ≤ L := by
      have hbl := hp_le_last b
      dsimp only [L] at *; linarith [hp_nonneg a]
    dsimp only [inst, exponentialGapCircleInstance]
    exact addCircle_dist_coe_eq_min hL h0 hle
  have hstep_diff : ∀ i : Fin n, 1 ≤ i.1 →
      pCoord i - pCoord ⟨i.1 - 1, by omega⟩ = d * (2 : ℝ) ^ (i.1 - 1) := by
    intro i hi
    have hpow : (2 : ℝ) ^ i.1 = 2 * (2 : ℝ) ^ (i.1 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hi]
    dsimp only [pCoord]; rw [hpow]; ring
  have hstep_dist : ∀ i : Fin n, 1 ≤ i.1 →
      dist (inst.pos ⟨i.1 - 1, by omega⟩) (inst.pos i) = d * (2 : ℝ) ^ (i.1 - 1) := by
    intro i hi
    rw [hdist_pos ⟨i.1 - 1, by omega⟩ i (by dsimp; omega), hstep_diff i hi]
    have hpow : (2 : ℝ) ^ (i.1 - 1) ≤ (2 : ℝ) ^ (n - 2) :=
      expGap_pow_mono (show i.1 - 1 ≤ n - 2 by omega)
    have hdouble : 2 * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    exact min_eq_left (by dsimp only [L]; nlinarith)
  let cust : Fin n → AddCircle L := fun i ↦
    if i.1 = 0 then M else inst.pos ⟨i.1 - 1, by omega⟩
  let g : Fin n → Fin n := id
  let o : Fin n → Fin n := fun i ↦ if i.1 = 0 then lastV else ⟨i.1 - 1, by omega⟩
  have hval : IsValidInput inst cust :=
    IsValidInput.mk (fun _ ↦ Set.mem_univ _) (by simp [inst, exponentialGapCircleInstance])
  have hg_feas : IsFeasibleAssignment inst g :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) g).mpr Function.injective_id
  have hg : IsGreedyAssignment inst cust g := by
    refine IsGreedyAssignment.mk hg_feas (fun i f hf ↦ ?_)
    have hprev := (isAvailableBefore_iff_of_cap_one (fun _ ↦ rfl) g i f).mp hf
    by_cases h0 : i.1 = 0
    · have hi0 : i = zeroV := Fin.ext h0
      rw [hi0]
      simp only [cust, g, id_eq, zeroV, ↓reduceIte, hM0]
      exact hMge f
    · have hf_ge : i.1 ≤ f.1 := by
        by_contra hlt
        push Not at hlt
        exact hprev f (Fin.lt_def.mpr hlt) rfl
      simp only [cust, g, id_eq, h0, ↓reduceIte]
      rw [hstep_dist i (by omega), hdist_pos ⟨i.1 - 1, by omega⟩ f (by dsimp; omega)]
      have hcw : d * (2 : ℝ) ^ (i.1 - 1) ≤ pCoord f - pCoord ⟨i.1 - 1, by omega⟩ := by
        have hpow := expGap_pow_mono hf_ge
        have hdiff := hstep_diff i (by omega)
        dsimp only [pCoord] at *; nlinarith
      have hccw : d * (2 : ℝ) ^ (i.1 - 1) ≤ L - (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) := by
        have hfl := hp_le_last f
        dsimp only [L, pCoord] at *; linarith
      exact le_min hcw hccw
  have ho_inj : Function.Injective o := shift_pred_injective (by omega)
  have ho_feas : IsFeasibleAssignment inst o :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) o).mpr ho_inj
  have hcost_o : assignmentCost inst cust o = d / 2 := by
    rw [assignmentCost_eq_sum]
    rw [Finset.sum_eq_single zeroV]
    · simp only [cust, o, zeroV, ↓reduceIte, hMlast]
    · intro i _ hne
      have h0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp only [cust, o, h0, ↓reduceIte, dist_self]
    · intro h; exact absurd (Finset.mem_univ zeroV) h
  have hopt_eq : optCost inst cust = d / 2 := by
    apply le_antisymm
    · rw [← hcost_o]; exact optCost_le ho_feas
    · apply le_optCost hval.le_totalCap
      intro o' _
      rw [assignmentCost_eq_sum]
      calc d / 2 ≤ dist (cust zeroV) (inst.pos (o' zeroV)) := by
            simp only [cust, zeroV, ↓reduceIte]; exact hMge (o' zeroV)
        _ ≤ ∑ i : Fin n, dist (cust i) (inst.pos (o' i)) :=
            Finset.single_le_sum (f := fun i : Fin n ↦ dist (cust i) (inst.pos (o' i)))
              (fun _ _ ↦ dist_nonneg) (Finset.mem_univ zeroV)
  have hcost_g : assignmentCost inst cust g = ((2 : ℝ) ^ n - 1) * (d / 2) := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin n,
        dist (cust i) (inst.pos (g i)) =
          (if i = zeroV then d / 2 else 0) + (if i.1 ≠ 0 then d * (2 : ℝ) ^ (i.1 - 1) else 0) := by
      intro i
      by_cases h0 : i = zeroV
      · subst h0
        simp [cust, g, zeroV, hM0]
      · have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        simp [cust, g, h0, h0', hstep_dist i (by omega)]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite, Finset.sum_const_zero,
      add_zero, ← Finset.mul_sum, expGap_sum_pow n (by omega)]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ n by omega)]
    rw [hpow]; ring
  have hratio : assignmentCost inst cust g / optCost inst cust = (2 : ℝ) ^ n - 1 := by
    rw [hcost_g, hopt_eq]
    have hne : d / 2 ≠ 0 := by positivity
    field_simp [hne]
  have hgt_pow : (2 : ℝ) ^ (n - 1) < (2 : ℝ) ^ n - 1 := by
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ n by omega)]
    linarith
  exact ⟨cust, g, hval, hg, hopt_eq, by rw [hopt_eq]; positivity,
    by rw [hcost_g, hopt_eq], hratio, by rw [hratio]; exact hgt_pow⟩

/-- Tie-breaking-independent strengthening of Case 4 (`main.tex:48, 65, 691-712, 722`): for every
`n ≥ 2`, `d > 0`, and `ε > 0`, there exists a valid `n`-customer sequence on
`exponentialGapCircleInstance d n` whose **unique** (strict) greedy assignment satisfies
`((2 ^ n - 1) - ε) * optCost < assignmentCost`. -/
theorem circle_case4_exponential_gap_lower_bound_strict {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) :
    let inst := exponentialGapCircleInstance d n
    let L := d * (2 : ℝ) ^ (n - 1)
    ∃ (cust : Fin n → AddCircle L) (g : Fin n → Fin n),
      IsValidInput inst cust ∧
      IsStrictGreedyAssignment inst cust g ∧
      0 < optCost inst cust ∧
      (((2 : ℝ) ^ n - 1) - ε) * optCost inst cust < assignmentCost inst cust g := by
  intro inst L
  have hL : 0 < L := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2n1_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    have := expGap_pow_mono (show 1 ≤ n - 1 by omega)
    simpa using this
  let Rbound : ℝ := 4 * ((2 : ℝ) ^ n + 1) * (n : ℝ)
  have hRbound_pos : 0 < Rbound := by positivity
  let δ : ℝ := min (d / 8) (ε * d / Rbound)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_d8 : δ ≤ d / 8 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε * d / Rbound := min_le_right _ _
  let zeroV : Fin n := ⟨0, by omega⟩
  let lastV : Fin n := ⟨n - 1, by omega⟩
  let pCoord : Fin n → ℝ := fun k ↦ d * ((2 : ℝ) ^ k.1 - 1)
  have hp_le_last : ∀ k : Fin n, pCoord k ≤ d * ((2 : ℝ) ^ (n - 1) - 1) := by
    intro k
    have hpow := expGap_pow_mono (show k.1 ≤ n - 1 by omega)
    dsimp only [pCoord]; nlinarith
  have hp_nonneg : ∀ k : Fin n, 0 ≤ pCoord k := by
    intro k
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k.1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    dsimp only [pCoord]; nlinarith
  let p₀ : AddCircle L := ((L - d / 2 + δ : ℝ) : AddCircle L)
  let cust : Fin n → AddCircle L := fun i ↦
    if i.1 = 0 then p₀ else ((pCoord ⟨i.1 - 1, by omega⟩ + δ : ℝ) : AddCircle L)
  let g : Fin n → Fin n := id
  let o : Fin n → Fin n := fun i ↦ if i.1 = 0 then lastV else ⟨i.1 - 1, by omega⟩
  have hp₀_dist : ∀ f : Fin n,
      dist p₀ (inst.pos f) = min ((L - d / 2 + δ) - pCoord f) (pCoord f + d / 2 - δ) := by
    intro f
    have hfl := hp_le_last f
    have h0 : 0 ≤ (L - d / 2 + δ) - pCoord f := by dsimp only [L] at *; linarith
    have hle : (L - d / 2 + δ) - pCoord f ≤ L := by linarith [hp_nonneg f]
    dsimp only [p₀, inst, exponentialGapCircleInstance]
    rw [addCircle_dist_coe_eq_min hL h0 hle]
    have h2 : L - ((L - d / 2 + δ) - pCoord f) = pCoord f + d / 2 - δ := by ring
    rw [h2]
  have hd_p₀_0 : dist p₀ (inst.pos zeroV) = d / 2 - δ := by
    rw [hp₀_dist zeroV]
    have hp0 : pCoord zeroV = 0 := by simp [pCoord, zeroV]
    rw [hp0, sub_zero, zero_add]
    exact min_eq_right (by dsimp only [L]; nlinarith)
  have hd_p₀_last : dist p₀ (inst.pos lastV) = d / 2 + δ := by
    rw [hp₀_dist lastV]
    have hplast : pCoord lastV = d * ((2 : ℝ) ^ (n - 1) - 1) := by simp [pCoord, lastV]
    rw [hplast]
    have h1 : (L - d / 2 + δ) - d * ((2 : ℝ) ^ (n - 1) - 1) = d / 2 + δ := by dsimp only [L]; ring
    rw [h1]
    exact min_eq_left (by nlinarith)
  have hd_p₀_other : ∀ f : Fin n, f ≠ zeroV → f ≠ lastV → d / 2 - δ < dist p₀ (inst.pos f) := by
    intro f hf0 hfl
    have hf1 : 1 ≤ f.1 := by
      have : f.1 ≠ 0 := fun h ↦ hf0 (Fin.ext h); omega
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ f.1 := by
      have := expGap_pow_mono hf1; simpa using this
    have hpf_ge : d ≤ pCoord f := by dsimp only [pCoord]; nlinarith
    have hfl' := hp_le_last f
    rw [hp₀_dist f]
    exact lt_min (by dsimp only [L] at *; linarith) (by linarith)
  have hstep_diff : ∀ i : Fin n, 1 ≤ i.1 →
      pCoord i - pCoord ⟨i.1 - 1, by omega⟩ = d * (2 : ℝ) ^ (i.1 - 1) := by
    intro i hi
    have hpow : (2 : ℝ) ^ i.1 = 2 * (2 : ℝ) ^ (i.1 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hi]
    dsimp only [pCoord]; rw [hpow]; ring
  have hd_shift_ge : ∀ (i f : Fin n), 1 ≤ i.1 → i.1 ≤ f.1 →
      dist ((pCoord ⟨i.1 - 1, by omega⟩ + δ : ℝ) : AddCircle L) (inst.pos f) =
        min ((pCoord f - pCoord ⟨i.1 - 1, by omega⟩) - δ)
            (L - (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) + δ) := by
    intro i f hi hif
    have hpow := expGap_pow_mono hif
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i.1 - 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hdiff_ge : d * (2 : ℝ) ^ (i.1 - 1) ≤ pCoord f - pCoord ⟨i.1 - 1, by omega⟩ := by
      have hd' := hstep_diff i hi
      dsimp only [pCoord] at *; nlinarith
    have h0 : 0 ≤ pCoord f - (pCoord ⟨i.1 - 1, by omega⟩ + δ) := by nlinarith
    have hle : pCoord f - (pCoord ⟨i.1 - 1, by omega⟩ + δ) ≤ L := by
      have hfl := hp_le_last f
      dsimp only [L] at *; linarith [hp_nonneg ⟨i.1 - 1, by omega⟩]
    rw [dist_comm]
    dsimp only [inst, exponentialGapCircleInstance]
    rw [addCircle_dist_coe_eq_min hL h0 hle]
    have h1 : pCoord f - (pCoord ⟨i.1 - 1, by omega⟩ + δ) =
        (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) - δ := by ring
    have h2 : L - (pCoord f - (pCoord ⟨i.1 - 1, by omega⟩ + δ)) =
        L - (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) + δ := by ring
    rw [h2, h1]
  have hd_shift_step : ∀ i : Fin n, 1 ≤ i.1 →
      dist ((pCoord ⟨i.1 - 1, by omega⟩ + δ : ℝ) : AddCircle L) (inst.pos i) =
        d * (2 : ℝ) ^ (i.1 - 1) - δ := by
    intro i hi
    rw [hd_shift_ge i i hi le_rfl, hstep_diff i hi]
    have hpow : (2 : ℝ) ^ (i.1 - 1) ≤ (2 : ℝ) ^ (n - 2) :=
      expGap_pow_mono (show i.1 - 1 ≤ n - 2 by omega)
    have hdouble : 2 * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    exact min_eq_left (by dsimp only [L]; nlinarith)
  have hval : IsValidInput inst cust :=
    IsValidInput.mk (fun _ ↦ Set.mem_univ _) (by simp [inst, exponentialGapCircleInstance])
  have hg_feas : IsFeasibleAssignment inst g :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) g).mpr Function.injective_id
  have hsg : IsStrictGreedyAssignment inst cust g := by
    refine IsStrictGreedyAssignment.mk hg_feas (fun i f hf hne ↦ ?_)
    have hprev := (isAvailableBefore_iff_of_cap_one (fun _ ↦ rfl) g i f).mp hf
    by_cases h0 : i.1 = 0
    · have hi0 : i = zeroV := Fin.ext h0
      rw [hi0] at hne ⊢
      simp only [cust, g, id_eq, zeroV, ↓reduceIte, hd_p₀_0]
      by_cases hfl : f = lastV
      · rw [hfl, hd_p₀_last]; linarith
      · exact hd_p₀_other f hne hfl
    · have hf_gt : i.1 < f.1 := by
        by_contra hle
        push Not at hle
        exact hprev f (lt_of_le_of_ne (Fin.le_def.mpr hle) hne) rfl
      simp only [cust, g, id_eq, h0, ↓reduceIte]
      rw [hd_shift_step i (by omega), hd_shift_ge i f (by omega) hf_gt.le]
      have hcw : d * (2 : ℝ) ^ (i.1 - 1) - δ < (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) - δ := by
        have hlt_pow := expGap_pow_lt hf_gt
        have hdiff := hstep_diff i (by omega)
        dsimp only [pCoord] at *; nlinarith
      have hccw : d * (2 : ℝ) ^ (i.1 - 1) - δ <
          L - (pCoord f - pCoord ⟨i.1 - 1, by omega⟩) + δ := by
        have hfl := hp_le_last f
        dsimp only [L, pCoord] at *; linarith
      exact lt_min hcw hccw
  have ho_inj : Function.Injective o := shift_pred_injective (by omega)
  have ho_feas : IsFeasibleAssignment inst o :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) o).mpr ho_inj
  have hcost_o : assignmentCost inst cust o = d / 2 + (n : ℝ) * δ := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin n,
        dist (cust i) (inst.pos (o i)) = δ + if i = zeroV then d / 2 else 0 := by
      intro i
      by_cases h0 : i = zeroV
      · subst h0
        simp only [cust, o, zeroV, ↓reduceIte, hd_p₀_last]; ring
      · have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        simp only [cust, o, h0, h0', ↓reduceIte, add_zero]
        dsimp only [inst, exponentialGapCircleInstance]
        have hsub : (pCoord ⟨i.1 - 1, by omega⟩ + δ) - pCoord ⟨i.1 - 1, by omega⟩ = δ := by ring
        rw [addCircle_dist_coe_eq_abs hL (by
          rw [hsub, abs_of_pos hδ_pos]; dsimp only [L]; nlinarith), hsub, abs_of_pos hδ_pos]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hcost_g : assignmentCost inst cust g = ((2 : ℝ) ^ n - 1) * (d / 2) - (n : ℝ) * δ := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin n,
        dist (cust i) (inst.pos (g i)) =
          ((if i = zeroV then d / 2 else 0) +
            (if i.1 ≠ 0 then d * (2 : ℝ) ^ (i.1 - 1) else 0)) - δ := by
      intro i
      by_cases h0 : i = zeroV
      · subst h0
        simp [cust, g, zeroV, hd_p₀_0]
      · have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        simp only [cust, g, id_eq, h0, h0', ne_eq, not_false_eq_true, ↓reduceIte, zero_add]
        exact hd_shift_step i (by omega)
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite,
      Finset.sum_const_zero, add_zero, ← Finset.mul_sum, expGap_sum_pow n (by omega),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ n by omega)]
    rw [hpow]; ring
  have hopt_ge : d / 2 - δ ≤ optCost inst cust := by
    apply le_optCost hval.le_totalCap
    intro o' _
    rw [assignmentCost_eq_sum]
    calc d / 2 - δ ≤ dist (cust zeroV) (inst.pos (o' zeroV)) := by
          simp only [cust, zeroV, ↓reduceIte]
          by_cases hf0 : o' zeroV = zeroV
          · rw [hf0, hd_p₀_0]
          · by_cases hfl : o' zeroV = lastV
            · rw [hfl, hd_p₀_last]; linarith
            · exact (hd_p₀_other (o' zeroV) hf0 hfl).le
      _ ≤ ∑ i : Fin n, dist (cust i) (inst.pos (o' i)) :=
          Finset.single_le_sum (f := fun i : Fin n ↦ dist (cust i) (inst.pos (o' i)))
            (fun _ _ ↦ dist_nonneg) (Finset.mem_univ zeroV)
  have hopt_pos : 0 < optCost inst cust := by linarith only [hopt_ge, hd, hδ_le_d8]
  have hopt_le : optCost inst cust ≤ d / 2 + (n : ℝ) * δ := by
    rw [← hcost_o]; exact optCost_le ho_feas
  refine ⟨cust, g, hval, hsg, hopt_pos, ?_⟩
  rw [hcost_g]
  by_cases hpos : 0 ≤ ((2 : ℝ) ^ n - 1) - ε
  · have hmul :
        (((2 : ℝ) ^ n - 1) - ε) * optCost inst cust ≤
          (((2 : ℝ) ^ n - 1) - ε) * (d / 2 + (n : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left hopt_le hpos
    have hδ_bound : ((2 : ℝ) ^ n + 1) * (n : ℝ) * δ ≤ ε * d / 4 := by
      have h1 : δ * Rbound ≤ ε * d := (le_div_iff₀ hRbound_pos).mp hδ_le_eps
      have h2 : Rbound = 4 * (((2 : ℝ) ^ n + 1) * (n : ℝ)) := by simp only [Rbound]; ring
      nlinarith only [h1, h2]
    have hgap : (((2 : ℝ) ^ n - 1) - ε) * (d / 2 + (n : ℝ) * δ) <
        ((2 : ℝ) ^ n - 1) * (d / 2) - (n : ℝ) * δ := by
      have hexp : (((2 : ℝ) ^ n - 1) - ε) * (d / 2 + (n : ℝ) * δ) =
          ((2 : ℝ) ^ n - 1) * (d / 2) + ((2 : ℝ) ^ n - 1) * ((n : ℝ) * δ) -
            ε * (d / 2) - ε * ((n : ℝ) * δ) := by ring
      have h1 : 0 ≤ ε * ((n : ℝ) * δ) := by positivity
      have h2 : 0 < ε * d := mul_pos hε hd
      have h3 : ((2 : ℝ) ^ n - 1) * ((n : ℝ) * δ) + (n : ℝ) * δ ≤
          ((2 : ℝ) ^ n + 1) * (n : ℝ) * δ := by
        nlinarith only [hn_pos, hδ_pos]
      linarith only [hexp, h1, h2, h3, hδ_bound]
    linarith only [hmul, hgap]
  · push Not at hpos
    have hneg : (((2 : ℝ) ^ n - 1) - ε) * optCost inst cust < 0 :=
      mul_neg_of_neg_of_pos hpos hopt_pos
    have h2n_ge : (2 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have hnat : ∀ m : ℕ, 2 ≤ m → 2 * m ≤ 2 ^ m := by
        intro m
        induction m with
        | zero => omega
        | succ k ih =>
          intro hk
          rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
          · norm_num
          · have hih := ih (by omega)
            rw [pow_succ']
            omega
      exact_mod_cast hnat n hn
    have hpos_g : 0 < ((2 : ℝ) ^ n - 1) * (d / 2) - (n : ℝ) * δ := by
      have h1 : (n : ℝ) * δ ≤ (n : ℝ) * (d / 8) := by nlinarith only [hn_pos, hδ_le_d8]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [h1, h2n_ge, hn2, hd]
    linarith only [hneg, hpos_g]

/-- Case 4 Matching Upper Bound (`main.tex:48, 65, 691-712, 722`): every greedy assignment on
`exponentialGapCircleInstance d n` is `(2 ^ n - 1)`-competitive, by the universal
Kalyanasundaram–Pruhs theorem `isCompetitive_two_pow_sub_one`. -/
theorem circle_case4_exponential_gap_upper_bound (d : ℝ) (n : ℕ) :
    IsCompetitive (exponentialGapCircleInstance d n) ((2 : ℝ) ^ n - 1) :=
  isCompetitive_two_pow_sub_one (fun _ ↦ rfl)

/-- Exact competitive ratio `2 ^ n - 1` for Case 4 (`main.tex:48, 65, 691-712, 722`, `n ≥ 2`
unit-capacity facilities with exponentially varying arc gaps). -/
theorem circle_case4_competitive_ratio_eq_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) {d : ℝ}
    (hd : 0 < d) :
    IsCompetitive (exponentialGapCircleInstance d n) ((2 : ℝ) ^ n - 1) ∧
      ∀ ρ : ℝ, IsCompetitive (exponentialGapCircleInstance d n) ρ → (2 : ℝ) ^ n - 1 ≤ ρ := by
  refine ⟨circle_case4_exponential_gap_upper_bound d n, fun ρ hρ ↦ ?_⟩
  obtain ⟨cust, g, hval, hg, _, hopt_pos, hcost, _, _⟩ :=
    circle_case4_exponential_gap_lower_bound hn hd
  exact hρ.le_of_witness hval hg hopt_pos hcost.ge

end Papers.arxiv_2504_04556
