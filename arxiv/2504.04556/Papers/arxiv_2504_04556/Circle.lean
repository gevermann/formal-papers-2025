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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2504_04556.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_04556.Rectangle
import Papers.arxiv_2504_04556.RegularPolygon
import Papers.arxiv_2504_04556.Triangle

/-!
# Online Facility Assignment on a Circle: Equidistant Configurations (Section 6)

This module formalizes the equidistant circular facility assignment results of Section 6
(*Facility assignment on a Circle*, `main.tex:593-689`) of *Online Facility Assignments on
Polygons* (`arXiv:2504.04556`), using the canonical intrinsic arc-length circle `AddCircle L` from
Mathlib. Non-uniform circular spacings (Cases 3–4 with linear and exponential gaps) are formalized
in `Papers.arxiv_2504_04556.CircleNonUniform`.

## Main definitions

- `Papers.arxiv_2504_04556.equidistantCircleInstance`: `n` equidistant facilities of uniform
  capacity `cap` on the circumference `AddCircle (2 * π * R)` of a circle of radius `R`.

## Main results

- `Papers.arxiv_2504_04556.lemma4_circle_opt_lower_bound_false` and
  `Papers.arxiv_2504_04556.lemma4_circle_opt_lower_bound_false_strict`: formal disproofs of
  Lemma 4 (`main.tex:607-617`), showing `Cost_OPT(I) ≥ (m / n) * (d / 2)` fails even for pairwise
  distinct customers placed strictly off all facility locations.
- `Papers.arxiv_2504_04556.circle_case1_three_equidistant_lower_bound`,
  `Papers.arxiv_2504_04556.circle_case1_three_equidistant_upper_bound`, and
  `Papers.arxiv_2504_04556.circle_case1_three_equidistant_ratio_eq_five`: Case 1
  (`main.tex:621-644`), proving the exact competitive ratio is `5` for `3` equidistant facilities.
- `Papers.arxiv_2504_04556.circle_case2_equidistant_lower_bound` and
  `Papers.arxiv_2504_04556.circle_case2_equidistant_lower_bound_strict`: Case 2
  (`main.tex:646-668`), establishing the `2n - 1` lower bound for `n ≥ 3` equidistant facilities
  (both exact and tie-breaking-independent).
- `Papers.arxiv_2504_04556.circle_case3_equidistant_quadratic_false`: refutation of the
  "equidistantly" prose slip at `main.tex:672` (and `722`) at `n = 4`, where the exact competitive
  ratio is `7 < 13 = 4^2 - 4 + 1`.
-/

public section

namespace Papers.arxiv_2504_04556

/-! ### Equidistant Circular Facility Configurations on `AddCircle` -/

/-- `n` facilities evenly distributed along the circumference `AddCircle (2 * π * R)` of a circle
of radius `R`, each with uniform capacity `cap`. Adjacent arc spacing is `d = 2 * π * R / n`. -/
noncomputable def equidistantCircleInstance (R : ℝ) (n : ℕ) (cap : ℕ := 1) :
    FacilityInstance (AddCircle (2 * Real.pi * R)) n where
  pos := fun k ↦
    (((k.1 : ℝ) * (2 * Real.pi * R / (n : ℝ)) : ℝ) : AddCircle (2 * Real.pi * R))
  cap := fun _ ↦ cap
  domain := Set.univ

private lemma equidistantCircle_dist {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) (cap : ℕ)
    (a b : Fin n) :
    let d := 2 * Real.pi * R / (n : ℝ)
    dist ((equidistantCircleInstance R n cap).pos a)
        ((equidistantCircleInstance R n cap).pos b) =
      min |(a.1 : ℝ) - (b.1 : ℝ)| ((n : ℝ) - |(a.1 : ℝ) - (b.1 : ℝ)|) * d := by
  intro d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < 2 * Real.pi * R := by positivity
  have hd : 0 < d := by positivity
  have hnd : (n : ℝ) * d = 2 * Real.pi * R := mul_div_cancel₀ _ hn_pos.ne'
  have hlt : |(a.1 : ℝ) - (b.1 : ℝ)| ≤ (n : ℝ) := by
    have ha : (a.1 : ℝ) < (n : ℝ) := by exact_mod_cast a.2
    have hb : (b.1 : ℝ) < (n : ℝ) := by exact_mod_cast b.2
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.1, Nat.cast_nonneg (α := ℝ) b.1]
  rcases le_total (b.1 : ℝ) (a.1 : ℝ) with hba | hab
  · have h0 : 0 ≤ (a.1 : ℝ) * d - (b.1 : ℝ) * d := by nlinarith
    have hle : (a.1 : ℝ) * d - (b.1 : ℝ) * d ≤ 2 * Real.pi * R := by
      rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hlt
      rw [← hnd]; nlinarith
    dsimp only [equidistantCircleInstance]
    rw [addCircle_dist_coe_eq_min hL h0 hle, abs_of_nonneg (sub_nonneg.mpr hba)]
    have h1 : (a.1 : ℝ) * d - (b.1 : ℝ) * d = ((a.1 : ℝ) - (b.1 : ℝ)) * d := by ring
    have h2 : 2 * Real.pi * R - ((a.1 : ℝ) * d - (b.1 : ℝ) * d) =
        ((n : ℝ) - ((a.1 : ℝ) - (b.1 : ℝ))) * d := by
      rw [← hnd]; ring
    rw [h2, h1, ← min_mul_of_nonneg _ _ hd.le]
  · rw [dist_comm]
    have h0 : 0 ≤ (b.1 : ℝ) * d - (a.1 : ℝ) * d := by nlinarith
    have hle : (b.1 : ℝ) * d - (a.1 : ℝ) * d ≤ 2 * Real.pi * R := by
      rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hlt
      rw [← hnd]; nlinarith
    dsimp only [equidistantCircleInstance]
    rw [addCircle_dist_coe_eq_min hL h0 hle, abs_of_nonpos (sub_nonpos.mpr hab)]
    have h1 : (b.1 : ℝ) * d - (a.1 : ℝ) * d = -((a.1 : ℝ) - (b.1 : ℝ)) * d := by ring
    have h2 : 2 * Real.pi * R - ((b.1 : ℝ) * d - (a.1 : ℝ) * d) =
        ((n : ℝ) - -((a.1 : ℝ) - (b.1 : ℝ))) * d := by
      rw [← hnd]; ring
    rw [h2, h1, ← min_mul_of_nonneg _ _ hd.le]

/-! ### Formal Disproofs of Lemma 4 (`main.tex:607-617`) -/

/-- Strengthened disproof of Lemma 4 (`main.tex:607-617`): for every radius `R > 0`, facility
count `n ≥ 1`, uniform capacity `l ≥ 1`, and customer count `1 ≤ m ≤ n * l`, there exist `m`
pairwise distinct customers strictly off all facility locations whose optimal cost is strictly
smaller than `(m / n) * (d / 2)` where `d = 2 * π * R / n`. -/
theorem lemma4_circle_opt_lower_bound_false_strict {R : ℝ} (hR : 0 < R) {n l m : ℕ}
    (hn : 1 ≤ n) (hl : 1 ≤ l) (hm1 : 1 ≤ m) (hml : m ≤ n * l) :
    let inst := equidistantCircleInstance R n l
    let d := 2 * Real.pi * R / (n : ℝ)
    ∃ cust : Fin m → AddCircle (2 * Real.pi * R),
      IsValidInput inst cust ∧
      Function.Injective cust ∧
      (∀ (i : Fin m) (f : Fin n), cust i ≠ inst.pos f) ∧
      optCost inst cust < ((m : ℝ) / (n : ℝ)) * (d / 2) := by
  intro inst d
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hL : 0 < 2 * Real.pi * R := by positivity
  have hd : 0 < d := by positivity
  have hnd : (n : ℝ) * d = 2 * Real.pi * R := mul_div_cancel₀ _ hn_pos.ne'
  let δ : ℝ := d / (4 * (n : ℝ) * ((l : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hlδ_lt_d4n : (l : ℝ) * δ < d / (4 * (n : ℝ)) := by
    have hlt : (l : ℝ) < (l : ℝ) + 1 := by linarith
    have hden : 0 < 4 * (n : ℝ) * ((l : ℝ) + 1) := by positivity
    simp only [δ]
    rw [mul_div_assoc', div_lt_div_iff₀ hden (by positivity)]
    nlinarith
  have hlδ_lt_d : (l : ℝ) * δ < d := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : d / (4 * (n : ℝ)) ≤ d / 4 :=
      div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
    linarith
  let coord : Fin m → ℝ := fun i ↦
    ((i.1 % n : ℕ) : ℝ) * d + (((i.1 / n : ℕ) : ℝ) + 1) * δ
  let cust : Fin m → AddCircle (2 * Real.pi * R) := fun i ↦
    (coord i : AddCircle (2 * Real.pi * R))
  let assign : Fin m → Fin n := fun i ↦ ⟨i.1 % n, Nat.mod_lt i.1 hn_pos_nat⟩
  have hq_lt : ∀ i : Fin m, i.1 / n < l := fun i ↦
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.2 hml)
  have hshift_bounds : ∀ i : Fin m, 0 < (((i.1 / n : ℕ) : ℝ) + 1) * δ ∧
      (((i.1 / n : ℕ) : ℝ) + 1) * δ ≤ (l : ℝ) * δ := by
    intro i
    have hle : ((i.1 / n : ℕ) : ℝ) + 1 ≤ (l : ℝ) := by
      have : i.1 / n + 1 ≤ l := hq_lt i
      exact_mod_cast this
    exact ⟨by positivity, mul_le_mul_of_nonneg_right hle hδ_pos.le⟩
  have hcoord_bounds : ∀ i : Fin m, 0 < coord i ∧ coord i < 2 * Real.pi * R := by
    intro i
    have hsb := hshift_bounds i
    have hr_le : ((i.1 % n : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : i.1 % n ≤ n - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt i.1 hn_pos_nat)
      have h2 : ((i.1 % n : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hn, Nat.cast_one] at h2
    refine ⟨by simp only [coord]; nlinarith [Nat.cast_nonneg (α := ℝ) (i.1 % n)], ?_⟩
    simp only [coord]
    nlinarith [hnd, hlδ_lt_d]
  have hval : IsValidInput inst cust := by
    refine IsValidInput.mk (fun _ ↦ Set.mem_univ _) ?_
    simpa [inst, equidistantCircleInstance] using hml
  have hcoord_eq : ∀ x y : ℝ, 0 ≤ x → x < 2 * Real.pi * R → 0 ≤ y → y < 2 * Real.pi * R →
      ((x : AddCircle (2 * Real.pi * R)) = (y : AddCircle (2 * Real.pi * R))) → x = y := by
    intro x y hx0 hxL hy0 hyL hEq
    have hzero : ((x - y : ℝ) : AddCircle (2 * Real.pi * R)) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hEq
    rw [AddCircle.coe_eq_zero_iff] at hzero
    rcases hzero with ⟨z, hz⟩
    have hz_eq : x - y = (z : ℝ) * (2 * Real.pi * R) := by
      simpa [zsmul_eq_mul] using hz.symm
    have hz0 : z = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rcases le_total 0 (z : ℝ) with hzpos | hzneg
      · rw [abs_of_nonneg hzpos] at habs
        nlinarith
      · rw [abs_of_nonpos hzneg] at habs
        nlinarith
    rw [hz0, Int.cast_zero, zero_mul] at hz_eq
    linarith
  have hinj : Function.Injective cust := by
    intro i j hij
    have hcEq : coord i = coord j :=
      hcoord_eq (coord i) (coord j) (hcoord_bounds i).1.le (hcoord_bounds i).2
        (hcoord_bounds j).1.le (hcoord_bounds j).2 hij
    have hri_eq_rj : i.1 % n = j.1 % n := by
      by_contra hne
      have hsi := hshift_bounds i
      have hsj := hshift_bounds j
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((i.1 % n : ℕ) : ℝ) + 1 ≤ ((j.1 % n : ℕ) : ℝ) := by exact_mod_cast hlt
        simp only [coord] at hcEq
        nlinarith [hlδ_lt_d]
      · have h1 : ((j.1 % n : ℕ) : ℝ) + 1 ≤ ((i.1 % n : ℕ) : ℝ) := by exact_mod_cast hgt
        simp only [coord] at hcEq
        nlinarith [hlδ_lt_d]
    have hqi_eq_qj : i.1 / n = j.1 / n := by
      simp only [coord, hri_eq_rj] at hcEq
      have hsub : (((i.1 / n : ℕ) : ℝ) - ((j.1 / n : ℕ) : ℝ)) * δ = 0 := by linarith
      have hq : ((i.1 / n : ℕ) : ℝ) = ((j.1 / n : ℕ) : ℝ) := by
        rcases mul_eq_zero.mp hsub with h | h
        · linarith
        · exact absurd h hδ_pos.ne'
      exact_mod_cast hq
    apply Fin.ext
    rw [← Nat.div_add_mod i.1 n, ← Nat.div_add_mod j.1 n, hqi_eq_qj, hri_eq_rj]
  have hne_pos : ∀ (i : Fin m) (f : Fin n), cust i ≠ inst.pos f := by
    intro i f hEq
    have hfL : (f.1 : ℝ) * d < 2 * Real.pi * R := by
      have hf : (f.1 : ℝ) < (n : ℝ) := by exact_mod_cast f.2
      rw [← hnd]; nlinarith
    have hcEq : coord i = (f.1 : ℝ) * d :=
      hcoord_eq (coord i) ((f.1 : ℝ) * d) (hcoord_bounds i).1.le (hcoord_bounds i).2
        (by positivity) hfL hEq
    have hsi := hshift_bounds i
    rcases le_or_gt (f.1) (i.1 % n) with hle | hgt
    · have h1 : (f.1 : ℝ) ≤ ((i.1 % n : ℕ) : ℝ) := by exact_mod_cast hle
      simp only [coord] at hcEq
      nlinarith
    · have h1 : ((i.1 % n : ℕ) : ℝ) + 1 ≤ (f.1 : ℝ) := by exact_mod_cast hgt
      simp only [coord] at hcEq
      nlinarith [hlδ_lt_d]
  have hfeas : IsFeasibleAssignment inst assign := by
    refine IsFeasibleAssignment.mk (fun f ↦ ?_)
    rw [facilityLoad_eq_card]
    let emb : {i : Fin m // assign i = f} → Fin l := fun x ↦ ⟨x.1.1 / n, hq_lt x.1⟩
    have hemb : Function.Injective emb := by
      intro x y hxy
      have hdiv : x.1.1 / n = y.1.1 / n := congrArg Fin.val hxy
      have hmod : x.1.1 % n = y.1.1 % n := by
        have hx := congrArg Fin.val x.2
        have hy := congrArg Fin.val y.2
        dsimp only [assign] at hx hy
        omega
      apply Subtype.ext
      apply Fin.ext
      rw [← Nat.div_add_mod x.1.1 n, ← Nat.div_add_mod y.1.1 n, hdiv, hmod]
    have hcard_le : Fintype.card {i : Fin m // assign i = f} ≤ Fintype.card (Fin l) :=
      Fintype.card_le_of_injective emb hemb
    simpa [Fintype.card_subtype, inst, equidistantCircleInstance] using hcard_le
  have hcost_le : assignmentCost inst cust assign ≤ (m : ℝ) * ((l : ℝ) * δ) := by
    rw [assignmentCost_eq_sum]
    have hterm : ∀ i : Fin m, dist (cust i) (inst.pos (assign i)) ≤ (l : ℝ) * δ := by
      intro i
      have hsb := hshift_bounds i
      have hdiff : coord i - ((assign i).1 : ℝ) * d = (((i.1 / n : ℕ) : ℝ) + 1) * δ := by
        simp only [coord, assign]; ring
      have hle_half : |coord i - ((assign i).1 : ℝ) * d| ≤ (2 * Real.pi * R) / 2 := by
        rw [hdiff, abs_of_pos hsb.1]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hd4 : d / (4 * (n : ℝ)) ≤ d / 4 :=
          div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
        have hdL : d ≤ 2 * Real.pi * R := by nlinarith [hnd, hn1, hd]
        linarith [hsb.2, hlδ_lt_d4n, hd4, hdL]
      dsimp only [cust, inst, equidistantCircleInstance]
      rw [addCircle_dist_coe_eq_abs hL hle_half, hdiff, abs_of_pos hsb.1]
      exact hsb.2
    calc ∑ i : Fin m, dist (cust i) (inst.pos (assign i))
        ≤ ∑ _i : Fin m, ((l : ℝ) * δ) := Finset.sum_le_sum (fun i _ ↦ hterm i)
      _ = (m : ℝ) * ((l : ℝ) * δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hopt_lt : optCost inst cust < ((m : ℝ) / (n : ℝ)) * (d / 2) := by
    have h1 : optCost inst cust ≤ (m : ℝ) * ((l : ℝ) * δ) :=
      le_trans (optCost_le hfeas) hcost_le
    have h2 : (m : ℝ) * ((l : ℝ) * δ) < (m : ℝ) * (d / (4 * (n : ℝ))) :=
      mul_lt_mul_of_pos_left hlδ_lt_d4n hm_pos
    have h3 : (m : ℝ) * (d / (4 * (n : ℝ))) < ((m : ℝ) / (n : ℝ)) * (d / 2) := by
      have hpos : 0 < (m : ℝ) * d / (4 * (n : ℝ)) := by positivity
      have heq1 : (m : ℝ) * (d / (4 * (n : ℝ))) = (m : ℝ) * d / (4 * (n : ℝ)) := by ring
      have heq2 : ((m : ℝ) / (n : ℝ)) * (d / 2) = 2 * ((m : ℝ) * d / (4 * (n : ℝ))) := by ring
      linarith
    linarith
  exact ⟨cust, hval, hinj, hne_pos, hopt_lt⟩

/-- Disproof of Lemma 4 (`main.tex:607-617`): for every `R > 0`, `n ≥ 1`, `l ≥ 1`, and
`1 ≤ m ≤ n * l`, the universal lower bound `Cost_OPT(I) ≥ (m / n) * (d / 2)` over valid
`m`-customer sequences on `equidistantCircleInstance R n l` is false. -/
theorem lemma4_circle_opt_lower_bound_false {R : ℝ} (hR : 0 < R) {n l m : ℕ}
    (hn : 1 ≤ n) (hl : 1 ≤ l) (hm1 : 1 ≤ m) (hml : m ≤ n * l) :
    let inst := equidistantCircleInstance R n l
    let d := 2 * Real.pi * R / (n : ℝ)
    ¬ (∀ cust : Fin m → AddCircle (2 * Real.pi * R),
        IsValidInput inst cust →
        ((m : ℝ) / (n : ℝ)) * (d / 2) ≤ optCost inst cust) := by
  intro inst d hall
  obtain ⟨cust, hval, _, _, hlt⟩ := lemma4_circle_opt_lower_bound_false_strict hR hn hl hm1 hml
  linarith [hall cust hval]

/-! ### Case 1 & Case 2: Equidistant Facilities on a Circle (`main.tex:621-668`) -/

/-- Case 2 (`main.tex:646-668`, specializing to Case 1 at `n = 3`, `main.tex:621-644`): for `n ≥ 3`
equidistant unit-capacity facilities on a circle of radius `R > 0` (`d = 2 * π * R / n`), the
greedy algorithm has competitive ratio at least `2 * n - 1` (achieved exactly by a valid
`n`-customer input sequence). -/
theorem circle_case2_equidistant_lower_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R) :
    let inst := equidistantCircleInstance R n 1
    let d := 2 * Real.pi * R / (n : ℝ)
    ∃ (cust : Fin n → AddCircle (2 * Real.pi * R)) (g : Fin n → Fin n),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = d / 2 ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = (2 * (n : ℝ) - 1) * optCost inst cust ∧
      assignmentCost inst cust g / optCost inst cust = 2 * (n : ℝ) - 1 := by
  intro inst d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < 2 * Real.pi * R := by positivity
  have hd : 0 < d := by positivity
  have hnd : (n : ℝ) * d = 2 * Real.pi * R := mul_div_cancel₀ _ hn_pos.ne'
  let zeroV : Fin n := ⟨0, by omega⟩
  let lastV : Fin n := ⟨n - 1, by omega⟩
  let M : AddCircle (2 * Real.pi * R) := ((((n : ℝ) - 1 / 2) * d : ℝ) : AddCircle (2 * Real.pi * R))
  have hgrid : ∀ a b : Fin n,
      dist (inst.pos a) (inst.pos b) =
        min |(a.1 : ℝ) - (b.1 : ℝ)| ((n : ℝ) - |(a.1 : ℝ) - (b.1 : ℝ)|) * d :=
    equidistantCircle_dist hR (by omega) 1
  have hM_dist : ∀ f : Fin n,
      dist M (inst.pos f) =
        min (((n : ℝ) - 1 / 2) - (f.1 : ℝ)) ((f.1 : ℝ) + 1 / 2) * d := by
    intro f
    have hf : (f.1 : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : f.1 ≤ n - 1 := by omega
      have h2 : (f.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h2
    have h0 : 0 ≤ ((n : ℝ) - 1 / 2) * d - (f.1 : ℝ) * d := by nlinarith
    have hle : ((n : ℝ) - 1 / 2) * d - (f.1 : ℝ) * d ≤ 2 * Real.pi * R := by
      rw [← hnd]; nlinarith [Nat.cast_nonneg (α := ℝ) f.1]
    dsimp only [M, inst, equidistantCircleInstance]
    rw [addCircle_dist_coe_eq_min hL h0 hle]
    have h1 : ((n : ℝ) - 1 / 2) * d - (f.1 : ℝ) * d = (((n : ℝ) - 1 / 2) - (f.1 : ℝ)) * d := by
      ring
    have h2 : 2 * Real.pi * R - (((n : ℝ) - 1 / 2) * d - (f.1 : ℝ) * d) =
        ((f.1 : ℝ) + 1 / 2) * d := by
      rw [← hnd]; ring
    rw [h2, h1, ← min_mul_of_nonneg _ _ hd.le]
  refine cyclic_lower_bound_of_midpoint hn hd (fun _ ↦ rfl) (fun _ ↦ Set.mem_univ _) ?_ ?_
    (Set.mem_univ M) ?_ ?_ ?_
  · intro k hk
    rw [hgrid k ⟨k.1 + 1, hk⟩]
    have hsub : |(k.1 : ℝ) - ((k.1 + 1 : ℕ) : ℝ)| = 1 := by
      rw [Nat.cast_add, Nat.cast_one, show (k.1 : ℝ) - ((k.1 : ℝ) + 1) = -1 by ring, abs_neg,
        abs_one]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [hsub, min_eq_left (by linarith), one_mul]
  · intro f₁ f₂ hne
    rw [hgrid f₁ f₂]
    have hdiff_ge : (1 : ℝ) ≤ |(f₁.1 : ℝ) - (f₂.1 : ℝ)| := by
      have hne' : f₁.1 ≠ f₂.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast hlt))]
        have : (f₁.1 : ℝ) + 1 ≤ (f₂.1 : ℝ) := by exact_mod_cast hlt
        linarith
      · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hgt))]
        have : (f₂.1 : ℝ) + 1 ≤ (f₁.1 : ℝ) := by exact_mod_cast hgt
        linarith
    have hdiff_le : |(f₁.1 : ℝ) - (f₂.1 : ℝ)| ≤ (n : ℝ) - 1 := by
      have h1 : (f₁.1 : ℝ) ≤ (n : ℝ) - 1 := by
        have h' : (f₁.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show f₁.1 ≤ n - 1 by omega)
        rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
      have h2 : (f₂.1 : ℝ) ≤ (n : ℝ) - 1 := by
        have h' : (f₂.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show f₂.1 ≤ n - 1 by omega)
        rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) f₁.1, Nat.cast_nonneg (α := ℝ) f₂.1]
    have hmin_ge : 1 ≤ min |(f₁.1 : ℝ) - (f₂.1 : ℝ)| ((n : ℝ) - |(f₁.1 : ℝ) - (f₂.1 : ℝ)|) :=
      le_min hdiff_ge (by linarith)
    nlinarith
  · rw [hM_dist zeroV]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [zeroV, Nat.cast_zero, sub_zero, zero_add]
    rw [min_eq_right (by linarith)]; ring
  · rw [hM_dist lastV]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlast : ((lastV.1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      dsimp only [lastV]; rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    rw [hlast]
    have h1 : (n : ℝ) - 1 / 2 - ((n : ℝ) - 1) = 1 / 2 := by ring
    rw [h1, min_eq_left (by linarith)]; ring
  · intro f
    rw [hM_dist f]
    have hf : (f.1 : ℝ) ≤ (n : ℝ) - 1 := by
      have h' : (f.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show f.1 ≤ n - 1 by omega)
      rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
    have hmin : (1 / 2 : ℝ) ≤ min (((n : ℝ) - 1 / 2) - (f.1 : ℝ)) ((f.1 : ℝ) + 1 / 2) :=
      le_min (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) f.1])
    nlinarith

/-- Tie-breaking-independent strengthening of Case 2 (`main.tex:646-668`): for every `n ≥ 3`,
`R > 0`, and `ε > 0`, there exists a valid `n`-customer sequence on
`equidistantCircleInstance R n 1` whose **unique** (strict) greedy assignment satisfies
`((2 * n - 1) - ε) * optCost < assignmentCost`. -/
theorem circle_case2_equidistant_lower_bound_strict {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    {ε : ℝ} (hε : 0 < ε) :
    let inst := equidistantCircleInstance R n 1
    ∃ (cust : Fin n → AddCircle (2 * Real.pi * R)) (g : Fin n → Fin n),
      IsValidInput inst cust ∧
      IsStrictGreedyAssignment inst cust g ∧
      0 < optCost inst cust ∧
      ((2 * (n : ℝ) - 1) - ε) * optCost inst cust < assignmentCost inst cust g := by
  intro inst
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let d : ℝ := 2 * Real.pi * R / (n : ℝ)
  have hL : 0 < 2 * Real.pi * R := by positivity
  have hd : 0 < d := by positivity
  have hnd : (n : ℝ) * d = 2 * Real.pi * R := mul_div_cancel₀ _ hn_pos.ne'
  let Rbound : ℝ := 4 * (2 * (n : ℝ) + 1)
  have hRbound_pos : 0 < Rbound := by positivity
  let δ : ℝ := min (d / 8) (ε * d / Rbound)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_d8 : δ ≤ d / 8 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε * d / Rbound := min_le_right _ _
  let zeroV : Fin n := ⟨0, by omega⟩
  let oneV : Fin n := ⟨1, by omega⟩
  let lastV : Fin n := ⟨n - 1, by omega⟩
  let p₀ : AddCircle (2 * Real.pi * R) :=
    ((((n : ℝ) - 1 / 2) * d + δ : ℝ) : AddCircle (2 * Real.pi * R))
  let p₁ : AddCircle (2 * Real.pi * R) := (δ : AddCircle (2 * Real.pi * R))
  have hgrid : ∀ a b : Fin n,
      dist (inst.pos a) (inst.pos b) =
        min |(a.1 : ℝ) - (b.1 : ℝ)| ((n : ℝ) - |(a.1 : ℝ) - (b.1 : ℝ)|) * d :=
    equidistantCircle_dist hR (by omega) 1
  have hp₀_dist : ∀ f : Fin n,
      dist p₀ (inst.pos f) =
        min (((n : ℝ) - 1 / 2 - (f.1 : ℝ)) * d + δ) (((f.1 : ℝ) + 1 / 2) * d - δ) := by
    intro f
    have hf : (f.1 : ℝ) ≤ (n : ℝ) - 1 := by
      have h' : (f.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show f.1 ≤ n - 1 by omega)
      rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
    have h0 : 0 ≤ (((n : ℝ) - 1 / 2) * d + δ) - (f.1 : ℝ) * d := by nlinarith
    have hle : (((n : ℝ) - 1 / 2) * d + δ) - (f.1 : ℝ) * d ≤ 2 * Real.pi * R := by
      rw [← hnd]; nlinarith [Nat.cast_nonneg (α := ℝ) f.1]
    dsimp only [p₀, inst, equidistantCircleInstance]
    rw [addCircle_dist_coe_eq_min hL h0 hle]
    have h1 : (((n : ℝ) - 1 / 2) * d + δ) - (f.1 : ℝ) * d =
        ((n : ℝ) - 1 / 2 - (f.1 : ℝ)) * d + δ := by ring
    have h2 : 2 * Real.pi * R - ((((n : ℝ) - 1 / 2) * d + δ) - (f.1 : ℝ) * d) =
        ((f.1 : ℝ) + 1 / 2) * d - δ := by rw [← hnd]; ring
    rw [h2, h1]
  have hd_p₀_0 : dist p₀ (inst.pos zeroV) = d / 2 - δ := by
    rw [hp₀_dist zeroV]
    simp only [zeroV, Nat.cast_zero, sub_zero, zero_add]
    rw [min_eq_right (by nlinarith)]; ring
  have hd_p₀_last : dist p₀ (inst.pos lastV) = d / 2 + δ := by
    rw [hp₀_dist lastV]
    have hlast : ((lastV.1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      dsimp only [lastV]; rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    rw [hlast]
    rw [min_eq_left (by nlinarith)]; ring
  have hd_p₀_other : ∀ f : Fin n, f ≠ zeroV → f ≠ lastV → d / 2 - δ < dist p₀ (inst.pos f) := by
    intro f hf0 hfl
    have hf1 : (1 : ℝ) ≤ (f.1 : ℝ) := by
      have : f.1 ≠ 0 := fun h ↦ hf0 (Fin.ext h)
      exact_mod_cast (show 1 ≤ f.1 by omega)
    have hf2 : (f.1 : ℝ) ≤ (n : ℝ) - 2 := by
      have hne : f.1 ≠ n - 1 := fun h ↦ hfl (Fin.ext h)
      have h' : (f.1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show f.1 ≤ n - 2 by omega)
      rwa [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat] at h'
    rw [hp₀_dist f]
    exact lt_min (by nlinarith) (by nlinarith)
  have hd_p₁_0 : dist p₁ (inst.pos zeroV) = δ := by
    dsimp only [p₁, inst, equidistantCircleInstance, zeroV]
    rw [Nat.cast_zero, zero_mul, addCircle_dist_coe_eq_abs hL (by
      rw [sub_zero, abs_of_pos hδ_pos, ← hnd]; nlinarith)]
    rw [sub_zero, abs_of_pos hδ_pos]
  have hd_p₁_pos : ∀ f : Fin n, 1 ≤ f.1 →
      dist p₁ (inst.pos f) = min ((f.1 : ℝ) * d - δ) (((n : ℝ) - (f.1 : ℝ)) * d + δ) := by
    intro f hf1
    have hf1r : (1 : ℝ) ≤ (f.1 : ℝ) := by exact_mod_cast hf1
    have hfn : (f.1 : ℝ) ≤ (n : ℝ) - 1 := by
      have h' : (f.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show f.1 ≤ n - 1 by omega)
      rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
    rw [dist_comm]
    dsimp only [p₁, inst, equidistantCircleInstance]
    have h0 : 0 ≤ (f.1 : ℝ) * d - δ := by nlinarith
    have hle : (f.1 : ℝ) * d - δ ≤ 2 * Real.pi * R := by rw [← hnd]; nlinarith
    rw [addCircle_dist_coe_eq_min hL h0 hle]
    have h2 : 2 * Real.pi * R - ((f.1 : ℝ) * d - δ) = ((n : ℝ) - (f.1 : ℝ)) * d + δ := by
      rw [← hnd]; ring
    rw [h2]
  have hd_p₁_1 : dist p₁ (inst.pos oneV) = d - δ := by
    rw [hd_p₁_pos oneV (by dsimp [oneV]; omega)]
    simp only [oneV, Nat.cast_one, one_mul]
    exact min_eq_left (by nlinarith)
  have hd_p₁_gt : ∀ f : Fin n, f ≠ zeroV → f ≠ oneV →
      dist p₁ (inst.pos oneV) < dist p₁ (inst.pos f) := by
    intro f hf0 hf1
    have hf_ge2 : 2 ≤ f.1 := by
      have h0 : f.1 ≠ 0 := fun h ↦ hf0 (Fin.ext h)
      have h1 : f.1 ≠ 1 := fun h ↦ hf1 (Fin.ext h)
      omega
    have hf2r : (2 : ℝ) ≤ (f.1 : ℝ) := by exact_mod_cast hf_ge2
    have hfn : (f.1 : ℝ) ≤ (n : ℝ) - 1 := by
      have h' : (f.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show f.1 ≤ n - 1 by omega)
      rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
    rw [hd_p₁_1, hd_p₁_pos f (by omega)]
    exact lt_min (by nlinarith) (by nlinarith)
  let cust : Fin n → AddCircle (2 * Real.pi * R) := fun i ↦
    if i.1 = 0 then p₀ else if i.1 = 1 then p₁ else inst.pos ⟨i.1 - 1, by omega⟩
  let g : Fin n → Fin n := id
  let o : Fin n → Fin n := fun i ↦ if i.1 = 0 then lastV else ⟨i.1 - 1, by omega⟩
  have hval : IsValidInput inst cust :=
    IsValidInput.mk (fun _ ↦ Set.mem_univ _) (by simp [inst, equidistantCircleInstance])
  have hg_feas : IsFeasibleAssignment inst g :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) g).mpr Function.injective_id
  have hsg : IsStrictGreedyAssignment inst cust g := by
    refine IsStrictGreedyAssignment.mk hg_feas (fun i f hf hne ↦ ?_)
    have hprev := (isAvailableBefore_iff_of_cap_one (fun _ ↦ rfl) g i f).mp hf
    by_cases h0 : i.1 = 0
    · have hi0 : i = zeroV := Fin.ext h0
      rw [hi0] at hne ⊢
      simp only [cust, g, id_eq, zeroV, ↓reduceIte]
      rw [hd_p₀_0]
      by_cases hfl : f = lastV
      · rw [hfl, hd_p₀_last]; linarith
      · exact hd_p₀_other f hne hfl
    · by_cases h1 : i.1 = 1
      · have hi1 : i = oneV := Fin.ext h1
        have hf0 : f ≠ zeroV := by
          have hlt : zeroV < i := by rw [Fin.lt_def]; dsimp [zeroV]; omega
          exact (hprev zeroV hlt).symm
        rw [hi1] at hne ⊢
        simp only [cust, g, id_eq, oneV, (show (1 : ℕ) ≠ 0 by decide), ↓reduceIte]
        exact hd_p₁_gt f hf0 hne
      · have hf_gt : i.1 < f.1 := by
          by_contra hle
          push Not at hle
          exact hprev f (lt_of_le_of_ne (Fin.le_def.mpr hle) hne) rfl
        simp only [cust, g, id_eq, h0, h1, ↓reduceIte]
        rw [hgrid ⟨i.1 - 1, by omega⟩ i, hgrid ⟨i.1 - 1, by omega⟩ f]
        have hi_sub : |((i.1 - 1 : ℕ) : ℝ) - (i.1 : ℝ)| = 1 := by
          rw [Nat.cast_sub (show 1 ≤ i.1 by omega), Nat.cast_one,
            show ((i.1 : ℝ) - 1) - (i.1 : ℝ) = -1 by ring, abs_neg, abs_one]
        rw [hi_sub, min_eq_left (by linarith), one_mul]
        have hf_diff_ge : (2 : ℝ) ≤ |((i.1 - 1 : ℕ) : ℝ) - (f.1 : ℝ)| := by
          rw [Nat.cast_sub (show 1 ≤ i.1 by omega), Nat.cast_one]
          have h1 : (i.1 : ℝ) + 1 ≤ (f.1 : ℝ) := by exact_mod_cast hf_gt
          rw [abs_of_neg (by linarith)]; linarith
        have hf_diff_le : |((i.1 - 1 : ℕ) : ℝ) - (f.1 : ℝ)| ≤ (n : ℝ) - 2 := by
          rw [Nat.cast_sub (show 1 ≤ i.1 by omega), Nat.cast_one]
          have h1 : (2 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast (show 2 ≤ i.1 by omega)
          have h2 : (f.1 : ℝ) ≤ (n : ℝ) - 1 := by
            have h' : (f.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show f.1 ≤ n - 1 by omega)
            rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
          rw [abs_of_neg (by
            have : (i.1 : ℝ) < (f.1 : ℝ) := by exact_mod_cast hf_gt
            linarith)]
          linarith
        have hmin_ge : (2 : ℝ) ≤ min |((i.1 - 1 : ℕ) : ℝ) - (f.1 : ℝ)|
            ((n : ℝ) - |((i.1 - 1 : ℕ) : ℝ) - (f.1 : ℝ)|) :=
          le_min hf_diff_ge (by linarith)
        nlinarith
  have ho_inj : Function.Injective o := by
    intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [o, ha, hb, ↓reduceIte] at hab
      have hv := congrArg Fin.val hab; dsimp [lastV] at hv; omega
    · simp only [o, ha, hb, ↓reduceIte] at hab
      have hv := congrArg Fin.val hab; dsimp [lastV] at hv; omega
    · simp only [o, ha, hb, ↓reduceIte] at hab
      have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)
  have ho_feas : IsFeasibleAssignment inst o :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) o).mpr ho_inj
  have hcost_o : assignmentCost inst cust o = d / 2 + 2 * δ := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin n,
        dist (cust i) (inst.pos (o i)) =
          (if i = zeroV then d / 2 + δ else 0) + (if i = oneV then δ else 0) := by
      intro i
      by_cases h0 : i = zeroV
      · subst h0
        have h01 : zeroV ≠ oneV := by
          intro h; have := congrArg Fin.val h; dsimp [zeroV, oneV] at this; omega
        simp only [cust, o, zeroV, ↓reduceIte, h01, add_zero]
        exact hd_p₀_last
      · by_cases h1 : i = oneV
        · subst h1
          have h10 : (1 : ℕ) ≠ 0 := by decide
          simp only [cust, o, oneV, h0, h10, ↓reduceIte, zero_add]
          exact hd_p₁_0
        · have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have h1' : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
          simp only [cust, o, h0, h1, h0', h1', ↓reduceIte, add_zero]
          exact dist_self _
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hcost_g : assignmentCost inst cust g = (2 * (n : ℝ) - 1) * (d / 2) - 2 * δ := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin n,
        dist (cust i) (inst.pos (g i)) =
          d + (if i = zeroV then -(d / 2 + δ) else 0) + (if i = oneV then -δ else 0) := by
      intro i
      by_cases h0 : i = zeroV
      · subst h0
        have h01 : zeroV ≠ oneV := by
          intro h; have := congrArg Fin.val h; dsimp [zeroV, oneV] at this; omega
        simp only [cust, g, id_eq, zeroV, ↓reduceIte, h01, add_zero]
        rw [hd_p₀_0]; ring
      · by_cases h1 : i = oneV
        · subst h1
          have h10 : (1 : ℕ) ≠ 0 := by decide
          simp only [cust, g, id_eq, oneV, h0, h10, ↓reduceIte, add_zero]
          rw [hd_p₁_1]; ring
        · have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have h1' : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
          simp only [cust, g, id_eq, h0, h1, h0', h1', ↓reduceIte, add_zero]
          rw [hgrid ⟨i.1 - 1, by omega⟩ i]
          have hi_sub : |((i.1 - 1 : ℕ) : ℝ) - (i.1 : ℝ)| = 1 := by
            rw [Nat.cast_sub (show 1 ≤ i.1 by omega), Nat.cast_one,
              show ((i.1 : ℝ) - 1) - (i.1 : ℝ) = -1 by ring, abs_neg, abs_one]
          rw [hi_sub, min_eq_left (by linarith), one_mul]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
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
  have hopt_pos : 0 < optCost inst cust := by linarith
  have hopt_le : optCost inst cust ≤ d / 2 + 2 * δ := by
    rw [← hcost_o]; exact optCost_le ho_feas
  refine ⟨cust, g, hval, hsg, hopt_pos, ?_⟩
  rw [hcost_g]
  by_cases hpos : 0 ≤ (2 * (n : ℝ) - 1) - ε
  · have hmul :
        ((2 * (n : ℝ) - 1) - ε) * optCost inst cust ≤
          ((2 * (n : ℝ) - 1) - ε) * (d / 2 + 2 * δ) :=
      mul_le_mul_of_nonneg_left hopt_le hpos
    have hδ_bound : (4 * (n : ℝ) + 2) * δ ≤ ε * d / 2 := by
      have h1 : δ * Rbound ≤ ε * d := (le_div_iff₀ hRbound_pos).mp hδ_le_eps
      have h2 : Rbound = 2 * (4 * (n : ℝ) + 2) := by simp only [Rbound]; ring
      nlinarith
    have h4n : ((2 * (n : ℝ) - 1) - ε) * (d / 2 + 2 * δ) <
        (2 * (n : ℝ) - 1) * (d / 2) - 2 * δ := by
      nlinarith only [hδ_bound, hδ_pos, hε, hd]
    linarith only [hmul, h4n]
  · push Not at hpos
    have hneg : ((2 * (n : ℝ) - 1) - ε) * optCost inst cust < 0 :=
      mul_neg_of_neg_of_pos hpos hopt_pos
    have hpos_g : 0 < (2 * (n : ℝ) - 1) * (d / 2) - 2 * δ := by
      nlinarith only [hn3, hd, hδ_le_d8]
    linarith only [hneg, hpos_g]

/-- Case 1 Lower Bound (`main.tex:621-644`): for `3` equidistant unit-capacity facilities on a
circle of radius `R > 0`, the greedy algorithm achieves exact ratio `5`. -/
theorem circle_case1_three_equidistant_lower_bound {R : ℝ} (hR : 0 < R) :
    let inst := equidistantCircleInstance R 3 1
    let d := 2 * Real.pi * R / 3
    ∃ (cust : Fin 3 → AddCircle (2 * Real.pi * R)) (g : Fin 3 → Fin 3),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = d / 2 ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = 5 * optCost inst cust ∧
      assignmentCost inst cust g / optCost inst cust = 5 := by
  obtain ⟨cust, g, hval, hg, hopt, hpos, hcost, hratio⟩ :=
    circle_case2_equidistant_lower_bound (n := 3) (by decide) hR
  norm_num at hcost hratio
  exact ⟨cust, g, hval, hg, by simpa using hopt, hpos, hcost, hratio⟩

/-- Case 1 Upper Bound (`main.tex:621-644`): for `3` equidistant facilities of any uniform
capacity `cap` on a circle of radius `R > 0`, every greedy assignment is `5`-competitive. -/
theorem circle_case1_three_equidistant_upper_bound {R : ℝ} (hR : 0 < R) (cap : ℕ) :
    IsCompetitive (equidistantCircleInstance R 3 cap) 5 := by
  refine IsCompetitive.mk (fun m cust g hval hg ↦ ?_)
  obtain ⟨o, ho, hopt⟩ := exists_optAssignment (equidistantCircleInstance R 3 cap) cust
    hval.le_totalCap
  rw [← hopt]
  refine equidistant_three_greedy_le_five_mul_opt (l := cap) (S := 2 * Real.pi * R / 3)
    (fun _ ↦ rfl) ?_ hg ho
  intro f₁ f₂ hne
  rw [equidistantCircle_dist hR (by decide) cap f₁ f₂]
  fin_cases f₁ <;> fin_cases f₂ <;> first | exact absurd rfl hne | norm_num

/-- Exact competitive ratio `5` for Case 1 (`main.tex:621-644`, `3` equidistant unit-capacity
facilities on a circle of radius `R > 0`). -/
theorem circle_case1_three_equidistant_ratio_eq_five {R : ℝ} (hR : 0 < R) :
    IsCompetitive (equidistantCircleInstance R 3 1) 5 ∧
      ∀ ρ : ℝ, IsCompetitive (equidistantCircleInstance R 3 1) ρ → 5 ≤ ρ := by
  refine ⟨circle_case1_three_equidistant_upper_bound hR 1, fun ρ hρ ↦ ?_⟩
  obtain ⟨cust, g, hval, hg, _, hopt_pos, hcost, _⟩ :=
    circle_case1_three_equidistant_lower_bound hR
  exact hρ.le_of_witness hval hg hopt_pos hcost.ge

/-- Standing-hypothesis non-vacuity witness for Section 6 (`R = 1`, `n = 3`, `l = 1`). -/
theorem lemma4_circle_standing_hyps_nonvacuous :
    let inst := equidistantCircleInstance 1 3 1
    ∃ (cust : Fin 3 → AddCircle (2 * Real.pi * 1)) (g : Fin 3 → Fin 3),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = 5 * optCost inst cust := by
  obtain ⟨cust, g, hval, hg, _, hopt_pos, hcost, _⟩ :=
    circle_case1_three_equidistant_lower_bound one_pos
  exact ⟨cust, g, hval, hg, hopt_pos, hcost⟩

/-! ### Case 3: Refutation of Equidistant `n^2 - n + 1` and Proof for Linearly Varying Gaps -/

/-- Refutation of the "equidistantly" prose slip in Case 3 (`main.tex:672, 722`): for `n = 4`
equidistant unit-capacity facilities on any circle of radius `R > 0`, every greedy assignment is
`7`-competitive (via `square_metric_greedy_le_seven_mul_opt`), strictly below `4^2 - 4 + 1 = 13`.
-/
theorem circle_case3_equidistant_quadratic_false {R : ℝ} (hR : 0 < R) :
    IsCompetitive (equidistantCircleInstance R 4 1) 7 ∧
      (7 : ℝ) < (4 : ℝ) ^ 2 - 4 + 1 := by
  refine ⟨?_, by norm_num⟩
  refine IsCompetitive.mk (fun m cust g hval hg ↦ ?_)
  obtain ⟨o, ho, hopt⟩ := exists_optAssignment (equidistantCircleInstance R 4 1) cust
    hval.le_totalCap
  rw [← hopt]
  let s : ℝ := 2 * Real.pi * R / 4
  have hs : 0 < s := by positivity
  refine square_metric_greedy_le_seven_mul_opt (s := s) (δ := 2 * s) (by linarith)
    (fun _ ↦ rfl) ?_ hg ho
  intro f₁ f₂ hne
  rw [equidistantCircle_dist hR (by decide) 1 f₁ f₂]
  fin_cases f₁ <;> fin_cases f₂
  all_goals try exact absurd rfl hne
  all_goals
    first
    | (rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]; norm_num [s])
    | (rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]; norm_num [s])

end Papers.arxiv_2504_04556
