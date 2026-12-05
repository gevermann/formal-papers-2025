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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Polygon.Basic
public import Papers.arxiv_2504_04556.Defs
public import Papers.arxiv_2504_04556.Triangle

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Facility Assignment on a Rectangle / Square (Section 4)

This module formalizes Section 4 (*Facility assignment on a Rectangle*, `main.tex:438-509`) of
*Online Facility Assignments on Polygons* (`arXiv:2504.04556`). Following the paper's standing
regularity convention that all polygon sides have equal length (`main.tex:47, 63, 456, 504`),
the four facilities occupy the corners of a square of side length `d > 0` with unit capacity.

## Main definitions

- `Papers.arxiv_2504_04556.squarePolygon`: canonical square of side length `d` in
  `EuclideanSpace ℝ (Fin 2)` as a `Polygon (EuclideanSpace ℝ (Fin 2)) 4`.
- `Papers.arxiv_2504_04556.squareInstance`: Euclidean unit-capacity OFA instance on
  `(squarePolygon d).boundary ℝ`.
- `Papers.arxiv_2504_04556.squarePerimeterInstance`: intrinsic perimeter-metric unit-capacity
  OFA instance on `AddCircle (4 * d)`.

## Main results

- `Papers.arxiv_2504_04556.lemma2_rectangle_opt_lower_bound_false` and
  `Papers.arxiv_2504_04556.lemma2_rectangle_opt_lower_bound_false_strict_interior`: formal
  disproofs of Lemma 2 (`main.tex:452-457`).
- `Papers.arxiv_2504_04556.theorem3_rectangle_lower_bound` and
  `Papers.arxiv_2504_04556.theorem3_rectangle_lower_bound_strict`: Theorem 3 (`main.tex:465-470`),
  establishing a competitive ratio lower bound of `7` (both exact and tie-breaking-independent).
- `Papers.arxiv_2504_04556.square_metric_greedy_le_seven_mul_opt` and
  `Papers.arxiv_2504_04556.theorem3_rectangle_upper_bound`: matching tight `7`-competitiveness
  upper bound for both the Euclidean and perimeter square metrics (`main.tex:500`).
- `Papers.arxiv_2504_04556.rectangle_competitive_ratio_eq_seven`: exact competitive ratio `7`.
-/

public section

namespace Papers.arxiv_2504_04556

/-! ### Geometric Instances for the Equal-Side Rectangle (Square) -/

/-- Canonical equal-side rectangle (square) polygon of side length `d` in `ℝ²` with vertices
`(0, 0), (d, 0), (d, d), (0, d)`. -/
noncomputable def squarePolygon (d : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 where
  vertices := ![!₂[0, 0], !₂[d, 0], !₂[d, d], !₂[0, d]]

/-- Unit-capacity OFA instance on the vertices and boundary of a square of side length `d`. -/
noncomputable def squareInstance (d : ℝ) : FacilityInstance (EuclideanSpace ℝ (Fin 2)) 4 where
  pos := (squarePolygon d).vertices
  cap := fun _ ↦ 1
  domain := (squarePolygon d).boundary ℝ

/-- Intrinsic perimeter-metric unit-capacity OFA instance on `AddCircle (4 * d)` with `4`
equally spaced facilities. -/
noncomputable def squarePerimeterInstance (d : ℝ) : FacilityInstance (AddCircle (4 * d)) 4 where
  pos := fun f ↦ (((f.1 : ℝ) * d : ℝ) : AddCircle (4 * d))
  cap := fun _ ↦ 1
  domain := Set.univ

private lemma dist_euclid2_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply]

private lemma square_vertex_dist {d : ℝ} (hd : 0 < d) {f₁ f₂ : Fin 4} (hne : f₁ ≠ f₂) :
    dist ((squareInstance d).pos f₁) ((squareInstance d).pos f₂) =
      if f₂ = f₁ + 2 then Real.sqrt 2 * d else d := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_nonneg : 0 ≤ Real.sqrt 2 * d := by positivity
  fin_cases f₁ <;> fin_cases f₂
  all_goals try exact absurd rfl hne
  all_goals
    first
    | (rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]
       apply (sq_eq_sq₀ dist_nonneg hsq2_nonneg).mp
       rw [dist_euclid2_sq]
       simp [squareInstance, squarePolygon]
       nlinarith [h2])
    | (rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
       apply (sq_eq_sq₀ dist_nonneg hd.le).mp
       rw [dist_euclid2_sq]
       simp [squareInstance, squarePolygon])

private lemma squarePerimeter_vertex_dist {d : ℝ} (hd : 0 < d) {f₁ f₂ : Fin 4} (hne : f₁ ≠ f₂) :
    dist ((squarePerimeterInstance d).pos f₁) ((squarePerimeterInstance d).pos f₂) =
      if f₂ = f₁ + 2 then 2 * d else d := by
  have h4d : 0 < 4 * d := by positivity
  have hgrid : ∀ a b : Fin 4,
      dist ((squarePerimeterInstance d).pos a) ((squarePerimeterInstance d).pos b) =
        min |(a.1 : ℝ) - (b.1 : ℝ)| (4 - |(a.1 : ℝ) - (b.1 : ℝ)|) * d := by
    intro a b
    have hlt : |(a.1 : ℝ) - (b.1 : ℝ)| ≤ 4 := by
      have ha : (a.1 : ℝ) < 4 := by exact_mod_cast a.2
      have hb : (b.1 : ℝ) < 4 := by exact_mod_cast b.2
      have ha0 : (0 : ℝ) ≤ a.1 := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ b.1 := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    rcases le_total (b.1 : ℝ) (a.1 : ℝ) with hba | hab
    · have h0 : 0 ≤ (a.1 : ℝ) * d - (b.1 : ℝ) * d := by nlinarith
      have h4 : (a.1 : ℝ) * d - (b.1 : ℝ) * d ≤ 4 * d := by
        rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hlt
        nlinarith
      dsimp only [squarePerimeterInstance]
      rw [addCircle_dist_coe_eq_min h4d h0 h4, abs_of_nonneg (sub_nonneg.mpr hba)]
      have h1 : (a.1 : ℝ) * d - (b.1 : ℝ) * d = ((a.1 : ℝ) - (b.1 : ℝ)) * d := by ring
      have h2 : 4 * d - ((a.1 : ℝ) * d - (b.1 : ℝ) * d) =
          (4 - ((a.1 : ℝ) - (b.1 : ℝ))) * d := by ring
      rw [h2, h1, ← min_mul_of_nonneg _ _ hd.le]
    · rw [dist_comm]
      have h0 : 0 ≤ (b.1 : ℝ) * d - (a.1 : ℝ) * d := by nlinarith
      have h4 : (b.1 : ℝ) * d - (a.1 : ℝ) * d ≤ 4 * d := by
        rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hlt
        nlinarith
      dsimp only [squarePerimeterInstance]
      rw [addCircle_dist_coe_eq_min h4d h0 h4, abs_of_nonpos (sub_nonpos.mpr hab)]
      have h1 : (b.1 : ℝ) * d - (a.1 : ℝ) * d = -((a.1 : ℝ) - (b.1 : ℝ)) * d := by ring
      have h2 : 4 * d - ((b.1 : ℝ) * d - (a.1 : ℝ) * d) =
          (4 - -((a.1 : ℝ) - (b.1 : ℝ))) * d := by ring
      rw [h2, h1, ← min_mul_of_nonneg _ _ hd.le]
  rw [hgrid f₁ f₂]
  fin_cases f₁ <;> fin_cases f₂
  all_goals try exact absurd rfl hne
  all_goals
    first
    | (rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]; norm_num)
    | (rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]; norm_num)

/-! ### Tight Upper Bound: 7-Competitiveness for Square Metric Configurations -/

private lemma fin4_opposite_of_bijective {g o : Fin 4 → Fin 4}
    (hg : Function.Injective g) (ho : Function.Injective o)
    (ho1 : o 1 = g 0) (ho2 : o 2 = g 1) (ho3 : o 3 = g 3 + 2) :
    g 1 = g 0 + 2 ∧ g 2 ≠ g 0 ∧ g 2 ≠ g 0 + 2 := by
  have hne01 : g 0 ≠ g 1 := fun h ↦ absurd (hg h) (by decide)
  have hne02 : g 0 ≠ g 2 := fun h ↦ absurd (hg h) (by decide)
  have hne03 : g 0 ≠ g 3 := fun h ↦ absurd (hg h) (by decide)
  have hne12 : g 1 ≠ g 2 := fun h ↦ absurd (hg h) (by decide)
  have hne13 : g 1 ≠ g 3 := fun h ↦ absurd (hg h) (by decide)
  have hne23 : g 2 ≠ g 3 := fun h ↦ absurd (hg h) (by decide)
  have ho3_ne0 : o 3 ≠ g 0 := fun h ↦ absurd (ho (h.trans ho1.symm)) (by decide)
  have ho3_ne1 : o 3 ≠ g 1 := fun h ↦ absurd (ho (h.trans ho2.symm)) (by decide)
  have ho3_ne3 : o 3 ≠ g 3 := by
    rw [ho3]
    generalize g 3 = x; fin_cases x <;> decide
  have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg
  obtain ⟨k, hk⟩ := hg_surj (o 3)
  have hk2 : k = 2 := by
    fin_cases k
    · exact absurd (hk.symm) ho3_ne0
    · exact absurd (hk.symm) ho3_ne1
    · rfl
    · exact absurd (hk.symm) ho3_ne3
  have hg2_eq : g 2 = g 3 + 2 :=
    calc g 2 = g k := by rw [hk2]
      _ = o 3 := hk
      _ = g 3 + 2 := ho3
  have hfin4 : ∀ a b c d : Fin 4,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → c = d + 2 →
      b = a + 2 ∧ c ≠ a + 2 := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  have h := hfin4 (g 0) (g 1) (g 2) (g 3) hne01 hne02 hne03 hne12 hne13 hne23 hg2_eq
  exact ⟨h.1, hne02.symm, h.2⟩

/-- General tight `7`-competitiveness theorem for any unit-capacity `4`-facility metric space
having square symmetry (`d(F_i, F_j) = s` for adjacent vertices and `δ ≥ s` for opposite
vertices, covering both Euclidean `δ = √2 · s` and perimeter `δ = 2 · s`). -/
theorem square_metric_greedy_le_seven_mul_opt {M : Type*} [PseudoMetricSpace M]
    {inst : FacilityInstance M 4} {m : ℕ} {s δ : ℝ} (hsδ : s ≤ δ)
    (hcap : ∀ f : Fin 4, inst.cap f = 1)
    (hdist : ∀ f₁ f₂ : Fin 4, f₁ ≠ f₂ →
      dist (inst.pos f₁) (inst.pos f₂) = if f₂ = f₁ + 2 then δ else s)
    {cust : Fin m → M} {g o : Fin m → Fin 4}
    (hg : IsGreedyAssignment inst cust g) (ho : IsFeasibleAssignment inst o) :
    assignmentCost inst cust g ≤ 7 * assignmentCost inst cust o := by
  have hg_inj : Function.Injective g :=
    (isFeasibleAssignment_iff_injective_of_cap_one hcap g).mp hg.feasible
  have ho_inj : Function.Injective o :=
    (isFeasibleAssignment_iff_injective_of_cap_one hcap o).mp ho
  have hm_le : m ≤ 4 := by
    have := Fintype.card_le_of_injective o ho_inj
    simpa using this
  by_cases hm3 : m ≤ 3
  · have hkp := greedy_le_two_pow_sub_one_mul_opt hcap hg ho
    have hpow : (2 : ℝ) ^ m - 1 ≤ 7 := by
      have hnat : (2 : ℕ) ^ m ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hm3
      have hreal : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 3 := by exact_mod_cast hnat
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    exact le_trans hkp (mul_le_mul_of_nonneg_right hpow (assignmentCost_nonneg inst cust o))
  · have hm4 : m = 4 := by omega
    subst hm4
    have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
    have hδ_le_2s : δ ≤ 2 * s := by
      have htri := dist_triangle (inst.pos 0) (inst.pos 1) (inst.pos 2)
      rw [hdist 0 2 (by decide), hdist 0 1 (by decide), hdist 1 2 (by decide)] at htri
      simp only [Fin.reduceAdd, Fin.reduceEq, ↓reduceIte] at htri
      linarith
    have hs_nonneg : 0 ≤ s := by
      have h := dist_nonneg (x := inst.pos 0) (y := inst.pos 1)
      rw [hdist 0 1 (by decide)] at h
      simpa using h
    let a (i : Fin 4) : ℝ := dist (cust i) (inst.pos (g i))
    let b (i : Fin 4) : ℝ := dist (cust i) (inst.pos (o i))
    have hb_nonneg : ∀ i : Fin 4, 0 ≤ b i := fun _ ↦ dist_nonneg
    have hsum_g : assignmentCost inst cust g = a 0 + a 1 + a 2 + a 3 := by
      rw [assignmentCost_eq_sum, Fin.sum_univ_four]
    have hsum_o : assignmentCost inst cust o = b 0 + b 1 + b 2 + b 3 := by
      rw [assignmentCost_eq_sum, Fin.sum_univ_four]
    -- Availability helper for `Fin 4`.
    have havail : ∀ (i : Fin 4) (f : Fin 4), (∀ j : Fin 4, j < i → g j ≠ f) →
        IsAvailableBefore inst g i f := fun i f h ↦
      (isAvailableBefore_iff_of_cap_one hcap g i f).mpr h
    -- Step 0: every facility is available.
    have ha0 : a 0 ≤ b 0 :=
      hg.dist_le 0 (o 0) (havail 0 (o 0) (fun j hj ↦ absurd hj (Fin.not_lt_zero j)))
    -- Case 1: `o 0 = g 0` reduces directly to the `m = 3` universal bound `2 ^ 3 - 1 = 7`.
    by_cases ho0_eq : o 0 = g 0
    · let inst' : FacilityInstance M 4 :=
        ⟨inst.pos, Function.update inst.cap (g 0) 0, inst.domain⟩
      have hcap' : ∀ f : Fin 4, inst'.cap f ≤ 1 := by
        intro f; by_cases hf : f = g 0 <;> simp [inst', hf, hcap]
      let g' : Fin 3 → Fin 4 := fun i ↦ g i.succ
      let o' : Fin 3 → Fin 4 := fun i ↦ o i.succ
      let cust' : Fin 3 → M := fun i ↦ cust i.succ
      have hg'_feas : IsFeasibleAssignment inst' g' := by
        rw [isFeasibleAssignment_of_cap_le_one_iff hcap' g']
        refine ⟨fun i j hij ↦ Fin.succ_injective _ (hg_inj hij), fun i ↦ ?_⟩
        have hne : g i.succ ≠ g 0 := fun h ↦ Fin.succ_ne_zero i (hg_inj h)
        simp [inst', g', hne, hcap]
      have ho'_feas : IsFeasibleAssignment inst' o' := by
        rw [isFeasibleAssignment_of_cap_le_one_iff hcap' o']
        refine ⟨fun i j hij ↦ Fin.succ_injective _ (ho_inj hij), fun i ↦ ?_⟩
        have hne : o i.succ ≠ g 0 := fun h ↦ Fin.succ_ne_zero i (ho_inj (h.trans ho0_eq.symm))
        simp [inst', o', hne, hcap]
      have hg'_greedy : IsGreedyAssignment inst' cust' g' := by
        refine IsGreedyAssignment.mk hg'_feas (fun i f hf ↦ ?_)
        have hne0 : f ≠ g 0 := by
          intro hEq; subst hEq
          rw [isAvailableBefore_iff] at hf
          simp [inst'] at hf
        have hload0 : loadBefore g' i f = 0 := by
          rw [isAvailableBefore_iff] at hf
          simp [inst', hne0, hcap] at hf
          omega
        have hav : IsAvailableBefore inst g i.succ f := by
          apply havail
          intro j hj hEq
          refine Fin.cases ?_ ?_ j hj hEq
          · intro _ h0; exact hne0 h0.symm
          · intro j' hj' hjeq
            have hmem : j' ∈ Finset.univ.filter (fun t : Fin 3 ↦ t < i ∧ g' t = f) := by
              simp [g', Fin.succ_lt_succ_iff.mp hj', hjeq]
            have hpos : 0 < loadBefore g' i f := by
              rw [loadBefore_eq_card]; exact Finset.card_pos.mpr ⟨j', hmem⟩
            omega
        exact hg.dist_le i.succ f hav
      have hkp3 := greedy_le_two_pow_sub_one_mul_opt_of_cap_le_one hcap' hg'_greedy ho'_feas
      have hcg' : assignmentCost inst' cust' g' = a 1 + a 2 + a 3 := by
        rw [assignmentCost_eq_sum, Fin.sum_univ_three]; rfl
      have hco' : assignmentCost inst' cust' o' = b 1 + b 2 + b 3 := by
        rw [assignmentCost_eq_sum, Fin.sum_univ_three]; rfl
      rw [hcg', hco'] at hkp3
      have h23 : (2 : ℝ) ^ 3 - 1 = 7 := by norm_num
      rw [h23] at hkp3
      rw [hsum_g, hsum_o]
      have ha0_eq : a 0 = b 0 := by simp [a, b, ho0_eq]
      linarith [hb_nonneg 0]
    -- Step 1 bounds: `a 1 ≤ b 1` if `o 1 ≠ g 0`, and always `a 1 ≤ b 1 + s`.
    have ha1_ne : o 1 ≠ g 0 → a 1 ≤ b 1 := fun hne ↦ by
      apply hg.dist_le 1 (o 1)
      apply havail
      intro j hj
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      rw [hj0]
      exact hne.symm
    have ha1_le : a 1 ≤ b 1 + s := by
      by_cases h1 : o 1 = g 0
      · have hne : g 0 ≠ g 0 + 1 := by generalize g 0 = x; fin_cases x <;> decide
        have hav1 : IsAvailableBefore inst g 1 (g 0 + 1) := by
          apply havail
          intro j hj
          have hj0 : j = 0 := by fin_cases j <;> simp_all
          rw [hj0]; exact hne
        have hle := hg.dist_le 1 (g 0 + 1) hav1
        have htri := dist_triangle (cust 1) (inst.pos (g 0)) (inst.pos (g 0 + 1))
        have hd1 : dist (inst.pos (g 0)) (inst.pos (g 0 + 1)) = s := by
          rw [hdist (g 0) (g 0 + 1) hne]
          have hnot : g 0 + 1 ≠ g 0 + 2 := by generalize g 0 = x; fin_cases x <;> decide
          simp [hnot]
        have hb1_eq : b 1 = dist (cust 1) (inst.pos (g 0)) := by simp [b, h1]
        linarith
      · linarith [ha1_ne h1]
    -- Step 2 bounds: `a 2 ≤ b 2` if `o 2 ∉ {g 0, g 1}`, and always `a 2 ≤ b 2 + s`.
    have hav2_g2 : IsAvailableBefore inst g 2 (g 2) := by
      apply havail; intro j hj hEq; exact absurd (hg_inj hEq) (ne_of_lt hj)
    have hav2_g3 : IsAvailableBefore inst g 2 (g 3) := by
      apply havail; intro j hj hEq
      exact absurd (hg_inj hEq) (ne_of_lt (lt_trans hj (by decide)))
    have ha2_ne : o 2 ≠ g 0 → o 2 ≠ g 1 → a 2 ≤ b 2 := fun h0 h1 ↦ by
      apply hg.dist_le 2 (o 2)
      apply havail
      intro j hj
      fin_cases j
      · exact h0.symm
      · exact h1.symm
      · exact absurd hj (lt_irrefl _)
      · exact absurd hj (by decide)
    have ha2_le : a 2 ≤ b 2 + s := by
      by_cases h2 : o 2 ≠ g 0 ∧ o 2 ≠ g 1
      · linarith [ha2_ne h2.1 h2.2]
      · have hne23 : g 2 ≠ g 3 := fun h ↦ absurd (hg_inj h) (by decide)
        by_cases hg2_opp : g 2 = o 2 + 2
        · have hg3_nopp : g 3 ≠ o 2 + 2 := fun h ↦ hne23 (hg2_opp.trans h.symm)
          by_cases hg3_eq : g 3 = o 2
          · have hle := hg.dist_le 2 (g 3) hav2_g3
            rw [hg3_eq] at hle
            linarith
          · have hle := hg.dist_le 2 (g 3) hav2_g3
            have htri := dist_triangle (cust 2) (inst.pos (o 2)) (inst.pos (g 3))
            have hd : dist (inst.pos (o 2)) (inst.pos (g 3)) = s := by
              rw [hdist (o 2) (g 3) (Ne.symm hg3_eq)]
              simp [hg3_nopp]
            linarith
        · by_cases hg2_eq : g 2 = o 2
          · have hEq : a 2 = b 2 := by simp [a, b, hg2_eq]
            linarith
          · have hle := hg.dist_le 2 (g 2) hav2_g2
            have htri := dist_triangle (cust 2) (inst.pos (o 2)) (inst.pos (g 2))
            have hd : dist (inst.pos (o 2)) (inst.pos (g 2)) = s := by
              rw [hdist (o 2) (g 2) (Ne.symm hg2_eq)]
              simp [hg2_opp]
            linarith
    -- Step 3 bounds.
    have ha3_le_delta : a 3 ≤ b 3 + δ := by
      by_cases h3 : o 3 = g 3
      · have : a 3 = b 3 := by simp [a, b, h3]
        linarith
      · have htri := dist_triangle (cust 3) (inst.pos (o 3)) (inst.pos (g 3))
        rw [hdist (o 3) (g 3) h3] at htri
        split_ifs at htri <;> linarith
    have ha3_le_s : o 3 ≠ g 3 + 2 → a 3 ≤ b 3 + s := fun hnopp ↦ by
      by_cases h3 : o 3 = g 3
      · have : a 3 = b 3 := by simp [a, b, h3]
        linarith
      · have htri := dist_triangle (cust 3) (inst.pos (o 3)) (inst.pos (g 3))
        rw [hdist (o 3) (g 3) h3] at htri
        have hnopp' : g 3 ≠ o 3 + 2 := by
          intro hEq
          apply hnopp
          rw [hEq, add_assoc]
          have : (2 : Fin 4) + 2 = 0 := by decide
          rw [this, add_zero]
        simp only [hnopp', ↓reduceIte] at htri
        exact htri
    -- Case 2: `o 0` is opposite to `g 0`.
    by_cases ho0_opp : o 0 = g 0 + 2
    · have h2b0 : δ ≤ 2 * b 0 := by
        have htri := dist_triangle_left (inst.pos (g 0)) (inst.pos (o 0)) (cust 0)
        rw [hdist (g 0) (o 0) (Ne.symm ho0_eq),
          show (if o 0 = g 0 + 2 then δ else s) = δ by simp [ho0_opp]] at htri
        linarith
      rw [hsum_g, hsum_o]
      linarith [hb_nonneg 1, hb_nonneg 2, hb_nonneg 3]
    -- Case 3: `o 0` is adjacent to `g 0`, so `s ≤ 2 * b 0`.
    · have h2b0 : s ≤ 2 * b 0 := by
        have htri := dist_triangle_left (inst.pos (g 0)) (inst.pos (o 0)) (cust 0)
        rw [hdist (g 0) (o 0) (Ne.symm ho0_eq),
          show (if o 0 = g 0 + 2 then δ else s) = s by simp [ho0_opp]] at htri
        linarith
      by_cases hc1 : o 1 ≠ g 0
      · rw [hsum_g, hsum_o]
        linarith [ha1_ne hc1, hb_nonneg 1, hb_nonneg 2, hb_nonneg 3]
      · push Not at hc1
        by_cases hc2 : o 2 ≠ g 0 ∧ o 2 ≠ g 1
        · rw [hsum_g, hsum_o]
          linarith [ha2_ne hc2.1 hc2.2, hb_nonneg 1, hb_nonneg 2, hb_nonneg 3]
        · by_cases hc3 : o 3 ≠ g 3 + 2
          · rw [hsum_g, hsum_o]
            linarith [ha3_le_s hc3, hb_nonneg 1, hb_nonneg 2, hb_nonneg 3]
          · push Not at hc3
            have ho2_eq : o 2 = g 1 := by
              have hne : o 2 ≠ g 0 := fun h ↦ absurd (ho_inj (h.trans hc1.symm)) (by decide)
              tauto
            have hgeom := fin4_opposite_of_bijective hg_inj ho_inj hc1 ho2_eq hc3
            have htri1 : δ ≤ b 1 + a 1 := by
              have htri := dist_triangle_left (inst.pos (g 0)) (inst.pos (g 1)) (cust 1)
              have hne01 : g 0 ≠ g 1 := fun h ↦ absurd (hg_inj h) (by decide)
              rw [hdist (g 0) (g 1) hne01,
                show (if g 1 = g 0 + 2 then δ else s) = δ by simp [hgeom.1]] at htri
              have hb1_eq : b 1 = dist (cust 1) (inst.pos (g 0)) := by simp [b, hc1]
              linarith
            have ha1_g2 : a 1 ≤ b 1 + s := by
              have hav1_g2 : IsAvailableBefore inst g 1 (g 2) := by
                apply havail
                intro j hj
                have hj0 : j = 0 := by fin_cases j <;> simp_all
                rw [hj0]; exact hgeom.2.1.symm
              have hle := hg.dist_le 1 (g 2) hav1_g2
              have htri := dist_triangle (cust 1) (inst.pos (g 0)) (inst.pos (g 2))
              rw [hdist (g 0) (g 2) hgeom.2.1.symm,
                show (if g 2 = g 0 + 2 then δ else s) = s by simp [hgeom.2.2]] at htri
              have hb1_eq : b 1 = dist (cust 1) (inst.pos (g 0)) := by simp [b, hc1]
              linarith
            rw [hsum_g, hsum_o]
            linarith [hb_nonneg 0, hb_nonneg 1, hb_nonneg 2, hb_nonneg 3]

/-- Matching tight upper bound for Theorem 3 (`main.tex:465-500`): the greedy algorithm on a
square of side length `d > 0` with unit capacities is `7`-competitive in the Euclidean metric. -/
theorem theorem3_rectangle_upper_bound {d : ℝ} (hd : 0 < d) :
    IsCompetitive (squareInstance d) 7 := by
  refine IsCompetitive.mk (fun m cust g hval hg ↦ ?_)
  obtain ⟨o, ho, hopt⟩ := exists_optAssignment (squareInstance d) cust hval.le_totalCap
  rw [← hopt]
  have hsδ : d ≤ Real.sqrt 2 * d := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith
  exact square_metric_greedy_le_seven_mul_opt hsδ (fun _ ↦ rfl)
    (fun _ _ hne ↦ square_vertex_dist hd hne) hg ho

/-- Matching tight upper bound for Theorem 3 (`main.tex:465-500`) in the intrinsic boundary
perimeter metric on `AddCircle (4 * d)`. -/
theorem theorem3_rectangle_perimeter_upper_bound {d : ℝ} (hd : 0 < d) :
    IsCompetitive (squarePerimeterInstance d) 7 := by
  refine IsCompetitive.mk (fun m cust g hval hg ↦ ?_)
  obtain ⟨o, ho, hopt⟩ := exists_optAssignment (squarePerimeterInstance d) cust hval.le_totalCap
  rw [← hopt]
  exact square_metric_greedy_le_seven_mul_opt (by linarith : d ≤ 2 * d) (fun _ ↦ rfl)
    (fun _ _ hne ↦ squarePerimeter_vertex_dist hd hne) hg ho

/-! ### Theorem 3: Lower Bound of 7 on a Square -/

/-- Theorem 3 (Lower Bound, `main.tex:465-470`): on a square of side length `d > 0` with unit
capacities, there exists a valid `4`-customer input sequence on the boundary and a valid greedy
assignment with `optCost = d / 2 > 0` and `assignmentCost = 7 * optCost`. -/
theorem theorem3_rectangle_lower_bound {d : ℝ} (hd : 0 < d) :
    let inst := squareInstance d
    ∃ (cust : Fin 4 → EuclideanSpace ℝ (Fin 2)) (g : Fin 4 → Fin 4),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = d / 2 ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = 7 * optCost inst cust ∧
      assignmentCost inst cust g / optCost inst cust = 7 := by
  intro inst
  let poly := squarePolygon d
  let M : EuclideanSpace ℝ (Fin 2) := !₂[0, d / 2]
  have hM_mem : M ∈ poly.boundary ℝ := by
    have h := midpoint_edge_mem_boundary poly 3
    have hrot : finRotate 4 (3 : Fin 4) = 0 := by decide
    have hMeq : midpoint ℝ (poly 3) (poly (finRotate 4 3)) = M := by
      rw [hrot]
      ext k
      fin_cases k <;>
        simp [poly, squarePolygon, M, midpoint_eq_smul_add,
          PiLp.add_apply, PiLp.smul_apply]
      ring
    rwa [hMeq] at h
  have hM_dist : ∀ f : Fin 4,
      dist M (inst.pos f) =
        if f = 0 ∨ f = 3 then d / 2 else Real.sqrt 5 / 2 * d := by
    intro f
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    fin_cases f
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]
      apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
      rw [dist_euclid2_sq]
      simp [M, inst, squareInstance, squarePolygon]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
      rw [dist_euclid2_sq]
      simp [M, inst, squareInstance, squarePolygon]
      nlinarith [h5]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
      rw [dist_euclid2_sq]
      simp [M, inst, squareInstance, squarePolygon]
      nlinarith [h5]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]
      apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
      rw [dist_euclid2_sq]
      simp [M, inst, squareInstance, squarePolygon]
      ring
  have hsqrt5 : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  let cust : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![M, inst.pos 0, inst.pos 1, inst.pos 2]
  let g : Fin 4 → Fin 4 := id
  let o : Fin 4 → Fin 4 := ![3, 0, 1, 2]
  have hval : IsValidInput inst cust := IsValidInput.mk (fun i ↦ by
    fin_cases i
    · exact hM_mem
    · exact vertex_mem_boundary poly 0
    · exact vertex_mem_boundary poly 1
    · exact vertex_mem_boundary poly 2) (by simp [inst, squareInstance])
  have hg_feas : IsFeasibleAssignment inst g :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) g).mpr Function.injective_id
  have hg : IsGreedyAssignment inst cust g := by
    refine IsGreedyAssignment.mk hg_feas (fun i f hf ↦ ?_)
    have hprev := (isAvailableBefore_iff_of_cap_one (fun _ ↦ rfl) g i f).mp hf
    fin_cases i
    · change dist M (inst.pos 0) ≤ dist M (inst.pos f)
      rw [hM_dist 0, hM_dist f]
      simp only [true_or, ↓reduceIte]
      split_ifs <;> nlinarith
    · have hf0 : f ≠ 0 := (hprev 0 (by decide)).symm
      change dist (inst.pos 0) (inst.pos 1) ≤ dist (inst.pos 0) (inst.pos f)
      rw [square_vertex_dist hd (by decide : (0 : Fin 4) ≠ 1),
        square_vertex_dist hd hf0.symm]
      fin_cases f <;> simp_all
    · have hf0 : f ≠ 0 := (hprev 0 (by decide)).symm
      have hf1 : f ≠ 1 := (hprev 1 (by decide)).symm
      change dist (inst.pos 1) (inst.pos 2) ≤ dist (inst.pos 1) (inst.pos f)
      rw [square_vertex_dist hd (by decide : (1 : Fin 4) ≠ 2),
        square_vertex_dist hd hf1.symm]
      fin_cases f <;> simp_all
    · have hf0 : f ≠ 0 := (hprev 0 (by decide)).symm
      have hf1 : f ≠ 1 := (hprev 1 (by decide)).symm
      have hf2 : f ≠ 2 := (hprev 2 (by decide)).symm
      have hf3 : f = 3 := by fin_cases f <;> simp_all
      change dist (inst.pos 2) (inst.pos 3) ≤ dist (inst.pos 2) (inst.pos f)
      rw [hf3]
  have ho_feas : IsFeasibleAssignment inst o :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) o).mpr (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [o])
  have hcost_o : assignmentCost inst cust o = d / 2 := by
    rw [assignmentCost_eq_sum, Fin.sum_univ_four]
    change dist M (inst.pos 3) + dist (inst.pos 0) (inst.pos 0) +
      dist (inst.pos 1) (inst.pos 1) + dist (inst.pos 2) (inst.pos 2) = d / 2
    rw [hM_dist 3, dist_self, dist_self, dist_self]
    simp
  have hopt_eq : optCost inst cust = d / 2 := by
    apply le_antisymm
    · rw [← hcost_o]; exact optCost_le ho_feas
    · apply le_optCost hval.le_totalCap
      intro o' _
      rw [assignmentCost_eq_sum, Fin.sum_univ_four]
      have h0 : d / 2 ≤ dist (cust 0) (inst.pos (o' 0)) := by
        change d / 2 ≤ dist M (inst.pos (o' 0))
        rw [hM_dist (o' 0)]
        split_ifs <;> nlinarith
      linarith [dist_nonneg (x := cust 1) (y := inst.pos (o' 1)),
        dist_nonneg (x := cust 2) (y := inst.pos (o' 2)),
        dist_nonneg (x := cust 3) (y := inst.pos (o' 3))]
  have hcost_g : assignmentCost inst cust g = 7 * (d / 2) := by
    rw [assignmentCost_eq_sum, Fin.sum_univ_four]
    change dist M (inst.pos 0) + dist (inst.pos 0) (inst.pos 1) +
      dist (inst.pos 1) (inst.pos 2) + dist (inst.pos 2) (inst.pos 3) = 7 * (d / 2)
    rw [hM_dist 0, square_vertex_dist hd (by decide : (0 : Fin 4) ≠ 1),
      square_vertex_dist hd (by decide : (1 : Fin 4) ≠ 2),
      square_vertex_dist hd (by decide : (2 : Fin 4) ≠ 3)]
    simp only [true_or, ↓reduceIte, Fin.reduceAdd, Fin.reduceEq]
    ring
  refine ⟨cust, g, hval, hg, hopt_eq, by rw [hopt_eq]; positivity, by rw [hcost_g, hopt_eq], ?_⟩
  rw [hcost_g, hopt_eq]
  have hne : d / 2 ≠ 0 := by positivity
  field_simp [hne]

/-- Tie-breaking-independent strengthening of Theorem 3 (`main.tex:465-470`): for every `ε > 0`,
there exists a valid `4`-customer input sequence on the square boundary whose **unique** (strict)
greedy assignment satisfies `(7 - ε) * optCost < assignmentCost`. -/
theorem theorem3_rectangle_lower_bound_strict {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    let inst := squareInstance d
    ∃ (cust : Fin 4 → EuclideanSpace ℝ (Fin 2)) (g : Fin 4 → Fin 4),
      IsValidInput inst cust ∧
      IsStrictGreedyAssignment inst cust g ∧
      0 < optCost inst cust ∧
      (7 - ε) * optCost inst cust < assignmentCost inst cust g := by
  intro inst
  let poly := squarePolygon d
  let δ : ℝ := min (d / 8) (ε * d / 32)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_d8 : δ ≤ d / 8 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε * d / 32 := min_le_right _ _
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, d / 2 - δ]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[δ, 0]
  have hp₀_mem : p₀ ∈ poly.boundary ℝ := by
    have ht : (1 / 2 + δ / d) ∈ Set.Icc (0 : ℝ) 1 := by
      have : δ / d ≤ 1 / 8 := (div_le_iff₀ hd).mpr (by linarith)
      exact ⟨by positivity, by linarith⟩
    have h := edgePath_mem_boundary poly 3 ht
    have hrot : finRotate 4 (3 : Fin 4) = 0 := by decide
    have hEq : poly.edgePath ℝ 3 (1 / 2 + δ / d) = p₀ := by
      ext k
      fin_cases k <;>
        simp [poly, Polygon.edgePath, hrot, squarePolygon, p₀,
          AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply]
      field_simp [hd.ne']
      ring
    rwa [hEq] at h
  have hp₁_mem : p₁ ∈ poly.boundary ℝ := by
    have ht : (δ / d) ∈ Set.Icc (0 : ℝ) 1 := by
      have : δ / d ≤ 1 / 8 := (div_le_iff₀ hd).mpr (by linarith)
      exact ⟨by positivity, by linarith⟩
    have h := edgePath_mem_boundary poly 0 ht
    have hrot : finRotate 4 (0 : Fin 4) = 1 := by decide
    have hEq : poly.edgePath ℝ 0 (δ / d) = p₁ := by
      ext k
      fin_cases k <;>
        simp [poly, Polygon.edgePath, hrot, squarePolygon, p₁,
          AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply]
      field_simp [hd.ne']
    rwa [hEq] at h
  -- Distances from `p₀` and `p₁` to the four corners.
  have hd_p₀_0 : dist p₀ (inst.pos 0) = d / 2 - δ := by
    apply (sq_eq_sq₀ dist_nonneg (by linarith)).mp
    rw [dist_euclid2_sq]
    simp [p₀, inst, squareInstance, squarePolygon]
  have hd_p₀_3 : dist p₀ (inst.pos 3) = d / 2 + δ := by
    apply (sq_eq_sq₀ dist_nonneg (by linarith)).mp
    rw [dist_euclid2_sq]
    simp [p₀, inst, squareInstance, squarePolygon]
    ring
  have hd_p₀_1_gt : d / 2 - δ < dist p₀ (inst.pos 1) := by
    have hsq : (d / 2 - δ) ^ 2 < dist p₀ (inst.pos 1) ^ 2 := by
      rw [dist_euclid2_sq]
      simp [p₀, inst, squareInstance, squarePolygon]
      nlinarith
    nlinarith [dist_nonneg (x := p₀) (y := inst.pos 1)]
  have hd_p₀_2_gt : d / 2 - δ < dist p₀ (inst.pos 2) := by
    have hsq : (d / 2 - δ) ^ 2 < dist p₀ (inst.pos 2) ^ 2 := by
      rw [dist_euclid2_sq]
      simp [p₀, inst, squareInstance, squarePolygon]
      nlinarith
    nlinarith [dist_nonneg (x := p₀) (y := inst.pos 2)]
  have hd_p₁_0 : dist p₁ (inst.pos 0) = δ := by
    apply (sq_eq_sq₀ dist_nonneg hδ_pos.le).mp
    rw [dist_euclid2_sq]
    simp [p₁, inst, squareInstance, squarePolygon]
  have hd_p₁_1 : dist p₁ (inst.pos 1) = d - δ := by
    apply (sq_eq_sq₀ dist_nonneg (by linarith)).mp
    rw [dist_euclid2_sq]
    simp [p₁, inst, squareInstance, squarePolygon]
    ring
  have hd_p₁_2_gt : dist p₁ (inst.pos 1) < dist p₁ (inst.pos 2) := by
    have hsq : dist p₁ (inst.pos 1) ^ 2 < dist p₁ (inst.pos 2) ^ 2 := by
      rw [hd_p₁_1, dist_euclid2_sq]
      simp [p₁, inst, squareInstance, squarePolygon]
      nlinarith
    nlinarith [dist_nonneg (x := p₁) (y := inst.pos 1), dist_nonneg (x := p₁) (y := inst.pos 2)]
  have hd_p₁_3_gt : dist p₁ (inst.pos 1) < dist p₁ (inst.pos 3) := by
    have hsq : dist p₁ (inst.pos 1) ^ 2 < dist p₁ (inst.pos 3) ^ 2 := by
      rw [hd_p₁_1, dist_euclid2_sq]
      simp [p₁, inst, squareInstance, squarePolygon]
      nlinarith
    nlinarith [dist_nonneg (x := p₁) (y := inst.pos 1), dist_nonneg (x := p₁) (y := inst.pos 3)]
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  let cust : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁, inst.pos 1, inst.pos 2]
  let g : Fin 4 → Fin 4 := id
  let o : Fin 4 → Fin 4 := ![3, 0, 1, 2]
  have hval : IsValidInput inst cust := IsValidInput.mk (fun i ↦ by
    fin_cases i
    · exact hp₀_mem
    · exact hp₁_mem
    · exact vertex_mem_boundary poly 1
    · exact vertex_mem_boundary poly 2) (by simp [inst, squareInstance])
  have hg_feas : IsFeasibleAssignment inst g :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) g).mpr Function.injective_id
  have hsg : IsStrictGreedyAssignment inst cust g := by
    refine IsStrictGreedyAssignment.mk hg_feas (fun i f hf hne ↦ ?_)
    have hprev := (isAvailableBefore_iff_of_cap_one (fun _ ↦ rfl) g i f).mp hf
    fin_cases i
    · change dist p₀ (inst.pos 0) < dist p₀ (inst.pos f)
      rw [hd_p₀_0]
      fin_cases f
      · exact absurd rfl hne
      · exact hd_p₀_1_gt
      · exact hd_p₀_2_gt
      · exact lt_of_lt_of_le (by linarith) hd_p₀_3.ge
    · have hf0 : f ≠ 0 := (hprev 0 (by decide)).symm
      change dist p₁ (inst.pos 1) < dist p₁ (inst.pos f)
      fin_cases f
      · exact absurd rfl hf0
      · exact absurd rfl hne
      · exact hd_p₁_2_gt
      · exact hd_p₁_3_gt
    · have hf0 : f ≠ 0 := (hprev 0 (by decide)).symm
      have hf1 : f ≠ 1 := (hprev 1 (by decide)).symm
      change dist (inst.pos 1) (inst.pos 2) < dist (inst.pos 1) (inst.pos f)
      fin_cases f
      · exact absurd rfl hf0
      · exact absurd rfl hf1
      · exact absurd rfl hne
      · change dist (inst.pos 1) (inst.pos 2) < dist (inst.pos 1) (inst.pos 3)
        rw [square_vertex_dist hd (by decide : (1 : Fin 4) ≠ 2),
          square_vertex_dist hd (by decide : (1 : Fin 4) ≠ 3)]
        simp only [Fin.reduceAdd, Fin.reduceEq, ↓reduceIte]
        nlinarith
    · have hf0 : f ≠ 0 := (hprev 0 (by decide)).symm
      have hf1 : f ≠ 1 := (hprev 1 (by decide)).symm
      have hf2 : f ≠ 2 := (hprev 2 (by decide)).symm
      have hf3 : f = 3 := by fin_cases f <;> simp_all
      exact absurd hf3 hne
  have ho_feas : IsFeasibleAssignment inst o :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) o).mpr (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [o])
  have hcost_o : assignmentCost inst cust o = d / 2 + 2 * δ := by
    rw [assignmentCost_eq_sum, Fin.sum_univ_four]
    change dist p₀ (inst.pos 3) + dist p₁ (inst.pos 0) +
      dist (inst.pos 1) (inst.pos 1) + dist (inst.pos 2) (inst.pos 2) = d / 2 + 2 * δ
    rw [hd_p₀_3, hd_p₁_0, dist_self, dist_self]
    ring
  have hcost_g : assignmentCost inst cust g = 7 * d / 2 - 2 * δ := by
    rw [assignmentCost_eq_sum, Fin.sum_univ_four]
    change dist p₀ (inst.pos 0) + dist p₁ (inst.pos 1) +
      dist (inst.pos 1) (inst.pos 2) + dist (inst.pos 2) (inst.pos 3) = 7 * d / 2 - 2 * δ
    rw [hd_p₀_0, hd_p₁_1, square_vertex_dist hd (by decide : (1 : Fin 4) ≠ 2),
      square_vertex_dist hd (by decide : (2 : Fin 4) ≠ 3)]
    simp only [Fin.reduceAdd, Fin.reduceEq, ↓reduceIte]
    ring
  have hopt_ge : d / 2 - δ ≤ optCost inst cust := by
    apply le_optCost hval.le_totalCap
    intro o' _
    rw [assignmentCost_eq_sum, Fin.sum_univ_four]
    have h0 : d / 2 - δ ≤ dist (cust 0) (inst.pos (o' 0)) := by
      simp only [cust, Matrix.cons_val_zero]
      generalize o' 0 = fi
      fin_cases fi
      · exact hd_p₀_0.ge
      · exact hd_p₀_1_gt.le
      · exact hd_p₀_2_gt.le
      · exact le_trans (by linarith) hd_p₀_3.ge
    linarith [dist_nonneg (x := cust 1) (y := inst.pos (o' 1)),
      dist_nonneg (x := cust 2) (y := inst.pos (o' 2)),
      dist_nonneg (x := cust 3) (y := inst.pos (o' 3))]
  have hopt_pos : 0 < optCost inst cust := by linarith
  have hopt_le : optCost inst cust ≤ d / 2 + 2 * δ := by
    rw [← hcost_o]; exact optCost_le ho_feas
  refine ⟨cust, g, hval, hsg, hopt_pos, ?_⟩
  rw [hcost_g]
  by_cases h7 : 0 ≤ 7 - ε
  · have hmul : (7 - ε) * optCost inst cust ≤ (7 - ε) * (d / 2 + 2 * δ) :=
      mul_le_mul_of_nonneg_left hopt_le h7
    nlinarith
  · push Not at h7
    have hneg : (7 - ε) * optCost inst cust < 0 := mul_neg_of_neg_of_pos h7 hopt_pos
    linarith

/-- Theorem 3 (Lower Bound, `main.tex:465-470`) in the intrinsic boundary perimeter metric on
`AddCircle (4 * d)`. -/
theorem theorem3_rectangle_perimeter_lower_bound {d : ℝ} (hd : 0 < d) :
    let inst := squarePerimeterInstance d
    ∃ (cust : Fin 4 → AddCircle (4 * d)) (g : Fin 4 → Fin 4),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = d / 2 ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = 7 * optCost inst cust := by
  intro inst
  have h4d : 0 < 4 * d := by positivity
  let M : AddCircle (4 * d) := ((7 * d / 2 : ℝ) : AddCircle (4 * d))
  have hM_dist : ∀ f : Fin 4,
      dist M (inst.pos f) = if f = 0 ∨ f = 3 then d / 2 else 3 * d / 2 := by
    intro f
    fin_cases f
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]
      simp only [M, inst, squarePerimeterInstance, Nat.cast_zero, zero_mul]
      rw [addCircle_dist_coe_eq_min h4d (by linarith) (by linarith), min_eq_right (by linarith)]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      simp only [M, inst, squarePerimeterInstance, Nat.cast_one, one_mul]
      rw [addCircle_dist_coe_eq_min h4d (by linarith) (by linarith), min_eq_right (by linarith)]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      simp only [M, inst, squarePerimeterInstance, Nat.cast_ofNat]
      rw [addCircle_dist_coe_eq_min h4d (by linarith) (by linarith), min_eq_left (by linarith)]
      ring
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]
      simp only [M, inst, squarePerimeterInstance, Nat.cast_ofNat]
      rw [addCircle_dist_coe_eq_min h4d (by linarith) (by linarith), min_eq_left (by linarith)]
      ring
  let cust : Fin 4 → AddCircle (4 * d) := ![M, inst.pos 0, inst.pos 1, inst.pos 2]
  let g : Fin 4 → Fin 4 := id
  let o : Fin 4 → Fin 4 := ![3, 0, 1, 2]
  have hval : IsValidInput inst cust := IsValidInput.mk (fun _ ↦ Set.mem_univ _)
    (by simp [inst, squarePerimeterInstance])
  have hg_feas : IsFeasibleAssignment inst g :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) g).mpr Function.injective_id
  have hg : IsGreedyAssignment inst cust g := by
    refine IsGreedyAssignment.mk hg_feas (fun i f hf ↦ ?_)
    have hprev := (isAvailableBefore_iff_of_cap_one (fun _ ↦ rfl) g i f).mp hf
    fin_cases i
    · change dist M (inst.pos 0) ≤ dist M (inst.pos f)
      rw [hM_dist 0, hM_dist f]
      simp only [true_or, ↓reduceIte]
      split_ifs <;> linarith
    · have hf0 : f ≠ 0 := (hprev 0 (by decide)).symm
      change dist (inst.pos 0) (inst.pos 1) ≤ dist (inst.pos 0) (inst.pos f)
      rw [squarePerimeter_vertex_dist hd (by decide : (0 : Fin 4) ≠ 1),
        squarePerimeter_vertex_dist hd hf0.symm]
      fin_cases f <;> simp_all
    · have hf0 : f ≠ 0 := (hprev 0 (by decide)).symm
      have hf1 : f ≠ 1 := (hprev 1 (by decide)).symm
      change dist (inst.pos 1) (inst.pos 2) ≤ dist (inst.pos 1) (inst.pos f)
      rw [squarePerimeter_vertex_dist hd (by decide : (1 : Fin 4) ≠ 2),
        squarePerimeter_vertex_dist hd hf1.symm]
      fin_cases f <;> simp_all
    · have hf0 : f ≠ 0 := (hprev 0 (by decide)).symm
      have hf1 : f ≠ 1 := (hprev 1 (by decide)).symm
      have hf2 : f ≠ 2 := (hprev 2 (by decide)).symm
      have hf3 : f = 3 := by fin_cases f <;> simp_all
      change dist (inst.pos 2) (inst.pos 3) ≤ dist (inst.pos 2) (inst.pos f)
      rw [hf3]
  have ho_feas : IsFeasibleAssignment inst o :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) o).mpr (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [o])
  have hcost_o : assignmentCost inst cust o = d / 2 := by
    rw [assignmentCost_eq_sum, Fin.sum_univ_four]
    change dist M (inst.pos 3) + dist (inst.pos 0) (inst.pos 0) +
      dist (inst.pos 1) (inst.pos 1) + dist (inst.pos 2) (inst.pos 2) = d / 2
    rw [hM_dist 3, dist_self, dist_self, dist_self]; simp
  have hopt_eq : optCost inst cust = d / 2 := by
    apply le_antisymm
    · rw [← hcost_o]; exact optCost_le ho_feas
    · apply le_optCost hval.le_totalCap
      intro o' _
      rw [assignmentCost_eq_sum, Fin.sum_univ_four]
      have h0 : d / 2 ≤ dist (cust 0) (inst.pos (o' 0)) := by
        change d / 2 ≤ dist M (inst.pos (o' 0))
        rw [hM_dist (o' 0)]; split_ifs <;> linarith
      linarith [dist_nonneg (x := cust 1) (y := inst.pos (o' 1)),
        dist_nonneg (x := cust 2) (y := inst.pos (o' 2)),
        dist_nonneg (x := cust 3) (y := inst.pos (o' 3))]
  have hcost_g : assignmentCost inst cust g = 7 * (d / 2) := by
    rw [assignmentCost_eq_sum, Fin.sum_univ_four]
    change dist M (inst.pos 0) + dist (inst.pos 0) (inst.pos 1) +
      dist (inst.pos 1) (inst.pos 2) + dist (inst.pos 2) (inst.pos 3) = 7 * (d / 2)
    rw [hM_dist 0, squarePerimeter_vertex_dist hd (by decide : (0 : Fin 4) ≠ 1),
      squarePerimeter_vertex_dist hd (by decide : (1 : Fin 4) ≠ 2),
      squarePerimeter_vertex_dist hd (by decide : (2 : Fin 4) ≠ 3)]
    simp only [true_or, ↓reduceIte, Fin.reduceAdd, Fin.reduceEq]
    ring
  exact ⟨cust, g, hval, hg, hopt_eq, by rw [hopt_eq]; positivity, by rw [hcost_g, hopt_eq]⟩

/-- Combined tight result for Section 4 (`main.tex:465-500`): on a square of side length `d > 0`
with unit capacities, the exact competitive ratio of the greedy algorithm is `7`. -/
theorem rectangle_competitive_ratio_eq_seven {d : ℝ} (hd : 0 < d) :
    IsCompetitive (squareInstance d) 7 ∧
      ∀ ρ : ℝ, IsCompetitive (squareInstance d) ρ → 7 ≤ ρ := by
  refine ⟨theorem3_rectangle_upper_bound hd, fun ρ hcomp ↦ ?_⟩
  obtain ⟨cust, g, hval, hg, _, hopt_pos, hcost, _⟩ := theorem3_rectangle_lower_bound hd
  exact hcomp.le_of_witness hval hg hopt_pos hcost.ge

/-! ### Formal Disproofs of Lemma 2 (`main.tex:452-457`) and Equal-Side Sharpness -/

/-- Disproof of Lemma 2 (`main.tex:452-457`): for every side length `d > 0`, there exists a valid
`4`-customer input sequence on the square boundary with `optCost = 0 < d / 2`. -/
theorem lemma2_rectangle_opt_lower_bound_false {d : ℝ} (hd : 0 < d) :
    ¬ (∀ cust : Fin 4 → EuclideanSpace ℝ (Fin 2),
        IsValidInput (squareInstance d) cust → d / 2 ≤ optCost (squareInstance d) cust) := by
  intro hall
  let inst := squareInstance d
  let poly := squarePolygon d
  let cust : Fin 4 → EuclideanSpace ℝ (Fin 2) := inst.pos
  have hval : IsValidInput inst cust := IsValidInput.mk
    (fun i ↦ vertex_mem_boundary poly i)
    (by simp [inst, squareInstance])
  have hfeas : IsFeasibleAssignment inst id :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) id).mpr Function.injective_id
  have hopt_le : optCost inst cust ≤ 0 := by
    calc optCost inst cust ≤ assignmentCost inst cust id := optCost_le hfeas
      _ = 0 := by rw [assignmentCost_eq_sum]; simp [cust]
  have hbound := hall cust hval
  linarith

/-- Strengthened disproof of Lemma 2 (`main.tex:452-457`): even when all `4` customers are
pairwise distinct and lie strictly in the open interior of edges, `optCost < d / 2`. -/
theorem lemma2_rectangle_opt_lower_bound_false_strict_interior {d : ℝ} (hd : 0 < d) :
    let inst := squareInstance d
    let poly := squarePolygon d
    ∃ cust : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsValidInput inst cust ∧
      Function.Injective cust ∧
      (∀ (i : Fin 4) (f : Fin 4), cust i ≠ inst.pos f) ∧
      (∀ i : Fin 4, ∃ (e : Fin 4) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧
        cust i = poly.edgePath ℝ e t) ∧
      optCost inst cust < d / 2 := by
  intro inst poly
  let t : ℝ := 1 / 16
  let cust : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ poly.edgePath ℝ i t
  have hdist_own : ∀ i : Fin 4, dist (cust i) (inst.pos i) = d / 16 := by
    intro i
    have hrot_ne : i ≠ finRotate 4 i := by fin_cases i <;> decide
    have hrot_nopp : finRotate 4 i ≠ i + 2 := by fin_cases i <;> decide
    have hc : cust i = AffineMap.lineMap (inst.pos i) (inst.pos (finRotate 4 i)) t := rfl
    rw [hc, dist_lineMap_left, square_vertex_dist hd hrot_ne,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hrot_nopp),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ t)]
    simp only [t]; ring
  have hdist_other : ∀ (i f : Fin 4), f ≠ i → d / 2 < dist (cust i) (inst.pos f) := by
    intro i f hne
    have htri := dist_triangle (inst.pos i) (cust i) (inst.pos f)
    rw [dist_comm (inst.pos i) (cust i), hdist_own i, square_vertex_dist hd hne.symm] at htri
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    split_ifs at htri <;> nlinarith
  have hval : IsValidInput inst cust := IsValidInput.mk
    (fun i ↦ edgePath_mem_boundary poly i ⟨by norm_num, by norm_num⟩)
    (by simp [inst, squareInstance])
  have hinj : Function.Injective cust := by
    intro i j hij
    by_contra hne
    have hgt := hdist_other i j (Ne.symm hne)
    rw [hij, hdist_own j] at hgt
    linarith
  have hne_pos : ∀ (i f : Fin 4), cust i ≠ inst.pos f := by
    intro i f hEq
    by_cases hf : f = i
    · have h := hdist_own i
      rw [hEq, hf, dist_self] at h
      linarith
    · have h := hdist_other i f hf
      rw [hEq, dist_self] at h
      linarith
  have hfeas : IsFeasibleAssignment inst id :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) id).mpr Function.injective_id
  have hcost : assignmentCost inst cust id = d / 4 := by
    rw [assignmentCost_eq_sum, Fin.sum_univ_four]
    simp only [id_eq, hdist_own]
    ring
  refine ⟨cust, hval, hinj, hne_pos, fun i ↦ ⟨i, t, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  have hle : optCost inst cust ≤ d / 4 := by rw [← hcost]; exact optCost_le hfeas
  linarith

/-- Standing-hypothesis non-vacuity witness for Section 4 (unit square `d = 2`, capacity `1`,
`4` customers). -/
theorem lemma2_rectangle_standing_hyps_nonvacuous :
    let inst := squareInstance 2
    ∃ (cust : Fin 4 → EuclideanSpace ℝ (Fin 2)) (g : Fin 4 → Fin 4),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = 7 * optCost inst cust := by
  obtain ⟨cust, g, hval, hg, _, hopt_pos, hcost, _⟩ :=
    theorem3_rectangle_lower_bound (d := 2) (by norm_num)
  exact ⟨cust, g, hval, hg, hopt_pos, hcost⟩

end Papers.arxiv_2504_04556
