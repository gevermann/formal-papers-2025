module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhe Shu, Mingpei Lin, "Analysis of
   pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body problem",
   arXiv:2503.17838, https://arxiv.org/abs/2503.17838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17838.Model
public import Papers.arxiv_2503_17838.LinearModes
public import PaperLib.Analysis.Bifurcation.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pitchfork Bifurcation Analysis for Breaking of `S_1` Symmetry

This module formalizes Section 4.1 (`main.tex:347–490`) of Haozhe Shu and Mingpei Lin,
*Analysis of pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body
problem* (`arXiv:2503.17838`), analyzing the third-order pitchfork bifurcation equation induced by
coupling motion in the `x`-direction to the `z`-direction. All proofs hold under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2503_17838.coeffAS1`, `coeffBS1`, `coeffCS1`, `bifurcationDeltaS1`:
  third-order `S_1` bifurcation polynomial `\Delta = a \eta^4 + b \eta^2 + c`, its `\mathbb{Z}_2`
  reflection invariance `\eta \mapsto -\eta`, and trivial branch `\eta = 0`.
* `Papers.arxiv_2503_17838.case1_1_surface_nonzero_roots`, `case1_1_right_nonzero_roots`,
  `case1_1_left_nonzero_roots`, `case1_2_surface_nonzero_roots`, `case1_3_surface_nonzero_roots`,
  `case1_3_interior_no_roots`, `coeffAS1_pos_of_isNonTransit`, `no_case1_2_locus_of_isNonTransit`:
  solvability and root classification across the transit (`\alpha_3 \in i\mathbb{R}`) and
  non-transit (`\alpha_3 \in \mathbb{R}`) critical surfaces.
* `Papers.arxiv_2503_17838.centerBifurcationCurveS1_iff`, `centerCritSqS1`, `centerCritAmpS1`,
  `haloBifurcationAmpS1`, `planarCenter_nonzero_roots`, `isBifurcationPoint_planarCenterS1_pos`,
  `isBifurcationPoint_planarCenterS1_neg`: center-manifold restriction (`\alpha_3 = 0`),
  hyperbolic bifurcation curve, northern/southern halo branches, and formal pitchfork
  bifurcation points.
* `Papers.arxiv_2503_17838.bifurcationDeltaS1_hyperbolic`, `hyperbolicNonTransit_nonzero_roots`,
  `hyperbolicTransit_four_nonzero_roots`, `hyperbolicTransit_two_nonzero_roots_of_l2_pos`:
  hyperbolic-orbit restriction (`\alpha_1 = \alpha_2 = 0`).
* `Papers.arxiv_2503_17838.transitSmallBranchS1`, `transitBigBranchS1`,
  `transitSmallBranchS1_lt_transitBigBranchS1`, `transit_branches_nonzero_roots`,
  `transit_hyperbolic_excursion_lt`: strict separation of the two positive transit branches and
  their hyperbolic vertical excursion amplitudes.

## Source correspondence

* Third-order `S_1` bifurcation equation (`main.tex:348–356`):
  `coeffAS1`, `coeffBS1`, `coeffCS1`, `bifurcationDeltaS1`,
  `bifurcationDeltaS1_eq_series_coeffs`, `bifurcationDeltaS1_neg_eta`,
  `isTrivialBranch_bifurcationConstraintS1_alpha1`.
* Solvability and critical surfaces (`main.tex:385–425`):
  `coeffAS1_transit`, `coeffBS1_transit`, `coeffCS1_transit`, `case1_1_surface_nonzero_roots`,
  `case1_1_right_nonzero_roots`, `case1_1_left_nonzero_roots`, `case1_2_surface_nonzero_roots`,
  `case1_2_four_roots_of_a_neg`, `case1_2_two_roots_of_a_neg`,
  `case1_3_surface_nonzero_roots`, `case1_3_interior_no_roots`,
  `coeffAS1_pos_of_isNonTransit`, `no_case1_2_locus_of_isNonTransit`,
  `nonTransit_surface_nonzero_roots`, `nonTransit_right_nonzero_roots`.
* Center manifolds (`main.tex:426–454`):
  `bifurcationDeltaS1_zero_alpha3`, `centerBifurcationCurveS1_iff`, `centerCritSqS1`,
  `centerCritAmpS1`, `centerBifurcationCurveS1_vertex_pos`, `centerBifurcationCurveS1_vertex_neg`,
  `haloBifurcationAmpS1`, `planarCenter_nonzero_roots`, `isBifurcationPoint_planarCenterS1_pos`,
  `isBifurcationPoint_planarCenterS1_neg`.
* Hyperbolic orbits (`main.tex:455–475`):
  `bifurcationDeltaS1_hyperbolic`, `hyperbolicNonTransit_nonzero_roots`,
  `hyperbolicTransit_four_nonzero_roots`, `hyperbolicTransit_two_nonzero_roots_of_l2_pos`.
* Transit orbit branch separation (`main.tex:476–490`):
  `transitSmallBranchS1`, `transitBigBranchS1`, `transitSmallBranchS1_lt_transitBigBranchS1`,
  `transit_branches_nonzero_roots`, `transit_hyperbolic_excursion_lt`.
-/

public section

namespace Papers.arxiv_2503_17838

open Set Topology

/-! ### Private biquadratic root classification lemmas -/

private lemma sq_eq_iff_eq_sqrt_or_eq_neg_sqrt {η r : ℝ} (hr : 0 ≤ r) :
    η ^ 2 = r ↔ η = Real.sqrt r ∨ η = -Real.sqrt r := by
  constructor
  · intro h
    have hfac : (η - Real.sqrt r) * (η + Real.sqrt r) = 0 := by
      calc (η - Real.sqrt r) * (η + Real.sqrt r) = η ^ 2 - (Real.sqrt r) ^ 2 := by ring
        _ = r - r := by rw [h, Real.sq_sqrt hr]
        _ = 0 := sub_self r
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl)
    · exact Real.sq_sqrt hr
    · rw [neg_sq, Real.sq_sqrt hr]

private lemma sqrt_ne_zero_of_pos {r : ℝ} (hr : 0 < r) : Real.sqrt r ≠ 0 :=
  (Real.sqrt_pos.mpr hr).ne'

private lemma neg_sqrt_ne_zero_of_pos {r : ℝ} (hr : 0 < r) : -Real.sqrt r ≠ 0 :=
  neg_ne_zero.mpr (sqrt_ne_zero_of_pos hr)

private lemma biquad_nonzero_roots_of_a_eq_zero {b c : ℝ} (hcb : 0 < -c / b) :
    {η : ℝ | η ≠ 0 ∧ 0 * η ^ 4 + b * η ^ 2 + c = 0} =
      {Real.sqrt (-c / b), -Real.sqrt (-c / b)} := by
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, div_zero] at hcb
    exact lt_irrefl 0 hcb
  ext η
  simp only [mem_ofPred_eq, zero_mul, zero_add, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, heq⟩
    have hsq : η ^ 2 = -c / b := by
      apply mul_left_cancel₀ hb
      calc b * η ^ 2 = b * η ^ 2 + c - c := by ring
        _ = -c := by linarith
        _ = b * (-c / b) := (mul_div_cancel₀ (-c) hb).symm
    exact (sq_eq_iff_eq_sqrt_or_eq_neg_sqrt hcb.le).mp hsq
  · rintro (rfl | rfl)
    · refine ⟨sqrt_ne_zero_of_pos hcb, ?_⟩
      rw [Real.sq_sqrt hcb.le, mul_div_cancel₀ (-c) hb]
      ring
    · refine ⟨neg_sqrt_ne_zero_of_pos hcb, ?_⟩
      rw [neg_sq, Real.sq_sqrt hcb.le, mul_div_cancel₀ (-c) hb]
      ring

private lemma biquad_nonzero_roots_of_c_eq_zero {a b : ℝ} (hba : 0 < -b / a) :
    {η : ℝ | η ≠ 0 ∧ a * η ^ 4 + b * η ^ 2 + 0 = 0} =
      {Real.sqrt (-b / a), -Real.sqrt (-b / a)} := by
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, div_zero] at hba
    exact lt_irrefl 0 hba
  ext η
  simp only [mem_ofPred_eq, add_zero, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hη, heq⟩
    have hη2 : η ^ 2 ≠ 0 := pow_ne_zero 2 hη
    have hlin : a * η ^ 2 + b = 0 := by
      apply mul_right_cancel₀ hη2
      calc (a * η ^ 2 + b) * η ^ 2 = a * η ^ 4 + b * η ^ 2 := by ring
        _ = 0 := heq
        _ = 0 * η ^ 2 := (zero_mul _).symm
    have hsq : η ^ 2 = -b / a := by
      apply mul_left_cancel₀ ha
      calc a * η ^ 2 = -b := by linarith
        _ = a * (-b / a) := (mul_div_cancel₀ (-b) ha).symm
    exact (sq_eq_iff_eq_sqrt_or_eq_neg_sqrt hba.le).mp hsq
  · rintro (rfl | rfl)
    · refine ⟨sqrt_ne_zero_of_pos hba, ?_⟩
      calc a * (Real.sqrt (-b / a)) ^ 4 + b * (Real.sqrt (-b / a)) ^ 2
          = (a * (Real.sqrt (-b / a)) ^ 2 + b) * (Real.sqrt (-b / a)) ^ 2 := by ring
        _ = (a * (-b / a) + b) * (-b / a) := by rw [Real.sq_sqrt hba.le]
        _ = 0 := by rw [mul_div_cancel₀ (-b) ha]; ring
    · refine ⟨neg_sqrt_ne_zero_of_pos hba, ?_⟩
      calc a * (-Real.sqrt (-b / a)) ^ 4 + b * (-Real.sqrt (-b / a)) ^ 2
          = (a * (Real.sqrt (-b / a)) ^ 2 + b) * (Real.sqrt (-b / a)) ^ 2 := by ring
        _ = (a * (-b / a) + b) * (-b / a) := by rw [Real.sq_sqrt hba.le]
        _ = 0 := by rw [mul_div_cancel₀ (-b) ha]; ring

private lemma biquad_eq_zero_iff_of_disc_nonneg {a b c η : ℝ} (ha : a ≠ 0)
    (hdisc : 0 ≤ b ^ 2 - 4 * a * c) :
    a * η ^ 4 + b * η ^ 2 + c = 0 ↔
      η ^ 2 = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨
        η ^ 2 = (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  set s := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs2 : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hdisc
  have h4a : 4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have h2a : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hid : 4 * a * (a * η ^ 4 + b * η ^ 2 + c) =
      (2 * a * η ^ 2 + b - s) * (2 * a * η ^ 2 + b + s) := by
    calc 4 * a * (a * η ^ 4 + b * η ^ 2 + c)
        = (2 * a * η ^ 2 + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
      _ = (2 * a * η ^ 2 + b) ^ 2 - s ^ 2 := by rw [hs2]
      _ = (2 * a * η ^ 2 + b - s) * (2 * a * η ^ 2 + b + s) := by ring
  constructor
  · intro heq
    have hprod : (2 * a * η ^ 2 + b - s) * (2 * a * η ^ 2 + b + s) = 0 := by
      rw [← hid, heq, mul_zero]
    rcases mul_eq_zero.mp hprod with h1 | h2
    · left
      apply mul_left_cancel₀ h2a
      calc 2 * a * η ^ 2 = -b + s := by linarith
        _ = 2 * a * ((-b + s) / (2 * a)) := (mul_div_cancel₀ (-b + s) h2a).symm
    · right
      apply mul_left_cancel₀ h2a
      calc 2 * a * η ^ 2 = -b - s := by linarith
        _ = 2 * a * ((-b - s) / (2 * a)) := (mul_div_cancel₀ (-b - s) h2a).symm
  · rintro (h1 | h2)
    · apply mul_left_cancel₀ h4a
      rw [hid, mul_zero, h1, mul_div_cancel₀ (-b + s) h2a]
      ring
    · apply mul_left_cancel₀ h4a
      rw [hid, mul_zero, h2, mul_div_cancel₀ (-b - s) h2a]
      ring

private lemma biquad_ne_zero_of_disc_neg {a b c : ℝ} (ha : a ≠ 0)
    (hdisc : b ^ 2 - 4 * a * c < 0) (η : ℝ) :
    a * η ^ 4 + b * η ^ 2 + c ≠ 0 := by
  intro heq
  have h4a : 4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hid : 4 * a * (a * η ^ 4 + b * η ^ 2 + c) =
      (2 * a * η ^ 2 + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
  rw [heq, mul_zero] at hid
  nlinarith [sq_nonneg (2 * a * η ^ 2 + b)]

private lemma biquad_nonzero_roots_of_disc_zero {a b c : ℝ} (hba : 0 < -b / a)
    (hdisc : b ^ 2 - 4 * a * c = 0) :
    {η : ℝ | η ≠ 0 ∧ a * η ^ 4 + b * η ^ 2 + c = 0} =
      {Real.sqrt (-b / (2 * a)), -Real.sqrt (-b / (2 * a))} := by
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, div_zero] at hba
    exact lt_irrefl 0 hba
  have hr : 0 < -b / (2 * a) := by
    have : -b / (2 * a) = (-b / a) / 2 := by ring
    linarith
  ext η
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, heq⟩
    have hiff := (biquad_eq_zero_iff_of_disc_nonneg ha hdisc.ge).mp heq
    rw [hdisc, Real.sqrt_zero, add_zero, sub_zero, or_self] at hiff
    exact (sq_eq_iff_eq_sqrt_or_eq_neg_sqrt hr.le).mp hiff
  · rintro (rfl | rfl)
    · refine ⟨sqrt_ne_zero_of_pos hr, ?_⟩
      apply (biquad_eq_zero_iff_of_disc_nonneg ha hdisc.ge).mpr
      left
      rw [hdisc, Real.sqrt_zero, add_zero, Real.sq_sqrt hr.le]
    · refine ⟨neg_sqrt_ne_zero_of_pos hr, ?_⟩
      apply (biquad_eq_zero_iff_of_disc_nonneg ha hdisc.ge).mpr
      left
      rw [hdisc, Real.sqrt_zero, add_zero, neg_sq, Real.sq_sqrt hr.le]

private lemma biquad_nonzero_roots_four_pos {a b c : ℝ} (ha : 0 < a) (hb : b < 0) (hc : 0 < c)
    (hdisc : 0 < b ^ 2 - 4 * a * c) :
    {η : ℝ | η ≠ 0 ∧ a * η ^ 4 + b * η ^ 2 + c = 0} =
      {Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} := by
  set s := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_lt : s < -b := by
    have hsq : s ^ 2 < (-b) ^ 2 := by
      rw [Real.sq_sqrt hdisc.le]
      nlinarith
    nlinarith
  have hrp : 0 < (-b + s) / (2 * a) := div_pos (by linarith) (by linarith)
  have hrm : 0 < (-b - s) / (2 * a) := div_pos (by linarith) (by linarith)
  ext η
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, heq⟩
    rcases (biquad_eq_zero_iff_of_disc_nonneg ha.ne' hdisc.le).mp heq with h1 | h2
    · rcases (sq_eq_iff_eq_sqrt_or_eq_neg_sqrt hrp.le).mp h1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (sq_eq_iff_eq_sqrt_or_eq_neg_sqrt hrm.le).mp h2 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨sqrt_ne_zero_of_pos hrp, (biquad_eq_zero_iff_of_disc_nonneg ha.ne' hdisc.le).mpr ?_⟩
      exact Or.inl (Real.sq_sqrt hrp.le)
    · refine ⟨neg_sqrt_ne_zero_of_pos hrp,
        (biquad_eq_zero_iff_of_disc_nonneg ha.ne' hdisc.le).mpr ?_⟩
      exact Or.inl (by rw [neg_sq, Real.sq_sqrt hrp.le])
    · refine ⟨sqrt_ne_zero_of_pos hrm, (biquad_eq_zero_iff_of_disc_nonneg ha.ne' hdisc.le).mpr ?_⟩
      exact Or.inr (Real.sq_sqrt hrm.le)
    · refine ⟨neg_sqrt_ne_zero_of_pos hrm,
        (biquad_eq_zero_iff_of_disc_nonneg ha.ne' hdisc.le).mpr ?_⟩
      exact Or.inr (by rw [neg_sq, Real.sq_sqrt hrm.le])

private lemma biquad_nonzero_roots_four_neg {a b c : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0)
    (hdisc : 0 < b ^ 2 - 4 * a * c) :
    {η : ℝ | η ≠ 0 ∧ a * η ^ 4 + b * η ^ 2 + c = 0} =
      {Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} := by
  set s := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_lt : s < b := by
    have hsq : s ^ 2 < b ^ 2 := by
      rw [Real.sq_sqrt hdisc.le]
      nlinarith
    nlinarith
  have hrp : 0 < (-b + s) / (2 * a) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hrm : 0 < (-b - s) / (2 * a) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  ext η
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, heq⟩
    rcases (biquad_eq_zero_iff_of_disc_nonneg ha.ne hdisc.le).mp heq with h1 | h2
    · rcases (sq_eq_iff_eq_sqrt_or_eq_neg_sqrt hrp.le).mp h1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (sq_eq_iff_eq_sqrt_or_eq_neg_sqrt hrm.le).mp h2 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨sqrt_ne_zero_of_pos hrp, (biquad_eq_zero_iff_of_disc_nonneg ha.ne hdisc.le).mpr ?_⟩
      exact Or.inl (Real.sq_sqrt hrp.le)
    · refine ⟨neg_sqrt_ne_zero_of_pos hrp,
        (biquad_eq_zero_iff_of_disc_nonneg ha.ne hdisc.le).mpr ?_⟩
      exact Or.inl (by rw [neg_sq, Real.sq_sqrt hrp.le])
    · refine ⟨sqrt_ne_zero_of_pos hrm, (biquad_eq_zero_iff_of_disc_nonneg ha.ne hdisc.le).mpr ?_⟩
      exact Or.inr (Real.sq_sqrt hrm.le)
    · refine ⟨neg_sqrt_ne_zero_of_pos hrm,
        (biquad_eq_zero_iff_of_disc_nonneg ha.ne hdisc.le).mpr ?_⟩
      exact Or.inr (by rw [neg_sq, Real.sq_sqrt hrm.le])

private lemma biquad_nonzero_roots_two_pos {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    {η : ℝ | η ≠ 0 ∧ a * η ^ 4 + b * η ^ 2 + c = 0} =
      {Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} := by
  have hdisc : 0 < b ^ 2 - 4 * a * c := by nlinarith [sq_nonneg b]
  set s := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hdisc
  have habs_lt : |b| < s := by
    have hsq : |b| ^ 2 < s ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hdisc.le]
      nlinarith
    nlinarith [abs_nonneg b]
  have hb_lt : b < s := lt_of_le_of_lt (le_abs_self b) habs_lt
  have hnb_lt : -b < s := lt_of_le_of_lt (neg_le_abs b) habs_lt
  have hrp : 0 < (-b + s) / (2 * a) := div_pos (by linarith) (by linarith)
  have hrm : (-b - s) / (2 * a) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  ext η
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, heq⟩
    rcases (biquad_eq_zero_iff_of_disc_nonneg ha.ne' hdisc.le).mp heq with h1 | h2
    · exact (sq_eq_iff_eq_sqrt_or_eq_neg_sqrt hrp.le).mp h1
    · exfalso
      nlinarith [sq_nonneg η]
  · rintro (rfl | rfl)
    · refine ⟨sqrt_ne_zero_of_pos hrp, (biquad_eq_zero_iff_of_disc_nonneg ha.ne' hdisc.le).mpr ?_⟩
      exact Or.inl (Real.sq_sqrt hrp.le)
    · refine ⟨neg_sqrt_ne_zero_of_pos hrp,
        (biquad_eq_zero_iff_of_disc_nonneg ha.ne' hdisc.le).mpr ?_⟩
      exact Or.inl (by rw [neg_sq, Real.sq_sqrt hrp.le])

private lemma biquad_nonzero_roots_two_neg {a b c : ℝ} (ha : a < 0) (hc : 0 < c) :
    {η : ℝ | η ≠ 0 ∧ a * η ^ 4 + b * η ^ 2 + c = 0} =
      {Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} := by
  have hdisc : 0 < b ^ 2 - 4 * a * c := by nlinarith [sq_nonneg b]
  set s := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hdisc
  have habs_lt : |b| < s := by
    have hsq : |b| ^ 2 < s ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hdisc.le]
      nlinarith
    nlinarith [abs_nonneg b]
  have hb_lt : b < s := lt_of_le_of_lt (le_abs_self b) habs_lt
  have hnb_lt : -b < s := lt_of_le_of_lt (neg_le_abs b) habs_lt
  have hrp : (-b + s) / (2 * a) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hrm : 0 < (-b - s) / (2 * a) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  ext η
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, heq⟩
    rcases (biquad_eq_zero_iff_of_disc_nonneg ha.ne hdisc.le).mp heq with h1 | h2
    · exfalso
      nlinarith [sq_nonneg η]
    · exact (sq_eq_iff_eq_sqrt_or_eq_neg_sqrt hrm.le).mp h2
  · rintro (rfl | rfl)
    · refine ⟨sqrt_ne_zero_of_pos hrm, (biquad_eq_zero_iff_of_disc_nonneg ha.ne hdisc.le).mpr ?_⟩
      exact Or.inr (Real.sq_sqrt hrm.le)
    · refine ⟨neg_sqrt_ne_zero_of_pos hrm,
        (biquad_eq_zero_iff_of_disc_nonneg ha.ne hdisc.le).mpr ?_⟩
      exact Or.inr (by rw [neg_sq, Real.sq_sqrt hrm.le])

/-! ### Third-order `S_1` bifurcation polynomial and symmetries -/

/-- Quartic coefficient `a = l_1 \alpha_1^2 + l_2 \alpha_3^2` of the third-order `S_1`
bifurcation equation (`\label{bifurcation equation1}`, `main.tex:353–356`). -/
def coeffAS1 (l : Fin 9 → ℝ) (α1 : ℝ) (α3 : ℂ) : ℝ :=
  l 0 * α1 ^ 2 + l 1 * (α3 ^ 2).re

theorem coeffAS1_def (l : Fin 9 → ℝ) (α1 : ℝ) (α3 : ℂ) :
    coeffAS1 l α1 α3 = l 0 * α1 ^ 2 + l 1 * (α3 ^ 2).re := by rfl

@[simp]
theorem coeffAS1_apply (l : Fin 9 → ℝ) (α1 : ℝ) (α3 : ℂ) :
    coeffAS1 l α1 α3 = l 0 * α1 ^ 2 + l 1 * (α3 ^ 2).re := by rfl

/-- Quadratic coefficient `b = l_3 \alpha_1^2 + l_4 \alpha_2^2 + l_5 \alpha_3^2` of the
third-order `S_1` bifurcation equation (`\label{bifurcation equation1}`, `main.tex:353–356`). -/
def coeffBS1 (l : Fin 9 → ℝ) (α1 α2 : ℝ) (α3 : ℂ) : ℝ :=
  l 2 * α1 ^ 2 + l 3 * α2 ^ 2 + l 4 * (α3 ^ 2).re

theorem coeffBS1_def (l : Fin 9 → ℝ) (α1 α2 : ℝ) (α3 : ℂ) :
    coeffBS1 l α1 α2 α3 = l 2 * α1 ^ 2 + l 3 * α2 ^ 2 + l 4 * (α3 ^ 2).re := by rfl

@[simp]
theorem coeffBS1_apply (l : Fin 9 → ℝ) (α1 α2 : ℝ) (α3 : ℂ) :
    coeffBS1 l α1 α2 α3 = l 2 * α1 ^ 2 + l 3 * α2 ^ 2 + l 4 * (α3 ^ 2).re := by rfl

/-- Constant coefficient
`c = l_6 \alpha_1^2 + l_7 \alpha_2^2 + l_8 \alpha_3^2 + l_9 e^2 + (\nu_0^2 - \omega_0^2)` of the
third-order `S_1` bifurcation equation (`\label{bifurcation equation1}`, `main.tex:353–356`). -/
noncomputable def coeffCS1 (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) : ℝ :=
  l 5 * α1 ^ 2 + l 6 * α2 ^ 2 + l 7 * (α3 ^ 2).re + l 8 * e ^ 2 +
    ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2)

theorem coeffCS1_def (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    coeffCS1 l c2 α1 α2 α3 e =
      l 5 * α1 ^ 2 + l 6 * α2 ^ 2 + l 7 * (α3 ^ 2).re + l 8 * e ^ 2 +
        ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) := by rfl

@[simp]
theorem coeffCS1_apply (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    coeffCS1 l c2 α1 α2 α3 e =
      l 5 * α1 ^ 2 + l 6 * α2 ^ 2 + l 7 * (α3 ^ 2).re + l 8 * e ^ 2 +
        ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) := by rfl

/-- Expression of `coeffCS1` using `d0000S1 c2 = \nu_0^2 - \omega_0^2`. -/
theorem coeffCS1_eq_d0000S1 (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    coeffCS1 l c2 α1 α2 α3 e =
      l 5 * α1 ^ 2 + l 6 * α2 ^ 2 + l 7 * (α3 ^ 2).re + l 8 * e ^ 2 + d0000S1 c2 := by
  rw [coeffCS1_apply, d0000S1_def]

/-- Third-order `S_1` bifurcation polynomial `\Delta = a \eta^4 + b \eta^2 + c`
(`\label{bifurcation equation1}`, `main.tex:352–354`). -/
noncomputable def bifurcationDeltaS1 (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ)
    (e η : ℝ) : ℝ :=
  coeffAS1 l α1 α3 * η ^ 4 + coeffBS1 l α1 α2 α3 * η ^ 2 + coeffCS1 l c2 α1 α2 α3 e

theorem bifurcationDeltaS1_def (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaS1 l c2 α1 α2 α3 e η =
      coeffAS1 l α1 α3 * η ^ 4 + coeffBS1 l α1 α2 α3 * η ^ 2 + coeffCS1 l c2 α1 α2 α3 e := by rfl

@[simp]
theorem bifurcationDeltaS1_apply (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaS1 l c2 α1 α2 α3 e η =
      coeffAS1 l α1 α3 * η ^ 4 + coeffBS1 l α1 α2 α3 * η ^ 2 + coeffCS1 l c2 α1 α2 α3 e := by rfl

/-- Equivalence between the expanded third-order series coefficients
`d_{0000} + d_{2000}\alpha_1^2 + d_{0200}\alpha_2^2 + d_{0020}\alpha_3^2 + d_{0002}e^2`
and the biquadratic form `a \eta^4 + b \eta^2 + c`. -/
theorem bifurcationDeltaS1_eq_series_coeffs (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ)
    (e η : ℝ) :
    bifurcationDeltaS1 l c2 α1 α2 α3 e η =
      d0000S1 c2 + (l 0 * η ^ 4 + l 2 * η ^ 2 + l 5) * α1 ^ 2 +
        (l 3 * η ^ 2 + l 6) * α2 ^ 2 +
        (l 1 * η ^ 4 + l 4 * η ^ 2 + l 7) * (α3 ^ 2).re + l 8 * e ^ 2 := by
  rw [bifurcationDeltaS1_apply, coeffAS1_apply, coeffBS1_apply, coeffCS1_apply, d0000S1_def]
  ring

/-- Pitchfork `\mathbb{Z}_2` reflection symmetry `\Delta(\dots, -\eta) = \Delta(\dots, \eta)`. -/
theorem bifurcationDeltaS1_neg_eta (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaS1 l c2 α1 α2 α3 e (-η) = bifurcationDeltaS1 l c2 α1 α2 α3 e η := by
  simp only [bifurcationDeltaS1_apply, even_two, Even.neg_pow]
  ring

/-- Amplitude reflection invariance `\alpha_1 \mapsto -\alpha_1` of `\Delta`. -/
theorem bifurcationDeltaS1_neg_alpha1 (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaS1 l c2 (-α1) α2 α3 e η = bifurcationDeltaS1 l c2 α1 α2 α3 e η := by
  simp only [bifurcationDeltaS1_apply, coeffAS1_apply, coeffBS1_apply, coeffCS1_apply, neg_sq]

/-- Amplitude reflection invariance `\alpha_2 \mapsto -\alpha_2` of `\Delta`. -/
theorem bifurcationDeltaS1_neg_alpha2 (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaS1 l c2 α1 (-α2) α3 e η = bifurcationDeltaS1 l c2 α1 α2 α3 e η := by
  simp only [bifurcationDeltaS1_apply, coeffAS1_apply, coeffBS1_apply, coeffCS1_apply, neg_sq]

/-- Hyperbolic amplitude reflection invariance `\alpha_3 \mapsto -\alpha_3` of `\Delta`. -/
theorem bifurcationDeltaS1_neg_alpha3 (l : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaS1 l c2 α1 α2 (-α3) e η = bifurcationDeltaS1 l c2 α1 α2 α3 e η := by
  simp only [bifurcationDeltaS1_apply, coeffAS1_apply, coeffBS1_apply, coeffCS1_apply, neg_sq]

/-- The uncoupled family `\eta = 0` forms a trivial solution branch of the constraint equation
`\eta \Delta(\alpha_1, \alpha_2, \alpha_3, e, \eta) = 0` (`main.tex:250–253, 349`). -/
theorem isTrivialBranch_bifurcationConstraintS1_alpha1 (l : Fin 9 → ℝ) (c2 α2 : ℝ)
    (α3 : ℂ) (e : ℝ) :
    Bifurcation.IsTrivialBranch
      (fun p : ℝ × ℝ ↦ p.2 * bifurcationDeltaS1 l c2 p.1 α2 α3 e p.2) := by
  rw [Bifurcation.isTrivialBranch_iff]
  intro α1
  simp

/-! ### Section 4.1.1: Solvability and critical surfaces -/

/-- Under the transit hyperbolic substitution `\alpha_3 = i \tilde{\alpha}_3`
(`\tilde{\alpha}_3 \in \mathbb{R}`), `\mathrm{Re}(\alpha_3^2) = -\tilde{\alpha}_3^2`
(`main.tex:387`). -/
@[simp]
theorem re_sq_I_mul_ofReal (α3Tilde : ℝ) :
    ((Complex.I * (α3Tilde : ℂ)) ^ 2).re = -α3Tilde ^ 2 := by
  rw [mul_pow, Complex.I_sq, sq, Complex.mul_re]
  simp [sq]

/-- Purely imaginary hyperbolic amplitudes `i \tilde{\alpha}_3` satisfy `IsTransitAmp`. -/
theorem isTransitAmp_I_mul_ofReal (α3Tilde : ℝ) :
    IsTransitAmp (Complex.I * (α3Tilde : ℂ)) := by
  rw [isTransitAmp_iff]
  simp

/-- Under the non-transit substitution `\alpha_3 \in \mathbb{R}`,
`\mathrm{Re}(\alpha_3^2) = \alpha_3^2`. -/
@[simp]
theorem re_sq_ofReal (α3Real : ℝ) :
    ((α3Real : ℂ) ^ 2).re = α3Real ^ 2 := by
  rw [sq, Complex.mul_re]
  simp [sq]

/-- Real hyperbolic amplitudes satisfy `IsNonTransitAmp`. -/
theorem isNonTransitAmp_ofReal (α3Real : ℝ) :
    IsNonTransitAmp (α3Real : ℂ) := by
  rw [isNonTransitAmp_iff]
  simp

/-- Transit form of the quartic coefficient `a = l_1 \alpha_1^2 - l_2 \tilde{\alpha}_3^2`
(`main.tex:400`). -/
theorem coeffAS1_transit (l : Fin 9 → ℝ) (α1 α3Tilde : ℝ) :
    coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)) = l 0 * α1 ^ 2 - l 1 * α3Tilde ^ 2 := by
  rw [coeffAS1_apply, re_sq_I_mul_ofReal]
  ring

/-- Transit form of the quadratic coefficient
`b = l_3 \alpha_1^2 + l_4 \alpha_2^2 - l_5 \tilde{\alpha}_3^2` (`main.tex:408`). -/
theorem coeffBS1_transit (l : Fin 9 → ℝ) (α1 α2 α3Tilde : ℝ) :
    coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ)) =
      l 2 * α1 ^ 2 + l 3 * α2 ^ 2 - l 4 * α3Tilde ^ 2 := by
  rw [coeffBS1_apply, re_sq_I_mul_ofReal]
  ring

/-- Transit form of the constant coefficient
`c = l_6 \alpha_1^2 + l_7 \alpha_2^2 - l_8 \tilde{\alpha}_3^2 + l_9 e^2 + (\nu_0^2 - \omega_0^2)`
(`\label{case1.1}`, `main.tex:390`). -/
theorem coeffCS1_transit (l : Fin 9 → ℝ) (c2 α1 α2 α3Tilde e : ℝ) :
    coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e =
      l 5 * α1 ^ 2 + l 6 * α2 ^ 2 - l 7 * α3Tilde ^ 2 + l 8 * e ^ 2 +
        ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) := by
  rw [coeffCS1_apply, re_sq_I_mul_ofReal]
  ring

/-- **Case 1.1 (critical hyperboloid surface)** (`main.tex:386–392`):
when `\alpha_3 = i \tilde{\alpha}_3`, `c = 0`, and `-b / a > 0`, the non-zero solutions of
`\Delta = 0` are precisely `\eta = \pm\sqrt{-b / a}`. -/
theorem case1_1_surface_nonzero_roots (l : Fin 9 → ℝ) (c2 α1 α2 α3Tilde e : ℝ)
    (hc : coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e = 0)
    (hba : 0 < -coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ)) /
      coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ))) :
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e η = 0} =
      {Real.sqrt (-coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ)) /
        coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ))),
      -Real.sqrt (-coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ)) /
        coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)))} := by
  simp only [bifurcationDeltaS1_apply, hc]
  exact biquad_nonzero_roots_of_c_eq_zero hba

/-- **Case 1.1 (right-side region)** (`main.tex:392–395`):
when `\alpha_3 = i \tilde{\alpha}_3`, `c > 0`, `a > 0`, `b < 0`, and `b^2 - 4 a c > 0`, there are
precisely four distinct non-zero solutions `\eta = \pm\sqrt{(-b \pm \sqrt{b^2 - 4ac}) / (2a)}`. -/
theorem case1_1_right_nonzero_roots (l : Fin 9 → ℝ) (c2 α1 α2 α3Tilde e : ℝ)
    (ha : 0 < coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)))
    (hb : coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ)) < 0)
    (hc : 0 < coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e)
    (hdisc : 0 < (coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ))) ^ 2 -
      4 * coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)) *
        coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e) :
    let a := coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ))
    let b := coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ))
    let c := coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e η = 0} =
      {Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} := by
  simp only [bifurcationDeltaS1_apply]
  exact biquad_nonzero_roots_four_pos ha hb hc hdisc

/-- **Case 1.1 (left-side region)** (`main.tex:395–396`):
when `\alpha_3 = i \tilde{\alpha}_3`, `c < 0`, and `a > 0`, there are precisely two non-zero
solutions `\eta = \pm\sqrt{(-b + \sqrt{b^2 - 4ac}) / (2a)}`. -/
theorem case1_1_left_nonzero_roots (l : Fin 9 → ℝ) (c2 α1 α2 α3Tilde e : ℝ)
    (ha : 0 < coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)))
    (hc : coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e < 0) :
    let a := coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ))
    let b := coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ))
    let c := coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e η = 0} =
      {Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} := by
  simp only [bifurcationDeltaS1_apply]
  exact biquad_nonzero_roots_two_pos ha hc

/-- **Case 1.2 (degenerate quartic surface)** (`main.tex:397–402`):
when `\alpha_3 = i \tilde{\alpha}_3`, `a = l_1 \alpha_1^2 - l_2 \tilde{\alpha}_3^2 = 0`, and
`-c / b > 0`, the non-zero solutions of `\Delta = 0` are precisely `\eta = \pm\sqrt{-c / b}`. -/
theorem case1_2_surface_nonzero_roots (l : Fin 9 → ℝ) (c2 α1 α2 α3Tilde e : ℝ)
    (ha : coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)) = 0)
    (hcb : 0 < -coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e /
      coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ))) :
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e η = 0} =
      {Real.sqrt (-coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e /
        coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ))),
      -Real.sqrt (-coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e /
        coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ)))} := by
  simp only [bifurcationDeltaS1_apply, ha]
  exact biquad_nonzero_roots_of_a_eq_zero hcb

/-- **Case 1.2 (four-root side for `a < 0`, `b > 0`, `c < 0`)** (`main.tex:402`):
when `a < 0`, `b > 0`, `c < 0`, and `b^2 - 4 a c > 0`, `\Delta = 0` has four non-zero roots
`\eta = \pm\sqrt{(-b \pm \sqrt{b^2 - 4ac}) / (2a)}`. -/
theorem case1_2_four_roots_of_a_neg {l : Fin 9 → ℝ} {c2 α1 α2 α3Tilde e a b c : ℝ}
    (ha_eq : a = coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)))
    (hb_eq : b = coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ)))
    (hc_eq : c = coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e)
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hdisc : 0 < b ^ 2 - 4 * a * c) :
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e η = 0} =
      {Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} := by
  simp only [bifurcationDeltaS1_apply, ← ha_eq, ← hb_eq, ← hc_eq]
  exact biquad_nonzero_roots_four_neg ha hb hc hdisc

/-- **Case 1.2 (two-root side for `a < 0`, `c > 0`)** (`main.tex:402`):
when `a < 0` and `c > 0`, `\Delta = 0` has two non-zero roots
`\eta = \pm\sqrt{(-b - \sqrt{b^2 - 4ac}) / (2a)}` (while for `a > 0`, `c < 0`,
`case1_1_left_nonzero_roots` yields the two roots `\pm\sqrt{(-b + \sqrt{b^2 - 4ac}) / (2a)}`). -/
theorem case1_2_two_roots_of_a_neg {l : Fin 9 → ℝ} {c2 α1 α2 α3Tilde e a b c : ℝ}
    (ha_eq : a = coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)))
    (hb_eq : b = coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ)))
    (hc_eq : c = coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e)
    (ha : a < 0) (hc : 0 < c) :
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e η = 0} =
      {Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} := by
  simp only [bifurcationDeltaS1_apply, ← ha_eq, ← hb_eq, ← hc_eq]
  exact biquad_nonzero_roots_two_neg ha hc

/-- **Case 1.3 (double-root discriminant surface)** (`main.tex:405–411`):
when `\alpha_3 = i \tilde{\alpha}_3`, `b^2 - 4 a c = 0`, and `-b / a > 0`, the non-zero solutions
of `\Delta = 0` are precisely the double-root pair `\eta = \pm\sqrt{-b / (2a)}`. -/
theorem case1_3_surface_nonzero_roots (l : Fin 9 → ℝ) (c2 α1 α2 α3Tilde e : ℝ)
    (hba : 0 < -coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ)) /
      coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)))
    (hdisc : (coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ))) ^ 2 -
      4 * coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)) *
        coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e = 0) :
    let a := coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ))
    let b := coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ))
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e η = 0} =
      {Real.sqrt (-b / (2 * a)), -Real.sqrt (-b / (2 * a))} := by
  simp only [bifurcationDeltaS1_apply]
  exact biquad_nonzero_roots_of_disc_zero hba hdisc

/-- **Case 1.3 (interior region `b^2 - 4 a c < 0`)** (`main.tex:411`):
when `a \neq 0` and `b^2 - 4 a c < 0`, `\Delta = 0` admits no real solution `\eta`. -/
theorem case1_3_interior_no_roots (l : Fin 9 → ℝ) (c2 α1 α2 α3Tilde e : ℝ)
    (ha : coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)) ≠ 0)
    (hdisc : (coeffBS1 l α1 α2 (Complex.I * (α3Tilde : ℂ))) ^ 2 -
      4 * coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)) *
        coeffCS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e < 0) (η : ℝ) :
    bifurcationDeltaS1 l c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e η ≠ 0 := by
  rw [bifurcationDeltaS1_apply]
  exact biquad_ne_zero_of_disc_neg ha hdisc η

/-- **Non-transit positivity of `a`** (`main.tex:413–414`):
for `\alpha_3 \in \mathbb{R}` (`IsNonTransitAmp \alpha_3`), `l_1 > 0`, `l_2 > 0`, and
`(\alpha_1, \mathrm{Re}(\alpha_3)) \neq (0, 0)`, the quartic coefficient
`a = l_1 \alpha_1^2 + l_2 \alpha_3^2` is strictly positive. -/
theorem coeffAS1_pos_of_isNonTransit {l : Fin 9 → ℝ} {α1 : ℝ} {α3 : ℂ}
    (hnt : IsNonTransitAmp α3) (hl0 : 0 < l 0) (hl1 : 0 < l 1)
    (hne : (α1, α3.re) ≠ (0, 0)) :
    0 < coeffAS1 l α1 α3 := by
  have hre : (α3 ^ 2).re = α3.re ^ 2 := by
    rw [isNonTransitAmp_iff] at hnt
    rw [sq, Complex.mul_re, hnt]
    ring
  rw [coeffAS1_apply, hre]
  have hsq : α1 ^ 2 ≠ 0 ∨ α3.re ^ 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Prod.ext (sq_eq_zero_iff.mp hcon.1) (sq_eq_zero_iff.mp hcon.2))
  rcases hsq with h1 | h2
  · have h1pos : 0 < α1 ^ 2 := lt_of_le_of_ne (sq_nonneg α1) h1.symm
    nlinarith [sq_nonneg α3.re]
  · have h2pos : 0 < α3.re ^ 2 := lt_of_le_of_ne (sq_nonneg α3.re) h2.symm
    nlinarith [sq_nonneg α1]

/-- **Non-existence of the `a = 0` degenerate locus on the non-transit branch** (`main.tex:414`):
for `\alpha_3 \in \mathbb{R}` with `l_1 > 0`, `l_2 > 0`, and
`(\alpha_1, \mathrm{Re}(\alpha_3)) \neq (0, 0)`, the locus `a = 0 \wedge -c / b > 0`
is empty. -/
theorem no_case1_2_locus_of_isNonTransit {l : Fin 9 → ℝ} {c2 α1 α2 : ℝ} {α3 : ℂ} {e : ℝ}
    (hnt : IsNonTransitAmp α3) (hl0 : 0 < l 0) (hl1 : 0 < l 1)
    (hne : (α1, α3.re) ≠ (0, 0)) :
    ¬ (coeffAS1 l α1 α3 = 0 ∧ 0 < -coeffCS1 l c2 α1 α2 α3 e / coeffBS1 l α1 α2 α3) := by
  rintro ⟨ha0, _⟩
  exact (coeffAS1_pos_of_isNonTransit hnt hl0 hl1 hne).ne' ha0

/-- Non-transit root characterization on the two-sheet hyperboloid `c = 0` (`main.tex:413`). -/
theorem nonTransit_surface_nonzero_roots {l : Fin 9 → ℝ} {c2 α1 α2 : ℝ} {α3 : ℂ} {e : ℝ}
    (hnt : IsNonTransitAmp α3) (hl0 : 0 < l 0) (hl1 : 0 < l 1)
    (hne : (α1, α3.re) ≠ (0, 0))
    (hb : coeffBS1 l α1 α2 α3 < 0)
    (hc : coeffCS1 l c2 α1 α2 α3 e = 0) :
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 α1 α2 α3 e η = 0} =
      {Real.sqrt (-coeffBS1 l α1 α2 α3 / coeffAS1 l α1 α3),
        -Real.sqrt (-coeffBS1 l α1 α2 α3 / coeffAS1 l α1 α3)} := by
  have ha : 0 < coeffAS1 l α1 α3 := coeffAS1_pos_of_isNonTransit hnt hl0 hl1 hne
  have hba : 0 < -coeffBS1 l α1 α2 α3 / coeffAS1 l α1 α3 := div_pos (by linarith) ha
  simp only [bifurcationDeltaS1_apply, hc]
  exact biquad_nonzero_roots_of_c_eq_zero hba

/-- Non-transit four-root characterization on the right side `c > 0` (`main.tex:413–414`). -/
theorem nonTransit_right_nonzero_roots {l : Fin 9 → ℝ} {c2 α1 α2 : ℝ} {α3 : ℂ} {e : ℝ}
    (hnt : IsNonTransitAmp α3) (hl0 : 0 < l 0) (hl1 : 0 < l 1)
    (hne : (α1, α3.re) ≠ (0, 0))
    (hb : coeffBS1 l α1 α2 α3 < 0)
    (hc : 0 < coeffCS1 l c2 α1 α2 α3 e)
    (hdisc : 0 < (coeffBS1 l α1 α2 α3) ^ 2 -
      4 * coeffAS1 l α1 α3 * coeffCS1 l c2 α1 α2 α3 e) :
    let a := coeffAS1 l α1 α3
    let b := coeffBS1 l α1 α2 α3
    let c := coeffCS1 l c2 α1 α2 α3 e
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 α1 α2 α3 e η = 0} =
      {Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} := by
  have ha : 0 < coeffAS1 l α1 α3 := coeffAS1_pos_of_isNonTransit hnt hl0 hl1 hne
  simp only [bifurcationDeltaS1_apply]
  exact biquad_nonzero_roots_four_pos ha hb hc hdisc

/-! ### Section 4.1.2: Bifurcation analysis restricted to center manifolds (`\alpha_3 = 0`) -/

/-- Reduced quartic coefficient `\hat{a} = l_1 \alpha_1^2` on center manifolds (`\alpha_3 = 0`). -/
theorem coeffAS1_zero_alpha3 (l : Fin 9 → ℝ) (α1 : ℝ) :
    coeffAS1 l α1 0 = l 0 * α1 ^ 2 := by
  simp [coeffAS1_apply]

/-- Reduced quadratic coefficient `\hat{b} = l_3 \alpha_1^2 + l_4 \alpha_2^2`
on center manifolds. -/
theorem coeffBS1_zero_alpha3 (l : Fin 9 → ℝ) (α1 α2 : ℝ) :
    coeffBS1 l α1 α2 0 = l 2 * α1 ^ 2 + l 3 * α2 ^ 2 := by
  simp [coeffBS1_apply]

/-- Reduced constant coefficient
`\hat{c} = l_6 \alpha_1^2 + l_7 \alpha_2^2 + l_9 e^2 + (\nu_0^2 - \omega_0^2)`
on center manifolds. -/
theorem coeffCS1_zero_alpha3 (l : Fin 9 → ℝ) (c2 α1 α2 e : ℝ) :
    coeffCS1 l c2 α1 α2 0 e =
      l 5 * α1 ^ 2 + l 6 * α2 ^ 2 + l 8 * e ^ 2 +
        ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) := by
  simp [coeffCS1_apply]

/-- Center-manifold bifurcation equation `\Delta = \hat{a}\eta^4 + \hat{b}\eta^2 + \hat{c} = 0`
(`\label{bifurcation equation center}`, `main.tex:428–431`). -/
theorem bifurcationDeltaS1_zero_alpha3 (l : Fin 9 → ℝ) (c2 α1 α2 e η : ℝ) :
    bifurcationDeltaS1 l c2 α1 α2 0 e η =
      (l 0 * α1 ^ 2) * η ^ 4 + (l 2 * α1 ^ 2 + l 3 * α2 ^ 2) * η ^ 2 +
        (l 5 * α1 ^ 2 + l 6 * α2 ^ 2 + l 8 * e ^ 2 +
          ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2)) := by
  simp [bifurcationDeltaS1_apply]

/-- Equivalence defining the hyperbolic bifurcation curve `\hat{c} = 0` in the
`(\alpha_1, \alpha_2)` plane (`main.tex:432–434`). -/
theorem centerBifurcationCurveS1_iff (l : Fin 9 → ℝ) (c2 α1 α2 e : ℝ) :
    coeffCS1 l c2 α1 α2 0 e = 0 ↔
      l 5 * α1 ^ 2 + l 6 * α2 ^ 2 =
        (inPlaneFreq0 c2) ^ 2 - (outOfPlaneFreq0 c2) ^ 2 - l 8 * e ^ 2 := by
  rw [coeffCS1_zero_alpha3]
  constructor <;> intro h <;> linarith

/-- Squared critical planar Lyapunov amplitude
`\alpha_{1,\mathrm{cri}}^2 = (\omega_0^2 - \nu_0^2 - l_9 e^2) / l_6` (`main.tex:435`). -/
noncomputable def centerCritSqS1 (l : Fin 9 → ℝ) (c2 e : ℝ) : ℝ :=
  ((inPlaneFreq0 c2) ^ 2 - (outOfPlaneFreq0 c2) ^ 2 - l 8 * e ^ 2) / l 5

theorem centerCritSqS1_def (l : Fin 9 → ℝ) (c2 e : ℝ) :
    centerCritSqS1 l c2 e =
      ((inPlaneFreq0 c2) ^ 2 - (outOfPlaneFreq0 c2) ^ 2 - l 8 * e ^ 2) / l 5 := by rfl

/-- Critical planar Lyapunov amplitude
`\alpha_{1,\mathrm{cri}} = \sqrt{(\omega_0^2 - \nu_0^2 - l_9 e^2) / l_6}` (`main.tex:435, 449`). -/
noncomputable def centerCritAmpS1 (l : Fin 9 → ℝ) (c2 e : ℝ) : ℝ :=
  Real.sqrt (centerCritSqS1 l c2 e)

theorem centerCritAmpS1_def (l : Fin 9 → ℝ) (c2 e : ℝ) :
    centerCritAmpS1 l c2 e = Real.sqrt (centerCritSqS1 l c2 e) := by rfl

/-- For `1 < c_2`, `l_6 > 0`, and small eccentricity satisfying `l_9 e^2 < \omega_0^2 - \nu_0^2`,
the squared critical amplitude `\alpha_{1,\mathrm{cri}}^2` is strictly positive. -/
theorem centerCritSqS1_pos {l : Fin 9 → ℝ} {c2 e : ℝ} (hc2 : 1 < c2) (hl5 : 0 < l 5)
    (hecc : l 8 * e ^ 2 < (inPlaneFreq0 c2) ^ 2 - (outOfPlaneFreq0 c2) ^ 2) :
    0 < centerCritSqS1 l c2 e := by
  have hfreq : outOfPlaneFreq0 c2 < inPlaneFreq0 c2 := outOfPlaneFreq0_lt_inPlaneFreq0 hc2
  rw [centerCritSqS1_def]
  exact div_pos (by linarith) hl5

/-- Strict positivity of the critical amplitude `\alpha_{1,\mathrm{cri}}` when
`0 < \alpha_{1,\mathrm{cri}}^2`. -/
theorem centerCritAmpS1_pos {l : Fin 9 → ℝ} {c2 e : ℝ} (hsq : 0 < centerCritSqS1 l c2 e) :
    0 < centerCritAmpS1 l c2 e :=
  Real.sqrt_pos.mpr hsq

/-- Positive vertex `(+\alpha_{1,\mathrm{cri}}, 0)` lies on the center bifurcation curve
`\hat{c} = 0` (`main.tex:435`). -/
theorem centerBifurcationCurveS1_vertex_pos {l : Fin 9 → ℝ} {c2 e : ℝ} (hl5 : l 5 ≠ 0)
    (hsq : 0 ≤ centerCritSqS1 l c2 e) :
    coeffCS1 l c2 (centerCritAmpS1 l c2 e) 0 0 e = 0 := by
  rw [coeffCS1_zero_alpha3, centerCritAmpS1_def, Real.sq_sqrt hsq, centerCritSqS1_def,
    mul_div_cancel₀ _ hl5]
  ring

/-- Negative vertex `(-\alpha_{1,\mathrm{cri}}, 0)` lies on the center bifurcation curve
`\hat{c} = 0` (`main.tex:435`). -/
theorem centerBifurcationCurveS1_vertex_neg {l : Fin 9 → ℝ} {c2 e : ℝ} (hl5 : l 5 ≠ 0)
    (hsq : 0 ≤ centerCritSqS1 l c2 e) :
    coeffCS1 l c2 (-centerCritAmpS1 l c2 e) 0 0 e = 0 := by
  rw [coeffCS1_zero_alpha3, neg_sq, centerCritAmpS1_def, Real.sq_sqrt hsq, centerCritSqS1_def,
    mul_div_cancel₀ _ hl5]
  ring

/-- Characterization of the intersections of the center bifurcation curve `\hat{c} = 0` with the
`\alpha_1`-axis (`\alpha_2 = 0`) (`main.tex:435`). -/
theorem centerBifurcationCurveS1_axis_iff {l : Fin 9 → ℝ} {c2 α1 e : ℝ} (hl5 : l 5 ≠ 0)
    (hsq : 0 ≤ centerCritSqS1 l c2 e) :
    coeffCS1 l c2 α1 0 0 e = 0 ↔
      α1 = centerCritAmpS1 l c2 e ∨ α1 = -centerCritAmpS1 l c2 e := by
  have hiff : coeffCS1 l c2 α1 0 0 e = 0 ↔ α1 ^ 2 = centerCritSqS1 l c2 e := by
    rw [coeffCS1_zero_alpha3, centerCritSqS1_def]
    constructor
    · intro h
      apply mul_left_cancel₀ hl5
      calc l 5 * α1 ^ 2 = (inPlaneFreq0 c2) ^ 2 - (outOfPlaneFreq0 c2) ^ 2 - l 8 * e ^ 2 := by
            linarith
        _ = l 5 * (((inPlaneFreq0 c2) ^ 2 - (outOfPlaneFreq0 c2) ^ 2 - l 8 * e ^ 2) / l 5) :=
            (mul_div_cancel₀ _ hl5).symm
    · intro h
      have hmul : l 5 * α1 ^ 2 =
          (inPlaneFreq0 c2) ^ 2 - (outOfPlaneFreq0 c2) ^ 2 - l 8 * e ^ 2 := by
        rw [h, mul_div_cancel₀ _ hl5]
      linarith
  rw [hiff, sq_eq_iff_eq_sqrt_or_eq_neg_sqrt hsq, centerCritAmpS1_def]

/-- Beyond the critical planar amplitude `|\alpha_1| > \alpha_{1,\mathrm{cri}}` with `l_6 > 0`,
the planar constant coefficient `\hat{c}` is strictly positive (`main.tex:449`). -/
theorem coeffCS1_planar_pos_of_abs_gt {l : Fin 9 → ℝ} {c2 α1 e : ℝ} (hl5 : 0 < l 5)
    (hsq : 0 ≤ centerCritSqS1 l c2 e) (hgt : centerCritAmpS1 l c2 e < |α1|) :
    0 < coeffCS1 l c2 α1 0 0 e := by
  have hsq_lt : centerCritSqS1 l c2 e < α1 ^ 2 := by
    have h1 : (centerCritAmpS1 l c2 e) ^ 2 < |α1| ^ 2 := by
      rw [centerCritAmpS1_def] at hgt ⊢
      nlinarith [Real.sqrt_nonneg (centerCritSqS1 l c2 e)]
    rw [centerCritAmpS1_def, Real.sq_sqrt hsq, sq_abs] at h1
    exact h1
  rw [coeffCS1_zero_alpha3]
  have hmul : l 5 * centerCritSqS1 l c2 e < l 5 * α1 ^ 2 :=
    mul_lt_mul_of_pos_left hsq_lt hl5
  rw [centerCritSqS1_def, mul_div_cancel₀ _ hl5.ne'] at hmul
  linarith

/-- Positive halo bifurcation amplitude
`\eta_{\mathrm{halo}}(\alpha_1)` bifurcating from planar Lyapunov orbits
(`\alpha_2 = \alpha_3 = 0`) (`main.tex:451`). -/
noncomputable def haloBifurcationAmpS1 (l : Fin 9 → ℝ) (c2 α1 e : ℝ) : ℝ :=
  Real.sqrt ((-l 2 * α1 ^ 2 -
    Real.sqrt ((l 2 * α1 ^ 2) ^ 2 -
      4 * (l 0 * α1 ^ 2) *
        (l 5 * α1 ^ 2 + l 8 * e ^ 2 + ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2)))) /
    (2 * (l 0 * α1 ^ 2)))

theorem haloBifurcationAmpS1_def (l : Fin 9 → ℝ) (c2 α1 e : ℝ) :
    haloBifurcationAmpS1 l c2 α1 e =
      Real.sqrt ((-l 2 * α1 ^ 2 -
        Real.sqrt ((l 2 * α1 ^ 2) ^ 2 -
          4 * (l 0 * α1 ^ 2) *
            (l 5 * α1 ^ 2 + l 8 * e ^ 2 + ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2)))) /
        (2 * (l 0 * α1 ^ 2))) := by rfl

/-- Exact root characterization for planar Lyapunov orbits (`\alpha_2 = \alpha_3 = 0`) beyond the
critical amplitude `|\alpha_1| > \alpha_{1,\mathrm{cri}}`, exhibiting the northern/southern halo
pair `\pm\eta_{\mathrm{halo}}(\alpha_1)` (`main.tex:449–453`). -/
theorem planarCenter_nonzero_roots {l : Fin 9 → ℝ} {c2 α1 e : ℝ}
    (hl0 : 0 < l 0) (hl2 : l 2 < 0) (hl5 : 0 < l 5)
    (hsq : 0 < centerCritSqS1 l c2 e)
    (hgt : centerCritAmpS1 l c2 e < |α1|)
    (hdisc : 0 < (l 2 * α1 ^ 2) ^ 2 -
      4 * (l 0 * α1 ^ 2) * (coeffCS1 l c2 α1 0 0 e)) :
    let a := l 0 * α1 ^ 2
    let b := l 2 * α1 ^ 2
    let c := coeffCS1 l c2 α1 0 0 e
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 α1 0 0 e η = 0} =
      {Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        haloBifurcationAmpS1 l c2 α1 e,
        -haloBifurcationAmpS1 l c2 α1 e} := by
  have hα1 : α1 ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hgt
    exact not_lt_of_ge (Real.sqrt_nonneg _) hgt
  have ha : 0 < coeffAS1 l α1 0 := by
    rw [coeffAS1_zero_alpha3]
    exact mul_pos hl0 (sq_pos_of_ne_zero hα1)
  have hb_eq : coeffBS1 l α1 0 0 = l 2 * α1 ^ 2 := by
    rw [coeffBS1_zero_alpha3]
    ring
  have hb : coeffBS1 l α1 0 0 < 0 := by
    rw [hb_eq]
    exact mul_neg_of_neg_of_pos hl2 (sq_pos_of_ne_zero hα1)
  have hc : 0 < coeffCS1 l c2 α1 0 0 e :=
    coeffCS1_planar_pos_of_abs_gt hl5 hsq.le hgt
  have hdisc' : 0 < (coeffBS1 l α1 0 0) ^ 2 -
      4 * coeffAS1 l α1 0 * coeffCS1 l c2 α1 0 0 e := by
    rw [coeffAS1_zero_alpha3, hb_eq]
    exact hdisc
  have hfour := biquad_nonzero_roots_four_pos ha hb hc hdisc'
  have hc_eq : coeffCS1 l c2 α1 0 0 e =
      l 5 * α1 ^ 2 + l 8 * e ^ 2 + ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) := by
    rw [coeffCS1_zero_alpha3]
    ring
  have hhalo : Real.sqrt ((-coeffBS1 l α1 0 0 -
      Real.sqrt ((coeffBS1 l α1 0 0) ^ 2 -
        4 * coeffAS1 l α1 0 * coeffCS1 l c2 α1 0 0 e)) /
      (2 * coeffAS1 l α1 0)) = haloBifurcationAmpS1 l c2 α1 e := by
    rw [coeffAS1_zero_alpha3, hb_eq, hc_eq, haloBifurcationAmpS1_def]
    congr 1
    ring
  dsimp only
  simp only [bifurcationDeltaS1_apply]
  rw [hfour, hhalo, coeffAS1_zero_alpha3, hb_eq]

/-- **Formal pitchfork bifurcation theorem at `+\alpha_{1,\mathrm{cri}}`** (`main.tex:449–453`):
for `l_1 > 0`, `l_3 < 0`, `l_6 > 0`, and `0 < \alpha_{1,\mathrm{cri}}^2`, the positive critical
planar Lyapunov amplitude `\alpha_{1,\mathrm{cri}}` is a genuine bifurcation point
(`Bifurcation.IsBifurcationPoint`) of the `S_1` constraint map
`(\alpha_1, \eta) \mapsto \eta \Delta(\alpha_1, 0, 0, e, \eta)`. -/
theorem isBifurcationPoint_planarCenterS1_pos {l : Fin 9 → ℝ} {c2 e : ℝ}
    (hl0 : 0 < l 0) (hl2 : l 2 < 0) (hl5 : 0 < l 5)
    (hsq : 0 < centerCritSqS1 l c2 e) :
    Bifurcation.IsBifurcationPoint
      (fun p : ℝ × ℝ ↦ p.2 * bifurcationDeltaS1 l c2 p.1 0 0 e p.2)
      (centerCritAmpS1 l c2 e) := by
  set αc := centerCritAmpS1 l c2 e
  have hαc_pos : 0 < αc := centerCritAmpS1_pos hsq
  have hαc_sq : αc ^ 2 = centerCritSqS1 l c2 e := Real.sq_sqrt hsq.le
  set aFn : ℝ → ℝ := fun s ↦ l 0 * (αc + s ^ 2) ^ 2
  set bFn : ℝ → ℝ := fun s ↦ l 2 * (αc + s ^ 2) ^ 2
  set cFn : ℝ → ℝ := fun s ↦ coeffCS1 l c2 (αc + s ^ 2) 0 0 e
  set discFn : ℝ → ℝ := fun s ↦ (bFn s) ^ 2 - 4 * aFn s * cFn s
  set denFn : ℝ → ℝ := fun s ↦ -bFn s + Real.sqrt (discFn s)
  set numFn : ℝ → ℝ := fun s ↦ 2 * l 5 * (2 * αc + s ^ 2)
  let α1Curve : ℝ → ℝ := fun s ↦ αc + s ^ 2
  let ηCurve : ℝ → ℝ := fun s ↦ s * Real.sqrt (numFn s / denFn s)
  have hb0_eq : bFn 0 = l 2 * αc ^ 2 := by
    dsimp [bFn]
    ring
  have hb0 : 0 < -bFn 0 := by
    rw [hb0_eq]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hl2 (sq_pos_of_ne_zero hαc_pos.ne'))
  have hc0 : cFn 0 = 0 := by
    simpa [cFn, αc] using centerBifurcationCurveS1_vertex_pos hl5.ne' hsq.le
  have hdisc0 : 0 < discFn 0 := by
    simp only [discFn, hc0, mul_zero, sub_zero]
    exact sq_pos_of_ne_zero (by linarith)
  have hden0 : 0 < denFn 0 := by
    have hsqrt0 : 0 ≤ Real.sqrt (discFn 0) := Real.sqrt_nonneg _
    dsimp [denFn]
    linarith
  have hnum0 : 0 < numFn 0 := by
    dsimp [numFn]
    positivity
  have hcont_a : Continuous aFn := by
    dsimp [aFn]; fun_prop
  have hcont_b : Continuous bFn := by
    dsimp [bFn]; fun_prop
  have hcont_c : Continuous cFn := by
    dsimp [cFn]; simp only [coeffCS1_zero_alpha3]; fun_prop
  have hcont_disc : Continuous discFn := by
    dsimp [discFn]; fun_prop
  have hcont_den : Continuous denFn := by
    dsimp [denFn]; fun_prop
  have hcont_num : Continuous numFn := by
    dsimp [numFn]; fun_prop
  have hcont_η : ContinuousAt ηCurve 0 := by
    dsimp [ηCurve]
    exact continuousAt_id.mul
      ((hcont_num.continuousAt.div hcont_den.continuousAt hden0.ne').sqrt)
  have hev_disc : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < discFn s :=
    hcont_disc.continuousAt.eventually (lt_mem_nhds hdisc0)
  have hev_den : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < denFn s :=
    hcont_den.continuousAt.eventually (lt_mem_nhds hden0)
  have hev_num : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < numFn s :=
    hcont_num.continuousAt.eventually (lt_mem_nhds hnum0)
  refine Bifurcation.IsBifurcationPoint.of_real_curve (μ := α1Curve) (x := ηCurve)
    (by simp) (by dsimp [α1Curve]; fun_prop) hcont_η
    (by dsimp [α1Curve]; ring) (by dsimp [ηCurve]; ring) ?_
  filter_upwards [eventually_nhdsWithin_of_forall fun _ hs ↦ hs,
    nhdsWithin_le_nhds hev_disc, nhdsWithin_le_nhds hev_den,
    nhdsWithin_le_nhds hev_num] with s hs_ne hs_disc hs_den hs_num
  have hη_ne : ηCurve s ≠ 0 := by
    dsimp [ηCurve]
    exact mul_ne_zero hs_ne (sqrt_ne_zero_of_pos (div_pos hs_num hs_den))
  refine ⟨?_, hη_ne⟩
  rw [mul_eq_zero]
  right
  have hc_fac : cFn s = l 5 * s ^ 2 * (2 * αc + s ^ 2) := by
    have hl5_eq : l 5 * αc ^ 2 =
        (inPlaneFreq0 c2) ^ 2 - (outOfPlaneFreq0 c2) ^ 2 - l 8 * e ^ 2 := by
      rw [hαc_sq, centerCritSqS1_def, mul_div_cancel₀ _ hl5.ne']
    dsimp [cFn]
    rw [coeffCS1_zero_alpha3]
    linear_combination hl5_eq
  have hconj : (-bFn s - Real.sqrt (discFn s)) * denFn s = 4 * aFn s * cFn s := by
    dsimp [denFn]
    calc (-bFn s - Real.sqrt (discFn s)) * (-bFn s + Real.sqrt (discFn s))
        = (bFn s) ^ 2 - (Real.sqrt (discFn s)) ^ 2 := by ring
      _ = (bFn s) ^ 2 - discFn s := by rw [Real.sq_sqrt hs_disc.le]
      _ = 4 * aFn s * cFn s := by dsimp [discFn]; ring
  have ha_pos : 0 < aFn s := by
    dsimp [aFn]
    exact mul_pos hl0 (sq_pos_of_ne_zero (by positivity))
  have hη_sq : (ηCurve s) ^ 2 = (-bFn s - Real.sqrt (discFn s)) / (2 * aFn s) := by
    dsimp [ηCurve]
    rw [mul_pow, Real.sq_sqrt (div_pos hs_num hs_den).le]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ha_pos.ne')
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ha_pos.ne')]
    apply mul_right_cancel₀ hs_den.ne'
    calc 2 * aFn s * (s ^ 2 * (numFn s / denFn s)) * denFn s
        = 2 * aFn s * (s ^ 2 * numFn s) * (denFn s / denFn s) := by ring
      _ = 2 * aFn s * (s ^ 2 * numFn s) * 1 := by rw [div_self hs_den.ne']
      _ = 4 * aFn s * cFn s := by dsimp [numFn]; rw [hc_fac]; ring
      _ = (-bFn s - Real.sqrt (discFn s)) * denFn s := hconj.symm
  have hsol_ab := (biquad_eq_zero_iff_of_disc_nonneg ha_pos.ne' hs_disc.le).mpr (Or.inr hη_sq)
  simpa only [bifurcationDeltaS1_apply, coeffAS1_zero_alpha3, coeffBS1_zero_alpha3,
    α1Curve, aFn, bFn, cFn, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] using hsol_ab

/-- **Formal pitchfork bifurcation theorem at `-\alpha_{1,\mathrm{cri}}`** (`main.tex:449–453`):
by reflection symmetry `\alpha_1 \mapsto -\alpha_1`, the negative critical planar Lyapunov
amplitude `-\alpha_{1,\mathrm{cri}}` is likewise a bifurcation point of the `S_1` constraint map. -/
theorem isBifurcationPoint_planarCenterS1_neg {l : Fin 9 → ℝ} {c2 e : ℝ}
    (hl0 : 0 < l 0) (hl2 : l 2 < 0) (hl5 : 0 < l 5)
    (hsq : 0 < centerCritSqS1 l c2 e) :
    Bifurcation.IsBifurcationPoint
      (fun p : ℝ × ℝ ↦ p.2 * bifurcationDeltaS1 l c2 p.1 0 0 e p.2)
      (-centerCritAmpS1 l c2 e) := by
  have hpos := isBifurcationPoint_planarCenterS1_pos hl0 hl2 hl5 hsq
  rw [Bifurcation.isBifurcationPoint_iff_forall_prod_nhds] at hpos ⊢
  refine ⟨by simp, fun U hU V hV ↦ ?_⟩
  have hUneg : Neg.neg ⁻¹' U ∈ 𝓝 (centerCritAmpS1 l c2 e) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hU)
  rcases hpos.2 (Neg.neg ⁻¹' U) hUneg V hV with ⟨α1, hα1U, η, hηV, hsol, hηne⟩
  refine ⟨-α1, hα1U, η, hηV, ?_, hηne⟩
  simpa only [bifurcationDeltaS1_neg_alpha1] using hsol

/-! ### Section 4.1.3: Bifurcation analysis of hyperbolic orbits (`\alpha_1 = \alpha_2 = 0`) -/

/-- Reduced hyperbolic bifurcation equation
`\Delta = l_2 \alpha_3^2 \eta^4 + l_5 \alpha_3^2 \eta^2 + l_8 \alpha_3^2 + l_9 e^2 +`
`(\nu_0^2 - \omega_0^2) = 0`
(`\label{bifurcation equation hyperbolic}`, `main.tex:457–459`). -/
theorem bifurcationDeltaS1_hyperbolic (l : Fin 9 → ℝ) (c2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaS1 l c2 0 0 α3 e η =
      l 1 * (α3 ^ 2).re * η ^ 4 + l 4 * (α3 ^ 2).re * η ^ 2 +
        (l 7 * (α3 ^ 2).re + l 8 * e ^ 2 +
          ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2)) := by
  simp [bifurcationDeltaS1_apply]

/-- **Non-transit hyperbolic bifurcation roots** (`main.tex:460–463`):
for `\alpha_1 = \alpha_2 = 0`, `\alpha_3 \in \mathbb{R} \setminus \{0\}` (`\alpha_3^2 > 0`),
`l_2 > 0`, and `l_8 \alpha_3^2 + l_9 e^2 + (\nu_0^2 - \omega_0^2) < 0`, there is a unique pair of
non-zero real solutions `\eta = \pm\sqrt{(-l_5 \alpha_3^2 + \sqrt{\dots}) / (2 l_2 \alpha_3^2)}`. -/
theorem hyperbolicNonTransit_nonzero_roots (l : Fin 9 → ℝ) (c2 α3Real e : ℝ)
    (hl1 : 0 < l 1) (hα3 : α3Real ≠ 0)
    (hc : l 7 * α3Real ^ 2 + l 8 * e ^ 2 +
      ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) < 0) :
    let a := l 1 * α3Real ^ 2
    let b := l 4 * α3Real ^ 2
    let c := l 7 * α3Real ^ 2 + l 8 * e ^ 2 +
      ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2)
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 0 0 (α3Real : ℂ) e η = 0} =
      {Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} := by
  have ha : 0 < l 1 * α3Real ^ 2 := mul_pos hl1 (sq_pos_of_ne_zero hα3)
  simp only [bifurcationDeltaS1_hyperbolic, re_sq_ofReal]
  exact biquad_nonzero_roots_two_pos ha hc

/-- **Transit hyperbolic four-root regime** (`main.tex:463–464`):
for `\alpha_1 = \alpha_2 = 0` and `\alpha_3 = i \tilde{\alpha}_3`
(`\alpha_3^2 = -\tilde{\alpha}_3^2 < 0`), when `a > 0`, `b < 0`, `c > 0`, and `b^2 - 4 a c > 0`,
`\Delta = 0` admits four non-zero roots. -/
theorem hyperbolicTransit_four_nonzero_roots (l : Fin 9 → ℝ) (c2 α3Tilde e : ℝ)
    (ha : 0 < coeffAS1 l 0 (Complex.I * (α3Tilde : ℂ)))
    (hb : coeffBS1 l 0 0 (Complex.I * (α3Tilde : ℂ)) < 0)
    (hc : 0 < coeffCS1 l c2 0 0 (Complex.I * (α3Tilde : ℂ)) e)
    (hdisc : 0 < (coeffBS1 l 0 0 (Complex.I * (α3Tilde : ℂ))) ^ 2 -
      4 * coeffAS1 l 0 (Complex.I * (α3Tilde : ℂ)) *
        coeffCS1 l c2 0 0 (Complex.I * (α3Tilde : ℂ)) e) :
    let a := coeffAS1 l 0 (Complex.I * (α3Tilde : ℂ))
    let b := coeffBS1 l 0 0 (Complex.I * (α3Tilde : ℂ))
    let c := coeffCS1 l c2 0 0 (Complex.I * (α3Tilde : ℂ)) e
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 0 0 (Complex.I * (α3Tilde : ℂ)) e η = 0} =
      {Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} :=
  case1_1_right_nonzero_roots l c2 0 0 α3Tilde e ha hb hc hdisc

/-- **Transit hyperbolic two-root regime for `l_2 > 0`** (`main.tex:463–464`):
for `\alpha_1 = \alpha_2 = 0`, `\alpha_3 = i \tilde{\alpha}_3` (`\tilde{\alpha}_3 \neq 0`),
`l_2 > 0` (so `a = -l_2 \tilde{\alpha}_3^2 < 0`), and
`-l_8 \tilde{\alpha}_3^2 + l_9 e^2 + (\nu_0^2 - \omega_0^2) > 0`, `\Delta = 0` has the exact
non-zero root pair `\eta = \pm\sqrt{(-b - \sqrt{b^2 - 4ac}) / (2a)}`. -/
theorem hyperbolicTransit_two_nonzero_roots_of_l2_pos (l : Fin 9 → ℝ) (c2 α3Tilde e : ℝ)
    (hl1 : 0 < l 1) (hα3 : α3Tilde ≠ 0)
    (hc : 0 < coeffCS1 l c2 0 0 (Complex.I * (α3Tilde : ℂ)) e) :
    let a := coeffAS1 l 0 (Complex.I * (α3Tilde : ℂ))
    let b := coeffBS1 l 0 0 (Complex.I * (α3Tilde : ℂ))
    let c := coeffCS1 l c2 0 0 (Complex.I * (α3Tilde : ℂ)) e
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 0 0 (Complex.I * (α3Tilde : ℂ)) e η = 0} =
      {Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)),
        -Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))} := by
  have ha : coeffAS1 l 0 (Complex.I * (α3Tilde : ℂ)) < 0 := by
    rw [coeffAS1_transit]
    nlinarith [sq_pos_of_ne_zero hα3]
  exact case1_2_two_roots_of_a_neg rfl rfl rfl ha hc

/-! ### Section 4.1.4: Transit orbit branch separation -/

/-- Smaller positive coupling root
`\eta_{\mathrm{small}} = \sqrt{(-b - \sqrt{b^2 - 4ac}) / (2a)}` for `\alpha_2 = 0` and
`\alpha_3 = i \tilde{\alpha}_3`, giving transit orbits of halo orbits (`main.tex:479–489`). -/
noncomputable def transitSmallBranchS1 (l : Fin 9 → ℝ) (c2 α1 α3Tilde e : ℝ) : ℝ :=
  let a := coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ))
  let b := coeffBS1 l α1 0 (Complex.I * (α3Tilde : ℂ))
  let c := coeffCS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e
  Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))

theorem transitSmallBranchS1_def (l : Fin 9 → ℝ) (c2 α1 α3Tilde e : ℝ) :
    transitSmallBranchS1 l c2 α1 α3Tilde e =
      let a := coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ))
      let b := coeffBS1 l α1 0 (Complex.I * (α3Tilde : ℂ))
      let c := coeffCS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e
      Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := by rfl

/-- Larger positive coupling root
`\eta_{\mathrm{big}} = \sqrt{(-b + \sqrt{b^2 - 4ac}) / (2a)}` for `\alpha_2 = 0` and
`\alpha_3 = i \tilde{\alpha}_3`, giving rapidly escaping hyperbolic-dominated transit orbits
(`main.tex:479–489`). -/
noncomputable def transitBigBranchS1 (l : Fin 9 → ℝ) (c2 α1 α3Tilde e : ℝ) : ℝ :=
  let a := coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ))
  let b := coeffBS1 l α1 0 (Complex.I * (α3Tilde : ℂ))
  let c := coeffCS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e
  Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))

theorem transitBigBranchS1_def (l : Fin 9 → ℝ) (c2 α1 α3Tilde e : ℝ) :
    transitBigBranchS1 l c2 α1 α3Tilde e =
      let a := coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ))
      let b := coeffBS1 l α1 0 (Complex.I * (α3Tilde : ℂ))
      let c := coeffCS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e
      Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := by rfl

/-- **Strict separation `0 < \eta_{\mathrm{small}} < \eta_{\mathrm{big}}`** (`main.tex:479–489`):
in the four-root transit regime (`a > 0`, `b < 0`, `c > 0`, `b^2 - 4 a c > 0`), the two positive
bifurcation branches are strictly ordered `0 < \eta_{\mathrm{small}} < \eta_{\mathrm{big}}`. -/
theorem transitSmallBranchS1_lt_transitBigBranchS1 (l : Fin 9 → ℝ) (c2 α1 α3Tilde e : ℝ)
    (ha : 0 < coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)))
    (hb : coeffBS1 l α1 0 (Complex.I * (α3Tilde : ℂ)) < 0)
    (hc : 0 < coeffCS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e)
    (hdisc : 0 < (coeffBS1 l α1 0 (Complex.I * (α3Tilde : ℂ))) ^ 2 -
      4 * coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)) *
        coeffCS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e) :
    0 < transitSmallBranchS1 l c2 α1 α3Tilde e ∧
      transitSmallBranchS1 l c2 α1 α3Tilde e < transitBigBranchS1 l c2 α1 α3Tilde e := by
  set a := coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ))
  set b := coeffBS1 l α1 0 (Complex.I * (α3Tilde : ℂ))
  set c := coeffCS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e
  set s := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_lt : s < -b := by
    have hsq : s ^ 2 < (-b) ^ 2 := by
      rw [Real.sq_sqrt hdisc.le]
      nlinarith
    nlinarith
  have hrm : 0 < (-b - s) / (2 * a) := div_pos (by linarith) (by linarith)
  have hlt : (-b - s) / (2 * a) < (-b + s) / (2 * a) :=
    div_lt_div_of_pos_right (by linarith) (by linarith)
  rw [transitSmallBranchS1_def, transitBigBranchS1_def]
  exact ⟨Real.sqrt_pos.mpr hrm, Real.sqrt_lt_sqrt hrm.le hlt⟩

/-- Complete four-branch decomposition `\{\pm\eta_{\mathrm{big}}, \pm\eta_{\mathrm{small}}\}`
for transit orbits with `\alpha_2 = 0` and `\alpha_3 = i \tilde{\alpha}_3` (`main.tex:478–489`). -/
theorem transit_branches_nonzero_roots (l : Fin 9 → ℝ) (c2 α1 α3Tilde e : ℝ)
    (ha : 0 < coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)))
    (hb : coeffBS1 l α1 0 (Complex.I * (α3Tilde : ℂ)) < 0)
    (hc : 0 < coeffCS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e)
    (hdisc : 0 < (coeffBS1 l α1 0 (Complex.I * (α3Tilde : ℂ))) ^ 2 -
      4 * coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)) *
        coeffCS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e) :
    {η : ℝ | η ≠ 0 ∧ bifurcationDeltaS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e η = 0} =
      {transitBigBranchS1 l c2 α1 α3Tilde e, -transitBigBranchS1 l c2 α1 α3Tilde e,
        transitSmallBranchS1 l c2 α1 α3Tilde e, -transitSmallBranchS1 l c2 α1 α3Tilde e} := by
  rw [transitSmallBranchS1_def, transitBigBranchS1_def]
  exact case1_1_right_nonzero_roots l c2 α1 0 α3Tilde e ha hb hc hdisc

/-- **Strict ordering of hyperbolic vertical excursion amplitudes** (`main.tex:479–489`):
for `1 < c_2` and `\tilde{\alpha}_3 \neq 0` in the four-root transit regime, the hyperbolic
`z`-component amplitude `|\eta \kappa_3 \tilde{\alpha}_3|` is strictly smaller on the
halo-transit branch `\eta_{\mathrm{small}}` than on the rapidly escaping branch
`\eta_{\mathrm{big}}`. -/
theorem transit_hyperbolic_excursion_lt (l : Fin 9 → ℝ) (c2 α1 α3Tilde e : ℝ)
    (hc2 : 1 < c2) (hα3 : α3Tilde ≠ 0)
    (ha : 0 < coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)))
    (hb : coeffBS1 l α1 0 (Complex.I * (α3Tilde : ℂ)) < 0)
    (hc : 0 < coeffCS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e)
    (hdisc : 0 < (coeffBS1 l α1 0 (Complex.I * (α3Tilde : ℂ))) ^ 2 -
      4 * coeffAS1 l α1 (Complex.I * (α3Tilde : ℂ)) *
        coeffCS1 l c2 α1 0 (Complex.I * (α3Tilde : ℂ)) e) :
    |transitSmallBranchS1 l c2 α1 α3Tilde e * kappa3S1 c2 * α3Tilde| <
      |transitBigBranchS1 l c2 α1 α3Tilde e * kappa3S1 c2 * α3Tilde| := by
  obtain ⟨hsmall_pos, hlt⟩ :=
    transitSmallBranchS1_lt_transitBigBranchS1 l c2 α1 α3Tilde e ha hb hc hdisc
  have hbig_pos : 0 < transitBigBranchS1 l c2 α1 α3Tilde e := lt_trans hsmall_pos hlt
  have hκ3 : kappa3S1 c2 ≠ 0 := (kappa3S1_neg hc2).ne
  have hscale : 0 < |kappa3S1 c2 * α3Tilde| := abs_pos.mpr (mul_ne_zero hκ3 hα3)
  calc |transitSmallBranchS1 l c2 α1 α3Tilde e * kappa3S1 c2 * α3Tilde|
      = |transitSmallBranchS1 l c2 α1 α3Tilde e * (kappa3S1 c2 * α3Tilde)| := by ring_nf
    _ = transitSmallBranchS1 l c2 α1 α3Tilde e * |kappa3S1 c2 * α3Tilde| := by
        rw [abs_mul, abs_of_pos hsmall_pos]
    _ < transitBigBranchS1 l c2 α1 α3Tilde e * |kappa3S1 c2 * α3Tilde| :=
        mul_lt_mul_of_pos_right hlt hscale
    _ = |transitBigBranchS1 l c2 α1 α3Tilde e * (kappa3S1 c2 * α3Tilde)| := by
        symm
        rw [abs_mul, abs_of_pos hbig_pos]
    _ = |transitBigBranchS1 l c2 α1 α3Tilde e * kappa3S1 c2 * α3Tilde| := by ring_nf

end Papers.arxiv_2503_17838
