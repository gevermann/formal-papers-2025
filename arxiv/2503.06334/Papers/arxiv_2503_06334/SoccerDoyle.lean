module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Stephenson, "A discrete Schwarzian
   derivative via circle packing", arXiv:2503.06334, https://arxiv.org/abs/2503.06334. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06334.FlowerLayout
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Soccerball Flowers and Doyle Flowers

Formalization of Sections 5.3–5.4 of Kenneth Stephenson's "A discrete Schwarzian derivative via
circle packing" (`arXiv:2503.06334`): alternating 6-flowers (`E:uup`), univalent and branched
soccerball flowers (`E:PKss`, `E:Pss`), counterexample to the literal index remark in
Section 5.3, and geometric Euclidean Doyle 6-flowers (`E:doyleradii`, `E:doylesch`,
`E:doyle_eq`) with their normalized two-parameter realization. Verified under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_06334

open Complex Filter Matrix OnePoint Set SphericalPacking
open scoped MatrixGroups Topology

private lemma sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma finNext_fin6 (i : Fin 6) : finNext (by omega) i = ![1, 2, 3, 4, 5, 0] i := by
  fin_cases i <;> ext <;> simp [finNext_val]
private lemma finPrev_fin6 (i : Fin 6) : finPrev (by omega) i = ![5, 0, 1, 2, 3, 4] i := by
  fin_cases i <;> ext <;> simp [finPrev_val]
private lemma ofBall_congr {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc : c₁ = c₂) (hr : r₁ = r₂) :
    GeneralizedDisc.ofBall c₁ r₁ hr₁ = GeneralizedDisc.ofBall c₂ r₂ hr₂ := by
  subst hc; subst hr; rfl
private lemma sqrt_one_div_three_sq {u : ℝ} (hu : 0 < u) :
    Real.sqrt (1 / (3 * u ^ 2)) = 1 / (Real.sqrt 3 * u) := by
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num), Real.sqrt_sq hu.le]
private lemma normRad_of_self {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hF : F.IsNormalized) {i : Fin n} {t r : ℝ} (hr : 0 < r) (hp : F.petal i = normPetal t r hr) :
    F.normRad i = r :=
  ClosedFlower.normRad_of_normPetal hr
    (by rwa [ClosedFlower.normalize_eq_self_of_isNormalized F hF])
private lemma normTang_of_self {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hF : F.IsNormalized) {i : Fin n} {t r : ℝ} (hr : 0 < r) (hp : F.petal i = normPetal t r hr) :
    F.normTang i = t :=
  ClosedFlower.normTang_of_normPetal hr
    (by rwa [ClosedFlower.normalize_eq_self_of_isNormalized F hF])
private lemma sixFlower_uParam_formulas {F : ClosedFlower 6 (by omega)} (hU : F.IsUnbranched)
    {t₂ t₅ r₂ r₃ r₄ : ℝ} (ht2 : F.normTang 2 = t₂) (ht5 : F.normTang 5 = t₅)
    (hr2 : F.normRad 2 = r₂) (hr3 : F.normRad 3 = r₃) (hr4 : F.normRad 4 = r₄) :
    F.uParam 0 = t₅ / (2 * Real.sqrt 3) ∧ F.uParam 1 = 2 / (Real.sqrt 3 * t₂) ∧
    F.uParam 2 = (Real.sqrt (r₂ / r₃) + Real.sqrt r₂) / Real.sqrt 3 ∧
    F.uParam 3 = (Real.sqrt (r₃ / r₄) + Real.sqrt (r₃ / r₂)) / Real.sqrt 3 ∧
    F.uParam 4 = (Real.sqrt r₄ + Real.sqrt (r₄ / r₃)) / Real.sqrt 3 ∧
    F.uParam 5 = 1 / (Real.sqrt 3 * Real.sqrt r₄) := by
  have hr1 : F.normRad 1 = 1 := ClosedFlower.normRad_one
  have hr5 : F.normRad 5 = 1 := ClosedFlower.normRad_last hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ClosedFlower.uParam_zero_of_isUnbranched hU).trans (by rw [show F.normTang ⟨5, _⟩ = t₅
      from ht5])
  · exact (ClosedFlower.uParam_one_of_isUnbranched hU).1.trans (by rw [show F.normTang ⟨2, _⟩ = t₂
      from ht2])
  · exact (ClosedFlower.uParam_mid_of_isUnbranched hU (j := 2) (by omega) (by omega)).trans
      (by change (Real.sqrt (F.normRad 2 / F.normRad 3) + Real.sqrt (F.normRad 2 / F.normRad 1)) /
        _ = _; rw [hr1, hr2, hr3, div_one])
  · exact (ClosedFlower.uParam_mid_of_isUnbranched hU (j := 3) (by omega) (by omega)).trans
      (by change (Real.sqrt (F.normRad 3 / F.normRad 4) + Real.sqrt (F.normRad 3 / F.normRad 2)) /
        _ = _; rw [hr2, hr3, hr4])
  · exact (ClosedFlower.uParam_mid_of_isUnbranched hU (j := 4) (by omega) (by omega)).trans
      (by change (Real.sqrt (F.normRad 4 / F.normRad 5) + Real.sqrt (F.normRad 4 / F.normRad 3)) /
        _ = _; rw [hr3, hr4, hr5, div_one])
  · exact (ClosedFlower.uParam_last_of_isUnbranched hU).trans
      (by rw [show F.normRad ⟨4, _⟩ = r₄ from hr4])

/-! ### Part 1: Alternating 6-Flowers, Soccerball Flowers, and Erratum #3 -/

/-- Alternating 6-flower identity: if an un-branched 6-flower has alternating `u`-parameters
`(u, u', u, u')` on spokes `1, 2, 3, 4`, then `u * u' = 1`. -/
theorem alternating6_mul_eq_one {F : ClosedFlower 6 (by omega)} (hF : F.IsUnbranched)
    {u u' : ℝ} (h1 : F.uParam 1 = u) (h2 : F.uParam 2 = u')
    (h3 : F.uParam 3 = u) (h4 : F.uParam 4 = u') : u * u' = 1 := by
  have hsix := sixFlower_formulas ((ClosedFlower.isUnbranched_iff F).mp hF)
  have hAdm := (ClosedFlower.isAdmissible_iff_uParam_pos F).mp hF.isAdmissible
  have hu : 0 < u := h1 ▸ hAdm 1; have hu' : 0 < u' := h2 ▸ hAdm 2
  have hD : 0 < 3 * u * u' * u - u - u := by
    simpa [ClosedFlower.uParam_normalize_apply, h1, h2, h3] using hsix.2.1
  have hU4 : u' = flowerU [u, u', u] := by
    simpa [ClosedFlower.uParam_normalize_apply, h1, h2, h3, h4] using hsix.2.2.2.1
  rw [flowerU_three, eq_div_iff hD.ne'] at hU4
  rcases mul_eq_zero.mp (show u * u' * (3 * (u * u') - 3) = 0 by linear_combination hU4) with h | h
  · exact absurd h (mul_pos hu hu').ne'
  · linarith

/-- Explicit normalized alternating 6-flower with `u₁ = u₃ = u₅ = u` and
`u₀ = u₂ = u₄ = 1 / u` for any `u > 0`. -/
def alternatingSixFlower (u : ℝ) (hu : 0 < u) : ClosedFlower 6 (by omega) where
  center := normCenter
  petal := ![normC0, normC1,
    normPetal (2 / (Real.sqrt 3 * u)) (1 / (3 * u ^ 2)) (by positivity),
    normPetal (3 / (Real.sqrt 3 * u)) (1 / 4) (by norm_num),
    normPetal (4 / (Real.sqrt 3 * u)) (1 / (3 * u ^ 2)) (by positivity),
    normPetal (6 / (Real.sqrt 3 * u)) 1 zero_lt_one]
  tangCenter i := by
    fin_cases i
    · exact normCenter_areTangent_normC0
    · simpa [normC1_def] using normCenter_areTangent_normPetal 0 zero_lt_one
    all_goals exact normCenter_areTangent_normPetal _ (by positivity)
  tangAdj i := by
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [finNext_fin6]; fin_cases i
    · exact normC0_areTangent_normC1
    · dsimp; rw [normC1_def]
      exact (normPetal_areTangent_iff _ _ zero_lt_one (by positivity)).mpr
        (by field_simp [h3, hu.ne']; rw [sqrt_three_sq]; ring)
    · exact (normPetal_areTangent_iff _ _ (by positivity) (by norm_num)).mpr
        (by field_simp [h3, hu.ne']; rw [sqrt_three_sq]; ring)
    · exact (normPetal_areTangent_iff _ _ (by norm_num) (by positivity)).mpr
        (by field_simp [h3, hu.ne']; rw [sqrt_three_sq]; ring)
    · exact (normPetal_areTangent_iff _ _ (by positivity) zero_lt_one).mpr
        (by field_simp [h3, hu.ne']; rw [sqrt_three_sq]; ring)
    · exact ((normC0_areTangent_normPetal_iff _ zero_lt_one).mpr rfl).symm

theorem alternatingSixFlower_isUnbranchedNormalized (u : ℝ) (hu : 0 < u) :
    (alternatingSixFlower u hu).IsUnbranchedNormalized := by
  rw [ClosedFlower.isUnbranchedNormalized_iff]
  refine ⟨(ClosedFlower.isNormalized_iff _).mpr ⟨rfl, rfl, rfl⟩,
    ![0, 0, 2 / (Real.sqrt 3 * u), 3 / (Real.sqrt 3 * u),
      4 / (Real.sqrt 3 * u), 6 / (Real.sqrt 3 * u)],
    ![1, 1, 1 / (3 * u ^ 2), 1 / 4, 1 / (3 * u ^ 2), 1],
    fun i _ ↦ by
      fin_cases i <;> first
        | exact zero_lt_one | (change 0 < 1 / (3 * u ^ 2); positivity)
        | (change (0 : ℝ) < 1 / 4; norm_num),
    fun i hi ↦ by fin_cases i <;> simp [alternatingSixFlower, normC1_def] at hi ⊢,
    fun i j hi hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val,
          lt_self_iff_false, Nat.not_lt_zero, Nat.reduceLT] at hi hij ⊢ <;>
        first | positivity | exact div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

/-- Radius `r₃ = 1 / 4` persists for all `u > 0` in the normalized alternating 6-flower. -/
theorem alternatingSixFlower_normRad_three (u : ℝ) (hu : 0 < u) :
    (alternatingSixFlower u hu).normRad ⟨3, by omega⟩ = 1 / 4 :=
  normRad_of_self ((ClosedFlower.isNormalized_iff _).mpr ⟨rfl, rfl, rfl⟩) (by norm_num) rfl
theorem alternatingSixFlower_normRad_two (u : ℝ) (hu : 0 < u) :
    (alternatingSixFlower u hu).normRad ⟨2, by omega⟩ = 1 / (3 * u ^ 2) :=
  normRad_of_self ((ClosedFlower.isNormalized_iff _).mpr ⟨rfl, rfl, rfl⟩) (by positivity) rfl
theorem alternatingSixFlower_normRad_four (u : ℝ) (hu : 0 < u) :
    (alternatingSixFlower u hu).normRad ⟨4, by omega⟩ = 1 / (3 * u ^ 2) :=
  normRad_of_self ((ClosedFlower.isNormalized_iff _).mpr ⟨rfl, rfl, rfl⟩) (by positivity) rfl

/-- Exact alternating `u`-parameters `(1/u, u, 1/u, u, 1/u, u)` of `alternatingSixFlower u hu`. -/
theorem alternatingSixFlower_uParam (u : ℝ) (hu : 0 < u) :
    (alternatingSixFlower u hu).uParam 0 = 1 / u ∧ (alternatingSixFlower u hu).uParam 1 = u ∧
    (alternatingSixFlower u hu).uParam 2 = 1 / u ∧ (alternatingSixFlower u hu).uParam 3 = u ∧
    (alternatingSixFlower u hu).uParam 4 = 1 / u ∧ (alternatingSixFlower u hu).uParam 5 = u := by
  set F := alternatingSixFlower u hu
  have hN : F.IsNormalized := (ClosedFlower.isNormalized_iff _).mpr ⟨rfl, rfl, rfl⟩
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsr2 := sqrt_one_div_three_sq hu
  have hsr3 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := sixFlower_uParam_formulas
    (alternatingSixFlower_isUnbranchedNormalized u hu).isUnbranched
    (normTang_of_self hN (r := 1 / (3 * u ^ 2)) (by positivity) rfl)
    (normTang_of_self hN (r := 1) zero_lt_one rfl) (alternatingSixFlower_normRad_two u hu)
    (alternatingSixFlower_normRad_three u hu) (alternatingSixFlower_normRad_four u hu)
  refine ⟨by rw [u0]; field_simp [h3, hu.ne']; rw [sqrt_three_sq]; norm_num,
    by rw [u1]; field_simp [h3, hu.ne'],
    by rw [u2, Real.sqrt_div (show 0 ≤ 1 / (3 * u ^ 2) by positivity), hsr2, hsr3]
       field_simp [h3, hu.ne']; rw [sqrt_three_sq]; ring,
    by rw [u3, Real.sqrt_div (by norm_num), hsr2, hsr3]; field_simp [h3, hu.ne']; norm_num,
    by rw [u4, Real.sqrt_div (show 0 ≤ 1 / (3 * u ^ 2) by positivity) (1 / 4), hsr2, hsr3]
       field_simp [h3, hu.ne']; rw [sqrt_three_sq]; ring,
    by rw [u5, hsr2]; field_simp [h3, hu.ne']⟩

/-- Petals `c₂` and `c₄` of `alternatingSixFlower u hu` are externally tangent iff
`u = 1 / √3` (equivalently `s₁ = uniformSchwarzian 3`). -/
theorem alternatingSixFlower_petals_two_four_areTangent_iff (u : ℝ) (hu : 0 < u) :
    ((alternatingSixFlower u hu).petal 2).AreTangent ((alternatingSixFlower u hu).petal 4) ↔
      u = 1 / Real.sqrt 3 := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  change (normPetal _ _ _).AreTangent (normPetal _ _ _) ↔ _
  rw [normPetal_areTangent_iff, show (4 / (Real.sqrt 3 * u) - 2 / (Real.sqrt 3 * u)) ^ 2 =
      4 / (3 * u ^ 2) by field_simp [h3.ne', hu.ne']; rw [sqrt_three_sq]; ring]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [h3.ne']; rw [sqrt_three_sq]⟩
  have hsq : 3 * u ^ 2 = 1 := by field_simp [hu.ne'] at h; linarith
  rw [eq_div_iff h3.ne']; nlinarith [mul_pos h3 hu, show (Real.sqrt 3 * u) ^ 2 = 1 by
    rw [mul_pow, sqrt_three_sq]; linarith]

/-- At `u = 1 / √3` (`s₁ = s₃`), petals `c₂` and `c₄` are unit discs externally tangent to each
other and to `normCenter`, and `descartes_upperHalfPlane_ofBall_eq` holds with `r₃ = 1 / 4`. -/
theorem alternatingSixFlower_descartes_at_s3 :
    let u := 1 / Real.sqrt 3; let hu : 0 < u := by positivity
    let F := alternatingSixFlower u hu
    F.schwarzian 1 = uniformSchwarzian 3 ∧ F.normRad 2 = 1 ∧ F.normRad 4 = 1 ∧
      F.normRad 3 = 1 / 4 ∧
      (1 / F.normRad 2 + 1 / F.normRad 3 + 1 / F.normRad 4) ^ 2 =
        2 * ((1 / F.normRad 2) ^ 2 + (1 / F.normRad 3) ^ 2 + (1 / F.normRad 4) ^ 2) := by
  intro u hu F; have h3 : 0 < Real.sqrt 3 := by positivity
  have h13 : 1 / (3 * u ^ 2) = 1 := by dsimp [u]; field_simp [h3.ne']; rw [sqrt_three_sq]
  have hr2 : F.normRad 2 = 1 := (alternatingSixFlower_normRad_two u hu).trans h13
  have hr4 : F.normRad 4 = 1 := (alternatingSixFlower_normRad_four u hu).trans h13
  have hr3 : F.normRad 3 = 1 / 4 := alternatingSixFlower_normRad_three u hu
  have h24 : (F.petal 2).AreTangent (F.petal 4) :=
    (alternatingSixFlower_petals_two_four_areTangent_iff u hu).mpr rfl
  have h23 : (F.petal 2).AreTangent (F.petal 3) := by simpa [finNext_fin6] using F.tangAdj 2
  have h34 : (F.petal 3).AreTangent (F.petal 4) := by simpa [finNext_fin6] using F.tangAdj 3
  change (normPetal _ _ _).AreTangent (normPetal _ _ _) at h23 h24 h34
  rw [normPetal_def, normPetal_def] at h23 h24 h34
  have him (t r : ℝ) : (((t : ℂ) - (r : ℂ) * Complex.I)).im = -r := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_im,
      Complex.ofReal_re]; ring
  have hdesc := SphericalPacking.descartes_upperHalfPlane_ofBall_eq
    (by positivity) (by norm_num) (by positivity) (him _ _) (him _ _) (him _ _)
    ((GeneralizedDisc.areTangent_ofBall_iff _ _).mp h23)
    ((GeneralizedDisc.areTangent_ofBall_iff _ _).mp h24)
    ((GeneralizedDisc.areTangent_ofBall_iff _ _).mp h34)
  rw [h13] at hdesc
  refine ⟨?_, hr2, hr4, hr3, by rw [hr2, hr3, hr4]; exact hdesc⟩
  have hu1 := (alternatingSixFlower_uParam u hu).2.1
  rw [ClosedFlower.uParam_def] at hu1; rw [uniformSchwarzian_three]; linarith

/-- Petals `c₂` and `c₄` of `alternatingSixFlower u hu` overlap iff `u < 1 / √3`
(equivalently `1 - u > uniformSchwarzian 3`). -/
theorem alternatingSixFlower_petals_two_four_overlap_iff (u : ℝ) (hu : 0 < u) :
    ¬Disjoint ((alternatingSixFlower u hu).petal 2).openDisc
        ((alternatingSixFlower u hu).petal 4).openDisc ↔ u < 1 / Real.sqrt 3 := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  change ¬Disjoint (normPetal _ _ _).openDisc (normPetal _ _ _).openDisc ↔ _
  rw [normPetal_disjoint_iff, not_le, show (4 / (Real.sqrt 3 * u) - 2 / (Real.sqrt 3 * u)) ^ 2 =
      4 / (3 * u ^ 2) by field_simp [h3.ne', hu.ne']; rw [sqrt_three_sq]; ring,
    show 4 * (1 / (3 * u ^ 2)) * (1 / (3 * u ^ 2)) = 4 / (9 * u ^ 4) by ring,
    div_lt_div_iff₀ (by positivity) (by positivity), lt_div_iff₀ h3]
  have hsq : (Real.sqrt 3 * u) ^ 2 = 3 * u ^ 2 := by rw [mul_pow, sqrt_three_sq]
  refine ⟨fun h ↦ by have : 3 * u ^ 2 < 1 := by nlinarith [pow_pos hu 2]
                     nlinarith [mul_pos h3 hu, hsq],
    fun h ↦ by have : 3 * u ^ 2 < 1 := by nlinarith [mul_pos h3 hu, hsq]
               nlinarith [pow_pos hu 2]⟩

/-- Exact univalence criterion for `alternatingSixFlower u hu`: univalent iff
`1 / √3 ≤ u ≤ √3`. -/
theorem alternatingSixFlower_isUnivalent_iff (u : ℝ) (hu : 0 < u) :
    (alternatingSixFlower u hu).IsUnivalent ↔ 1 / Real.sqrt 3 ≤ u ∧ u ≤ Real.sqrt 3 := by
  rw [ClosedFlower.isUnivalent_iff]; have h3 : 0 < Real.sqrt 3 := by positivity
  have hlo : 1 / (3 * u ^ 2) ≤ 1 ↔ 1 / Real.sqrt 3 ≤ u := by
    rw [div_le_one (by positivity), div_le_iff₀ h3]
    exact ⟨fun h ↦ by nlinarith [sq_nonneg (Real.sqrt 3 * u - 1), sqrt_three_sq, mul_pos h3 hu],
      fun h ↦ by nlinarith [sq_nonneg (Real.sqrt 3 * u - 1), sqrt_three_sq, mul_pos h3 hu]⟩
  have hhi : (1 : ℝ) ≤ (3 / (Real.sqrt 3 * u)) ^ 2 ↔ u ≤ Real.sqrt 3 := by
    rw [show (3 / (Real.sqrt 3 * u)) ^ 2 = 3 / u ^ 2 by
        field_simp [h3.ne', hu.ne']; rw [sqrt_three_sq], le_div_iff₀ (by positivity)]
    exact ⟨fun h ↦ by nlinarith [sq_nonneg (u - Real.sqrt 3), sqrt_three_sq],
      fun h ↦ by nlinarith [sq_nonneg (u - Real.sqrt 3), sqrt_three_sq]⟩
  have h16 : (4 / (Real.sqrt 3 * u)) ^ 2 = 16 / (3 * u ^ 2) := by
    field_simp [h3.ne', hu.ne']; rw [sqrt_three_sq]; ring
  have hdisj (hl : 1 / Real.sqrt 3 ≤ u) (hh : u ≤ Real.sqrt 3) {i j : Fin 6} (hij : i.1 < j.1) :
      Disjoint ((alternatingSixFlower u hu).petal i).openDisc
        ((alternatingSixFlower u hu).petal j).openDisc := by
    have ht (k : Fin 6) := by
      have := ((alternatingSixFlower u hu).tangAdj k).disjoint; rwa [finNext_fin6] at this
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;> try omega
    · exact ht 0
    · exact (normC0_disjoint_normPetal_iff _ _).mpr (hlo.mpr hl)
    · exact (normC0_disjoint_normPetal_iff _ _).mpr (by norm_num)
    · exact (normC0_disjoint_normPetal_iff _ _).mpr (hlo.mpr hl)
    · exact (ht 5).symm
    · exact ht 1
    · change Disjoint normC1.openDisc (normPetal _ _ _).openDisc
      rw [normC1_def, normPetal_disjoint_iff, sub_zero]; linarith [hhi.mpr hh]
    · change Disjoint normC1.openDisc (normPetal _ _ _).openDisc
      rw [normC1_def, normPetal_disjoint_iff, sub_zero, h16]
      linarith [show 16 / (3 * u ^ 2) = 16 * (1 / (3 * u ^ 2)) by ring,
        show (0 : ℝ) < 1 / (3 * u ^ 2) by positivity]
    · change Disjoint normC1.openDisc (normPetal _ _ _).openDisc
      rw [normC1_def, normPetal_disjoint_iff, sub_zero]
      linarith [hhi.mpr hh, show (6 / (Real.sqrt 3 * u)) ^ 2 = 4 * (3 / (Real.sqrt 3 * u)) ^ 2 by
        ring]
    · exact ht 2
    · exact not_not.mp
        ((alternatingSixFlower_petals_two_four_overlap_iff u hu).not.mpr (not_lt.mpr hl))
    · change Disjoint (normPetal _ _ _).openDisc (normPetal _ _ _).openDisc
      rw [normPetal_disjoint_iff, show 6 / (Real.sqrt 3 * u) - 2 / (Real.sqrt 3 * u) =
        4 / (Real.sqrt 3 * u) by ring, h16]
      linarith [show 16 / (3 * u ^ 2) = 16 * (1 / (3 * u ^ 2)) by ring,
        show (0 : ℝ) < 1 / (3 * u ^ 2) by positivity]
    · exact ht 3
    · change Disjoint (normPetal _ _ _).openDisc (normPetal _ _ _).openDisc
      rw [normPetal_disjoint_iff, show 6 / (Real.sqrt 3 * u) - 3 / (Real.sqrt 3 * u) =
        3 / (Real.sqrt 3 * u) by ring]; linarith [hhi.mpr hh]
    · exact ht 4
  refine ⟨fun hU ↦ ⟨hlo.mp ((normC0_disjoint_normPetal_iff _ _).mp (hU 0 2 (by decide))), ?_⟩,
    fun ⟨hl, hh⟩ i j hij ↦ by
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      exacts [hdisj hl hh hlt, (hij (Fin.ext heq)).elim, (hdisj hl hh hgt).symm]⟩
  have h13 : Disjoint normC1.openDisc (normPetal _ _ _).openDisc := hU 1 3 (by decide)
  rw [normC1_def, normPetal_disjoint_iff, sub_zero] at h13; exact hhi.mp (by linarith)

/-- Counterexample to the literal 1-based index remark in the alternating 6-flower discussion:
under 0-based normalized flower indexing, at `u = 1 / √3` (`s₁ = s₃`), `normRad 4 = 1 ≠ 1 / 4`
(and at `u = √3` with `s₀ = s₃`, `normRad 4 = 1 / 9 ≠ 1 / 4`), while for `s₁ > s₃` (`u = 1 / 5`),
`normRad 3 = 1 / 4` persists and petals `c₃, c₅` remain disjoint while `c₂, c₄` overlap. -/
theorem alternatingSixFlower_literal_index_counterexample :
    let F1 := alternatingSixFlower (1 / Real.sqrt 3) (by positivity)
    let F2 := alternatingSixFlower (Real.sqrt 3) (by positivity)
    let F3 := alternatingSixFlower (1 / 5) (by norm_num)
    F1.schwarzian 1 = uniformSchwarzian 3 ∧ F1.normRad 4 = 1 ∧ F1.normRad 4 ≠ 1 / 4 ∧
      F2.schwarzian 0 = uniformSchwarzian 3 ∧ F2.normRad 4 = 1 / 9 ∧ F2.normRad 4 ≠ 1 / 4 ∧
      uniformSchwarzian 3 < F3.schwarzian 1 ∧ F3.normRad 3 = 1 / 4 ∧
      Disjoint (F3.petal 3).openDisc (F3.petal 5).openDisc ∧
      ¬Disjoint (F3.petal 2).openDisc (F3.petal 4).openDisc := by
  intro F1 F2 F3; have h3 : 0 < Real.sqrt 3 := by positivity
  have h1 := alternatingSixFlower_descartes_at_s3
  have hF2_r4 : F2.normRad 4 = 1 / 9 := by
    have h := alternatingSixFlower_normRad_four (Real.sqrt 3) (by positivity)
    change F2.normRad 4 = 1 / (3 * Real.sqrt 3 ^ 2) at h; rw [h, sqrt_three_sq]; norm_num
  have hlt15 : (1 / 5 : ℝ) < 1 / Real.sqrt 3 := by
    rw [div_lt_div_iff₀ (by norm_num) h3]; nlinarith [sqrt_three_sq]
  refine ⟨h1.1, h1.2.2.1, by rw [h1.2.2.1]; norm_num, ?_, hF2_r4, by rw [hF2_r4]; norm_num, ?_,
    alternatingSixFlower_normRad_three _ _, ?_,
    (alternatingSixFlower_petals_two_four_overlap_iff (1 / 5) (by norm_num)).mpr hlt15⟩
  · have hu0 := (alternatingSixFlower_uParam (Real.sqrt 3) (by positivity)).1
    rw [ClosedFlower.uParam_def] at hu0; rw [uniformSchwarzian_three]; linarith
  · have hu1 := (alternatingSixFlower_uParam (1 / 5) (by norm_num)).2.1
    rw [ClosedFlower.uParam_def] at hu1; rw [uniformSchwarzian_three]; linarith
  · change Disjoint (normPetal _ _ _).openDisc (normPetal _ _ _).openDisc
    rw [normPetal_disjoint_iff,
      show (6 / (Real.sqrt 3 * (1 / 5 : ℝ)) - 3 / (Real.sqrt 3 * (1 / 5 : ℝ))) ^ 2 = 75 by
        field_simp [h3.ne']; rw [sqrt_three_sq]; norm_num]; norm_num

/-- Univalent soccerball `u`-parameter `(2 / √3) cos (π / 5)`. -/
def soccerUnivalentU : ℝ := 2 / Real.sqrt 3 * Real.cos (Real.pi / 5)
/-- Univalent soccerball conjugate `u'`-parameter `√3 / (2 cos (π / 5))`. -/
def soccerUnivalentU' : ℝ := Real.sqrt 3 / (2 * Real.cos (Real.pi / 5))
/-- Univalent soccerball intrinsic schwarzian `1 - soccerUnivalentU`. -/
def soccerUnivalentS : ℝ := 1 - soccerUnivalentU
/-- Univalent soccerball conjugate intrinsic schwarzian `1 - soccerUnivalentU'`. -/
def soccerUnivalentS' : ℝ := 1 - soccerUnivalentU'
/-- Branched soccerball `u`-parameter `(2 / √3) cos (2 π / 5)`. -/
def soccerBranchedU : ℝ := 2 / Real.sqrt 3 * Real.cos (2 * Real.pi / 5)
/-- Branched soccerball conjugate `u'`-parameter `√3 / (2 cos (2 π / 5))`. -/
def soccerBranchedU' : ℝ := Real.sqrt 3 / (2 * Real.cos (2 * Real.pi / 5))
/-- Branched soccerball intrinsic schwarzian `1 - soccerBranchedU`. -/
def soccerBranchedS : ℝ := 1 - soccerBranchedU
/-- Branched soccerball conjugate intrinsic schwarzian `1 - soccerBranchedU'`. -/
def soccerBranchedS' : ℝ := 1 - soccerBranchedU'

theorem soccerUnivalentU_def :
    soccerUnivalentU = 2 / Real.sqrt 3 * Real.cos (Real.pi / 5) := by rfl
theorem soccerUnivalentU'_def :
    soccerUnivalentU' = Real.sqrt 3 / (2 * Real.cos (Real.pi / 5)) := by rfl
theorem soccerUnivalentS_def : soccerUnivalentS = 1 - soccerUnivalentU := by rfl
theorem soccerUnivalentS'_def : soccerUnivalentS' = 1 - soccerUnivalentU' := by rfl
theorem soccerBranchedU_def :
    soccerBranchedU = 2 / Real.sqrt 3 * Real.cos (2 * Real.pi / 5) := by rfl
theorem soccerBranchedU'_def :
    soccerBranchedU' = Real.sqrt 3 / (2 * Real.cos (2 * Real.pi / 5)) := by rfl
theorem soccerBranchedS_def : soccerBranchedS = 1 - soccerBranchedU := by rfl
theorem soccerBranchedS'_def : soccerBranchedS' = 1 - soccerBranchedU' := by rfl

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
private lemma sqrt_five_bounds : 1 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  exact ⟨by nlinarith [Real.sqrt_nonneg 5], by nlinarith [Real.sqrt_nonneg 5]⟩

theorem soccerUnivalentU_pos : 0 < soccerUnivalentU := by
  rw [soccerUnivalentU_def, Real.cos_pi_div_five]; positivity
theorem soccerUnivalentU_mul_eq_one : soccerUnivalentU * soccerUnivalentU' = 1 := by
  rw [soccerUnivalentU_def, soccerUnivalentU'_def]
  have hcos : Real.cos (Real.pi / 5) ≠ 0 := by rw [Real.cos_pi_div_five]; positivity
  field_simp [hcos, (by positivity : Real.sqrt 3 ≠ 0)]
theorem soccerUnivalentS_eq_uniformSchwarzian : soccerUnivalentS = uniformSchwarzian 5 := by
  rw [soccerUnivalentS_def, soccerUnivalentU_def, uniformSchwarzian_def,
    uniformSchwarzianAngle_def, Nat.cast_ofNat]; ring
theorem soccerUnivalent_isUnivalent :
    (alternatingSixFlower soccerUnivalentU soccerUnivalentU_pos).IsUnivalent := by
  rw [alternatingSixFlower_isUnivalent_iff, soccerUnivalentU_def, Real.cos_pi_div_five,
    show 2 / Real.sqrt 3 * ((1 + Real.sqrt 5) / 4) = (1 + Real.sqrt 5) / (2 * Real.sqrt 3) by ring]
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  exact ⟨by rw [div_le_div_iff₀ h3 (by positivity)]; nlinarith [sqrt_five_bounds.1],
    by rw [div_le_iff₀ (by positivity)]; nlinarith [sqrt_three_sq, h5sq, Real.sqrt_nonneg 5]⟩
theorem soccerBranchedU_pos : 0 < soccerBranchedU := by
  rw [soccerBranchedU_def, cos_two_pi_div_five]
  exact mul_pos (by positivity) (by linarith [sqrt_five_bounds.1])
theorem soccerBranchedU_mul_eq_one : soccerBranchedU * soccerBranchedU' = 1 := by
  rw [soccerBranchedU_def, soccerBranchedU'_def]
  field_simp [show Real.cos (2 * Real.pi / 5) ≠ 0 by
    rw [cos_two_pi_div_five]; linarith [sqrt_five_bounds.1], show Real.sqrt 3 ≠ 0 by positivity]
theorem soccerBranchedS_eq_uniformSchwarzianAngle :
    soccerBranchedS = uniformSchwarzianAngle (2 * Real.pi / 5) := by
  rw [soccerBranchedS_def, soccerBranchedU_def, uniformSchwarzianAngle_def]; ring
theorem soccerBranched_not_isUnivalent :
    ¬(alternatingSixFlower soccerBranchedU soccerBranchedU_pos).IsUnivalent := by
  rw [alternatingSixFlower_isUnivalent_iff, not_and_or]; left; rw [not_le, soccerBranchedU_def,
    cos_two_pi_div_five,
    show 2 / Real.sqrt 3 * ((Real.sqrt 5 - 1) / 4) = (Real.sqrt 5 - 1) / (2 * Real.sqrt 3) by ring,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sqrt_five_bounds.2, show (0 : ℝ) < Real.sqrt 3 by positivity]


/-! ### Part 2: Doyle Flowers -/

/-- Six Doyle petal radii `![a, b, b / a, 1 / a, 1 / b, a / b]` around the unit circle. -/
def doyleRadii (a b : ℝ) : Fin 6 → ℝ := ![a, b, b / a, 1 / a, 1 / b, a / b]
theorem doyleRadii_def (a b : ℝ) : doyleRadii a b = ![a, b, b / a, 1 / a, 1 / b, a / b] := by rfl
theorem doyleRadii_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin 6) : 0 < doyleRadii a b i := by
  fin_cases i <;> dsimp [doyleRadii] <;> positivity

/-- Central angle subtended by two mutually tangent petals of radii `x, y > 0` externally
tangent to the unit circle: `2 arctan √(x y / (1 + x + y))`. -/
def doyleAngle (x y : ℝ) : ℝ := 2 * Real.arctan (Real.sqrt (x * y / (1 + x + y)))
theorem doyleAngle_def (x y : ℝ) :
    doyleAngle x y = 2 * Real.arctan (Real.sqrt (x * y / (1 + x + y))) := by rfl
theorem doyleAngle_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < doyleAngle x y := by
  rw [doyleAngle_def]; exact mul_pos zero_lt_two (Real.arctan_pos.mpr (by positivity))
private lemma doyleAngle_comm (x y : ℝ) : doyleAngle x y = doyleAngle y x := by
  rw [doyleAngle_def, doyleAngle_def, mul_comm x y, add_right_comm 1 x y]

private lemma cos_sin_doyleAngle {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.cos (doyleAngle x y) = (1 + x + y - x * y) / ((1 + x) * (1 + y)) ∧
    Real.sin (doyleAngle x y) = 2 * Real.sqrt (x * y * (1 + x + y)) / ((1 + x) * (1 + y)) := by
  set t := Real.sqrt (x * y / (1 + x + y))
  have h1t : 1 + t ^ 2 = (1 + x) * (1 + y) / (1 + x + y) := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [show 1 + x + y ≠ 0 by positivity]; ring
  have hne : 1 + x + y ≠ 0 ∧ 1 + x ≠ 0 ∧ 1 + y ≠ 0 := ⟨by positivity, by positivity, by positivity⟩
  refine ⟨by rw [doyleAngle_def, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
      Real.sq_sqrt (by positivity), h1t]; field_simp [hne.1, hne.2.1, hne.2.2]; ring, ?_⟩
  rw [doyleAngle_def, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan,
    show 2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2)) =
      2 * t / (Real.sqrt (1 + t ^ 2) ^ 2) by ring, Real.sq_sqrt (by positivity), h1t,
    show t = Real.sqrt (x * y * (1 + x + y)) / (1 + x + y) by
      dsimp [t]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : 0 ≤ x * y)]
      field_simp [show Real.sqrt (1 + x + y) ≠ 0 by positivity]; rw [Real.sq_sqrt (by positivity)]]
  field_simp [hne.1, hne.2.1, hne.2.2]

private lemma arctan_triple_sum {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * y + y * z + z * x = 1) :
    Real.arctan x + Real.arctan y + Real.arctan z = Real.pi / 2 := by
  have hxy : x * y < 1 := by nlinarith
  rw [Real.arctan_add hxy, show (x + y) / (1 - x * y) = z⁻¹ by
    field_simp [show 1 - x * y ≠ 0 by linarith, hz.ne']; linarith, Real.arctan_inv_of_pos hz]; ring
private lemma sqrt_mul_eq_of_sq {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (h : x * y = z ^ 2) :
    Real.sqrt x * Real.sqrt y = z := by rw [← Real.sqrt_mul hx, h, Real.sqrt_sq hz]

/-- The six Doyle angles sum identically to `2 π` for all `a, b > 0`. -/
theorem doyleAngle_sum_eq_two_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    doyleAngle a b + doyleAngle b (b / a) + doyleAngle (b / a) (1 / a) +
      doyleAngle (1 / a) (1 / b) + doyleAngle (1 / b) (a / b) + doyleAngle (a / b) a =
      2 * Real.pi := by
  let s (x y : ℝ) := Real.sqrt (x * y / (1 + x + y))
  have h1ab : 1 + a + b ≠ 0 := by positivity
  have hD : a + b + a * b ≠ 0 := by positivity
  have hA : s a b * s (b / a) (1 / a) + s (b / a) (1 / a) * s (1 / b) (a / b) +
      s (1 / b) (a / b) * s a b = 1 := by
    dsimp only [s]
    rw [sqrt_mul_eq_of_sq (by positivity) (by positivity)
          (by field_simp [ha.ne', h1ab]; ring : _ = (b / (1 + a + b)) ^ 2),
        sqrt_mul_eq_of_sq (by positivity) (by positivity)
          (by field_simp [ha.ne', hb.ne', h1ab]; ring : _ = (1 / (1 + a + b)) ^ 2),
        sqrt_mul_eq_of_sq (by positivity) (by positivity)
          (by field_simp [hb.ne', h1ab]; ring : _ = (a / (1 + a + b)) ^ 2)]
    field_simp [h1ab]; ring
  have hB : s b (b / a) * s (1 / a) (1 / b) + s (1 / a) (1 / b) * s (a / b) a +
      s (a / b) a * s b (b / a) = 1 := by
    dsimp only [s]
    rw [sqrt_mul_eq_of_sq (by positivity) (by positivity)
          (by field_simp [ha.ne', hb.ne', hD]; ring : _ = (b / (a + b + a * b)) ^ 2),
        sqrt_mul_eq_of_sq (by positivity) (by positivity)
          (by field_simp [ha.ne', hb.ne', hD]; ring : _ = (a / (a + b + a * b)) ^ 2),
        sqrt_mul_eq_of_sq (by positivity) (by positivity)
          (by field_simp [ha.ne', hb.ne', hD]; ring : _ = (a * b / (a + b + a * b)) ^ 2)]
    field_simp [hD]; ring
  have hsumA := arctan_triple_sum (by dsimp [s]; positivity) (by dsimp [s]; positivity)
    (by dsimp [s]; positivity) hA
  have hsumB := arctan_triple_sum (by dsimp [s]; positivity) (by dsimp [s]; positivity)
    (by dsimp [s]; positivity) hB
  simp only [doyleAngle_def]; linarith

/-- Cumulative petal angles around the unit circle for the Doyle 6-flower. -/
def doyleCumAngle (a b : ℝ) : Fin 6 → ℝ :=
  let α₀ := doyleAngle a b; let α₁ := doyleAngle b (b / a)
  let α₂ := doyleAngle (b / a) (1 / a); let α₃ := doyleAngle (1 / a) (1 / b)
  let α₄ := doyleAngle (1 / b) (a / b)
  ![0, α₀, α₀ + α₁, α₀ + α₁ + α₂, α₀ + α₁ + α₂ + α₃, α₀ + α₁ + α₂ + α₃ + α₄]

private lemma doyle_center_dist {x y φ₁ φ₂ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hcos : Real.cos (φ₂ - φ₁) = Real.cos (doyleAngle x y)) :
    dist (((1 + x : ℝ) : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
      (((1 + y : ℝ) : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)) = x + y := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero,
    zero_mul, add_zero]
  have hmul : (1 + x) * (1 + y) * Real.cos (φ₂ - φ₁) = 1 + x + y - x * y := by
    rw [hcos, (cos_sin_doyleAngle hx hy).1]
    field_simp [show 1 + x ≠ 0 by positivity, show 1 + y ≠ 0 by positivity]
  nlinarith [Real.cos_sub φ₂ φ₁, Real.sin_sq_add_cos_sq φ₁, Real.sin_sq_add_cos_sq φ₂, hmul,
    show ((1 + x) * Real.cos φ₁ - (1 + y) * Real.cos φ₂) ^ 2 +
      ((1 + x) * Real.sin φ₁ - (1 + y) * Real.sin φ₂) ^ 2 =
      (1 + x) ^ 2 * (Real.sin φ₁ ^ 2 + Real.cos φ₁ ^ 2) +
      (1 + y) ^ 2 * (Real.sin φ₂ ^ 2 + Real.cos φ₂ ^ 2) -
      2 * (1 + x) * (1 + y) * (Real.cos φ₂ * Real.cos φ₁ + Real.sin φ₂ * Real.sin φ₁) by ring]

/-- Geometric Euclidean Doyle 6-flower around the unit disc `ofBall 0 1` with petal radii
`![a, b, b / a, 1 / a, 1 / b, a / b]`. -/
def doyleFlower (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ClosedFlower 6 (by omega) where
  center := GeneralizedDisc.ofBall 0 1 zero_lt_one
  petal i := GeneralizedDisc.ofBall
    (((1 + doyleRadii a b i : ℝ) : ℂ) * Complex.exp ((doyleCumAngle a b i : ℂ) * Complex.I))
    (doyleRadii a b i) (doyleRadii_pos ha hb i)
  tangCenter i := by
    rw [GeneralizedDisc.areTangent_ofBall_iff, dist_zero_left, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (by linarith [doyleRadii_pos ha hb i])]
  tangAdj i := by
    rw [finNext_fin6, GeneralizedDisc.areTangent_ofBall_iff]
    refine doyle_center_dist (doyleRadii_pos ha hb i) (doyleRadii_pos ha hb _) ?_
    fin_cases i <;> dsimp [doyleRadii, doyleCumAngle]
    · simp
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · rw [show (0 : ℝ) - _ = doyleAngle (a / b) a - 2 * Real.pi by
          linarith [doyleAngle_sum_eq_two_pi ha hb], Real.cos_sub_two_pi]

private lemma exists_psl_eq_gl_smul' (g : GL (Fin 2) ℂ) :
    ∃ m : PSL(2, ℂ), (∀ D : GeneralizedDisc, m • D = g • D) ∧
      (∀ p : OnePoint ℂ, m • p = g • p) := by
  obtain ⟨s, u, hsu⟩ := Matrix.GeneralLinearGroup.exists_toGL_mul_scalar_eq g
  have hsc (p : OnePoint ℂ) : Matrix.GeneralLinearGroup.scalar (Fin 2) u • p = p := by
    cases p <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.scalar]
  exact ⟨(s : PSL(2, ℂ)),
    fun D ↦ by rw [GeneralizedDisc.pslMk_smul, ← hsu, mul_smul, GeneralizedDisc.scalar_smul],
    fun p ↦ by rw [OnePoint.pslMk_smul, ← hsu, mul_smul, hsc]⟩

private lemma affineGL_smul_ofBall {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {r : ℝ} (hr : 0 < r) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![a, b], ![0, 1]]
    let hM : IsUnit M.det := by rw [isUnit_iff_ne_zero]; simpa [M, Matrix.det_fin_two] using ha
    Matrix.GeneralLinearGroup.mk'' M hM • GeneralizedDisc.ofBall c r hr =
      GeneralizedDisc.ofBall (a * c + b) (‖a‖ * r) (mul_pos (norm_pos_iff.mpr ha) hr) := by
  intro M hM; apply GeneralizedDisc.hermMatrix_injective; rw [GeneralizedDisc.hermMatrix_smul]
  have hcoe : ((Matrix.GeneralLinearGroup.mk'' M hM : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = M := rfl
  have hdet : M.det = a := by simp [M, Matrix.det_fin_two]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnaC : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have hns : Complex.normSq (a * c + b) = Complex.normSq a * Complex.normSq c +
      2 * (starRingEnd ℂ b * (a * c)).re + Complex.normSq b := by
    rw [Complex.normSq_add, Complex.normSq_mul, mul_comm (a * c) (starRingEnd ℂ b)]; ring
  have hcc : starRingEnd ℂ b * (a * c) + starRingEnd ℂ a * starRingEnd ℂ c * b =
      2 * ((starRingEnd ℂ b * (a * c)).re : ℂ) := by
    have h1 := Complex.add_conj (starRingEnd ℂ b * (a * c))
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  have hbb : starRingEnd ℂ b * b = (Complex.normSq b : ℂ) := by rw [mul_comm, Complex.mul_conj]
  have haa : starRingEnd ℂ a * a = (Complex.normSq a : ℂ) := by rw [mul_comm, Complex.mul_conj]
  have hns_a : (‖a‖ : ℂ) ^ 2 = (Complex.normSq a : ℂ) := by
    exact_mod_cast (Complex.normSq_eq_norm_sq a).symm
  rw [hcoe, hdet]; ext i j; fin_cases i <;> fin_cases j
  · simp [M, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
      mul_comm]
  · simp [M, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    field_simp [hnaC, hrC]
  · simp [M, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    field_simp [hnaC, hrC]
  · suffices -((‖a‖ : ℂ)⁻¹ * ((-(starRingEnd ℂ b * (r : ℂ)⁻¹) +
        starRingEnd ℂ a * (-starRingEnd ℂ c / (r : ℂ))) * b)) +
        (‖a‖ : ℂ)⁻¹ * ((-(starRingEnd ℂ b * (-c / (r : ℂ))) +
        starRingEnd ℂ a * (((Complex.normSq c : ℂ) - (r : ℂ) ^ 2) / (r : ℂ))) * a) =
        (((Complex.normSq (a * c + b) : ℂ) - ((‖a‖ : ℂ) * (r : ℂ)) ^ 2) / ((‖a‖ : ℂ) * (r : ℂ))) by
      simpa [M, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    field_simp [hnaC, hrC]; rw [mul_comm c a, hns]; push_cast
    linear_combination hbb + hcc + ((Complex.normSq c : ℂ) - (r : ℂ) ^ 2) * haa +
      (r : ℂ) ^ 2 * hns_a

private lemma doyle_flip_id {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ((1 + r : ℝ) : ℂ) - (((r : ℂ) * ((1 + q / r : ℝ) : ℂ)) *
        Complex.exp (((-(σ * doyleAngle (q / r) (1 / r)) : ℝ) : ℂ) * Complex.I)) =
      ((1 + q : ℝ) : ℂ) * Complex.exp (((σ * doyleAngle r q : ℝ) : ℂ) * Complex.I) := by
  have ⟨hc1, hs1⟩ := cos_sin_doyleAngle (div_pos hq hr) (one_div_pos.mpr hr)
  have ⟨hc2, hs2⟩ := cos_sin_doyleAngle hr hq
  have hsq : Real.sqrt (q / r * (1 / r) * (1 + q / r + 1 / r)) =
      Real.sqrt (r * q * (1 + r + q)) / r ^ 2 := by
    rw [show q / r * (1 / r) * (1 + q / r + 1 / r) = r * q * (1 + r + q) / (r ^ 2) ^ 2 by
        field_simp [hr.ne']; ring, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
      mul_zero, sub_zero, add_zero] <;>
    (rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
      simp only [one_mul, neg_one_mul, neg_neg, Real.cos_neg, Real.sin_neg, hc1, hs1, hc2, hs2,
        hsq] <;> field_simp [hr.ne', show 1 + r ≠ 0 by positivity, show 1 + q ≠ 0 by positivity,
        show r + q ≠ 0 by positivity] <;> ring)

/-- Periodicity of intrinsic schwarzians in a Doyle 6-flower: `s_{i + 3} = s_i` for `i = 0, 1, 2`,
proved via explicit Euclidean similarities `Λ : patch (i + 3) → (patch i).flip`. -/
theorem doyleFlower_schwarzian_periodic (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (i : Fin 3) :
    (doyleFlower a b ha hb).schwarzian ⟨i.1 + 3, by omega⟩ =
      (doyleFlower a b ha hb).schwarzian ⟨i.1, by omega⟩ := by
  set F := doyleFlower a b ha hb
  set j : Fin 6 := ⟨i.1, by omega⟩; set j3 : Fin 6 := ⟨i.1 + 3, by omega⟩
  set r := doyleRadii a b j
  set p := doyleRadii a b (finPrev (by omega) j); set q := doyleRadii a b (finNext (by omega) j)
  have hr : 0 < r := doyleRadii_pos ha hb j
  have hp : 0 < p := doyleRadii_pos ha hb _; have hq : 0 < q := doyleRadii_pos ha hb _
  set φ₀ := doyleCumAngle a b j; set φ₃ := doyleCumAngle a b j3
  set lam : ℂ := -((r : ℂ) * Complex.exp (((φ₀ - φ₃ : ℝ) : ℂ) * Complex.I))
  set w : ℂ := ((1 + r : ℝ) : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I)
  have hlam_ne : lam ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _))
  have hlam_norm : ‖lam‖ = r := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![lam, w], ![0, 1]]
  have hM : IsUnit M.det := by rw [isUnit_iff_ne_zero]; simpa [M, Matrix.det_fin_two] using hlam_ne
  obtain ⟨m, hmD, _⟩ := exists_psl_eq_gl_smul' (Matrix.GeneralLinearGroup.mk'' M hM)
  have hsmul (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : m • GeneralizedDisc.ofBall c ρ hρ =
      GeneralizedDisc.ofBall (lam * c + w) (r * ρ) (mul_pos hr hρ) := by
    rw [hmD, affineGL_smul_ofBall hlam_ne w c hρ]; exact ofBall_congr _ _ rfl (by rw [hlam_norm])
  have hrad : doyleRadii a b j3 = 1 / r ∧ doyleRadii a b (finPrev (by omega) j3) = q / r ∧
      doyleRadii a b (finNext (by omega) j3) = p / r := by
    fin_cases i <;>
      (dsimp [j, j3, r, p, q]; simp only [finPrev_fin6, finNext_fin6]; dsimp [doyleRadii];
        refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha.ne', hb.ne'])
  have hang : Complex.exp ((doyleCumAngle a b (finPrev (by omega) j) : ℂ) * Complex.I) =
        Complex.exp ((φ₀ : ℂ) * Complex.I) * Complex.exp (((-doyleAngle r p : ℝ) : ℂ) * Complex.I) ∧
      Complex.exp ((doyleCumAngle a b (finNext (by omega) j) : ℂ) * Complex.I) =
        Complex.exp ((φ₀ : ℂ) * Complex.I) * Complex.exp ((doyleAngle r q : ℂ) * Complex.I) ∧
      Complex.exp ((doyleCumAngle a b (finPrev (by omega) j3) : ℂ) * Complex.I) =
        Complex.exp ((φ₃ : ℂ) * Complex.I) *
          Complex.exp (((-doyleAngle (q / r) (1 / r) : ℝ) : ℂ) * Complex.I) ∧
      Complex.exp ((doyleCumAngle a b (finNext (by omega) j3) : ℂ) * Complex.I) =
        Complex.exp ((φ₃ : ℂ) * Complex.I) *
          Complex.exp ((doyleAngle (p / r) (1 / r) : ℂ) * Complex.I) := by
    have hsum := doyleAngle_sum_eq_two_pi ha hb
    have hdiv : b / a / b = 1 / a ∧ a / b / a = 1 / b ∧ 1 / a / (b / a) = 1 / b ∧
        1 / (b / a) = a / b ∧ b / (b / a) = a := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [ha.ne', hb.ne']
    have hexp {x y z : ℝ} (h : x = y + z ∨ x = y + z + 2 * Real.pi ∨ x = y + z - 2 * Real.pi) :
        Complex.exp ((x : ℂ) * Complex.I) =
          Complex.exp ((y : ℂ) * Complex.I) * Complex.exp ((z : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, show (y : ℂ) * Complex.I + (z : ℂ) * Complex.I =
          (((y + z : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rcases h with rfl | rfl | rfl
      · rfl
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add, h2pi, Complex.exp_two_pi_mul_I, mul_one]
      · rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h2pi, Complex.exp_two_pi_mul_I, div_one]
    fin_cases i <;>
      (dsimp [j, j3, r, p, q, φ₀, φ₃]; simp only [finPrev_fin6, finNext_fin6];
       dsimp [doyleRadii, doyleCumAngle]; simp only [hdiv.1, hdiv.2.1, hdiv.2.2.1, hdiv.2.2.2];
       refine ⟨?_, ?_, ?_, ?_⟩ <;>
       (try rw [doyleAngle_comm a (a / b)]) <;> (try rw [doyleAngle_comm (1 / b) (1 / a)]) <;>
       (try rw [doyleAngle_comm b a]) <;> (try rw [doyleAngle_comm (a / b) (1 / b)]) <;>
       (try rw [doyleAngle_comm (b / a) b]) <;>
       exact hexp (by
         first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
  have hexp_diff : Complex.exp (((φ₀ - φ₃ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((φ₃ : ℂ) * Complex.I) = Complex.exp ((φ₀ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpatch : m • F.patch j3 = (F.patch j).flip := by
    apply GeometricPatch.ext
    · rw [GeometricPatch.cv_smul, GeometricPatch.flip_def]; dsimp only
      rw [ClosedFlower.patch_cv, ClosedFlower.patch_cw]; dsimp only [F, doyleFlower]; rw [hsmul]
      refine ofBall_congr _ _ ?_ (by rw [hrad.1]; field_simp [hr.ne'])
      dsimp only [lam, w]; rw [hrad.1]
      calc _ = (-((r : ℂ) * ((1 + 1 / r : ℝ) : ℂ)) + ((1 + r : ℝ) : ℂ)) *
              Complex.exp ((φ₀ : ℂ) * Complex.I) := by rw [← hexp_diff]; ring
        _ = 0 := by rw [show -((r : ℂ) * ((1 + 1 / r : ℝ) : ℂ)) + ((1 + r : ℝ) : ℂ) = 0 by
              push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']; ring, zero_mul]
    · rw [GeometricPatch.cw_smul, GeometricPatch.flip_def]; dsimp only
      rw [ClosedFlower.patch_cw, ClosedFlower.patch_cv]; dsimp only [F, doyleFlower]; rw [hsmul]
      exact ofBall_congr _ _ (by simp [w, r, φ₀]) (by simp [r])
    · rw [GeometricPatch.ca_smul, GeometricPatch.flip_def]; dsimp only
      rw [ClosedFlower.patch_ca, ClosedFlower.patch_cb]; dsimp only [F, doyleFlower]; rw [hsmul]
      refine ofBall_congr _ _ ?_ (by rw [hrad.2.1]; field_simp [hr.ne']; rfl)
      rw [hrad.2.1, hang.2.2.1, hang.2.1]; dsimp only [lam, w]
      have hid := doyle_flip_id hr hq 1 (by norm_num); simp only [one_mul] at hid
      rw [show -((r : ℂ) * Complex.exp (((φ₀ - φ₃ : ℝ) : ℂ) * Complex.I)) *
          (((1 + q / r : ℝ) : ℂ) * (Complex.exp ((φ₃ : ℂ) * Complex.I) *
            Complex.exp (((-doyleAngle (q / r) (1 / r) : ℝ) : ℂ) * Complex.I))) +
          ((1 + r : ℝ) : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) =
          (((1 + r : ℝ) : ℂ) - ((r : ℂ) * ((1 + q / r : ℝ) : ℂ)) *
            Complex.exp (((-doyleAngle (q / r) (1 / r) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((φ₀ : ℂ) * Complex.I) by rw [← hexp_diff]; ring, hid]; ring
    · rw [GeometricPatch.cb_smul, GeometricPatch.flip_def]; dsimp only
      rw [ClosedFlower.patch_cb, ClosedFlower.patch_ca]; dsimp only [F, doyleFlower]; rw [hsmul]
      refine ofBall_congr _ _ ?_ (by rw [hrad.2.2]; field_simp [hr.ne']; rfl)
      rw [hrad.2.2, hang.2.2.2, hang.1]; dsimp only [lam, w]
      have hid := doyle_flip_id hr hp (-1) (by norm_num); simp only [neg_one_mul, neg_neg] at hid
      rw [show -((r : ℂ) * Complex.exp (((φ₀ - φ₃ : ℝ) : ℂ) * Complex.I)) *
          (((1 + p / r : ℝ) : ℂ) * (Complex.exp ((φ₃ : ℂ) * Complex.I) *
            Complex.exp ((doyleAngle (p / r) (1 / r) : ℂ) * Complex.I))) +
          ((1 + r : ℝ) : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) =
          (((1 + r : ℝ) : ℂ) - ((r : ℂ) * ((1 + p / r : ℝ) : ℂ)) *
            Complex.exp ((doyleAngle (p / r) (1 / r) : ℂ) * Complex.I)) *
            Complex.exp ((φ₀ : ℂ) * Complex.I) by rw [← hexp_diff]; ring, hid]; ring
  rw [ClosedFlower.schwarzian_def, ClosedFlower.schwarzian_def,
    ← GeometricPatch.intrinsicSchwarzian_smul m (F.patch j3), hpatch,
    GeometricPatch.intrinsicSchwarzian_flip]

private lemma cayleyGL_smul_unitBall :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![Complex.I, Complex.I], ![-1, 1]]
    let hM : IsUnit M.det := by rw [isUnit_iff_ne_zero]; simp [M, Matrix.det_fin_two]
    Matrix.GeneralLinearGroup.mk'' M hM • GeneralizedDisc.ofBall 0 1 zero_lt_one = normCenter := by
  intro M hM; apply GeneralizedDisc.hermMatrix_injective; rw [GeneralizedDisc.hermMatrix_smul]
  have hcoe : ((Matrix.GeneralLinearGroup.mk'' M hM : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = M := rfl
  have hdet : M.det = 2 * Complex.I := by simp [M, Matrix.det_fin_two]; ring
  rw [hcoe, hdet]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, normCenter_def,
      Complex.real_smul] <;> ring

private lemma realAffineGL_smul_norm {c : ℝ} (hc : 0 < c) (d y : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(c : ℂ), (d : ℂ)], ![0, 1]]
    let hM : IsUnit M.det := by
      rw [isUnit_iff_ne_zero]; simpa [M, Matrix.det_fin_two] using hc.ne'
    Matrix.GeneralLinearGroup.mk'' M hM • normCenter = normCenter ∧
      Matrix.GeneralLinearGroup.mk'' M hM • normLowerHalf y = normLowerHalf (c * y) := by
  intro M hM
  have hcoe : ((Matrix.GeneralLinearGroup.mk'' M hM : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = M := rfl
  have hdet : M.det = (c : ℂ) := by simp [M, Matrix.det_fin_two]
  have hn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  constructor <;> (apply GeneralizedDisc.hermMatrix_injective; rw [GeneralizedDisc.hermMatrix_smul,
    hcoe, hdet, hn]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, normCenter_def,
      normLowerHalf_def, Complex.real_smul, hcC, mul_left_comm]; field_simp [hcC]; ring)

private lemma cayleyGL_smul_exp {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![Complex.I, Complex.I], ![-1, 1]]
    let hM : IsUnit M.det := by rw [isUnit_iff_ne_zero]; simp [M, Matrix.det_fin_two]
    Matrix.GeneralLinearGroup.mk'' M hM • (Complex.exp ((θ : ℂ) * Complex.I) : OnePoint ℂ) =
      (((-Real.cos (θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) : OnePoint ℂ) := by
  intro M hM
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  have hden : (-1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1 ≠ 0 := by
    intro h0'; have hre := congr_arg Complex.re h0'
    simp only [neg_mul, one_mul, Complex.add_re, Complex.neg_re, Complex.exp_ofReal_mul_I_re,
      Complex.one_re, Complex.zero_re] at hre
    nlinarith [sq_pos_of_pos hsin, Real.sin_sq_add_cos_sq (θ / 2), hcos]
  have hcoe : ((Matrix.GeneralLinearGroup.mk'' M hM : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = M := rfl
  rw [OnePoint.smul_some_eq_ite]
  simp only [hcoe, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hden, ↓reduceIte]
  congr 1; rw [div_eq_iff hden]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, hcos, hsin2] <;> field_simp [hsin.ne']
  · rw [show Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]]; ring
  · ring

/-- Every Euclidean Doyle 6-flower `doyleFlower a b ha hb` is un-branched (and hence admissible). -/
theorem doyleFlower_isUnbranched (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (doyleFlower a b ha hb).IsUnbranched := by
  set F := doyleFlower a b ha hb
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![Complex.I, Complex.I], ![-1, 1]]
  have hM : IsUnit M.det := by rw [isUnit_iff_ne_zero]; simp [M, Matrix.det_fin_two]
  obtain ⟨m₀, hm₀D, hm₀p⟩ := exists_psl_eq_gl_smul' (Matrix.GeneralLinearGroup.mk'' M hM)
  have hC : (m₀ • F).center = normCenter := by
    rw [ClosedFlower.smul_center, hm₀D]; exact cayleyGL_smul_unitBall
  have htp_m₀ (i : Fin 6) : GeneralizedDisc.tangencyPoint (hC ▸ (m₀ • F).tangCenter i :
        normCenter.AreTangent ((m₀ • F).petal i)) = Matrix.GeneralLinearGroup.mk'' M hM •
        (Complex.exp ((doyleCumAngle a b i : ℂ) * Complex.I) : OnePoint ℂ) := by
    have htp_F : GeneralizedDisc.tangencyPoint (F.tangCenter i) =
        (Complex.exp ((doyleCumAngle a b i : ℂ) * Complex.I) : OnePoint ℂ) := by
      refine (GeneralizedDisc.tangencyPoint_ofBall_ofBall zero_lt_one
        (doyleRadii_pos ha hb i) _).trans ?_
      congr 1; have h1r : (1 : ℂ) + (doyleRadii a b i : ℂ) ≠ 0 := by
        exact_mod_cast (by linarith [doyleRadii_pos ha hb i] : (1 : ℝ) + doyleRadii a b i ≠ 0)
      push_cast; field_simp [h1r]; ring
    have h2 : GeneralizedDisc.tangencyPoint (hC ▸ (m₀ • F).tangCenter i) =
        GeneralizedDisc.tangencyPoint ((m₀ • F).tangCenter i) :=
      GeneralizedDisc.tangencyPoint_eq_of_mem _
        (by rw [← hC]; exact GeneralizedDisc.tangencyPoint_mem_left _)
        (GeneralizedDisc.tangencyPoint_mem_right _)
    rw [h2, GeneralizedDisc.tangencyPoint_psl_smul, htp_F, hm₀p]
  have ha0 := doyleAngle_pos ha hb; have ha1 := doyleAngle_pos hb (div_pos hb ha)
  have ha2 := doyleAngle_pos (div_pos hb ha) (one_div_pos.mpr ha)
  have ha3 := doyleAngle_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb)
  have ha4 := doyleAngle_pos (one_div_pos.mpr hb) (div_pos ha hb)
  have ha5 := doyleAngle_pos (div_pos ha hb) ha
  have hcum_pos (i : Fin 6) (hi : 0 < i.1) :
      0 < doyleCumAngle a b i ∧ doyleCumAngle a b i < 2 * Real.pi := by
    have := doyleAngle_sum_eq_two_pi ha hb
    fin_cases i <;> dsimp [doyleCumAngle] at hi ⊢ <;> constructor <;> linarith
  have hcum_mono {i j : Fin 6} (hij : i.1 < j.1) : doyleCumAngle a b i < doyleCumAngle a b j := by
    fin_cases i <;> fin_cases j <;> dsimp [doyleCumAngle] at hij ⊢ <;> linarith
  obtain ⟨d₀, ⟨_, hd₀_eq⟩, _⟩ := normLowerHalf_eq_of_areTangent_normCenter
    (hC ▸ (m₀ • F).tangCenter 0) (by
      rw [htp_m₀ 0, show doyleCumAngle a b 0 = 0 from rfl, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, OnePoint.smul_some_eq_ite]; simp [M])
  have hGk (i : Fin 6) (hi : i.1 ≠ 0) : ∃ r : ℝ, ∃ hr : 0 < r, (m₀ • F).petal i =
      normPetal (-Real.cos (doyleCumAngle a b i / 2) /
        Real.sin (doyleCumAngle a b i / 2)) r hr := by
    have ⟨hlo, hhi⟩ := hcum_pos i (Nat.pos_of_ne_zero hi)
    have htp := (htp_m₀ i).trans (cayleyGL_smul_exp hlo hhi)
    obtain ⟨t, r, hr, hp⟩ := normPetal_eq_of_areTangent_normCenter
      (hC ▸ (m₀ • F).tangCenter i) (by rw [htp]; simp)
    have ht_eq : t = -Real.cos (doyleCumAngle a b i / 2) / Real.sin (doyleCumAngle a b i / 2) := by
      have h3 := (tangencyPoint_normCenter_normPetal t hr).symm.trans (by
        have : GeneralizedDisc.tangencyPoint (normCenter_areTangent_normPetal t hr) =
            GeneralizedDisc.tangencyPoint (hC ▸ (m₀ • F).tangCenter i) :=
          GeneralizedDisc.tangencyPoint_eq_of_mem _ (GeneralizedDisc.tangencyPoint_mem_left _)
            (by rw [← hp]; exact GeneralizedDisc.tangencyPoint_mem_right _)
        rw [this, htp])
      exact Complex.ofReal_injective (OnePoint.coe_injective h3)
    exact ⟨r, hr, ht_eq ▸ hp⟩
  obtain ⟨r₁, hr₁, hp₁⟩ := hGk 1 (by decide)
  set t₁ := -Real.cos (doyleCumAngle a b 1 / 2) / Real.sin (doyleCumAngle a b 1 / 2)
  have hd₀_r₁ : d₀ = -2 * r₁ := by
    have h01 := (m₀ • F).tangAdj 0
    rw [finNext_fin6, show (![1, 2, 3, 4, 5, 0] : Fin 6 → Fin 6) 0 = 1 from rfl, hd₀_eq, hp₁] at h01
    exact (normLowerHalf_areTangent_normPetal_iff d₀ t₁ hr₁).mp h01
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![((1 / r₁ : ℝ) : ℂ), ((-t₁ / r₁ : ℝ) : ℂ)], ![0, 1]]
  have hA : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]; simpa [A, Matrix.det_fin_two] using (one_div_pos.mpr hr₁).ne'
  obtain ⟨m₁, hm₁D, _⟩ := exists_psl_eq_gl_smul' (Matrix.GeneralLinearGroup.mk'' A hA)
  have h1r₁ : (0 : ℝ) < 1 / r₁ := one_div_pos.mpr hr₁
  have hsmul_petal (t r : ℝ) (hr : 0 < r) :
      m₁ • normPetal t r hr = normPetal ((t - t₁) / r₁) (r / r₁) (div_pos hr hr₁) := by
    rw [hm₁D, normPetal_def, normPetal_def,
      affineGL_smul_ofBall (Complex.ofReal_ne_zero.mpr h1r₁.ne') ((-t₁ / r₁ : ℝ) : ℂ) _ hr]
    refine ofBall_congr _ _ (by push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr₁.ne']; ring)
      (by rw [Complex.norm_real, Real.norm_of_nonneg h1r₁.le]; ring)
  set H := (m₁ * m₀) • F
  have hH_unb : H.IsUnbranchedNormalized := by
    rw [ClosedFlower.isUnbranchedNormalized_iff]; choose rFun hrFun hpFun using hGk
    refine ⟨(ClosedFlower.isNormalized_iff _).mpr ⟨?_, ?_, ?_⟩,
      fun i ↦ (-Real.cos (doyleCumAngle a b i / 2) / Real.sin (doyleCumAngle a b i / 2) - t₁) / r₁,
      fun i ↦ if hi : i.1 ≠ 0 then rFun i hi / r₁ else 1,
      fun i hi ↦ by dsimp only; split_ifs; exact div_pos (hrFun i hi) hr₁,
      fun i hi ↦ by
        dsimp only; split_ifs; rw [ClosedFlower.smul_petal, mul_smul,
          show m₀ • F.petal i = (m₀ • F).petal i from rfl, hpFun i hi, hsmul_petal],
      fun i j hi hij ↦ ?_⟩
    · rw [ClosedFlower.smul_center, mul_smul, ← ClosedFlower.smul_center, hC, hm₁D]
      exact (realAffineGL_smul_norm h1r₁ (-t₁ / r₁) 0).1
    · rw [ClosedFlower.smul_petal, mul_smul,
        show m₀ • F.petal ⟨0, by omega⟩ = (m₀ • F).petal 0 from rfl, hd₀_eq, hd₀_r₁, hm₁D,
        (realAffineGL_smul_norm h1r₁ (-t₁ / r₁) (-2 * r₁)).2, normC0_eq_normLowerHalf]
      congr 1; field_simp [hr₁.ne']
    · rw [ClosedFlower.smul_petal, mul_smul,
        show m₀ • F.petal ⟨1, by omega⟩ = (m₀ • F).petal 1 from rfl, hp₁, hsmul_petal,
        normC1_def, normPetal_eq_iff]; exact ⟨by simp, by field_simp [hr₁.ne']⟩
    · apply div_lt_div_of_pos_right _ hr₁; apply sub_lt_sub_right
      have ⟨hi0, hi2⟩ := hcum_pos i hi; have ⟨hj0, hj2⟩ := hcum_pos j (by omega)
      rw [div_lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))]
      have hdiff : 0 < Real.sin ((doyleCumAngle a b j - doyleCumAngle a b i) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hcum_mono hij]) (by linarith)
      have hsub := Real.sin_sub (doyleCumAngle a b j / 2) (doyleCumAngle a b i / 2)
      rw [show doyleCumAngle a b j / 2 - doyleCumAngle a b i / 2 =
        (doyleCumAngle a b j - doyleCumAngle a b i) / 2 by ring] at hsub; linarith
  have := hH_unb.isUnbranched; rwa [ClosedFlower.isUnbranched_smul] at this

/-- Doyle `u`-parameter equation: if `u₁, u₂, u₃ > 0` satisfy `u₁ = flowerU [u₁, u₂, u₃]` with
`flowerC [u₁, u₂, u₃] ≠ 0`, then `0 < 3 u₁ u₂ - 1` and `u₃ = (u₁ + u₂) / (3 u₁ u₂ - 1)`. -/
theorem doyle_u_eq {u₁ u₂ u₃ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu₃ : 0 < u₃)
    (hC : flowerC [u₁, u₂, u₃] ≠ 0) (heq : u₁ = flowerU [u₁, u₂, u₃]) :
    0 < 3 * u₁ * u₂ - 1 ∧ u₃ = (u₁ + u₂) / (3 * u₁ * u₂ - 1) := by
  have hD : 3 * u₁ * u₂ * u₃ - u₁ - u₃ ≠ 0 := by
    rw [flowerC_three] at hC; exact right_ne_zero_of_mul hC
  rw [flowerU_three, eq_div_iff hD] at heq
  have hsym : 3 * u₁ * u₂ * u₃ = u₁ + u₂ + u₃ := by
    rcases mul_eq_zero.mp (show u₁ * (3 * u₁ * u₂ * u₃ - u₁ - u₃ - u₂) = 0 by
      linear_combination heq) with h0 | h0 <;> linarith
  have hpos : 0 < 3 * u₁ * u₂ - 1 := by nlinarith
  exact ⟨hpos, by rw [eq_div_iff hpos.ne']; linarith⟩

/-- Every Euclidean Doyle 6-flower satisfies the Doyle `u`-parameter relation. -/
theorem doyleFlower_uParam_eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let F := doyleFlower a b ha hb
    0 < 3 * F.uParam 1 * F.uParam 2 - 1 ∧
      F.uParam 0 = (F.uParam 1 + F.uParam 2) / (3 * F.uParam 1 * F.uParam 2 - 1) := by
  intro F; have hU := doyleFlower_isUnbranched a b ha hb
  have hsix := sixFlower_formulas ((ClosedFlower.isUnbranched_iff F).mp hU)
  have hAdm := (ClosedFlower.isAdmissible_iff_uParam_pos F).mp hU.isAdmissible
  have hp0 : F.uParam 3 = F.uParam 0 := by
    rw [ClosedFlower.uParam_def, ClosedFlower.uParam_def]
    exact congr_arg (1 - ·) (doyleFlower_schwarzian_periodic a b ha hb 0)
  have hp1 : F.uParam 4 = F.uParam 1 := by
    rw [ClosedFlower.uParam_def, ClosedFlower.uParam_def]
    exact congr_arg (1 - ·) (doyleFlower_schwarzian_periodic a b ha hb 1)
  have hC : flowerC [F.uParam 1, F.uParam 2, F.uParam 0] ≠ 0 := by
    rw [flowerC_three, ← hp0]
    exact mul_ne_zero (by positivity)
      (sub_pos.mpr (by simpa [ClosedFlower.uParam_normalize_apply] using hsix.2.1)).ne'
  exact doyle_u_eq (hAdm 1) (hAdm 2) (hAdm 0) hC
    (by simpa [ClosedFlower.uParam_normalize_apply, hp0, hp1] using hsix.2.2.2.1)

/-- Positivity of all prefix continuants for Doyle parameters `(u₁, u₂, (u₁ + u₂) / (3 u₁ u₂ - 1))`.
-/
theorem doyle_flowerCTailPos {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hD : 0 < 3 * u₁ * u₂ - 1) :
    flowerCTailPos [u₁, u₂, (u₁ + u₂) / (3 * u₁ * u₂ - 1)] := by
  set u₃ := (u₁ + u₂) / (3 * u₁ * u₂ - 1)
  rw [flowerCTailPos_def]; intro k hk; simp only [List.length_cons, List.length_nil] at hk
  interval_cases k
  · simp
  · rw [show ([u₁, u₂, u₃] : List ℝ).take 1 = [u₁] by rfl, flowerC_one]; positivity
  · rw [show ([u₁, u₂, u₃] : List ℝ).take 2 = [u₁, u₂] by rfl, flowerC_two]; exact hD
  · rw [show ([u₁, u₂, u₃] : List ℝ).take 3 = [u₁, u₂, u₃] by rfl, flowerC_three,
      show 3 * u₁ * u₂ * u₃ - u₁ - u₃ = u₂ by dsimp [u₃]; field_simp [hD.ne']; ring]; positivity

private lemma doyle_t_diffs {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hD : 0 < 3 * u₁ * u₂ - 1) :
    let D := 3 * u₁ * u₂ - 1; let u₃ := (u₁ + u₂) / D
    let t₂ := 2 / (Real.sqrt 3 * u₁); let t₃ := 2 * Real.sqrt 3 * u₂ / D
    let t₄ := t₃ + 2 / (Real.sqrt 3 * u₂ * D); let t₅ := 2 * Real.sqrt 3 * u₃
    t₃ - t₂ = 2 / (Real.sqrt 3 * u₁ * D) ∧ t₅ - t₄ = 2 / (Real.sqrt 3 * u₂) := by
  intro D u₃ t₂ t₃ t₄ t₅; have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hDne : D ≠ 0 := hD.ne'
  refine ⟨?_, ?_⟩ <;> dsimp only [t₂, t₃, t₄, t₅, u₃] <;>
    field_simp [h3, hu₁.ne', hu₂.ne', hDne] <;> dsimp only [D] <;> rw [sqrt_three_sq] <;> ring

private lemma doyleSixFlower_tangAdj {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hD : 0 < 3 * u₁ * u₂ - 1) (i : Fin 6) :
    let D := 3 * u₁ * u₂ - 1; let u₃ := (u₁ + u₂) / D
    let t₂ := 2 / (Real.sqrt 3 * u₁); let t₃ := 2 * Real.sqrt 3 * u₂ / D
    let t₄ := t₃ + 2 / (Real.sqrt 3 * u₂ * D); let t₅ := 2 * Real.sqrt 3 * u₃
    let ps : Fin 6 → GeneralizedDisc := ![normC0, normC1,
      normPetal t₂ (1 / (3 * u₁ ^ 2)) (by positivity), normPetal t₃ (1 / D ^ 2) (by positivity),
      normPetal t₄ (1 / (3 * u₂ ^ 2)) (by positivity), normPetal t₅ 1 zero_lt_one]
    (ps i).AreTangent (ps (finNext (by omega) i)) := by
  intro D u₃ t₂ t₃ t₄ t₅ ps; have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have ⟨h23, h45⟩ := doyle_t_diffs hu₁ hu₂ hD
  rw [finNext_fin6]; fin_cases i
  · exact normC0_areTangent_normC1
  · dsimp [ps]; rw [normC1_def]
    exact (normPetal_areTangent_iff _ _ zero_lt_one (by positivity)).mpr
      (by dsimp [t₂]; field_simp [h3, hu₁.ne']; rw [sqrt_three_sq]; ring)
  · exact (normPetal_areTangent_iff _ _ (by positivity) (by positivity)).mpr
      (by rw [h23]; field_simp [h3, hu₁.ne', hD.ne']; rw [sqrt_three_sq]; ring)
  · exact (normPetal_areTangent_iff _ _ (by positivity) (by positivity)).mpr
      (by dsimp [ps, t₄]; rw [add_sub_cancel_left]; field_simp [h3, hu₂.ne', hD.ne']
          rw [sqrt_three_sq]; ring)
  · exact (normPetal_areTangent_iff _ _ (by positivity) zero_lt_one).mpr
      (by rw [h45]; field_simp [h3, hu₂.ne']; rw [sqrt_three_sq]; ring)
  · exact ((normC0_areTangent_normPetal_iff _ zero_lt_one).mpr rfl).symm

/-- Explicit normalized un-branched 6-flower realizing any admissible Doyle pair `(u₁, u₂)` with
`0 < 3 u₁ u₂ - 1`, with periodic `u`-parameters `(u₃, u₁, u₂, u₃, u₁, u₂)`. -/
def doyleSixFlowerOfParams (u₁ u₂ : ℝ) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hD : 0 < 3 * u₁ * u₂ - 1) : ClosedFlower 6 (by omega) :=
  let D := 3 * u₁ * u₂ - 1; let u₃ := (u₁ + u₂) / D
  let t₂ := 2 / (Real.sqrt 3 * u₁); let t₃ := 2 * Real.sqrt 3 * u₂ / D
  let t₄ := t₃ + 2 / (Real.sqrt 3 * u₂ * D); let t₅ := 2 * Real.sqrt 3 * u₃
  { center := normCenter
    petal := ![normC0, normC1, normPetal t₂ (1 / (3 * u₁ ^ 2)) (by positivity),
      normPetal t₃ (1 / D ^ 2) (by positivity), normPetal t₄ (1 / (3 * u₂ ^ 2)) (by positivity),
      normPetal t₅ 1 zero_lt_one]
    tangCenter i := by
      fin_cases i
      · exact normCenter_areTangent_normC0
      · simpa [normC1_def] using normCenter_areTangent_normPetal 0 zero_lt_one
      all_goals exact normCenter_areTangent_normPetal _ (by positivity)
    tangAdj := doyleSixFlower_tangAdj hu₁ hu₂ hD }

theorem doyleSixFlowerOfParams_isUnbranchedNormalized {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hD : 0 < 3 * u₁ * u₂ - 1) :
    (doyleSixFlowerOfParams u₁ u₂ hu₁ hu₂ hD).IsUnbranchedNormalized := by
  rw [ClosedFlower.isUnbranchedNormalized_iff]
  set D := 3 * u₁ * u₂ - 1; set u₃ := (u₁ + u₂) / D
  set t₂ := 2 / (Real.sqrt 3 * u₁); set t₃ := 2 * Real.sqrt 3 * u₂ / D
  set t₄ := t₃ + 2 / (Real.sqrt 3 * u₂ * D); set t₅ := 2 * Real.sqrt 3 * u₃
  have ⟨h23, h45⟩ := doyle_t_diffs hu₁ hu₂ hD
  have hlt : (0 : ℝ) < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₅ := ⟨by positivity,
    by linarith [show (0 : ℝ) < 2 / (Real.sqrt 3 * u₁ * D) by positivity],
    by dsimp [t₄]; linarith [show (0 : ℝ) < 2 / (Real.sqrt 3 * u₂ * D) by positivity],
    by linarith [show (0 : ℝ) < 2 / (Real.sqrt 3 * u₂) by positivity]⟩
  refine ⟨(ClosedFlower.isNormalized_iff _).mpr ⟨rfl, rfl, rfl⟩, ![0, 0, t₂, t₃, t₄, t₅],
    ![1, 1, 1 / (3 * u₁ ^ 2), 1 / D ^ 2, 1 / (3 * u₂ ^ 2), 1],
    fun i _ ↦ by
      fin_cases i <;> first
        | exact zero_lt_one | (change 0 < 1 / (3 * u₁ ^ 2); positivity)
        | (change 0 < 1 / D ^ 2; positivity) | (change 0 < 1 / (3 * u₂ ^ 2); positivity),
    fun i hi ↦ by
      fin_cases i <;> simp [doyleSixFlowerOfParams, normC1_def, t₂, t₃, t₄, t₅, D, u₃] at hi ⊢,
    fun i j hi hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val,
          lt_self_iff_false, Nat.not_lt_zero, Nat.reduceLT] at hi hij ⊢ <;> linarith⟩

/-- `doyleSixFlowerOfParams` has periodic `u`-parameters `(u₃, u₁, u₂, u₃, u₁, u₂)`. -/
theorem doyleSixFlowerOfParams_uParam {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hD : 0 < 3 * u₁ * u₂ - 1) :
    let F := doyleSixFlowerOfParams u₁ u₂ hu₁ hu₂ hD
    let u₃ := (u₁ + u₂) / (3 * u₁ * u₂ - 1)
    F.uParam 0 = u₃ ∧ F.uParam 1 = u₁ ∧ F.uParam 2 = u₂ ∧
      F.uParam 3 = u₃ ∧ F.uParam 4 = u₁ ∧ F.uParam 5 = u₂ := by
  intro F u₃; set D := 3 * u₁ * u₂ - 1
  have hN : F.IsNormalized := (ClosedFlower.isNormalized_iff _).mpr ⟨rfl, rfl, rfl⟩
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsr2 := sqrt_one_div_three_sq hu₁; have hsr4 := sqrt_one_div_three_sq hu₂
  have hsr3 : Real.sqrt (1 / D ^ 2) = 1 / D := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hD.le]
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := sixFlower_uParam_formulas
    (doyleSixFlowerOfParams_isUnbranchedNormalized hu₁ hu₂ hD).isUnbranched
    (normTang_of_self hN (r := 1 / (3 * u₁ ^ 2)) (by positivity) rfl)
    (normTang_of_self hN (r := 1) zero_lt_one rfl) (normRad_of_self hN (by positivity) rfl)
    (normRad_of_self hN (by positivity) rfl) (normRad_of_self hN (by positivity) rfl)
  refine ⟨by rw [p0]; dsimp [u₃]; field_simp [h3], by rw [p1]; field_simp [h3, hu₁.ne'],
    by rw [p2, Real.sqrt_div (show 0 ≤ 1 / (3 * u₁ ^ 2) by positivity) (1 / D ^ 2), hsr2, hsr3]
       dsimp [D]; field_simp [h3, hu₁.ne', hD.ne']; rw [sqrt_three_sq]; ring,
    by rw [p3, Real.sqrt_div (show 0 ≤ 1 / D ^ 2 by positivity) (1 / (3 * u₂ ^ 2)),
         Real.sqrt_div (show 0 ≤ 1 / D ^ 2 by positivity) (1 / (3 * u₁ ^ 2)), hsr2, hsr3, hsr4]
       dsimp [u₃, D]; field_simp [h3, hu₁.ne', hu₂.ne', hD.ne']; ring,
    by rw [p4, Real.sqrt_div (show 0 ≤ 1 / (3 * u₂ ^ 2) by positivity) (1 / D ^ 2), hsr3, hsr4]
       dsimp [D]; field_simp [h3, hu₂.ne', hD.ne']; rw [sqrt_three_sq]; ring,
    by rw [p5, hsr4]; field_simp [h3, hu₂.ne']⟩

end Papers.arxiv_2503_06334
