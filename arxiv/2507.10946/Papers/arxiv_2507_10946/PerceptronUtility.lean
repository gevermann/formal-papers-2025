module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.PerceptronAzuma
public import Papers.arxiv_2507_10946.VolumeRescaling
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Rescaling Guarantee and Utility Analysis of Private Perceptron (Section 3.3, Part 2)

This module formalizes the rescaling-boosting claims and end-to-end epoch utility analysis of
Algorithms 1 and 2 (`alg:private-perceptron`, `alg:private-perceptron-epoch`) from Section 3.3
of Alina Ene, Huy Le Nguyen, Ta Duy Nguyen, and Adrian Vladu,
*Solving Linear Programs with Differential Privacy* (`arXiv:2507.10946`):

* **Claim `claim:boosting`** (`main.tex:749-804`): `good_rescaling_of_norm_ge` (deterministic
  two-sided bound `‖ĉ‖⁻¹ |⟪ĉ, x⟫| ≤ 2 / (3 √d)` for `T ≥ 125000 d²`) and
  `rescaling_trial_boosting` (single-trial probability `≥ 10⁻³`).
* **Lemma `lem:rescaling-gaurantee`** (`main.tex:598-602, 806-811`): `rescaling_trials_amplified`
  and `rescaling_guarantee` (succeeding with probability at least `1 - 4 p`).
* **Proposition `prop:utility-guarantee`** (`main.tex:559-564, 606-618`):
  `not_all_epochs_good_volume` and `privatePerceptron_utility_guarantee` (halting within
  `τ > 51 d log(2 / ρ₀)` epochs with probability at least `1 - 5 β`).
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

public section

namespace Papers.arxiv_2507_10946

/-! ### Claim `claim:boosting` -/

/-- `rescalingDirection A xs g` equals `halfspaceCombination` on the indexed rows of `A`. -/
theorem rescalingDirection_eq_halfspaceCombination {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d)) :
    rescalingDirection A xs g =
      halfspaceCombination (fun i : Fin A.length ↦ normalizeVec A[i])
        (fun i : Fin A.length ↦ rowWeight A xs A[i]) g := by
  classical
  have hL : ∀ L : HomogeneousLP d,
      ((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
        fun a ↦ rowWeight A xs a • normalizeVec a).sum =
      ∑ i : Fin L.length, if 0 ≤ ⟪normalizeVec L[i], g⟫ then
        rowWeight A xs L[i] • normalizeVec L[i] else 0 := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      change ((List.filter (fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)) (a :: tl)).map
          fun a ↦ rowWeight A xs a • normalizeVec a).sum =
        ∑ i : Fin (tl.length + 1), if 0 ≤ ⟪normalizeVec (a :: tl)[i], g⟫ then
          rowWeight A xs (a :: tl)[i] • normalizeVec (a :: tl)[i] else 0
      rw [Fin.sum_univ_succ]
      simp only [List.filter_cons, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ]
      by_cases h : 0 ≤ ⟪normalizeVec a, g⟫
      · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
        exact congrArg (rowWeight A xs a • normalizeVec a + ·) ih
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih
  exact hL A

/-- Measurability of `g ↦ rescalingDirection A xs g`. -/
theorem measurable_rescalingDirection_g {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) :
    Measurable (rescalingDirection A xs) := by
  classical
  have hL : ∀ L : HomogeneousLP d,
      Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦
        ((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
          fun a ↦ rowWeight A xs a • normalizeVec a).sum) := by
    intro L; induction L with
    | nil => simp
    | cons a tl ih =>
      have hst : (fun g : EuclideanSpace ℝ (Fin d) ↦
          (((a :: tl).filter fun b ↦ decide (0 ≤ ⟪normalizeVec b, g⟫)).map
            fun b ↦ rowWeight A xs b • normalizeVec b).sum) =
          fun g ↦ (if 0 ≤ ⟪normalizeVec a, g⟫ then rowWeight A xs a • normalizeVec a else 0) +
            ((tl.filter fun b ↦ decide (0 ≤ ⟪normalizeVec b, g⟫)).map
              fun b ↦ rowWeight A xs b • normalizeVec b).sum := by
        ext g; simp only [List.filter_cons]
        by_cases h : 0 ≤ ⟪normalizeVec a, g⟫ <;> simp [h]
      rw [hst]
      exact (Measurable.ite (measurableSet_le measurable_const
        (continuous_const.inner continuous_id).measurable) measurable_const
        measurable_const).add ih
  exact hL A

/-- For any `x ∈ feasibleCone A ∩ unitBall d`, `0 ≤ ⟪rescalingDirection A xs g, x⟫` and
`⟪rescalingDirection A xs g, x⟫ ≤ ‖weightedRowSum A xs‖`. -/
theorem inner_rescalingDirection_bounds {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (g x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ feasibleCone A ∩ unitBall d) :
    0 ≤ ⟪rescalingDirection A xs g, x⟫ ∧
      ⟪rescalingDirection A xs g, x⟫ ≤ ‖weightedRowSum A xs‖ := by
  classical
  have hpos_row : ∀ a ∈ A, 0 ≤ ⟪normalizeVec a, x⟫ := by
    intro a ha
    rw [inner_normalizeVec]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg a)) ((mem_feasibleCone_iff.mp hx.1) a ha)
  have hL : ∀ L : HomogeneousLP d, (∀ a ∈ L, 0 ≤ ⟪normalizeVec a, x⟫) →
      0 ≤ ⟪((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
          fun a ↦ rowWeight A xs a • normalizeVec a).sum, x⟫ ∧
      ⟪((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
          fun a ↦ rowWeight A xs a • normalizeVec a).sum, x⟫ ≤
        ⟪(L.map fun a ↦ rowWeight A xs a • normalizeVec a).sum, x⟫ := by
    intro L hLpos
    induction L with
    | nil => simp
    | cons a tl ih =>
      have ha_nn : 0 ≤ rowWeight A xs a * ⟪normalizeVec a, x⟫ :=
        mul_nonneg (rowWeight_nonneg A xs a) (hLpos a List.mem_cons_self)
      have htl := ih fun b hb ↦ hLpos b (List.mem_cons_of_mem a hb)
      simp only [List.filter_cons, List.map_cons, List.sum_cons, inner_add_left,
        real_inner_smul_left]
      by_cases h : 0 ≤ ⟪normalizeVec a, g⟫
      · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, inner_add_left,
          real_inner_smul_left]
        constructor <;> linarith
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        constructor <;> linarith
  obtain ⟨h0, hle⟩ := hL A hpos_row
  refine ⟨h0, hle.trans ?_⟩
  calc ⟪weightedRowSum A xs, x⟫
      ≤ ‖weightedRowSum A xs‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ ‖weightedRowSum A xs‖ * 1 :=
        mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hx.2) (norm_nonneg _)
    _ = ‖weightedRowSum A xs‖ := mul_one _

/-- **Claim `claim:boosting` (deterministic geometry, `main.tex:782-804`)**:
if `T ≥ 125000 d²`, `‖weightedRowSum A xs‖ ≤ 11 / √T`, `‖γ‖ ≤ 1 / (16 √π d)`, and
`cHat = rescalingDirection A xs g + γ` satisfies `‖cHat‖ ≥ 3 / (16 √(π d))`, then `cHat ≠ 0`
and for all `x ∈ feasibleCone A ∩ unitBall d`, `‖cHat‖⁻¹ * |⟪cHat, x⟫| ≤ 2 / (3 √d)`. -/
theorem good_rescaling_of_norm_ge {d T : ℕ} (hd : 0 < d) (hT : 125000 * d ^ 2 ≤ T)
    (A : HomogeneousLP d) (xs : Fin T → EuclideanSpace ℝ (Fin d))
    (g γ : EuclideanSpace ℝ (Fin d))
    (hcoeff : ‖weightedRowSum A xs‖ ≤ 11 / Real.sqrt T)
    (hγ : ‖γ‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹)
    (hc : 3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖rescalingDirection A xs g + γ‖) :
    let cHat := rescalingDirection A xs g + γ
    cHat ≠ 0 ∧ ∀ x ∈ feasibleCone A ∩ unitBall d,
      ‖cHat‖⁻¹ * |⟪cHat, x⟫| ≤ 2 / (3 * Real.sqrt d) := by
  set cHat := rescalingDirection A xs g + γ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < ‖cHat‖ := lt_of_lt_of_le (by positivity) hc
  refine ⟨norm_pos_iff.mp hc_pos, fun x hx ↦ ?_⟩
  obtain ⟨hv0, hv_le⟩ := inner_rescalingDirection_bounds A xs g x hx
  have hγx : |⟪γ, x⟫| ≤ (16 * Real.sqrt Real.pi * d)⁻¹ := by
    calc |⟪γ, x⟫| ≤ ‖γ‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖γ‖ * 1 := mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hx.2) (norm_nonneg _)
      _ = ‖γ‖ := mul_one _
      _ ≤ (16 * Real.sqrt Real.pi * d)⁻¹ := hγ
  have habs : |⟪cHat, x⟫| ≤ 11 / Real.sqrt T + (16 * Real.sqrt Real.pi * d)⁻¹ := by
    have hadd : ⟪cHat, x⟫ = ⟪rescalingDirection A xs g, x⟫ + ⟪γ, x⟫ := inner_add_left _ _ _
    rw [hadd]
    calc |⟪rescalingDirection A xs g, x⟫ + ⟪γ, x⟫|
        ≤ |⟪rescalingDirection A xs g, x⟫| + |⟪γ, x⟫| := abs_add_le _ _
      _ = ⟪rescalingDirection A xs g, x⟫ + |⟪γ, x⟫| := by rw [abs_of_nonneg hv0]
      _ ≤ 11 / Real.sqrt T + (16 * Real.sqrt Real.pi * d)⁻¹ :=
          add_le_add (hv_le.trans hcoeff) hγx
  have hcinv : ‖cHat‖⁻¹ ≤ 16 * Real.sqrt (Real.pi * d) / 3 := by
    rw [inv_le_iff_one_le_mul₀ hc_pos]
    have h := mul_le_mul_of_nonneg_left hc
      (by positivity : (0 : ℝ) ≤ 16 * Real.sqrt (Real.pi * d) / 3)
    have h1 : 16 * Real.sqrt (Real.pi * d) / 3 * (3 / (16 * Real.sqrt (Real.pi * d))) = 1 := by
      have hne : Real.sqrt (Real.pi * d) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
    linarith
  have hterm1 : (16 * Real.sqrt (Real.pi * d) / 3) * (11 / Real.sqrt T) ≤
      1 / (3 * Real.sqrt d) := by
    have hT_cast : (125000 : ℝ) * (d : ℝ) ^ 2 ≤ T := by exact_mod_cast hT
    have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT_cast
    have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hbound : 176 * Real.sqrt (Real.pi * d) * Real.sqrt d ≤ Real.sqrt T := by
      rw [mul_assoc, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi * d)]
      have hsq_le : (176 * Real.sqrt (Real.pi * d * d)) ^ 2 ≤ (Real.sqrt T) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hT_pos.le]
        nlinarith [sq_nonneg (d : ℝ)]
      nlinarith [Real.sqrt_nonneg (Real.pi * d * d), Real.sqrt_nonneg T]
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hterm2 : (16 * Real.sqrt (Real.pi * d) / 3) * (16 * Real.sqrt Real.pi * d)⁻¹ =
      1 / (3 * Real.sqrt d) := by
    rw [Real.sqrt_mul hpi_pos.le, inv_eq_one_div, div_mul_div_comm,
        div_eq_div_iff (by positivity) (by positivity)]
    have hsqd : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    calc 16 * (Real.sqrt Real.pi * Real.sqrt d) * 1 * (3 * Real.sqrt d)
        = 48 * Real.sqrt Real.pi * (Real.sqrt d * Real.sqrt d) := by ring
      _ = 1 * (3 * (16 * Real.sqrt Real.pi * d)) := by rw [hsqd]; ring
  calc ‖cHat‖⁻¹ * |⟪cHat, x⟫|
      ≤ (16 * Real.sqrt (Real.pi * d) / 3) *
          (11 / Real.sqrt T + (16 * Real.sqrt Real.pi * d)⁻¹) :=
        mul_le_mul hcinv habs (abs_nonneg _) (by positivity)
    _ = (16 * Real.sqrt (Real.pi * d) / 3) * (11 / Real.sqrt T) +
          (16 * Real.sqrt (Real.pi * d) / 3) * (16 * Real.sqrt Real.pi * d)⁻¹ := mul_add _ _ _
    _ ≤ 1 / (3 * Real.sqrt d) + 1 / (3 * Real.sqrt d) := by rw [hterm2]; linarith
    _ = 2 / (3 * Real.sqrt d) := by ring

/-- Hoberg–Rothvoss probability lower bound for `rescalingDirection A xs g`. -/
private theorem prob_rescalingDirection_ge {d T : ℕ} (hd : 0 < d) (hT : 0 < T)
    (A : HomogeneousLP d) (hA_nz : ∀ a ∈ A, a ≠ 0)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (hm : ∀ t : Fin T, 1 ≤ mCount A (xs t)) :
    (5 / 1000 : ℝ) ≤ (gaussianNoise d 1).real
      {g | (4 * Real.sqrt (Real.pi * d))⁻¹ ≤ ‖rescalingDirection A xs g‖} := by
  rw [gaussianNoise_one_eq_stdGaussian]
  have hsum : ∑ i : Fin A.length, rowWeight A xs A[i] = 1 := by
    have hlist := list_sum_rowWeight_eq_one hT A xs hm
    have hconv : ∀ L : HomogeneousLP d,
        (L.map (rowWeight A xs)).sum = ∑ i : Fin L.length, rowWeight A xs L[i] := by
      intro L; induction L with
      | nil => simp
      | cons a tl ih =>
        change (List.map (rowWeight A xs) (a :: tl)).sum =
          ∑ i : Fin (tl.length + 1), rowWeight A xs (a :: tl)[i]
        rw [Fin.sum_univ_succ]
        simp only [List.map_cons, List.sum_cons, Fin.getElem_fin, Fin.val_zero,
          List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
        exact congrArg (rowWeight A xs a + ·) ih
    rwa [hconv A] at hlist
  have hhr := hoberg_rothvoss_lemma6 hd (fun i : Fin A.length ↦ normalizeVec A[i])
    (fun i : Fin A.length ↦ rowWeight A xs A[i])
    (fun i ↦ rowWeight_nonneg A xs A[i]) hsum
    (fun i ↦ norm_normalizeVec_of_ne_zero (hA_nz A[i] (List.getElem_mem i.2)))
  convert hhr using 2
  ext g; simp only [Set.mem_ofPred_eq, rescalingDirection_eq_halfspaceCombination]

/-- **Claim `claim:boosting`** (`main.tex:749-781`): conditioned on `‖weightedRowSum A xs‖ ≤ 11/√T`
and nonzero rows with `∀ t, 1 ≤ mCount A (xs t)`, a single rescaling trial `(g, γ)` produces
`cHat = rescalingDirection A xs g + γ` with `‖cHat‖ ≥ 3 / (16 √(π d))` and
`‖cHat‖⁻¹ |⟪cHat, x⟫| ≤ 2 / (3 √d)` on `𝒫 ∩ ℬ` with probability at least `10⁻³`. -/
theorem rescaling_trial_boosting {d T : ℕ} (hd : 0 < d) (hT : 125000 * d ^ 2 ≤ T)
    (A : HomogeneousLP d) (hA_nz : ∀ a ∈ A, a ≠ 0)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (hm : ∀ t : Fin T, 1 ≤ mCount A (xs t))
    (hcoeff : ‖weightedRowSum A xs‖ ≤ 11 / Real.sqrt T)
    {θ : ℝ} (hθ : 0 < θ) (hθ_ub : 5 * θ ^ 2 * (d : ℝ) ≤ (16 * Real.sqrt Real.pi * d)⁻¹ ^ 2) :
    (1 / 1000 : ℝ) ≤ ((gaussianNoise d 1).prod (gaussianNoise d θ)).real
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        let cHat := rescalingDirection A xs p.1 + p.2
        3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat‖ ∧
        cHat ≠ 0 ∧
        ∀ x ∈ feasibleCone A ∩ unitBall d, ‖cHat‖⁻¹ * |⟪cHat, x⟫| ≤ 2 / (3 * Real.sqrt d)} := by
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let E₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    {g | (4 * Real.sqrt (Real.pi * d))⁻¹ ≤ ‖rescalingDirection A xs g‖}
  let E₂ : Set (EuclideanSpace ℝ (Fin d)) :=
    {γ | ‖γ‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹}
  have hE₁ : (5 / 1000 : ℝ) ≤ (gaussianNoise d 1).real E₁ :=
    prob_rescalingDirection_ge hd hTpos A hA_nz xs hm
  have hE₂ : (1 / 2 : ℝ) ≤ (gaussianNoise d θ).real E₂ := by
    have hE₂_meas : MeasurableSet E₂ :=
      measurableSet_le continuous_norm.measurable measurable_const
    have htail := gaussianNoise_five_d_tail hd hθ
      (X := id) (P := gaussianNoise d θ) ⟨aemeasurable_id, Measure.map_id⟩ (a := 1) le_rfl
    have hsub : E₂ᶜ ⊆ {γ | 5 * θ ^ 2 * (d : ℝ) * 1 ≤ ‖γ‖ ^ 2} := by
      intro γ hγ
      simp only [E₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hγ
      have hc0 : (0 : ℝ) ≤ (16 * Real.sqrt Real.pi * d)⁻¹ := by positivity
      have hsq : (16 * Real.sqrt Real.pi * d)⁻¹ ^ 2 < ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
      exact (by linarith :
        5 * θ ^ 2 * (d : ℝ) * 1 ≤ (16 * Real.sqrt Real.pi * d)⁻¹ ^ 2).trans hsq.le
    have hbad : (gaussianNoise d θ).real E₂ᶜ ≤ 1 / 2 := by
      calc (gaussianNoise d θ).real E₂ᶜ
          ≤ (gaussianNoise d θ).real {γ | 5 * θ ^ 2 * (d : ℝ) * 1 ≤ ‖γ‖ ^ 2} :=
            measureReal_mono hsub
        _ ≤ Real.exp (-1) := htail
        _ ≤ 1 / 2 := by
            rw [Real.exp_neg]
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by norm_num; exact h2e)
    rw [probReal_compl_eq_one_sub hE₂_meas] at hbad
    linarith
  let Target : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | let cHat := rescalingDirection A xs p.1 + p.2
      3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat‖ ∧
      cHat ≠ 0 ∧
      ∀ x ∈ feasibleCone A ∩ unitBall d, ‖cHat‖⁻¹ * |⟪cHat, x⟫| ≤ 2 / (3 * Real.sqrt d)}
  have hprod_sub : E₁ ×ˢ E₂ ⊆ Target := by
    rintro ⟨g, γ⟩ ⟨hg, hγ⟩
    have hγ_le : ‖γ‖ ≤ (16 * Real.sqrt (Real.pi * d))⁻¹ := by
      refine hγ.trans ?_
      rw [inv_le_inv₀ (by positivity) (by positivity), Real.sqrt_mul Real.pi_pos.le]
      have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      have hsqd : Real.sqrt d ≤ d := by
        calc Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = d := Real.sqrt_sq hd_pos.le
      nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
    have hc : 3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖rescalingDirection A xs g + γ‖ := by
      have hrev : ‖rescalingDirection A xs g‖ - ‖γ‖ ≤ ‖rescalingDirection A xs g + γ‖ := by
        have := norm_add_le (rescalingDirection A xs g + γ) (-γ)
        simp only [add_neg_cancel_right, norm_neg] at this
        linarith
      have hnum : (4 * Real.sqrt (Real.pi * d))⁻¹ - (16 * Real.sqrt (Real.pi * d))⁻¹ =
          3 / (16 * Real.sqrt (Real.pi * d)) := by
        have hne : Real.sqrt (Real.pi * d) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp; ring
      have hg' : (4 * Real.sqrt (Real.pi * d))⁻¹ ≤ ‖rescalingDirection A xs g‖ := hg
      linarith
    obtain ⟨hne, hgood⟩ := good_rescaling_of_norm_ge hd hT A xs g γ hcoeff hγ hc
    exact ⟨hc, hne, hgood⟩
  calc (1 / 1000 : ℝ) ≤ (5 / 1000 : ℝ) * (1 / 2 : ℝ) := by norm_num
    _ ≤ (gaussianNoise d 1).real E₁ * (gaussianNoise d θ).real E₂ :=
        mul_le_mul hE₁ hE₂ (by norm_num) measureReal_nonneg
    _ = ((gaussianNoise d 1).prod (gaussianNoise d θ)).real (E₁ ×ˢ E₂) := by
        rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod,
            ENNReal.toReal_mul]
    _ ≤ _ := measureReal_mono hprod_sub

/-! ### Lemma `lem:rescaling-gaurantee` -/

/-- First trial index `s : Fin S` whose noisy direction satisfies `‖cHat s‖ ≥ 3 / (16 √(π d))`
(Algorithm 2, Lines 14–15). -/
noncomputable def selectRescalingVector {d S : ℕ}
    (cHat : Fin S → EuclideanSpace ℝ (Fin d)) : Option (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact ((List.finRange S).find? fun s ↦
    decide (3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat s‖)).map cHat

/-- Measurability of `selectRescalingVector`. -/
theorem measurable_selectRescalingVector {d S : ℕ} :
    Measurable (selectRescalingVector (d := d) (S := S)) := by
  classical
  have hlist : ∀ L : List (Fin S),
      Measurable (fun cHat : Fin S → EuclideanSpace ℝ (Fin d) ↦
        (L.find? fun s ↦ decide (3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat s‖)).map cHat) := by
    intro L
    induction L with
    | nil => simp
    | cons s tl ih =>
      have hset : MeasurableSet {cHat : Fin S → EuclideanSpace ℝ (Fin d) |
          3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat s‖} :=
        measurableSet_le measurable_const (continuous_norm.measurable.comp (measurable_pi_apply s))
      have hcond : (fun cHat : Fin S → EuclideanSpace ℝ (Fin d) ↦
          ((s :: tl).find? fun r ↦
            decide (3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat r‖)).map cHat) =
          fun cHat ↦ if 3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat s‖ then some (cHat s)
            else (tl.find? fun r ↦
              decide (3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat r‖)).map cHat := by
        funext cHat
        simp only [List.find?_cons]
        by_cases h : 3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat s‖
        · simp only [h, decide_true, ↓reduceIte, Option.map_some]
        · simp only [h, decide_false, ↓reduceIte]
      rw [hcond]
      exact Measurable.ite hset (Option.measurable_some.comp (measurable_pi_apply s)) ih
  exact hlist (List.finRange S)

/-- Deterministic selection lemma: if some trial `s0` has `‖rescalingDirection A xs (gs s0)‖ ≥
1 / (4 √(π d))` and all trials have `‖γs s‖ ≤ 1 / (16 √π d)`, then `selectRescalingVector`
returns `some c` satisfying `good_rescaling_of_norm_ge`. -/
theorem selectRescalingVector_good {d T S : ℕ} (hd : 0 < d) (hT : 125000 * d ^ 2 ≤ T)
    (A : HomogeneousLP d) (xs : Fin T → EuclideanSpace ℝ (Fin d))
    (gs γs : Fin S → EuclideanSpace ℝ (Fin d))
    (hcoeff : ‖weightedRowSum A xs‖ ≤ 11 / Real.sqrt T)
    (hgs : ∃ s0 : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤ ‖rescalingDirection A xs (gs s0)‖)
    (hγall : ∀ s : Fin S, ‖γs s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹) :
    ∃ c, selectRescalingVector (fun s : Fin S ↦ rescalingDirection A xs (gs s) + γs s) = some c ∧
      c ≠ 0 ∧
      ∀ x ∈ feasibleCone A ∩ unitBall d, ‖c‖⁻¹ * |⟪c, x⟫| ≤ 2 / (3 * Real.sqrt d) := by
  classical
  obtain ⟨s0, hs0⟩ := hgs
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let cHat : Fin S → EuclideanSpace ℝ (Fin d) := fun s ↦ rescalingDirection A xs (gs s) + γs s
  have hγ_le_d : ‖γs s0‖ ≤ (16 * Real.sqrt (Real.pi * d))⁻¹ := by
    refine (hγall s0).trans ?_
    rw [inv_le_inv₀ (by positivity) (by positivity), Real.sqrt_mul Real.pi_pos.le]
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hsqd : Real.sqrt d ≤ d := by
      calc Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = d := Real.sqrt_sq hd_pos.le
    nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
  have hs0_pass : 3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat s0‖ := by
    have hrev : ‖rescalingDirection A xs (gs s0)‖ - ‖γs s0‖ ≤ ‖cHat s0‖ := by
      have := norm_add_le (rescalingDirection A xs (gs s0) + γs s0) (-γs s0)
      simp only [add_neg_cancel_right, norm_neg] at this
      change ‖rescalingDirection A xs (gs s0)‖ - ‖γs s0‖ ≤
        ‖rescalingDirection A xs (gs s0) + γs s0‖
      linarith
    have hnum : (4 * Real.sqrt (Real.pi * d))⁻¹ - (16 * Real.sqrt (Real.pi * d))⁻¹ =
        3 / (16 * Real.sqrt (Real.pi * d)) := by
      have hne : Real.sqrt (Real.pi * d) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp; ring
    linarith
  have hex : ∃ s ∈ List.finRange S,
      decide (3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat s‖) = true :=
    ⟨s0, List.mem_finRange s0, decide_eq_true hs0_pass⟩
  obtain ⟨s_star, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hs_star_pass : 3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat s_star‖ :=
    of_decide_eq_true (List.find?_some
      (p := fun s ↦ decide (3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat s‖)) hfind)
  refine ⟨cHat s_star, ?_, ?_⟩
  · change ((List.finRange S).find? fun s ↦
        decide (3 / (16 * Real.sqrt (Real.pi * d)) ≤ ‖cHat s‖)).map cHat = some (cHat s_star)
    rw [hfind, Option.map_some]
  · exact good_rescaling_of_norm_ge hd hT A xs (gs s_star) (γs s_star) hcoeff
      (hγall s_star) hs_star_pass

/-- Core amplified-trial probability lower bound for a fixed iterate family `xs`. -/
theorem rescaling_good_slice_prob {d T S : ℕ} (hd : 0 < d) (hT : 0 < T)
    (A : HomogeneousLP d) (hA_nz : ∀ a ∈ A, a ≠ 0)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (hm : ∀ t : Fin T, 1 ≤ mCount A (xs t))
    {p θ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hθ : 0 < θ)
    (hS : 200 * Real.log (2 / p) ≤ S)
    (hθ_ub : 5 * θ ^ 2 * (d : ℝ) * max 1 (Real.log (2 * (S : ℝ) / p)) ≤
      (16 * Real.sqrt Real.pi * d)⁻¹ ^ 2) :
    1 - p ≤ ((Measure.pi fun _ : Fin S ↦ gaussianNoise d 1).prod
        (Measure.pi fun _ : Fin S ↦ gaussianNoise d θ)).real
      {pair | (∃ s : Fin S,
          (4 * Real.sqrt (Real.pi * d))⁻¹ ≤ ‖rescalingDirection A xs (pair.1 s)‖) ∧
        ∀ s : Fin S, ‖pair.2 s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹} := by
  have hlog2p_pos : 0 < Real.log (2 / p) := Real.log_pos (by rw [one_lt_div hp0]; linarith)
  have hS_pos : 0 < S := by
    have h1 : (0 : ℝ) < S := lt_of_lt_of_le (by positivity) hS
    exact_mod_cast h1
  set μg := Measure.pi fun _ : Fin S ↦ gaussianNoise d 1
  set μγ := Measure.pi fun _ : Fin S ↦ gaussianNoise d θ
  let E_g : Set (EuclideanSpace ℝ (Fin d)) :=
    {g | (4 * Real.sqrt (Real.pi * d))⁻¹ ≤ ‖rescalingDirection A xs g‖}
  have hEg_meas : MeasurableSet E_g :=
    measurableSet_le measurable_const (continuous_norm.measurable.comp
      (measurable_rescalingDirection_g A xs))
  have hEg_lb : (5 / 1000 : ℝ) ≤ (gaussianNoise d 1).real E_g :=
    prob_rescalingDirection_ge hd hT A hA_nz xs hm
  let GoodG : Set (Fin S → EuclideanSpace ℝ (Fin d)) := {gs | ∃ s : Fin S, gs s ∈ E_g}
  have hGoodG_meas : MeasurableSet GoodG := by
    have heq : GoodG = ⋃ s : Fin S, (Function.eval s) ⁻¹' E_g := by ext gs; simp [GoodG]
    rw [heq]; exact MeasurableSet.iUnion fun s ↦ (measurable_pi_apply s) hEg_meas
  have hGoodG_bad : μg.real GoodGᶜ ≤ p / 2 := by
    have hpi : GoodGᶜ = Set.univ.pi (fun _ : Fin S ↦ E_gᶜ) := by ext gs; simp [GoodG]
    rw [hpi, measureReal_def, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow]
    have h1 : (gaussianNoise d 1).real E_gᶜ ≤ 1 - 5 / 1000 := by
      rw [probReal_compl_eq_one_sub hEg_meas]; linarith
    have hexp1 : 1 - (5 / 1000 : ℝ) ≤ Real.exp (-(5 / 1000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(5 / 1000 : ℝ))]
    calc ((gaussianNoise d 1) E_gᶜ).toReal ^ S
        ≤ (Real.exp (-(5 / 1000 : ℝ))) ^ S :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg (h1.trans hexp1) S
      _ = Real.exp (-(5 / 1000 : ℝ) * S) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-Real.log (2 / p)) := Real.exp_le_exp.mpr (by linarith)
      _ = p / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let GoodΓ : Set (Fin S → EuclideanSpace ℝ (Fin d)) :=
    {γs | ∀ s : Fin S, ‖γs s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹}
  have hGoodΓ_meas : MeasurableSet GoodΓ := by
    have heq : GoodΓ = ⋂ s : Fin S, {γs | ‖γs s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹} := by
      ext γs; simp [GoodΓ]
    rw [heq]
    exact MeasurableSet.iInter fun s ↦
      measurableSet_le (continuous_norm.measurable.comp (measurable_pi_apply s)) measurable_const
  have hGoodΓ_bad : μγ.real GoodΓᶜ ≤ p / 2 := by
    set a : ℝ := max 1 (Real.log (2 * (S : ℝ) / p))
    have hcomp : GoodΓᶜ = ⋃ s ∈ (Finset.univ : Finset (Fin S)),
        {γs | (16 * Real.sqrt Real.pi * d)⁻¹ < ‖γs s‖} := by ext γs; simp [GoodΓ]
    rw [hcomp]
    have hstep : ∀ s : Fin S, μγ.real {γs | (16 * Real.sqrt Real.pi * d)⁻¹ < ‖γs s‖} ≤
        p / (2 * (S : ℝ)) := by
      intro s
      have hmp := measurePreserving_eval (fun _ : Fin S ↦ gaussianNoise d θ) s
      have hlaw : HasLaw (fun γs : Fin S → EuclideanSpace ℝ (Fin d) ↦ γs s)
          (gaussianNoise d θ) μγ := ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
      have htail := gaussianNoise_five_d_tail hd hθ hlaw (a := a) (le_max_left 1 _)
      have hsub : {γs : Fin S → EuclideanSpace ℝ (Fin d) |
          (16 * Real.sqrt Real.pi * d)⁻¹ < ‖γs s‖} ⊆
          {γs | 5 * θ ^ 2 * (d : ℝ) * a ≤ ‖γs s‖ ^ 2} := by
        intro γs hγs
        simp only [Set.mem_ofPred_eq] at hγs
        have hc0 : (0 : ℝ) ≤ (16 * Real.sqrt Real.pi * d)⁻¹ := by positivity
        have hsq : (16 * Real.sqrt Real.pi * d)⁻¹ ^ 2 < ‖γs s‖ ^ 2 := by
          nlinarith [norm_nonneg (γs s)]
        exact hθ_ub.trans hsq.le
      calc μγ.real {γs | (16 * Real.sqrt Real.pi * d)⁻¹ < ‖γs s‖}
          ≤ μγ.real {γs | 5 * θ ^ 2 * (d : ℝ) * a ≤ ‖γs s‖ ^ 2} := measureReal_mono hsub
        _ ≤ Real.exp (-a) := htail
        _ ≤ Real.exp (-Real.log (2 * (S : ℝ) / p)) :=
            Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
        _ = p / (2 * (S : ℝ)) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc μγ.real _ ≤ ∑ s : Fin S, μγ.real {γs | (16 * Real.sqrt Real.pi * d)⁻¹ < ‖γs s‖} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _s : Fin S, (p / (2 * (S : ℝ))) := Finset.sum_le_sum fun s _ ↦ hstep s
      _ = p / 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hSne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
          field_simp
  have hg_ge : 1 - p / 2 ≤ μg.real GoodG := by
    rw [probReal_compl_eq_one_sub hGoodG_meas] at hGoodG_bad; linarith
  have hγ_ge : 1 - p / 2 ≤ μγ.real GoodΓ := by
    rw [probReal_compl_eq_one_sub hGoodΓ_meas] at hGoodΓ_bad; linarith
  have hprod_eq : {pair : (Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d)) |
      (∃ s : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤ ‖rescalingDirection A xs (pair.1 s)‖) ∧
      ∀ s : Fin S, ‖pair.2 s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹} = GoodG ×ˢ GoodΓ := by
    ext pair; simp [GoodG, GoodΓ, E_g]
  rw [hprod_eq, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  change 1 - p ≤ μg.real GoodG * μγ.real GoodΓ
  nlinarith [hp0, measureReal_nonneg (μ := μg) (s := GoodG),
    measureReal_nonneg (μ := μγ) (s := GoodΓ)]

/-- Amplified `S`-trial rescaling guarantee (conditioned on `‖weightedRowSum A xs‖ ≤ 11 / √T`):
for `S ≥ 200 log (2 / p)` trials, `selectRescalingVector` returns `some c` satisfying Lemma
`lem:increase-volume` with probability at least `1 - p`. -/
theorem rescaling_trials_amplified {d T S : ℕ} (hd : 0 < d) (hT : 125000 * d ^ 2 ≤ T)
    (A : HomogeneousLP d) (hA_nz : ∀ a ∈ A, a ≠ 0)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (hm : ∀ t : Fin T, 1 ≤ mCount A (xs t))
    (hcoeff : ‖weightedRowSum A xs‖ ≤ 11 / Real.sqrt T)
    {p θ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hθ : 0 < θ)
    (hS : 200 * Real.log (2 / p) ≤ S)
    (hθ_ub : 5 * θ ^ 2 * (d : ℝ) * max 1 (Real.log (2 * (S : ℝ) / p)) ≤
      (16 * Real.sqrt Real.pi * d)⁻¹ ^ 2) :
    1 - p ≤ ((Measure.pi fun _ : Fin S ↦ gaussianNoise d 1).prod
        (Measure.pi fun _ : Fin S ↦ gaussianNoise d θ)).real
      {pair | ∃ c, selectRescalingVector
          (fun s : Fin S ↦ rescalingDirection A xs (pair.1 s) + pair.2 s) = some c ∧
        c ≠ 0 ∧
        ∀ x ∈ feasibleCone A ∩ unitBall d, ‖c‖⁻¹ * |⟪c, x⟫| ≤ 2 / (3 * Real.sqrt d)} := by
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  refine (rescaling_good_slice_prob hd hTpos A hA_nz xs hm hp0 hp1 hθ hS hθ_ub).trans
    (measureReal_mono ?_)
  rintro ⟨gs, γs⟩ ⟨hgs, hγall⟩
  exact selectRescalingVector_good hd hT A xs gs γs hcoeff hgs hγall

/-- **Lemma `lem:rescaling-gaurantee`** (`main.tex:598-602, 806-811`):
for a full non-halting epoch `(η, g, γ)` with `T ≥ 125000 d²` and `S ≥ 200 log(2 / p)`, if
`mCount A (x⁽ᵗ⁾) ≥ 1` on the iterates, then `selectRescalingVector` outputs `some c` satisfying
Lemma `lem:increase-volume` with probability at least `1 - 4 p` (for `p = β / τ`, `1 - 4 β / τ`). -/
theorem rescaling_guarantee {d T S : ℕ} (hd : 0 < d) (hT : 125000 * d ^ 2 ≤ T)
    (A : HomogeneousLP d) (hA_nz : ∀ a ∈ A, a ≠ 0)
    {p σ θ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hσ : 0 < σ) (hθ : 0 < θ)
    (hσ1 : σ * Real.sqrt (2 * Real.log (4 * (T : ℝ) / p)) ≤ 1 / 2)
    (hσ2 : 5 * σ ^ 2 * (d : ℝ) * Real.log (4 * (T : ℝ) / p) ≤
      1 / Real.log (4 * (T : ℝ) / p))
    (hS : 200 * Real.log (2 / p) ≤ S)
    (hθ_ub : 5 * θ ^ 2 * (d : ℝ) * max 1 (Real.log (2 * (S : ℝ) / p)) ≤
      (16 * Real.sqrt Real.pi * d)⁻¹ ^ 2)
    (hm_ge : ∀ (η : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T),
      1 ≤ mCount A (perceptronIterate A η t.1)) :
    1 - 4 * p ≤ ((Measure.pi fun _ : Fin T ↦ gaussianNoise d σ).prod
        ((Measure.pi fun _ : Fin S ↦ gaussianNoise d 1).prod
          (Measure.pi fun _ : Fin S ↦ gaussianNoise d θ))).real
      {ω | ∃ c, selectRescalingVector (fun s : Fin S ↦
            rescalingDirection A (fun t : Fin T ↦ perceptronIterate A ω.1 t.1) (ω.2.1 s) +
              ω.2.2 s) = some c ∧
        c ≠ 0 ∧
        ∀ x ∈ feasibleCone A ∩ unitBall d, ‖c‖⁻¹ * |⟪c, x⟫| ≤ 2 / (3 * Real.sqrt d)} := by
  classical
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  set μη := Measure.pi fun _ : Fin T ↦ gaussianNoise d σ
  set μr := (Measure.pi fun _ : Fin S ↦ gaussianNoise d 1).prod
    (Measure.pi fun _ : Fin S ↦ gaussianNoise d θ)
  let Goodη : Set (Fin T → EuclideanSpace ℝ (Fin d)) :=
    {η | ‖weightedRowSum A (fun t : Fin T ↦ perceptronIterate A η t.1)‖ ≤ 11 / Real.sqrt T}
  let GoodSlice : (Fin T → EuclideanSpace ℝ (Fin d)) →
      Set ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) :=
    fun η ↦ {pair | (∃ s : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
        ‖rescalingDirection A (fun t : Fin T ↦ perceptronIterate A η t.1) (pair.1 s)‖) ∧
      ∀ s : Fin S, ‖pair.2 s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹}
  have hGη_meas : MeasurableSet Goodη := by
    have heq : Goodη = {η : Fin T → EuclideanSpace ℝ (Fin d) |
        ‖(T : ℝ)⁻¹ • ∑ t : Fin T, uAvg A (perceptronIterate A η t.1)‖ ≤
          11 / Real.sqrt T} := by
      ext η; simp only [Goodη, Set.mem_ofPred_eq, weightedRowSum_eq_avg_uAvg]
    rw [heq]
    exact measurableSet_le
      (continuous_norm.measurable.comp ((measurable_const_smul (T : ℝ)⁻¹).comp
        (Finset.measurable_sum Finset.univ fun (t : Fin T) _ ↦
          (measurable_uAvg A).comp (measurable_perceptronIterateGen (measurable_uAvg A) t.1))))
      measurable_const
  have hη_ge : 1 - 3 * p ≤ μη.real Goodη := by
    have h := avg_update_length_bound hd hTpos hp0 hp1 hσ
      (measurable_uAvg A) (norm_uAvg_le_one A) (inner_self_uAvg_nonpos A) hσ1 hσ2
    have heq : {η : Fin T → EuclideanSpace ℝ (Fin d) |
        ‖(T : ℝ)⁻¹ • ∑ t : Fin T, uAvg A (perceptronIterateGen (uAvg A) η t.1)‖ ≤
          11 / Real.sqrt T} = Goodη := by
      ext η
      simp only [Goodη, Set.mem_ofPred_eq, perceptronIterate_eq_gen, weightedRowSum_eq_avg_uAvg]
    rwa [← heq]
  have hmeas_dir2 : ∀ s : Fin S,
      Measurable (fun ω : (Fin T → EuclideanSpace ℝ (Fin d)) ×
          ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) ↦
        rescalingDirection A (fun t : Fin T ↦ perceptronIterate A ω.1 t.1) (ω.2.1 s)) := by
    intro s
    have hxs : ∀ t : Fin T,
        Measurable (fun ω : (Fin T → EuclideanSpace ℝ (Fin d)) ×
            ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) ↦
          perceptronIterate A ω.1 t.1) := fun t ↦
      (measurable_perceptronIterateGen (measurable_uAvg A) t.1).comp measurable_fst
    have hwt : ∀ a : EuclideanSpace ℝ (Fin d),
        Measurable (fun ω : (Fin T → EuclideanSpace ℝ (Fin d)) ×
            ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) ↦
          rowWeight A (fun t : Fin T ↦ perceptronIterate A ω.1 t.1) a) := by
      intro a
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
      have hset : MeasurableSet {ω : (Fin T → EuclideanSpace ℝ (Fin d)) ×
          ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) |
          ⟪normalizeVec a, perceptronIterate A ω.1 t.1⟫ ≤ 0} :=
        measurableSet_le ((continuous_const.inner continuous_id).measurable.comp (hxs t))
          measurable_const
      exact Measurable.ite hset ((measurable_mCount A).comp (hxs t)).inv measurable_const
    have hL : ∀ L : HomogeneousLP d,
        Measurable (fun ω : (Fin T → EuclideanSpace ℝ (Fin d)) ×
            ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) ↦
          ((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, ω.2.1 s⟫)).map
            fun a ↦ rowWeight A (fun t : Fin T ↦ perceptronIterate A ω.1 t.1) a •
              normalizeVec a).sum) := by
      intro L; induction L with
      | nil => simp
      | cons a tl ih =>
        have hst : (fun ω : (Fin T → EuclideanSpace ℝ (Fin d)) ×
            ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) ↦
            (((a :: tl).filter fun b ↦ decide (0 ≤ ⟪normalizeVec b, ω.2.1 s⟫)).map
              fun b ↦ rowWeight A (fun t : Fin T ↦ perceptronIterate A ω.1 t.1) b •
                normalizeVec b).sum) =
            fun ω ↦ (if 0 ≤ ⟪normalizeVec a, ω.2.1 s⟫ then
                rowWeight A (fun t : Fin T ↦ perceptronIterate A ω.1 t.1) a • normalizeVec a
              else 0) +
              ((tl.filter fun b ↦ decide (0 ≤ ⟪normalizeVec b, ω.2.1 s⟫)).map
                fun b ↦ rowWeight A (fun t : Fin T ↦ perceptronIterate A ω.1 t.1) b •
                  normalizeVec b).sum := by
          ext ω; simp only [List.filter_cons]
          by_cases h : 0 ≤ ⟪normalizeVec a, ω.2.1 s⟫ <;> simp [h]
        rw [hst]
        have hset : MeasurableSet {ω : (Fin T → EuclideanSpace ℝ (Fin d)) ×
            ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) |
            0 ≤ ⟪normalizeVec a, ω.2.1 s⟫} :=
          measurableSet_le measurable_const
            ((continuous_const.inner continuous_id).measurable.comp
              ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)))
        exact (Measurable.ite hset ((hwt a).smul measurable_const) measurable_const).add ih
    exact hL A
  let E : Set ((Fin T → EuclideanSpace ℝ (Fin d)) ×
      ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d)))) :=
    {ω | ω.1 ∈ Goodη ∧ ω.2 ∈ GoodSlice ω.1}
  have hE_meas : MeasurableSet E := by
    have hEeq : E = Prod.fst ⁻¹' Goodη ∩
        ({ω : (Fin T → EuclideanSpace ℝ (Fin d)) ×
            ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) |
          ∃ s : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
            ‖rescalingDirection A (fun t : Fin T ↦ perceptronIterate A ω.1 t.1) (ω.2.1 s)‖} ∩
        {ω : (Fin T → EuclideanSpace ℝ (Fin d)) ×
            ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) |
          ∀ s : Fin S, ‖ω.2.2 s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹}) := rfl
    rw [hEeq]
    refine (measurable_fst hGη_meas).inter (MeasurableSet.inter ?_ ?_)
    · have heq : {ω : (Fin T → EuclideanSpace ℝ (Fin d)) ×
          ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) |
          ∃ s : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
            ‖rescalingDirection A (fun t : Fin T ↦ perceptronIterate A ω.1 t.1) (ω.2.1 s)‖} =
          ⋃ s : Fin S, {ω | (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
            ‖rescalingDirection A (fun t : Fin T ↦ perceptronIterate A ω.1 t.1) (ω.2.1 s)‖} := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.iUnion fun s ↦
        measurableSet_le measurable_const (continuous_norm.measurable.comp (hmeas_dir2 s))
    · have heq : {ω : (Fin T → EuclideanSpace ℝ (Fin d)) ×
          ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d))) |
          ∀ s : Fin S, ‖ω.2.2 s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹} =
          ⋂ s : Fin S, {ω | ‖ω.2.2 s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹} := by ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun s ↦
        measurableSet_le (continuous_norm.measurable.comp
          ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd))) measurable_const
  have hE_enn : ENNReal.ofReal (1 - 4 * p) ≤ (μη.prod μr) E := by
    rw [Measure.prod_apply hE_meas]
    have hpt : ∀ η, Goodη.indicator (fun _ ↦ ENNReal.ofReal (1 - p)) η ≤
        μr (Prod.mk η ⁻¹' E) := by
      intro η
      by_cases hη : η ∈ Goodη
      · simp only [Set.indicator_of_mem hη]
        have hpre : Prod.mk η ⁻¹' E = GoodSlice η := by ext pair; simp [E, hη]
        rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal
          (rescaling_good_slice_prob hd hTpos A hA_nz (fun t : Fin T ↦ perceptronIterate A η t.1)
            (hm_ge η) hp0 hp1 hθ hS hθ_ub)
      · simp [Set.indicator_of_notMem hη]
    calc ENNReal.ofReal (1 - 4 * p)
        ≤ ENNReal.ofReal (1 - p) * ENNReal.ofReal (1 - 3 * p) := by
          by_cases h1 : 1 - 3 * p ≤ 0
          · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact bot_le
          · push Not at h1
            rw [← ENNReal.ofReal_mul (by linarith)]
            exact ENNReal.ofReal_le_ofReal (by nlinarith)
      _ ≤ ENNReal.ofReal (1 - p) * μη Goodη := by
          gcongr
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal hη_ge
      _ = ∫⁻ η, Goodη.indicator (fun _ ↦ ENNReal.ofReal (1 - p)) η ∂μη := by
          rw [lintegral_indicator_const hGη_meas]
      _ ≤ ∫⁻ η, μr (Prod.mk η ⁻¹' E) ∂μη := lintegral_mono hpt
  have hE_real : 1 - 4 * p ≤ (μη.prod μr).real E := by
    by_cases h4 : 1 - 4 * p ≤ 0
    · exact h4.trans measureReal_nonneg
    · push Not at h4
      rw [measureReal_def]
      exact (ENNReal.toReal_ofReal h4.le).symm.trans_le
        (ENNReal.toReal_mono (measure_ne_top _ _) hE_enn)
  refine hE_real.trans (measureReal_mono ?_)
  rintro ⟨η, gs, γs⟩ ⟨hη, hgs, hγall⟩
  exact selectRescalingVector_good hd hT A (fun t : Fin T ↦ perceptronIterate A η t.1)
    gs γs hη hgs hγall

/-! ### Volume Ceiling and Proposition `prop:utility-guarantee` -/

/-- Elementary lower bound `exp (1 / 51) ≤ 102 / 100`. -/
theorem exp_inv_51_le_102_div_100 : Real.exp (1 / 51 : ℝ) ≤ 102 / 100 := by
  have h1 : (50 / 51 : ℝ) ≤ Real.exp (-(1 / 51 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 51 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2 := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 50 / 51) (Real.exp_pos _)).mp h1
  norm_num at h2
  linarith

/-- **Deterministic volume-ceiling lemma** (`main.tex:613-618`):
starting from a homogeneous LP `A₀` with margin `ρ₀ ∈ (0, 1]` in dimension `d ≥ 1`, if
`τ > 51 d log (2 / ρ₀)`, then it is impossible to apply `τ` consecutive rescalings
`c_0, …, c_{τ-1}` that each satisfy Lemma `lem:increase-volume`. -/
theorem not_all_epochs_good_volume {d τ : ℕ} (hd : 0 < d) {ρ₀ : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) {A₀ : HomogeneousLP d} (hM : HasMargin A₀ ρ₀)
    (hτ : 51 * (d : ℝ) * Real.log (2 / ρ₀) < τ)
    (cs : Fin τ → EuclideanSpace ℝ (Fin d)) :
    let As : ℕ → HomogeneousLP d :=
      fun k ↦ Nat.rec A₀ (fun j cur ↦ if h : j < τ then rescaleLP (cs ⟨j, h⟩) cur else cur) k
    ¬ (∀ k : Fin τ, cs k ≠ 0 ∧
        ∀ x ∈ feasibleCone (As k.1) ∩ unitBall d,
          ‖cs k‖⁻¹ * |⟪cs k, x⟫| ≤ 2 / (3 * Real.sqrt d)) := by
  intro As hgood
  have hvol_step : ∀ k : ℕ, k ≤ τ →
      ENNReal.ofReal ((102 / 100 : ℝ) ^ k) * volume (feasibleCone A₀ ∩ unitBall d) ≤
        volume (feasibleCone (As k) ∩ unitBall d) := by
    intro k hk
    induction k with
    | zero => simp [As]
    | succ k ih =>
      have hkτ : k < τ := Nat.lt_of_succ_le hk
      obtain ⟨hcnz, hcbnd⟩ := hgood ⟨k, hkτ⟩
      have hAs_succ : As (k + 1) = rescaleLP (cs ⟨k, hkτ⟩) (As k) := by simp [As, hkτ]
      rw [hAs_succ, feasibleCone_rescaleLP hcnz, pow_succ',
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 102 / 100), mul_assoc]
      calc ENNReal.ofReal (102 / 100 : ℝ) *
              (ENNReal.ofReal ((102 / 100 : ℝ) ^ k) * volume (feasibleCone A₀ ∩ unitBall d))
          ≤ ENNReal.ofReal (102 / 100 : ℝ) * volume (feasibleCone (As k) ∩ unitBall d) := by
            gcongr; exact ih (Nat.le_of_lt hk)
        _ ≤ volume ((stretchMap (cs ⟨k, hkτ⟩) '' feasibleCone (As k)) ∩ unitBall d) :=
            increase_volume hd hcnz hcbnd
  have hinit := initial_volume_half_lower_bound hρ0 hρ1 hM
  have hfinal := hvol_step τ le_rfl
  have hgt1 : (1 : ℝ) < (102 / 100 : ℝ) ^ τ * (ρ₀ / 2) ^ d := by
    have h1 : Real.exp ((τ : ℝ) / 51) ≤ (102 / 100 : ℝ) ^ τ := by
      calc Real.exp ((τ : ℝ) / 51)
          = Real.exp (τ * (1 / 51 : ℝ)) := by ring_nf
        _ = (Real.exp (1 / 51 : ℝ)) ^ τ := Real.exp_nat_mul _ _
        _ ≤ (102 / 100 : ℝ) ^ τ := pow_le_pow_left₀ (Real.exp_pos _).le exp_inv_51_le_102_div_100 τ
    have h2 : (ρ₀ / 2) ^ d = Real.exp (-(d : ℝ) * Real.log (2 / ρ₀)) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), ← inv_pow, inv_div]
    rw [h2]
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp ((τ : ℝ) / 51 + -(d : ℝ) * Real.log (2 / ρ₀)) :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp ((τ : ℝ) / 51) * Real.exp (-(d : ℝ) * Real.log (2 / ρ₀)) := Real.exp_add _ _
      _ ≤ (102 / 100 : ℝ) ^ τ * Real.exp (-(d : ℝ) * Real.log (2 / ρ₀)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hunit : unitBall d = Metric.closedBall 0 1 := by
    ext x; rw [mem_unitBall_iff, Metric.mem_closedBall, dist_zero_right]
  have hball_pos : (0 : ℝ≥0∞) < volume (unitBall d) := by
    rw [hunit]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one)
      (measure_mono Metric.ball_subset_closedBall)
  have hball_fin : volume (unitBall d) ≠ ⊤ := by rw [hunit]; exact measure_closedBall_lt_top.ne
  have hgt_vol : volume (unitBall d) < volume (feasibleCone (As τ) ∩ unitBall d) := by
    calc volume (unitBall d)
        = ENNReal.ofReal 1 * volume (unitBall d) := by simp
      _ < ENNReal.ofReal ((102 / 100 : ℝ) ^ τ * (ρ₀ / 2) ^ d) * volume (unitBall d) := by
          rw [mul_comm (ENNReal.ofReal 1), mul_comm _ (volume (unitBall d))]
          refine ENNReal.mul_lt_mul_right hball_pos.ne' hball_fin ?_
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt1
      _ = ENNReal.ofReal ((102 / 100 : ℝ) ^ τ) *
            (ENNReal.ofReal ((ρ₀ / 2) ^ d) * volume (unitBall d)) := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal ((102 / 100 : ℝ) ^ τ) * volume (feasibleCone A₀ ∩ unitBall d) := by
          gcongr
      _ ≤ volume (feasibleCone (As τ) ∩ unitBall d) := hfinal
  have hle_vol : volume (feasibleCone (As τ) ∩ unitBall d) ≤ volume (unitBall d) :=
    measure_mono Set.inter_subset_right
  exact not_lt_of_ge hle_vol hgt_vol

/-- **Proposition `prop:utility-guarantee`** (`main.tex:559-564, 606-618`):
combining the volume-ceiling lemma (`not_all_epochs_good_volume`) with the solution-accuracy
event (failure probability `≤ β`, Lemma `lem:solution-guarantee`) and the `τ` per-epoch
rescaling events (failure probability `≤ 4 β / τ` each, Lemma `lem:rescaling-gaurantee`), on any
probability space `(Ω, P)` modeling an execution of Algorithm 1 over `τ > 51 d log (2 / ρ₀)`
epochs, Algorithm 1 terminates with a solution violating at most `M` constraints with probability
at least `1 - 5 β`. -/
theorem privatePerceptron_utility_guarantee {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d τ : ℕ} (hd : 0 < d) {ρ₀ β : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) {A₀ : HomogeneousLP d} (hM : HasMargin A₀ ρ₀)
    (hτ : 51 * (d : ℝ) * Real.log (2 / ρ₀) < τ)
    {M : ℕ}
    (halted : Ω → Prop) (output : Ω → EuclideanSpace ℝ (Fin d))
    (rescalingVec : Ω → Fin τ → EuclideanSpace ℝ (Fin d))
    (h_bad_sol : P.real {ω | halted ω ∧ M < violatedCount A₀ (output ω)} ≤ β)
    (h_bad_resc : ∀ k : Fin τ,
      P.real {ω | ¬ halted ω ∧
        ¬ (rescalingVec ω k ≠ 0 ∧
          ∀ x ∈ feasibleCone
              (Nat.rec A₀ (fun j cur ↦
                if h : j < τ then rescaleLP (rescalingVec ω ⟨j, h⟩) cur else cur) k.1) ∩
              unitBall d,
            ‖rescalingVec ω k‖⁻¹ * |⟪rescalingVec ω k, x⟫| ≤ 2 / (3 * Real.sqrt d))} ≤
        4 * β / (τ : ℝ))
    (h_good_meas : MeasurableSet {ω | halted ω ∧ violatedCount A₀ (output ω) ≤ M}) :
    1 - 5 * β ≤ P.real {ω | halted ω ∧ violatedCount A₀ (output ω) ≤ M} := by
  let Good : Set Ω := {ω | halted ω ∧ violatedCount A₀ (output ω) ≤ M}
  let BadSol : Set Ω := {ω | halted ω ∧ M < violatedCount A₀ (output ω)}
  let BadResc : Fin τ → Set Ω := fun k ↦
    {ω | ¬ halted ω ∧
      ¬ (rescalingVec ω k ≠ 0 ∧
        ∀ x ∈ feasibleCone
            (Nat.rec A₀ (fun j cur ↦
              if h : j < τ then rescaleLP (rescalingVec ω ⟨j, h⟩) cur else cur) k.1) ∩
            unitBall d,
          ‖rescalingVec ω k‖⁻¹ * |⟪rescalingVec ω k, x⟫| ≤ 2 / (3 * Real.sqrt d))}
  have hsub : Goodᶜ ⊆ BadSol ∪ ⋃ k : Fin τ, BadResc k := by
    intro ω hω
    by_cases hhalt : halted ω
    · left
      refine ⟨hhalt, ?_⟩
      by_contra hle
      exact hω ⟨hhalt, not_lt.mp hle⟩
    · right
      have hnot := not_all_epochs_good_volume hd hρ0 hρ1 hM hτ (rescalingVec ω)
      push Not at hnot
      obtain ⟨k, hk⟩ := hnot
      refine Set.mem_iUnion.mpr ⟨k, hhalt, ?_⟩
      rintro ⟨hne, hgood⟩
      obtain ⟨x, hx, hlt⟩ := hk hne
      exact not_lt_of_ge (hgood x hx) hlt
  have hτpos : 0 < τ := by
    have hlog : 0 < Real.log (2 / ρ₀) := Real.log_pos (by rw [one_lt_div hρ0]; linarith)
    have h1 : (0 : ℝ) < τ := lt_trans (by positivity) hτ
    exact_mod_cast h1
  have hbad : P.real Goodᶜ ≤ 5 * β := by
    have hunion : P.real (⋃ k : Fin τ, BadResc k) ≤ ∑ k : Fin τ, P.real (BadResc k) := by
      have hfin : (⋃ k : Fin τ, BadResc k) = ⋃ k ∈ (Finset.univ : Finset (Fin τ)), BadResc k := by
        simp
      rw [hfin]
      exact measureReal_biUnion_finset_le _ _
    calc P.real Goodᶜ
        ≤ P.real (BadSol ∪ ⋃ k : Fin τ, BadResc k) := measureReal_mono hsub
      _ ≤ P.real BadSol + P.real (⋃ k : Fin τ, BadResc k) := measureReal_union_le _ _
      _ ≤ β + ∑ k : Fin τ, P.real (BadResc k) := add_le_add h_bad_sol hunion
      _ ≤ β + ∑ _k : Fin τ, (4 * β / (τ : ℝ)) :=
          add_le_add_right (Finset.sum_le_sum fun k _ ↦ h_bad_resc k) _
      _ = 5 * β := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hτne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτpos.ne'
          field_simp; ring
  rw [probReal_compl_eq_one_sub h_good_meas] at hbad
  linarith

end Papers.arxiv_2507_10946
