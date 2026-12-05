module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Fastest mixing
   reversible Markov chain on friendship graph: Trade-off between transition probabilities among
   friends and convergence rate", arXiv:2501.02117 (v1), https://arxiv.org/abs/2501.02117, DOI:
   https://doi.org/10.1016/j.sysconle.2019.07.001. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02117.OneBlade

/-!
# One-Blade Friendship Graph ($m = 1$): Symmetric Leaves and Example 3

This module completes the formalization of the one-blade friendship graph $\mathcal{F}_1$
($m = 1$) in Saber Jafarizadeh, *"Fastest mixing reversible Markov chain on friendship graph:
Trade-off between transition probabilities among friends and convergence rate"*
(arXiv:2501.02117v1) under standard Lean axioms, building on `OneBlade.lean`.

## Main declarations

* `Papers.arxiv_2501_02117.oneBladeHighCutoff`, `oneBladeZeroCutoff`,
  `oneBladeHighCutoff_lt_zeroCutoff`, `isParetoOptimal_oneBladeUpperWeights_of_sq_lt`,
  `not_isParetoOptimal_of_gt_zeroCutoff`, `isParetoOptimal_oneBladeLowerWeights`: Pareto
  optimality in the general $\pi_3^2 < \pi_1 \pi_2$ regime.
* `Papers.arxiv_2501_02117.oneBladeLower_feasible_of_eq`, `slem_oneBladeLowerWeights_of_eq`,
  `isParetoOptimal_oneBladeLowerWeights_of_eq`, `oneBladeUpper_feasible_of_eq`,
  `slem_oneBladeUpperWeights_of_eq`, `isParetoOptimal_oneBladeUpperWeights_of_eq`,
  `image_paretoOptimal_oneBlade_of_eq`, `image_paretoOptimal_oneBlade_of_eq_of_le`: complete
  two-segment Pareto frontier for symmetric leaves ($\pi_1 = \pi_2$).
* `Papers.arxiv_2501_02117.ex3Pi`, `ex3MidSlem`, `ex3MidWeights`, `ex3Low_feasible`,
  `isParetoOptimal_ex3Low`, `ex3Mid_feasible`, `ex3Mid_optimal`, `slem_ex3MidWeights`,
  `isParetoOptimal_ex3MidWeights`, `ex3High_feasible`, `isParetoOptimal_ex3High`,
  `image_paretoOptimal_ex3`: complete three-regime Pareto frontier for Example 3
  ($\pi_1 = 2$, $\pi_2 = \pi_3 = 1$).

## Source correspondence

* Section 3.2.2 (`\pi_3^2 < \pi_1 \pi_2`), Eq. `(eq:201809302893-main-result)`, and Section
  4.3.1: `oneBladeHighCutoff`, `oneBladeZeroCutoff`,
  `isParetoOptimal_oneBladeUpperWeights_of_sq_lt`, `not_isParetoOptimal_of_gt_zeroCutoff`,
  `isParetoOptimal_oneBladeLowerWeights`.
* Section 3.2.2, Eqs. `(eq:201809303083-main-result)`,
  `(eq:201809303092-main-result)`, and `(eq:201809303124-main-result)`:
  `oneBladeLower_feasible_of_eq`, `slem_oneBladeLowerWeights_of_eq`,
  `isParetoOptimal_oneBladeLowerWeights_of_eq`, `oneBladeUpper_feasible_of_eq`,
  `slem_oneBladeUpperWeights_of_eq`, `isParetoOptimal_oneBladeUpperWeights_of_eq`,
  `image_paretoOptimal_oneBlade_of_eq`, `image_paretoOptimal_oneBlade_of_eq_of_le`.
* Example 3 and Fig. 2(b): `ex3Pi`,
  `ex3Low_feasible`, `ex3Low_optimal`, `isParetoOptimal_ex3Low`, `ex3MidSlem`, `ex3MidWeights`,
  `ex3Mid_feasible`, `ex3Mid_optimal`, `slem_ex3MidWeights`, `isParetoOptimal_ex3MidWeights`,
  `ex3High_feasible`, `ex3High_optimal`, `isParetoOptimal_ex3High`, `image_paretoOptimal_ex3`.

## Formalization Notes

None.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

/-! ### Private Three-Vertex Helpers -/

private theorem bladeLeft_eq_one (i : Fin 1) : bladeLeft i = 1 := by fin_cases i; rfl

private theorem bladeRight_eq_two (i : Fin 1) : bladeRight i = 2 := by fin_cases i; rfl

private theorem oneBladeUpperWeights_one_two (π : Fin 3 → ℝ) (t : ℝ) :
    oneBladeUpperWeights π t 1 2 = t := by
  rw [oneBladeUpperWeights_def, oneBladeWeights_one_two]

private theorem oneBladeLowerWeights_one_two (π : Fin 3 → ℝ) (t : ℝ) :
    oneBladeLowerWeights π t 1 2 = t := by
  rw [oneBladeLowerWeights_def, oneBladeWeights_one_two]

private theorem sum_fin3_eq {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three, add_assoc]

private theorem sum_filter_ne_fin3 (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ k with k ≠ i, f k) =
      if i = 0 then f 1 + f 2 else if i = 1 then f 0 + f 2 else f 0 + f 1 := by
  rw [Finset.sum_filter, sum_fin3_eq]; fin_cases i <;> simp [add_comm]

private theorem isFeasibleFriendshipWeights_m1_bounds {π : Fin 3 → ℝ}
    {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : IsFeasibleFriendshipWeights (m := 1) π q) :
    0 ≤ q 0 1 ∧ 0 ≤ q 0 2 ∧ 0 ≤ q 1 2 ∧
      q 0 1 + q 0 2 ≤ π 0 ∧ q 0 1 + q 1 2 ≤ π 1 ∧ q 0 2 + q 1 2 ≤ π 2 := by
  have h0 := hq.sum_le_pi 0; have h1 := hq.sum_le_pi 1; have h2 := hq.sum_le_pi 2
  rw [sum_filter_ne_fin3] at h0 h1 h2
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at h0 h1 h2
  rw [hq.isSymm.apply 0 1] at h1
  rw [hq.isSymm.apply 0 2, hq.isSymm.apply 1 2] at h2
  exact ⟨hq.nonneg 0 1, hq.nonneg 0 2, hq.nonneg 1 2, h0, h1, h2⟩

private theorem isFeasibleGivenFriends_self {π : Fin 3 → ℝ} {q : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : IsFeasibleFriendshipWeights (m := 1) π q) : IsFeasibleGivenFriends π ![q 1 2] q :=
  (isFeasibleGivenFriends_def _ _ _).mpr
    ⟨hq, fun i ↦ by fin_cases i; rw [bladeLeft_eq_one, bladeRight_eq_two]; rfl⟩

private theorem dotProduct_symmLaplacian_mulVec_fin3 {q : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : q.IsSymm) (x : Fin 3 → ℝ) :
    dotProduct x (symmLaplacian q *ᵥ x) =
      q 0 1 * (x 0 - x 1) ^ 2 + q 0 2 * (x 0 - x 2) ^ 2 + q 1 2 * (x 1 - x 2) ^ 2 := by
  rw [dotProduct_symmLaplacian_mulVec hq x, sum_fin3_eq]
  simp only [sum_fin3_eq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add, add_zero]
  rw [hq.apply 1 0, hq.apply 2 0, hq.apply 2 1]; ring

private theorem sum_pi_mul_fin3 (π x : Fin 3 → ℝ) :
    (∑ v : Fin 3, π v * x v) = π 0 * x 0 + π 1 * x 1 + π 2 * x 2 :=
  sum_fin3_eq (fun v ↦ π v * x v)

private theorem sum_pi_mul_sq_fin3 (π x : Fin 3 → ℝ) :
    (∑ v : Fin 3, π v * x v ^ 2) = π 0 * x 0 ^ 2 + π 1 * x 1 ^ 2 + π 2 * x 2 ^ 2 :=
  sum_fin3_eq (fun v ↦ π v * x v ^ 2)

private theorem sum_pi_mul_vec3 (π : Fin 3 → ℝ) (a b c : ℝ) :
    (∑ v : Fin 3, π v * ![a, b, c] v) = π 0 * a + π 1 * b + π 2 * c := by
  rw [sum_pi_mul_fin3]; rfl

private theorem sum_pi_mul_sq_vec3 (π : Fin 3 → ℝ) (a b c : ℝ) :
    (∑ v : Fin 3, π v * ![a, b, c] v ^ 2) = π 0 * a ^ 2 + π 1 * b ^ 2 + π 2 * c ^ 2 := by
  rw [sum_pi_mul_sq_fin3]; rfl

private theorem quad_symmLaplacian_vec3 {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : q.IsSymm)
    (a b c : ℝ) : dotProduct ![a, b, c] (symmLaplacian q *ᵥ ![a, b, c]) =
      q 0 1 * (a - b) ^ 2 + q 0 2 * (a - c) ^ 2 + q 1 2 * (b - c) ^ 2 := by
  rw [dotProduct_symmLaplacian_mulVec_fin3 hq]; rfl

private theorem slem_le_of_rayleigh_fin3 {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : q.IsSymm) {s : ℝ} (hs : 0 ≤ s)
    (hbound : ∀ x : Fin 3 → ℝ, π 0 * x 0 + π 1 * x 1 + π 2 * x 2 = 0 →
      0 ≤ dotProduct x (symmLaplacian q *ᵥ x) - (1 - s) * (∑ v : Fin 3, π v * x v ^ 2) ∧
        0 ≤ (1 + s) * (∑ v : Fin 3, π v * x v ^ 2) - dotProduct x (symmLaplacian q *ᵥ x)) :
    slem π q ≤ s := by
  rw [slem_le_iff_rayleigh hπ hq hs]
  intro x hx; rw [sum_pi_mul_fin3] at hx
  obtain ⟨h1, h2⟩ := hbound x hx; exact ⟨sub_nonneg.mp h1, sub_nonneg.mp h2⟩

private theorem isParetoOptimal_oneBlade_of_strict {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    {q0 : Matrix (Fin 3) (Fin 3) ℝ} (hq0 : IsFeasibleFriendshipWeights (m := 1) π q0)
    (h_lt : ∀ q', IsFeasibleFriendshipWeights (m := 1) π q' → q' 1 2 < q0 1 2 →
      slem π q0 < slem π q')
    (h_eq : ∀ q', IsFeasibleGivenFriends π ![q0 1 2] q' → slem π q0 ≤ slem π q') :
    IsParetoOptimal (m := 1) π q0 := by
  have hp1 := hπ.pos 1
  rw [isParetoOptimal_def]
  refine ⟨hq0, fun q' hq' hle ↦ ?_⟩
  rw [fmrmcWeightObj_def, fmrmcWeightObj_def, fmrmcObjVec_le_iff] at hle
  have hdiv := hle.2 (0 : Fin 1)
  rw [bladeLeft_eq_one, bladeRight_eq_two] at hdiv
  rcases eq_or_lt_of_le ((div_le_div_iff_of_pos_right hp1).mp hdiv) with hq12_eq | hlt
  · have hfeas' : IsFeasibleGivenFriends π ![q0 1 2] q' := by
      have h := isFeasibleGivenFriends_self hq'; rwa [hq12_eq] at h
    rw [fmrmcWeightObj_def, fmrmcWeightObj_def, le_antisymm hle.1 (h_eq q' hfeas')]
    congr 1; ext i; fin_cases i; rw [bladeLeft_eq_one, bladeRight_eq_two, hq12_eq]
  · exact absurd (h_lt q' hq' hlt) (not_lt.mpr hle.1)

private theorem not_isParetoOptimal_of_zero_slem {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    {q0 q : Matrix (Fin 3) (Fin 3) ℝ} (hq0 : IsFeasibleFriendshipWeights (m := 1) π q0)
    (hs0 : slem π q0 = 0) (hgt : q0 1 2 < q 1 2) : ¬ IsParetoOptimal (m := 1) π q := by
  have hp1 := hπ.pos 1
  intro hpo; rw [isParetoOptimal_def] at hpo
  have hle : fmrmcWeightObj (m := 1) π q0 ≤ fmrmcWeightObj (m := 1) π q := by
    rw [fmrmcWeightObj_def, fmrmcWeightObj_def, fmrmcObjVec_le_iff]
    refine ⟨by rw [hs0]; exact slem_nonneg π q, fun i ↦ ?_⟩
    fin_cases i; rw [bladeLeft_eq_one, bladeRight_eq_two]
    exact (div_le_div_iff_of_pos_right hp1).mpr hgt.le
  have hcoord := congrFun (hpo.2 q0 hq0 hle) ((0 : Fin 1).succ)
  rw [fmrmcWeightObj_succ, fmrmcWeightObj_succ, bladeLeft_eq_one, bladeRight_eq_two] at hcoord
  linarith [(div_left_inj₀ hp1.ne').mp hcoord]

private theorem image_paretoOptimal_oneBlade_of_cutoff {π : Fin 3 → ℝ}
    (qOpt : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (sOpt : ℝ → ℝ) (T : ℝ)
    (h12 : ∀ t, qOpt t 1 2 = t)
    (hpo_t : ∀ t, 0 ≤ t → t ≤ T → IsParetoOptimal (m := 1) π (qOpt t))
    (hs_t : ∀ t, 0 ≤ t → t ≤ T → slem π (qOpt t) = sOpt t)
    (hlow_t : ∀ t, 0 ≤ t → t ≤ T → ∀ q, IsFeasibleGivenFriends π ![t] q → sOpt t ≤ slem π q)
    (hnot : ∀ q, IsFeasibleFriendshipWeights (m := 1) π q → T < q 1 2 →
      ¬ IsParetoOptimal (m := 1) π q) :
    fmrmcWeightObj (m := 1) π '' {q | IsParetoOptimal (m := 1) π q} =
      (fun t ↦ fmrmcObjVec (sOpt t) ![t / π 1]) '' Set.Icc 0 T := by
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨q, hpo, rfl⟩
    have hfeas := (isParetoOptimal_def (m := 1) π q).mp hpo |>.1
    have hbnds := isFeasibleFriendshipWeights_m1_bounds hfeas
    have hle : q 1 2 ≤ T := by by_contra hgt; exact hnot q hfeas (lt_of_not_ge hgt) hpo
    have hfeas_opt := ((isParetoOptimal_def (m := 1) π (qOpt (q 1 2))).mp
      (hpo_t (q 1 2) hbnds.2.2.1 hle)).1
    have hlow := hlow_t (q 1 2) hbnds.2.2.1 hle q (isFeasibleGivenFriends_self hfeas)
    have hs_opt := hs_t (q 1 2) hbnds.2.2.1 hle
    have hobj_le : fmrmcWeightObj (m := 1) π (qOpt (q 1 2)) ≤ fmrmcWeightObj (m := 1) π q := by
      rw [fmrmcWeightObj_def, fmrmcWeightObj_def, fmrmcObjVec_le_iff]
      refine ⟨by linarith, fun i ↦ ?_⟩
      fin_cases i; rw [bladeLeft_eq_one, bladeRight_eq_two, h12]
    have hobj_eq := ((isParetoOptimal_def (m := 1) π q).mp hpo).2 _ hfeas_opt hobj_le
    refine ⟨q 1 2, ⟨hbnds.2.2.1, hle⟩, ?_⟩
    rw [← hobj_eq, fmrmcWeightObj_def, hs_opt]
    congr 1; ext i; fin_cases i; rw [bladeLeft_eq_one, bladeRight_eq_two, h12]; rfl
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨qOpt t, hpo_t t ht0 ht1, ?_⟩
    rw [fmrmcWeightObj_def, hs_t t ht0 ht1]
    congr 1; ext i; fin_cases i; rw [bladeLeft_eq_one, bladeRight_eq_two, h12]; rfl

/-! ### General $\pi_3^2 < \pi_1 \pi_2$ Cutoffs and Pareto Optimality -/

/-- Upper-regime friend-weight cutoff $(\pi_1 \pi_2 - \pi_3^2) / (2 \pi_3 + \pi_1 + \pi_2)$. -/
noncomputable def oneBladeHighCutoff (π : Fin 3 → ℝ) : ℝ :=
  (π 1 * π 2 - π 0 ^ 2) / (2 * π 0 + π 1 + π 2)

/-- Zero-SLEM friend-weight cutoff $\pi_1 \pi_2 / (\pi_1 + \pi_2 + \pi_3)$. -/
noncomputable def oneBladeZeroCutoff (π : Fin 3 → ℝ) : ℝ :=
  π 1 * π 2 / (π 1 + π 2 + π 0)

/-- Definitional formula for `oneBladeHighCutoff`. -/
theorem oneBladeHighCutoff_def (π : Fin 3 → ℝ) :
    oneBladeHighCutoff π = (π 1 * π 2 - π 0 ^ 2) / (2 * π 0 + π 1 + π 2) := by rfl

/-- Definitional formula for `oneBladeZeroCutoff`. -/
theorem oneBladeZeroCutoff_def (π : Fin 3 → ℝ) :
    oneBladeZeroCutoff π = π 1 * π 2 / (π 1 + π 2 + π 0) := by rfl

/-- Positivity of `oneBladeHighCutoff π` when $\pi_3^2 < \pi_1 \pi_2$. -/
theorem oneBladeHighCutoff_pos {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    (hsq : π 0 ^ 2 < π 1 * π 2) : 0 < oneBladeHighCutoff π := by
  rw [oneBladeHighCutoff_def]
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  exact div_pos (sub_pos.mpr hsq) (by linarith)

/-- Positivity of `oneBladeZeroCutoff π` for every positive equilibrium distribution. -/
theorem oneBladeZeroCutoff_pos {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) :
    0 < oneBladeZeroCutoff π := by
  rw [oneBladeZeroCutoff_def]
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  exact div_pos (mul_pos hp1 hp2) (by linarith)

/-- Strict ordering `oneBladeHighCutoff π < oneBladeZeroCutoff π` for all positive
distributions $\pi$. -/
theorem oneBladeHighCutoff_lt_zeroCutoff {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) :
    oneBladeHighCutoff π < oneBladeZeroCutoff π := by
  rw [oneBladeHighCutoff_def, oneBladeZeroCutoff_def]
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hp0 (mul_pos hp1 hp2), sq_pos_of_pos hp0]

/-- Strict ordering `oneBladeZeroCutoff π < min (π 1) (π 2)` for all positive distributions $\pi$.
-/
theorem oneBladeZeroCutoff_lt_min {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) :
    oneBladeZeroCutoff π < min (π 1) (π 2) := by
  rw [oneBladeZeroCutoff_def, lt_min_iff]
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  have hS : 0 < π 1 + π 2 + π 0 := by linarith
  exact ⟨(div_lt_iff₀ hS).mpr (by nlinarith), (div_lt_iff₀ hS).mpr (by nlinarith)⟩

/-- Pareto optimality of `oneBladeUpperWeights π t` on the upper interval
`[oneBladeHighCutoff π, oneBladeZeroCutoff π]` when $\pi_3^2 < \pi_1 \pi_2$. -/
theorem isParetoOptimal_oneBladeUpperWeights_of_sq_lt {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    (hsq : π 0 ^ 2 < π 1 * π 2) {t : ℝ} (htlo : oneBladeHighCutoff π ≤ t)
    (hthi : t ≤ oneBladeZeroCutoff π) :
    IsParetoOptimal (m := 1) π (oneBladeUpperWeights π t) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  have hS_pos : 0 < π 1 + π 2 + π 0 := by linarith
  have ht0 : 0 ≤ t := le_trans (oneBladeHighCutoff_pos hπ hsq).le htlo
  have htmin : t ≤ min (π 1) (π 2) := le_trans hthi (oneBladeZeroCutoff_lt_min hπ).le
  rw [oneBladeHighCutoff_def] at htlo
  have hfeas := ((isFeasibleGivenFriends_def _ _ _).mp
    (oneBladeUpper_feasible hπ ht0 htmin htlo)).1
  have h12 := oneBladeUpperWeights_one_two π t
  refine isParetoOptimal_oneBlade_of_strict hπ hfeas (fun q' hq' hlt ↦ ?_) (fun q' hq' ↦ ?_)
  · rw [h12] at hlt
    have hlow := oneBladeUpper_optimal hπ (q' 1 2) (isFeasibleGivenFriends_self hq')
    rw [slem_oneBladeUpperWeights hπ t, oneBladeUpperSlem_def]
    rw [oneBladeUpperSlem_def] at hlow
    rw [oneBladeZeroCutoff_def] at hthi
    have hct : 0 ≤ π 1 * π 2 - (π 1 + π 2 + π 0) * t := by
      have := (le_div_iff₀ hS_pos).mp hthi; nlinarith
    have hcq' : 0 ≤ π 1 * π 2 - (π 1 + π 2 + π 0) * q' 1 2 := by nlinarith
    rw [abs_of_nonneg hct]; rw [abs_of_nonneg hcq'] at hlow
    have hR_pos : 0 < Real.sqrt (π 1 * π 2 * (π 1 + π 0) * (π 2 + π 0)) :=
      Real.sqrt_pos.mpr (by positivity)
    exact lt_of_lt_of_le ((div_lt_div_iff_of_pos_right hR_pos).mpr (by nlinarith)) hlow
  · rw [h12] at hq'; rw [slem_oneBladeUpperWeights hπ t]; exact oneBladeUpper_optimal hπ t hq'

/-- No weight matrix with $q(1, 2) > \pi_1 \pi_2 / (\pi_1 + \pi_2 + \pi_3)$ is Pareto optimal. -/
theorem not_isParetoOptimal_of_gt_zeroCutoff {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin 3) (Fin 3) ℝ} (hgt : oneBladeZeroCutoff π < q 1 2) :
    ¬ IsParetoOptimal (m := 1) π q := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  have hS_pos : 0 < π 1 + π 2 + π 0 := by linarith
  let t0 : ℝ := oneBladeZeroCutoff π
  have hq0_feas := ((isFeasibleGivenFriends_def _ _ _).mp
    (oneBladeUpper_feasible hπ (oneBladeZeroCutoff_pos hπ).le
      (oneBladeZeroCutoff_lt_min hπ).le (oneBladeHighCutoff_lt_zeroCutoff hπ).le)).1
  have hs_zero : slem π (oneBladeUpperWeights π t0) = 0 := by
    rw [slem_oneBladeUpperWeights hπ t0, oneBladeUpperSlem_def]
    have hc0 : π 1 * π 2 - (π 1 + π 2 + π 0) * t0 = 0 := by
      dsimp [t0]; rw [oneBladeZeroCutoff_def]; field_simp [hS_pos.ne']; ring
    rw [hc0, abs_zero, zero_div]
  exact not_isParetoOptimal_of_zero_slem hπ hq0_feas hs_zero
    ((oneBladeUpperWeights_one_two π t0).symm ▸ hgt)

/-- Pareto optimality of `oneBladeLowerWeights π t` on its degree-constrained spectral validity
domain. -/
theorem isParetoOptimal_oneBladeLowerWeights {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) {t : ℝ}
    (ht0 : 0 ≤ t) (hthi : t ≤ oneBladeHighCutoff π)
    (hq13 : 0 ≤ oneBladeLowerQ13 π t) (hq23 : 0 ≤ oneBladeLowerQ23 π t)
    (h1 : oneBladeLowerQ13 π t + t ≤ π 1) (h2 : oneBladeLowerQ23 π t + t ≤ π 2)
    (hneg : -oneBladeLowerSlem π t ≤ oneBladeLowerNegEig π t) :
    IsParetoOptimal (m := 1) π (oneBladeLowerWeights π t) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  have hB0_pos := oneBladeLowerB0_pos hπ
  have hfeas := ((isFeasibleGivenFriends_def _ _ _).mp
    (oneBladeLower_feasible hπ ht0 hq13 hq23 h1 h2)).1
  rw [oneBladeHighCutoff_def] at hthi
  have hslem := slem_oneBladeLowerWeights hπ hthi hneg
  have h12 := oneBladeLowerWeights_one_two π t
  refine isParetoOptimal_oneBlade_of_strict hπ hfeas (fun q' hq' hlt ↦ ?_) (fun q' hq' ↦ ?_)
  · rw [h12] at hlt
    have hlow := oneBladeLower_optimal hπ (q' 1 2) (isFeasibleGivenFriends_self hq')
    rw [hslem]
    have hlt_slem : oneBladeLowerSlem π t < oneBladeLowerSlem π (q' 1 2) := by
      rw [oneBladeLowerSlem_def, oneBladeLowerSlem_def, div_lt_div_iff_of_pos_right hB0_pos]
      nlinarith
    exact lt_of_lt_of_le hlt_slem hlow
  · rw [h12] at hq'; rw [hslem]; exact oneBladeLower_optimal hπ t hq'

/-! ### Symmetric Leaves Case ($\pi_1 = \pi_2$) -/

/-- When $\pi_1 = \pi_2$, `oneBladeHighCutoff π` simplifies to $(\pi_1 - \pi_3) / 2$. -/
theorem oneBladeHighCutoff_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2) :
    oneBladeHighCutoff π = (π 1 - π 0) / 2 := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  rw [oneBladeHighCutoff_def, ← heq]; field_simp; ring

/-- When $\pi_1 = \pi_2$, `oneBladeZeroCutoff π` simplifies to
$\pi_1^2 / (2 \pi_1 + \pi_3)$. -/
theorem oneBladeZeroCutoff_of_eq {π : Fin 3 → ℝ} (heq : π 1 = π 2) :
    oneBladeZeroCutoff π = π 1 ^ 2 / (2 * π 1 + π 0) := by
  rw [oneBladeZeroCutoff_def, ← heq]; ring_nf

/-- Strict ordering $(\pi_1 - \pi_3) / 2 < \pi_1^2 / (2 \pi_1 + \pi_3)$ for positive $\pi$. -/
theorem half_sub_lt_zeroCutoff_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2) :
    (π 1 - π 0) / 2 < π 1 ^ 2 / (2 * π 1 + π 0) := by
  simpa [oneBladeHighCutoff_of_eq hπ heq, oneBladeZeroCutoff_of_eq heq] using
    oneBladeHighCutoff_lt_zeroCutoff hπ

/-- Strict ordering $\pi_1^2 / (2 \pi_1 + \pi_3) < \pi_1$ for positive $\pi$. -/
theorem zeroCutoff_of_eq_lt {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) :
    π 1 ^ 2 / (2 * π 1 + π 0) < π 1 := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)

/-- When $\pi_1 = \pi_2$, `oneBladeLowerQ13 π t` simplifies to $\pi_3 / 2$. -/
theorem oneBladeLowerQ13_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2) (t : ℝ) :
    oneBladeLowerQ13 π t = π 0 / 2 := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  rw [oneBladeLowerQ13_def, oneBladeLowerB0_def, ← heq]; field_simp; ring

/-- When $\pi_1 = \pi_2$, `oneBladeLowerQ23 π t` simplifies to $\pi_3 / 2$. -/
theorem oneBladeLowerQ23_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2) (t : ℝ) :
    oneBladeLowerQ23 π t = π 0 / 2 := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  rw [oneBladeLowerQ23_def, oneBladeLowerB0_def, ← heq]; field_simp; ring

/-- When $\pi_1 = \pi_2$, `oneBladeLowerSlem π t` simplifies to
$(2 \pi_1 - \pi_3 - 4 t) / (2 \pi_1)$. -/
theorem oneBladeLowerSlem_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2) (t : ℝ) :
    oneBladeLowerSlem π t = (2 * π 1 - π 0 - 4 * t) / (2 * π 1) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  rw [oneBladeLowerSlem_def, oneBladeLowerB0_def, ← heq]; field_simp; ring

/-- When $\pi_1 = \pi_2$, `oneBladeLowerNegEig π t` simplifies to $-\pi_3 / (2 \pi_1)$. -/
theorem oneBladeLowerNegEig_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2)
    (t : ℝ) : oneBladeLowerNegEig π t = -π 0 / (2 * π 1) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  rw [oneBladeLowerNegEig_def, oneBladeLowerB0_def, ← heq]; field_simp; ring

/-- When $\pi_1 = \pi_2$, the spectral validity condition
`-oneBladeLowerSlem π t ≤ oneBladeLowerNegEig π t` holds iff $t \le (\pi_1 - \pi_3) / 2$. -/
theorem neg_oneBladeLowerSlem_le_negEig_of_eq_iff {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    (heq : π 1 = π 2) (t : ℝ) :
    -oneBladeLowerSlem π t ≤ oneBladeLowerNegEig π t ↔ t ≤ (π 1 - π 0) / 2 := by
  rw [oneBladeLowerSlem_of_eq hπ heq t, oneBladeLowerNegEig_of_eq hπ heq t, ← neg_div,
    div_le_div_iff_of_pos_right (by linarith [hπ.pos 1] : 0 < 2 * π 1)]
  constructor <;> intro h <;> linarith

/-- Feasibility of `oneBladeLowerWeights π t` for symmetric leaves on
$0 \le t \le (\pi_1 - \pi_3) / 2$. -/
theorem oneBladeLower_feasible_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2)
    {t : ℝ} (ht0 : 0 ≤ t) (hthi : t ≤ (π 1 - π 0) / 2) :
    IsFeasibleGivenFriends π ![t] (oneBladeLowerWeights π t) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  refine oneBladeLower_feasible hπ ht0 ?_ ?_ ?_ ?_
  · rw [oneBladeLowerQ13_of_eq hπ heq t]; linarith
  · rw [oneBladeLowerQ23_of_eq hπ heq t]; linarith
  · rw [oneBladeLowerQ13_of_eq hπ heq t]; linarith
  · rw [oneBladeLowerQ23_of_eq hπ heq t, ← heq]; linarith

/-- Exact SLEM of `oneBladeLowerWeights π t` for symmetric leaves when
$t \le (\pi_1 - \pi_3) / 2$. -/
theorem slem_oneBladeLowerWeights_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2)
    {t : ℝ} (hthi : t ≤ (π 1 - π 0) / 2) :
    slem π (oneBladeLowerWeights π t) = (2 * π 1 - π 0 - 4 * t) / (2 * π 1) := by
  have hle : t ≤ (π 1 * π 2 - π 0 ^ 2) / (2 * π 0 + π 1 + π 2) := by
    rw [← oneBladeHighCutoff_def, oneBladeHighCutoff_of_eq hπ heq]; exact hthi
  rw [slem_oneBladeLowerWeights hπ hle ((neg_oneBladeLowerSlem_le_negEig_of_eq_iff hπ heq t).mpr
    hthi), oneBladeLowerSlem_of_eq hπ heq t]

/-- Pareto optimality of `oneBladeLowerWeights π t` for symmetric leaves on
$0 \le t \le (\pi_1 - \pi_3) / 2$. -/
theorem isParetoOptimal_oneBladeLowerWeights_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    (heq : π 1 = π 2) {t : ℝ} (ht0 : 0 ≤ t) (hthi : t ≤ (π 1 - π 0) / 2) :
    IsParetoOptimal (m := 1) π (oneBladeLowerWeights π t) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  have hcut : t ≤ oneBladeHighCutoff π := by
    rw [oneBladeHighCutoff_of_eq hπ heq]; exact hthi
  refine isParetoOptimal_oneBladeLowerWeights hπ ht0 hcut ?_ ?_ ?_ ?_
    ((neg_oneBladeLowerSlem_le_negEig_of_eq_iff hπ heq t).mpr hthi)
  · rw [oneBladeLowerQ13_of_eq hπ heq t]; linarith
  · rw [oneBladeLowerQ23_of_eq hπ heq t]; linarith
  · rw [oneBladeLowerQ13_of_eq hπ heq t]; linarith
  · rw [oneBladeLowerQ23_of_eq hπ heq t, ← heq]; linarith

/-- Explicit formula for `oneBladeUpperQ13 π t`. -/
theorem oneBladeUpperQ13_of_eq (π : Fin 3 → ℝ) (t : ℝ) :
    oneBladeUpperQ13 π t = π 0 * (π 1 - t) / (π 1 + π 0) :=
  oneBladeUpperQ13_def π t

/-- When $\pi_1 = \pi_2$, `oneBladeUpperQ23 π t` equals $\pi_3 (\pi_1 - t) / (\pi_1 + \pi_3)$. -/
theorem oneBladeUpperQ23_of_eq {π : Fin 3 → ℝ} (heq : π 1 = π 2) (t : ℝ) :
    oneBladeUpperQ23 π t = π 0 * (π 1 - t) / (π 1 + π 0) := by
  rw [oneBladeUpperQ23_def, ← heq]

/-- When $\pi_1 = \pi_2$, `oneBladeUpperSlem π t` simplifies to
$|\pi_1^2 - (2 \pi_1 + \pi_3) t| / (\pi_1 (\pi_1 + \pi_3))$. -/
theorem oneBladeUpperSlem_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2)
    (t : ℝ) : oneBladeUpperSlem π t =
      |π 1 ^ 2 - (2 * π 1 + π 0) * t| / (π 1 * (π 1 + π 0)) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  rw [oneBladeUpperSlem_def, ← heq]
  have hnum : π 1 * π 1 - (π 1 + π 1 + π 0) * t = π 1 ^ 2 - (2 * π 1 + π 0) * t := by ring
  have hden : Real.sqrt (π 1 * π 1 * (π 1 + π 0) * (π 1 + π 0)) = π 1 * (π 1 + π 0) := by
    have hsq : π 1 * π 1 * (π 1 + π 0) * (π 1 + π 0) = (π 1 * (π 1 + π 0)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hnum, hden]

/-- Feasibility of `oneBladeUpperWeights π t` for symmetric leaves on
$(\pi_1 - \pi_3) / 2 \le t \le \pi_1$. -/
theorem oneBladeUpper_feasible_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2)
    {t : ℝ} (ht0 : 0 ≤ t) (htlo : (π 1 - π 0) / 2 ≤ t) (hthi : t ≤ π 1) :
    IsFeasibleGivenFriends π ![t] (oneBladeUpperWeights π t) := by
  have htmin : t ≤ min (π 1) (π 2) := by rw [← heq, min_self]; exact hthi
  have hlo : (π 1 * π 2 - π 0 ^ 2) / (2 * π 0 + π 1 + π 2) ≤ t := by
    rw [← oneBladeHighCutoff_def, oneBladeHighCutoff_of_eq hπ heq]; exact htlo
  exact oneBladeUpper_feasible hπ ht0 htmin hlo

/-- Exact SLEM of `oneBladeUpperWeights π t` for symmetric leaves. -/
theorem slem_oneBladeUpperWeights_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2)
    (t : ℝ) : slem π (oneBladeUpperWeights π t) =
      |π 1 ^ 2 - (2 * π 1 + π 0) * t| / (π 1 * (π 1 + π 0)) := by
  rw [slem_oneBladeUpperWeights hπ t, oneBladeUpperSlem_of_eq hπ heq t]

/-- Pareto optimality of `oneBladeUpperWeights π t` for symmetric leaves with $\pi_3 < \pi_1$ on
$(\pi_1 - \pi_3) / 2 \le t \le \pi_1^2 / (2 \pi_1 + \pi_3)$. -/
theorem isParetoOptimal_oneBladeUpperWeights_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    (heq : π 1 = π 2) (hlt : π 0 < π 1) {t : ℝ} (htlo : (π 1 - π 0) / 2 ≤ t)
    (hthi : t ≤ π 1 ^ 2 / (2 * π 1 + π 0)) :
    IsParetoOptimal (m := 1) π (oneBladeUpperWeights π t) := by
  have hsq : π 0 ^ 2 < π 1 * π 2 := by rw [← heq, ← sq]; nlinarith [hπ.pos 0, hπ.pos 1]
  have hlo' : oneBladeHighCutoff π ≤ t := by
    rw [oneBladeHighCutoff_of_eq hπ heq]; exact htlo
  have hhi' : t ≤ oneBladeZeroCutoff π := by
    rw [oneBladeZeroCutoff_of_eq heq]; exact hthi
  exact isParetoOptimal_oneBladeUpperWeights_of_sq_lt hπ hsq hlo' hhi'

/-- Continuity of the two SLEM formulas at the symmetric breakpoint $t = (\pi_1 - \pi_3) / 2$. -/
theorem oneBladeSlem_of_eq_breakpoint {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (heq : π 1 = π 2) :
    oneBladeLowerSlem π ((π 1 - π 0) / 2) = π 0 / (2 * π 1) ∧
      oneBladeUpperSlem π ((π 1 - π 0) / 2) = π 0 / (2 * π 1) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  constructor
  · rw [oneBladeLowerSlem_of_eq hπ heq]; field_simp [hp1.ne']; ring
  · rw [oneBladeUpperSlem_of_eq hπ heq]
    have hnum : π 1 ^ 2 - (2 * π 1 + π 0) * ((π 1 - π 0) / 2) = π 0 * (π 1 + π 0) / 2 := by
      ring
    rw [hnum, abs_of_nonneg (by positivity)]
    field_simp [hp1.ne', (by linarith : π 1 + π 0 ≠ 0)]

/-- Complete Pareto frontier characterization for symmetric leaves ($\pi_1 = \pi_2$) with
$\pi_3 < \pi_1$. -/
theorem image_paretoOptimal_oneBlade_of_eq {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    (heq : π 1 = π 2) (hlt : π 0 < π 1) :
    fmrmcWeightObj (m := 1) π '' {q | IsParetoOptimal (m := 1) π q} =
      (fun t ↦ fmrmcObjVec ((2 * π 1 - π 0 - 4 * t) / (2 * π 1)) ![t / π 1]) ''
        Set.Icc 0 ((π 1 - π 0) / 2) ∪
      (fun t ↦ fmrmcObjVec ((π 1 ^ 2 - (2 * π 1 + π 0) * t) / (π 1 * (π 1 + π 0)))
        ![t / π 1]) '' Set.Icc ((π 1 - π 0) / 2) (π 1 ^ 2 / (2 * π 1 + π 0)) := by
  classical
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  let C : ℝ := (π 1 - π 0) / 2
  let T : ℝ := π 1 ^ 2 / (2 * π 1 + π 0)
  have hC0 : 0 < C := by dsimp [C]; linarith
  have hCT : C < T := half_sub_lt_zeroCutoff_of_eq hπ heq
  let qOpt : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
    if t ≤ C then oneBladeLowerWeights π t else oneBladeUpperWeights π t
  let sOpt : ℝ → ℝ := fun t ↦
    if t ≤ C then (2 * π 1 - π 0 - 4 * t) / (2 * π 1)
    else (π 1 ^ 2 - (2 * π 1 + π 0) * t) / (π 1 * (π 1 + π 0))
  have hmain : fmrmcWeightObj (m := 1) π '' {q | IsParetoOptimal (m := 1) π q} =
      (fun t ↦ fmrmcObjVec (sOpt t) ![t / π 1]) '' Set.Icc 0 T := by
    refine image_paretoOptimal_oneBlade_of_cutoff qOpt sOpt T ?_ ?_ ?_ ?_ ?_
    · intro t; dsimp [qOpt]; split_ifs
      · exact oneBladeLowerWeights_one_two π t
      · exact oneBladeUpperWeights_one_two π t
    · intro t ht0 htT
      dsimp [qOpt]; split_ifs with htc
      · exact isParetoOptimal_oneBladeLowerWeights_of_eq hπ heq ht0 htc
      · exact isParetoOptimal_oneBladeUpperWeights_of_eq hπ heq hlt (le_of_not_ge htc) htT
    · intro t _ htT
      dsimp [qOpt, sOpt]; split_ifs with htc
      · exact slem_oneBladeLowerWeights_of_eq hπ heq htc
      · rw [slem_oneBladeUpperWeights_of_eq hπ heq t]
        have hc : 0 ≤ π 1 ^ 2 - (2 * π 1 + π 0) * t := by
          have := (le_div_iff₀ (by linarith : 0 < 2 * π 1 + π 0)).mp htT; nlinarith
        rw [abs_of_nonneg hc]
    · intro t _ htT q hq
      dsimp [sOpt]; split_ifs with htc
      · rw [← oneBladeLowerSlem_of_eq hπ heq t]; exact oneBladeLower_optimal hπ t hq
      · have hc : 0 ≤ π 1 ^ 2 - (2 * π 1 + π 0) * t := by
          have := (le_div_iff₀ (by linarith : 0 < 2 * π 1 + π 0)).mp htT; nlinarith
        have hup := oneBladeUpper_optimal hπ t hq
        rwa [oneBladeUpperSlem_of_eq hπ heq t, abs_of_nonneg hc] at hup
    · intro q _ hgt
      apply not_isParetoOptimal_of_gt_zeroCutoff hπ; rwa [oneBladeZeroCutoff_of_eq heq]
  have hIcc : Set.Icc 0 T = Set.Icc 0 C ∪ Set.Icc C T := by
    ext t; simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · intro ⟨h0, hT⟩
      by_cases htc : t ≤ C
      · exact Or.inl ⟨h0, htc⟩
      · exact Or.inr ⟨le_of_not_ge htc, hT⟩
    · rintro (⟨h0, htc⟩ | ⟨htc, hT⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hmain, hIcc, Set.image_union]
  congr 1
  · refine Set.image_congr fun t ht ↦ ?_; dsimp [sOpt]; simp only [ht.2, ↓reduceIte]
  · refine Set.image_congr fun t ht ↦ ?_; dsimp [sOpt]; split_ifs with htc
    · have hteq : t = C := le_antisymm htc ht.1
      subst hteq; congr 1
      have hbr := oneBladeSlem_of_eq_breakpoint hπ heq
      rw [oneBladeLowerSlem_of_eq hπ heq] at hbr
      rw [hbr.1]
      have hnum : π 1 ^ 2 - (2 * π 1 + π 0) * C = π 0 * (π 1 + π 0) / 2 := by dsimp [C]; ring
      rw [hnum]; field_simp [hp1.ne', (by linarith : π 1 + π 0 ≠ 0)]
    · rfl

/-- Complete Pareto frontier characterization for symmetric leaves ($\pi_1 = \pi_2$) with
$\pi_1 \le \pi_3$. -/
theorem image_paretoOptimal_oneBlade_of_eq_of_le {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    (heq : π 1 = π 2) (hle : π 1 ≤ π 0) :
    fmrmcWeightObj (m := 1) π '' {q | IsParetoOptimal (m := 1) π q} =
      (fun t ↦ fmrmcObjVec ((π 1 ^ 2 - (2 * π 1 + π 0) * t) / (π 1 * (π 1 + π 0)))
        ![t / π 1]) '' Set.Icc 0 (π 1 ^ 2 / (2 * π 1 + π 0)) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1
  have hsq : π 1 * π 2 ≤ π 0 ^ 2 := by rw [← heq, ← sq]; nlinarith
  rw [image_paretoOptimal_oneBlade_of_sq_ge hπ hsq, ← heq]
  have hnum : ∀ t : ℝ, π 1 * π 1 - (π 1 + π 1 + π 0) * t = π 1 ^ 2 - (2 * π 1 + π 0) * t :=
    fun t ↦ by ring
  have hden : Real.sqrt (π 1 * π 1 * (π 1 + π 0) * (π 1 + π 0)) = π 1 * (π 1 + π 0) := by
    have hsq' : π 1 * π 1 * (π 1 + π 0) * (π 1 + π 0) = (π 1 * (π 1 + π 0)) ^ 2 := by ring
    rw [hsq', Real.sqrt_sq (by positivity)]
  simp_rw [hnum, hden]
  have hcut : π 1 * π 1 / (π 1 + π 1 + π 0) = π 1 ^ 2 / (2 * π 1 + π 0) := by ring_nf
  rw [hcut]

/-! ### Example 3 ($\pi_1 = 2$, $\pi_2 = \pi_3 = 1$, i.e. `![1, 2, 1]`) -/

/-- Equilibrium weights $\pi = (1, 2, 1)$ on `Fin 3` (center weight `1`, leaves `2` and `1`). -/
def ex3Pi : Fin 3 → ℝ := ![1, 2, 1]

/-- Definitional formula for `ex3Pi`. -/
theorem ex3Pi_def : ex3Pi = ![1, 2, 1] := by rfl

@[simp, grind =] theorem ex3Pi_zero : ex3Pi 0 = 1 := by rfl

@[simp, grind =] theorem ex3Pi_one : ex3Pi 1 = 2 := by rfl

@[simp, grind =] theorem ex3Pi_two : ex3Pi 2 = 1 := by rfl

/-- `ex3Pi` is a positive distribution. -/
theorem isPositiveDist_ex3Pi : IsPositiveDist ex3Pi := by
  rw [isPositiveDist_def]; intro v; fin_cases v <;> norm_num

/-- Upper cutoff for `ex3Pi` equals $1/5$. -/
theorem oneBladeHighCutoff_ex3Pi : oneBladeHighCutoff ex3Pi = 1 / 5 := by
  rw [oneBladeHighCutoff_def]; simp; norm_num

/-- Zero-SLEM cutoff for `ex3Pi` equals $1/2$. -/
theorem oneBladeZeroCutoff_ex3Pi : oneBladeZeroCutoff ex3Pi = 1 / 2 := by
  rw [oneBladeZeroCutoff_def]; simp; norm_num

/-- Lower-regime spoke weight $q_{1,3}$ for `ex3Pi`. -/
theorem oneBladeLowerQ13_ex3Pi (t : ℝ) : oneBladeLowerQ13 ex3Pi t = (6 + 2 * t) / 11 := by
  rw [oneBladeLowerQ13_def, oneBladeLowerB0_def]; simp; ring

/-- Lower-regime spoke weight $q_{2,3}$ for `ex3Pi`. -/
theorem oneBladeLowerQ23_ex3Pi (t : ℝ) : oneBladeLowerQ23 ex3Pi t = (5 - 2 * t) / 11 := by
  rw [oneBladeLowerQ23_def, oneBladeLowerB0_def]; simp; ring

/-- Lower-regime SLEM for `ex3Pi`. -/
theorem oneBladeLowerSlem_ex3Pi (t : ℝ) : oneBladeLowerSlem ex3Pi t = (7 - 16 * t) / 11 := by
  rw [oneBladeLowerSlem_def, oneBladeLowerB0_def]; simp; ring

/-- Lower-regime negative eigenvalue for `ex3Pi`. -/
theorem oneBladeLowerNegEig_ex3Pi (t : ℝ) : oneBladeLowerNegEig ex3Pi t = (t - 8) / 22 := by
  rw [oneBladeLowerNegEig_def, oneBladeLowerB0_def]; simp; ring

/-- Feasibility of `oneBladeLowerWeights ex3Pi t` on $0 \le t \le 6 / 31$. -/
theorem ex3Low_feasible {t : ℝ} (ht0 : 0 ≤ t) (hthi : t ≤ 6 / 31) :
    IsFeasibleGivenFriends ex3Pi ![t] (oneBladeLowerWeights ex3Pi t) := by
  refine oneBladeLower_feasible isPositiveDist_ex3Pi ht0 ?_ ?_ ?_ ?_
  · rw [oneBladeLowerQ13_ex3Pi]; linarith
  · rw [oneBladeLowerQ23_ex3Pi]; linarith
  · rw [oneBladeLowerQ13_ex3Pi, ex3Pi_one]; linarith
  · rw [oneBladeLowerQ23_ex3Pi, ex3Pi_two]; linarith

/-- Exact SLEM of `oneBladeLowerWeights ex3Pi t` for $t \le 6 / 31$. -/
theorem slem_ex3Low {t : ℝ} (hthi : t ≤ 6 / 31) :
    slem ex3Pi (oneBladeLowerWeights ex3Pi t) = (7 - 16 * t) / 11 := by
  have hle : t ≤ (ex3Pi 1 * ex3Pi 2 - ex3Pi 0 ^ 2) / (2 * ex3Pi 0 + ex3Pi 1 + ex3Pi 2) := by
    rw [← oneBladeHighCutoff_def, oneBladeHighCutoff_ex3Pi]; linarith
  have hneg : -oneBladeLowerSlem ex3Pi t ≤ oneBladeLowerNegEig ex3Pi t := by
    rw [oneBladeLowerSlem_ex3Pi, oneBladeLowerNegEig_ex3Pi]; linarith
  rw [slem_oneBladeLowerWeights isPositiveDist_ex3Pi hle hneg, oneBladeLowerSlem_ex3Pi]

/-- Lower bound $(7 - 16 t) / 11 \le \mu(q)$ over all feasible weights with $q(1, 2) = t$. -/
theorem ex3Low_optimal (t : ℝ) {q : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : IsFeasibleGivenFriends ex3Pi ![t] q) : (7 - 16 * t) / 11 ≤ slem ex3Pi q := by
  rw [← oneBladeLowerSlem_ex3Pi t]
  exact oneBladeLower_optimal isPositiveDist_ex3Pi t hq

/-- Pareto optimality of `oneBladeLowerWeights ex3Pi t` on $0 \le t \le 6 / 31$. -/
theorem isParetoOptimal_ex3Low {t : ℝ} (ht0 : 0 ≤ t) (hthi : t ≤ 6 / 31) :
    IsParetoOptimal (m := 1) ex3Pi (oneBladeLowerWeights ex3Pi t) := by
  have hcut : t ≤ oneBladeHighCutoff ex3Pi := by rw [oneBladeHighCutoff_ex3Pi]; linarith
  have hneg : -oneBladeLowerSlem ex3Pi t ≤ oneBladeLowerNegEig ex3Pi t := by
    rw [oneBladeLowerSlem_ex3Pi, oneBladeLowerNegEig_ex3Pi]; linarith
  refine isParetoOptimal_oneBladeLowerWeights isPositiveDist_ex3Pi ht0 hcut ?_ ?_ ?_ ?_ hneg
  · rw [oneBladeLowerQ13_ex3Pi]; linarith
  · rw [oneBladeLowerQ23_ex3Pi]; linarith
  · rw [oneBladeLowerQ13_ex3Pi, ex3Pi_one]; linarith
  · rw [oneBladeLowerQ23_ex3Pi, ex3Pi_two]; linarith

/-- Middle-regime SLEM $\sqrt{18 t^2 - 8 t + 1}$ for $\pi = (1, 2, 1)$. -/
noncomputable def ex3MidSlem (t : ℝ) : ℝ := Real.sqrt (18 * t ^ 2 - 8 * t + 1)

/-- Middle-regime optimal weight matrix with $q_{1,3} = 3 t$, $q_{2,3} = 1 - 3 t$, and
$q_{1,2} = t$. -/
noncomputable def ex3MidWeights (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  oneBladeWeights (3 * t) (1 - 3 * t) t

/-- Definitional formula for `ex3MidSlem`. -/
theorem ex3MidSlem_def (t : ℝ) : ex3MidSlem t = Real.sqrt (18 * t ^ 2 - 8 * t + 1) := by rfl

/-- Definitional formula for `ex3MidWeights`. -/
theorem ex3MidWeights_def (t : ℝ) :
    ex3MidWeights t = oneBladeWeights (3 * t) (1 - 3 * t) t := by rfl

@[simp, grind =] theorem ex3MidWeights_one_two (t : ℝ) : ex3MidWeights t 1 2 = t := by
  rw [ex3MidWeights_def, oneBladeWeights_one_two]

private theorem ex3Mid_poly_pos (t : ℝ) : 0 < 18 * t ^ 2 - 8 * t + 1 := by
  have hid : 18 * t ^ 2 - 8 * t + 1 = 18 * (t - 2 / 9) ^ 2 + 1 / 9 := by ring
  rw [hid]; positivity

private theorem ex3MidSlem_pos (t : ℝ) : 0 < ex3MidSlem t := by
  rw [ex3MidSlem_def]; exact Real.sqrt_pos.mpr (ex3Mid_poly_pos t)

private theorem nonneg_of_add_pos_of_mul_nonneg {a b : ℝ} (hadd : 0 < a + b)
    (hmul : 0 ≤ a * b) : 0 ≤ a ∧ 0 ≤ b :=
  ⟨by nlinarith, by nlinarith⟩

private theorem ex3Mid_dual_id (t s q01 q02 : ℝ) (hs : s ^ 2 = 18 * t ^ 2 - 8 * t + 1) :
    ((27 * t ^ 2 - 1) - (36 * t - 7) * s) * ((12 * s ^ 2 + 4 * s) -
        (q01 * (3 - 12 * t + s) ^ 2 + 4 * q02 * (1 - 6 * t - s) ^ 2 + t * (-1 - 3 * s) ^ 2)) -
      ((27 * t ^ 2 - 1) + (36 * t - 7) * s) * ((12 * s ^ 2 - 4 * s) -
        (q01 * (3 - 12 * t - s) ^ 2 + 4 * q02 * (1 - 6 * t + s) ^ 2 + t * (-1 + 3 * s) ^ 2)) -
      s * (((27 * t ^ 2 - 1) - (36 * t - 7) * s) * (12 * s ^ 2 + 4 * s) +
        ((27 * t ^ 2 - 1) + (36 * t - 7) * s) * (12 * s ^ 2 - 4 * s)) =
      32 * (5 * t - 1) * (9 * t - 2) ^ 2 * (q01 + q02 - 1) * s := by
  have h0 : ((27 * t ^ 2 - 1) - (36 * t - 7) * s) * ((12 * s ^ 2 + 4 * s) -
        (q01 * (3 - 12 * t + s) ^ 2 + 4 * q02 * (1 - 6 * t - s) ^ 2 + t * (-1 - 3 * s) ^ 2)) -
      ((27 * t ^ 2 - 1) + (36 * t - 7) * s) * ((12 * s ^ 2 - 4 * s) -
        (q01 * (3 - 12 * t - s) ^ 2 + 4 * q02 * (1 - 6 * t + s) ^ 2 + t * (-1 + 3 * s) ^ 2)) -
      s * (((27 * t ^ 2 - 1) - (36 * t - 7) * s) * (12 * s ^ 2 + 4 * s) +
        ((27 * t ^ 2 - 1) + (36 * t - 7) * s) * (12 * s ^ 2 - 4 * s)) =
      2 * s * ((27 * t ^ 2 - 1) * (4 - 2 * q01 * (3 - 12 * t) + 8 * q02 * (1 - 6 * t) - 6 * t) -
        (36 * t - 7) * (12 * s ^ 2 - (q01 * ((3 - 12 * t) ^ 2 + s ^ 2) +
          4 * q02 * ((1 - 6 * t) ^ 2 + s ^ 2) + t * (1 + 9 * s ^ 2))) -
        (12 * (27 * t ^ 2 - 1) - 4 * (36 * t - 7)) * s ^ 2) := by ring
  rw [h0, hs]; ring

/-- Feasibility of `ex3MidWeights t` on $6 / 31 \le t \le 1 / 5$. -/
theorem ex3Mid_feasible {t : ℝ} (htlo : 6 / 31 ≤ t) (hthi : t ≤ 1 / 5) :
    IsFeasibleGivenFriends ex3Pi ![t] (ex3MidWeights t) := by
  rw [ex3MidWeights_def, isFeasibleGivenFriends_oneBladeWeights_iff]
  simp only [ex3Pi_zero, ex3Pi_one, ex3Pi_two]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Optimality of `ex3MidSlem t` over all feasible weights with $q(1, 2) = t$ when
$6 / 31 \le t \le 1 / 5$. -/
theorem ex3Mid_optimal {t : ℝ} (htlo : 6 / 31 ≤ t) (hthi : t ≤ 1 / 5)
    {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : IsFeasibleGivenFriends ex3Pi ![t] q) :
    ex3MidSlem t ≤ slem ex3Pi q := by
  let s : ℝ := ex3MidSlem t
  have hs_pos : 0 < s := ex3MidSlem_pos t
  have hs_sq : s ^ 2 = 18 * t ^ 2 - 8 * t + 1 := by
    dsimp [s]; rw [ex3MidSlem_def, Real.sq_sqrt (ex3Mid_poly_pos t).le]
  have hs_lb : 3 / 25 ≤ s ^ 2 := by
    have hdiff : s ^ 2 - 3 / 25 = (5 * t - 1) * (90 * t - 22) / 25 := by rw [hs_sq]; ring
    have hfac : 0 ≤ (5 * t - 1) * (90 * t - 22) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith only [hthi]) (by linarith only [hthi])
    linarith only [hdiff, hfac]
  have hs_gt : 1 / 3 < s := by nlinarith only [hs_pos, hs_lb]
  let v1 : Fin 3 → ℝ := ![2 - 9 * t, -(1 - 3 * t + s), 3 * t + 2 * s]
  let v2 : Fin 3 → ℝ := ![2 - 9 * t, -(1 - 3 * t - s), 3 * t - 2 * s]
  let A : ℝ := (27 * t ^ 2 - 1) - (36 * t - 7) * s
  let B : ℝ := (27 * t ^ 2 - 1) + (36 * t - 7) * s
  have hv1_orth : ∑ k : Fin 3, ex3Pi k * v1 k = 0 := by
    dsimp [v1]; rw [sum_pi_mul_vec3]; simp; ring
  have hv2_orth : ∑ k : Fin 3, ex3Pi k * v2 k = 0 := by
    dsimp [v2]; rw [sum_pi_mul_vec3]; simp; ring
  let n1 : ℝ := ∑ k : Fin 3, ex3Pi k * v1 k ^ 2
  let n2 : ℝ := ∑ k : Fin 3, ex3Pi k * v2 k ^ 2
  have hn1 : n1 = 12 * s ^ 2 + 4 * s := by
    dsimp [n1, v1]; rw [sum_pi_mul_sq_vec3]
    simp only [ex3Pi_zero, ex3Pi_one, ex3Pi_two, one_mul]
    have hid : (2 - 9 * t) ^ 2 + 2 * (-(1 - 3 * t + s)) ^ 2 + (3 * t + 2 * s) ^ 2 -
        (12 * s ^ 2 + 4 * s) = 6 * ((18 * t ^ 2 - 8 * t + 1) - s ^ 2) := by ring
    rw [hs_sq, sub_self, mul_zero] at hid; linarith only [hid]
  have hn2 : n2 = 12 * s ^ 2 - 4 * s := by
    dsimp [n2, v2]; rw [sum_pi_mul_sq_vec3]
    simp only [ex3Pi_zero, ex3Pi_one, ex3Pi_two, one_mul]
    have hid : (2 - 9 * t) ^ 2 + 2 * (-(1 - 3 * t - s)) ^ 2 + (3 * t - 2 * s) ^ 2 -
        (12 * s ^ 2 - 4 * s) = 6 * ((18 * t ^ 2 - 8 * t + 1) - s ^ 2) := by ring
    rw [hs_sq, sub_self, mul_zero] at hid; linarith only [hid]
  have hn2_pos : 0 < n2 := by rw [hn2]; nlinarith only [hs_gt]
  have hn2_le_n1 : n2 ≤ n1 := by rw [hn1, hn2]; linarith only [hs_pos]
  have ht_sq : 36 / 961 ≤ t ^ 2 := by nlinarith only [htlo]
  have hAB_pos : 0 < A + B := by dsimp [A, B]; linarith only [ht_sq]
  have hAB_prod : 0 ≤ A * B := by
    have hfac : A * B = -(9 * t - 2) ^ 3 * (31 * t - 6) := by
      dsimp [A, B]
      calc ((27 * t ^ 2 - 1) - (36 * t - 7) * s) * ((27 * t ^ 2 - 1) + (36 * t - 7) * s) =
            (27 * t ^ 2 - 1) ^ 2 - (36 * t - 7) ^ 2 * s ^ 2 := by ring
        _ = (27 * t ^ 2 - 1) ^ 2 - (36 * t - 7) ^ 2 * (18 * t ^ 2 - 8 * t + 1) := by rw [hs_sq]
        _ = -(9 * t - 2) ^ 3 * (31 * t - 6) := by ring
    rw [hfac]
    have hpow : 0 ≤ -(9 * t - 2) ^ 3 := by
      have h9 : 9 * t - 2 ≤ 0 := by linarith only [hthi]
      nlinarith only [h9, sq_nonneg (9 * t - 2)]
    exact mul_nonneg hpow (by linarith only [htlo])
  obtain ⟨hA_nonneg, hB_nonneg⟩ := nonneg_of_add_pos_of_mul_nonneg hAB_pos hAB_prod
  have hW_pos : 0 < A * n1 + B * n2 := by
    have h1 : A * n2 ≤ A * n1 := mul_le_mul_of_nonneg_left hn2_le_n1 hA_nonneg
    have h2 : 0 < (A + B) * n2 := mul_pos hAB_pos hn2_pos
    linarith only [h1, h2]
  have hq' := (isFeasibleGivenFriends_def _ _ _).mp hq
  have hbnds := isFeasibleFriendshipWeights_m1_bounds hq'.1
  have hq12 : q 1 2 = t := by
    have h := hq'.2 (0 : Fin 1); rwa [bladeLeft_eq_one, bladeRight_eq_two] at h
  let Q1 : ℝ := dotProduct v1 (symmLaplacian q *ᵥ v1)
  let Q2 : ℝ := dotProduct v2 (symmLaplacian q *ᵥ v2)
  have hQ1 : Q1 = q 0 1 * (3 - 12 * t + s) ^ 2 + 4 * q 0 2 * (1 - 6 * t - s) ^ 2 +
      t * (-1 - 3 * s) ^ 2 := by
    dsimp [Q1, v1]; rw [quad_symmLaplacian_vec3 hq'.1.isSymm, hq12]; ring
  have hQ2 : Q2 = q 0 1 * (3 - 12 * t - s) ^ 2 + 4 * q 0 2 * (1 - 6 * t + s) ^ 2 +
      t * (-1 + 3 * s) ^ 2 := by
    dsimp [Q2, v2]; rw [quad_symmLaplacian_vec3 hq'.1.isSymm, hq12]; ring
  have hid : A * (n1 - Q1) - B * (n2 - Q2) - s * (A * n1 + B * n2) =
      32 * (5 * t - 1) * (9 * t - 2) ^ 2 * (q 0 1 + q 0 2 - 1) * s := by
    dsimp [A, B]; rw [hn1, hn2, hQ1, hQ2]; exact ex3Mid_dual_id t s (q 0 1) (q 0 2) hs_sq
  have hrhs_nonneg : 0 ≤ 32 * (5 * t - 1) * (9 * t - 2) ^ 2 * (q 0 1 + q 0 2 - 1) * s := by
    have hq0_le : q 0 1 + q 0 2 - 1 ≤ 0 := by
      have := hbnds.2.2.2.1; rw [ex3Pi_zero] at this; linarith only [this]
    have h1 : 0 ≤ 32 * (5 * t - 1) * (q 0 1 + q 0 2 - 1) :=
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith only [hthi])) hq0_le
    have h2 : 0 ≤ (9 * t - 2) ^ 2 * s := mul_nonneg (sq_nonneg _) hs_pos.le
    calc 0 ≤ (32 * (5 * t - 1) * (q 0 1 + q 0 2 - 1)) * ((9 * t - 2) ^ 2 * s) :=
          mul_nonneg h1 h2
      _ = _ := by ring
  have hray := (slem_le_iff_rayleigh isPositiveDist_ex3Pi hq'.1.isSymm
    (slem_nonneg ex3Pi q)).mp le_rfl
  obtain ⟨hv1_lo, _⟩ := hray v1 hv1_orth
  obtain ⟨_, hv2_hi⟩ := hray v2 hv2_orth
  have h1 : n1 - Q1 ≤ slem ex3Pi q * n1 := by
    change (1 - slem ex3Pi q) * n1 ≤ Q1 at hv1_lo; linarith only [hv1_lo]
  have h2 : -(n2 - Q2) ≤ slem ex3Pi q * n2 := by
    change Q2 ≤ (1 + slem ex3Pi q) * n2 at hv2_hi; linarith only [hv2_hi]
  have hcomb : A * (n1 - Q1) - B * (n2 - Q2) ≤ slem ex3Pi q * (A * n1 + B * n2) := by
    have ha := mul_le_mul_of_nonneg_left h1 hA_nonneg
    have hb := mul_le_mul_of_nonneg_left h2 hB_nonneg
    linarith only [ha, hb]
  have hmul : s * (A * n1 + B * n2) ≤ slem ex3Pi q * (A * n1 + B * n2) := by
    linarith only [hid, hrhs_nonneg, hcomb]
  exact le_of_mul_le_mul_right hmul hW_pos

/-- Exact SLEM achieved by `ex3MidWeights t` on $6 / 31 \le t \le 1 / 5$. -/
theorem slem_ex3MidWeights {t : ℝ} (htlo : 6 / 31 ≤ t) (hthi : t ≤ 1 / 5) :
    slem ex3Pi (ex3MidWeights t) = ex3MidSlem t := by
  apply le_antisymm _ (ex3Mid_optimal htlo hthi (ex3Mid_feasible htlo hthi))
  let s : ℝ := ex3MidSlem t
  have hs_pos : 0 < s := ex3MidSlem_pos t
  have hs_sq : s ^ 2 = 18 * t ^ 2 - 8 * t + 1 := by
    dsimp [s]; rw [ex3MidSlem_def, Real.sq_sqrt (ex3Mid_poly_pos t).le]
  rw [ex3MidWeights_def]
  refine slem_le_of_rayleigh_fin3 isPositiveDist_ex3Pi (oneBladeWeights_isSymm _ _ _)
    hs_pos.le fun x hx ↦ ?_
  have hx0 : x 0 = -(2 * x 1 + x 2) := by simp at hx; linarith
  let N : ℝ := ∑ v : Fin 3, ex3Pi v * x v ^ 2
  let Q : ℝ := dotProduct x (symmLaplacian (oneBladeWeights (3 * t) (1 - 3 * t) t) *ᵥ x)
  let a11m : ℝ := 16 * t + 6 * s - 2
  let a12m : ℝ := -4 * t + 2 * s + 2
  let a11p : ℝ := -16 * t + 6 * s + 2
  let a12p : ℝ := 4 * t + 2 * s - 2
  have ha11m_pos : 0 < a11m := by dsimp [a11m]; linarith only [htlo, hs_pos]
  have ha11p_pos : 0 < a11p := by
    have hdiff : (6 * s) ^ 2 - (16 * t - 2) ^ 2 = 8 * (7 * t - 2) ^ 2 := by
      rw [mul_pow, hs_sq]; ring
    have h7 : 0 < 8 * (7 * t - 2) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_neg (by linarith only [hthi] : 7 * t - 2 < 0))
    dsimp [a11p]; nlinarith only [hdiff, h7, sq_nonneg (16 * t - 2), hs_pos]
  have hid_m : a11m * (Q - (1 - s) * N) = (a11m * x 1 + a12m * x 2) ^ 2 := by
    dsimp [Q, N, a11m, a12m]
    rw [dotProduct_symmLaplacian_mulVec_fin3 (oneBladeWeights_isSymm _ _ _), sum_pi_mul_sq_fin3,
      hx0]
    simp only [oneBladeWeights_zero_one, oneBladeWeights_zero_two, oneBladeWeights_one_two,
      ex3Pi_zero, ex3Pi_one, ex3Pi_two]
    have h0 : (16 * t + 6 * s - 2) * ((3 * t * (-(2 * x 1 + x 2) - x 1) ^ 2 +
        (1 - 3 * t) * (-(2 * x 1 + x 2) - x 2) ^ 2 + t * (x 1 - x 2) ^ 2) -
        (1 - s) * (1 * (-(2 * x 1 + x 2)) ^ 2 + 2 * x 1 ^ 2 + 1 * x 2 ^ 2)) -
        ((16 * t + 6 * s - 2) * x 1 + (-4 * t + 2 * s + 2) * x 2) ^ 2 =
        8 * (s ^ 2 - (18 * t ^ 2 - 8 * t + 1)) * x 2 ^ 2 := by ring
    rw [hs_sq, sub_self, mul_zero, zero_mul] at h0; linarith only [h0]
  have hid_p : a11p * ((1 + s) * N - Q) = (a11p * x 1 + a12p * x 2) ^ 2 := by
    dsimp [Q, N, a11p, a12p]
    rw [dotProduct_symmLaplacian_mulVec_fin3 (oneBladeWeights_isSymm _ _ _), sum_pi_mul_sq_fin3,
      hx0]
    simp only [oneBladeWeights_zero_one, oneBladeWeights_zero_two, oneBladeWeights_one_two,
      ex3Pi_zero, ex3Pi_one, ex3Pi_two]
    have h0 : (-16 * t + 6 * s + 2) * ((1 + s) * (1 * (-(2 * x 1 + x 2)) ^ 2 + 2 * x 1 ^ 2 +
        1 * x 2 ^ 2) - (3 * t * (-(2 * x 1 + x 2) - x 1) ^ 2 +
        (1 - 3 * t) * (-(2 * x 1 + x 2) - x 2) ^ 2 + t * (x 1 - x 2) ^ 2)) -
        ((-16 * t + 6 * s + 2) * x 1 + (4 * t + 2 * s - 2) * x 2) ^ 2 =
        8 * (s ^ 2 - (18 * t ^ 2 - 8 * t + 1)) * x 2 ^ 2 := by ring
    rw [hs_sq, sub_self, mul_zero, zero_mul] at h0; linarith only [h0]
  exact ⟨nonneg_of_mul_nonneg_right (hid_m ▸ sq_nonneg _) ha11m_pos,
    nonneg_of_mul_nonneg_right (hid_p ▸ sq_nonneg _) ha11p_pos⟩

/-- Strict monotonicity of `ex3MidSlem` (decreasing) on $[6 / 31, 1 / 5]$. -/
theorem ex3MidSlem_strictAntiOn : StrictAntiOn ex3MidSlem (Set.Icc (6 / 31) (1 / 5)) := by
  intro t1 ht1 t2 ht2 hlt
  rw [ex3MidSlem_def, ex3MidSlem_def]
  refine Real.sqrt_lt_sqrt (ex3Mid_poly_pos t2).le ?_
  have hdiff : (18 * t1 ^ 2 - 8 * t1 + 1) - (18 * t2 ^ 2 - 8 * t2 + 1) =
      (t2 - t1) * (8 - 18 * (t1 + t2)) := by ring
  have hpos : 0 < (t2 - t1) * (8 - 18 * (t1 + t2)) :=
    mul_pos (sub_pos.mpr hlt) (by linarith [ht1.2, ht2.2])
  linarith

/-- Pareto optimality of `ex3MidWeights t` on $6 / 31 \le t \le 1 / 5$. -/
theorem isParetoOptimal_ex3MidWeights {t : ℝ} (htlo : 6 / 31 ≤ t) (hthi : t ≤ 1 / 5) :
    IsParetoOptimal (m := 1) ex3Pi (ex3MidWeights t) := by
  have hfeas := ((isFeasibleGivenFriends_def _ _ _).mp (ex3Mid_feasible htlo hthi)).1
  refine isParetoOptimal_oneBlade_of_strict isPositiveDist_ex3Pi hfeas
    (fun q' hq' hlt ↦ ?_) (fun q' hq' ↦ ?_)
  · rw [ex3MidWeights_one_two] at hlt
    rw [slem_ex3MidWeights htlo hthi]
    by_cases hcut : q' 1 2 ≤ 6 / 31
    · have hlow := ex3Low_optimal (q' 1 2) (isFeasibleGivenFriends_self hq')
      have hbr : ex3MidSlem (6 / 31) = 121 / 341 := by
        rw [ex3MidSlem_def]
        have hsq : 18 * (6 / 31 : ℝ) ^ 2 - 8 * (6 / 31) + 1 = (121 / 341) ^ 2 := by norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
      have hlow_cmp : (121 : ℝ) / 341 ≤ (7 - 16 * q' 1 2) / 11 := by linarith
      rcases eq_or_lt_of_le htlo with rfl | hstrict
      · have : (121 : ℝ) / 341 < (7 - 16 * q' 1 2) / 11 := by linarith
        linarith
      · have hsm : ex3MidSlem t < ex3MidSlem (6 / 31) :=
          ex3MidSlem_strictAntiOn ⟨le_rfl, by norm_num⟩ ⟨htlo, hthi⟩ hstrict
        linarith
    · have hlo' : 6 / 31 ≤ q' 1 2 := le_of_not_ge hcut
      have hhi' : q' 1 2 ≤ 1 / 5 := by linarith
      exact lt_of_lt_of_le (ex3MidSlem_strictAntiOn ⟨hlo', hhi'⟩ ⟨htlo, hthi⟩ hlt)
        (ex3Mid_optimal hlo' hhi' (isFeasibleGivenFriends_self hq'))
  · rw [ex3MidWeights_one_two] at hq'
    rw [slem_ex3MidWeights htlo hthi]
    exact ex3Mid_optimal htlo hthi hq'

/-- Upper-regime spoke weight $q_{1,3}$ for `ex3Pi`. -/
theorem oneBladeUpperQ13_ex3Pi (t : ℝ) : oneBladeUpperQ13 ex3Pi t = (2 - t) / 3 := by
  rw [oneBladeUpperQ13_def]; simp; ring

/-- Upper-regime spoke weight $q_{2,3}$ for `ex3Pi`. -/
theorem oneBladeUpperQ23_ex3Pi (t : ℝ) : oneBladeUpperQ23 ex3Pi t = (1 - t) / 2 := by
  rw [oneBladeUpperQ23_def]; simp; ring

/-- Upper-regime SLEM formula for `ex3Pi`. -/
theorem oneBladeUpperSlem_ex3Pi (t : ℝ) :
    oneBladeUpperSlem ex3Pi t = |1 - 2 * t| / Real.sqrt 3 := by
  rw [oneBladeUpperSlem_def]; simp only [ex3Pi_zero, ex3Pi_one, ex3Pi_two]
  have h1 : (2 : ℝ) * 1 - (2 + 1 + 1) * t = 2 * (1 - 2 * t) := by ring
  have h2 : Real.sqrt ((2 : ℝ) * 1 * (2 + 1) * (1 + 1)) = 2 * Real.sqrt 3 := by
    have : (2 : ℝ) * 1 * (2 + 1) * (1 + 1) = 2 ^ 2 * 3 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h1, h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Feasibility of `oneBladeUpperWeights ex3Pi t` on $1 / 5 \le t \le 1 / 2$. -/
theorem ex3High_feasible {t : ℝ} (htlo : 1 / 5 ≤ t) (hthi : t ≤ 1 / 2) :
    IsFeasibleGivenFriends ex3Pi ![t] (oneBladeUpperWeights ex3Pi t) := by
  refine oneBladeUpper_feasible isPositiveDist_ex3Pi (by linarith) ?_ ?_
  · rw [ex3Pi_one, ex3Pi_two, min_eq_right (by norm_num : (1 : ℝ) ≤ 2)]; linarith
  · rw [← oneBladeHighCutoff_def, oneBladeHighCutoff_ex3Pi]; exact htlo

/-- Exact SLEM of `oneBladeUpperWeights ex3Pi t` for $t \le 1 / 2$. -/
theorem slem_ex3High {t : ℝ} (hthi : t ≤ 1 / 2) :
    slem ex3Pi (oneBladeUpperWeights ex3Pi t) = (1 - 2 * t) / Real.sqrt 3 := by
  rw [slem_oneBladeUpperWeights isPositiveDist_ex3Pi t, oneBladeUpperSlem_ex3Pi,
    abs_of_nonneg (by linarith)]

/-- Lower bound $|1 - 2 t| / \sqrt{3} \le \mu(q)$ over all feasible weights with $q(1, 2) = t$. -/
theorem ex3High_optimal (t : ℝ) {q : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : IsFeasibleGivenFriends ex3Pi ![t] q) :
    |1 - 2 * t| / Real.sqrt 3 ≤ slem ex3Pi q := by
  rw [← oneBladeUpperSlem_ex3Pi t]; exact oneBladeUpper_optimal isPositiveDist_ex3Pi t hq

/-- Pareto optimality of `oneBladeUpperWeights ex3Pi t` on $1 / 5 \le t \le 1 / 2$. -/
theorem isParetoOptimal_ex3High {t : ℝ} (htlo : 1 / 5 ≤ t) (hthi : t ≤ 1 / 2) :
    IsParetoOptimal (m := 1) ex3Pi (oneBladeUpperWeights ex3Pi t) := by
  have hsq : ex3Pi 0 ^ 2 < ex3Pi 1 * ex3Pi 2 := by simp
  have hlo' : oneBladeHighCutoff ex3Pi ≤ t := by rw [oneBladeHighCutoff_ex3Pi]; exact htlo
  have hhi' : t ≤ oneBladeZeroCutoff ex3Pi := by rw [oneBladeZeroCutoff_ex3Pi]; exact hthi
  exact isParetoOptimal_oneBladeUpperWeights_of_sq_lt isPositiveDist_ex3Pi hsq hlo' hhi'

/-- No weight matrix for `ex3Pi` with $q(1, 2) > 1 / 2$ is Pareto optimal. -/
theorem not_isParetoOptimal_ex3_of_gt_half {q : Matrix (Fin 3) (Fin 3) ℝ} (hgt : 1 / 2 < q 1 2) :
    ¬ IsParetoOptimal (m := 1) ex3Pi q := by
  apply not_isParetoOptimal_of_gt_zeroCutoff isPositiveDist_ex3Pi
  rwa [oneBladeZeroCutoff_ex3Pi]

/-- Continuity at the lower breakpoint $t = 6 / 31$ (common SLEM $121 / 341 = 11 / 31$). -/
theorem ex3_breakpoint_low :
    oneBladeLowerSlem ex3Pi (6 / 31) = 121 / 341 ∧ ex3MidSlem (6 / 31) = 121 / 341 := by
  constructor
  · rw [oneBladeLowerSlem_ex3Pi]; norm_num
  · rw [ex3MidSlem_def]
    have hsq : 18 * (6 / 31 : ℝ) ^ 2 - 8 * (6 / 31) + 1 = (121 / 341) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]

/-- Continuity at the upper breakpoint $t = 1 / 5$ (common SLEM $\sqrt{3} / 5$). -/
theorem ex3_breakpoint_high :
    ex3MidSlem (1 / 5) = Real.sqrt 3 / 5 ∧
      oneBladeUpperSlem ex3Pi (1 / 5) = Real.sqrt 3 / 5 := by
  constructor
  · rw [ex3MidSlem_def]
    have hsq : 18 * (1 / 5 : ℝ) ^ 2 - 8 * (1 / 5) + 1 = 3 / 5 ^ 2 := by norm_num
    rw [hsq, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  · rw [oneBladeUpperSlem_ex3Pi, abs_of_nonneg (by norm_num)]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']; nlinarith

/-- Complete three-piece Pareto frontier in objective space for `ex3Pi`. -/
theorem image_paretoOptimal_ex3 :
    fmrmcWeightObj (m := 1) ex3Pi '' {q | IsParetoOptimal (m := 1) ex3Pi q} =
      (fun t ↦ fmrmcObjVec ((7 - 16 * t) / 11) ![t / 2]) '' Set.Icc 0 (6 / 31) ∪
      (fun t ↦ fmrmcObjVec (ex3MidSlem t) ![t / 2]) '' Set.Icc (6 / 31) (1 / 5) ∪
      (fun t ↦ fmrmcObjVec ((1 - 2 * t) / Real.sqrt 3) ![t / 2]) '' Set.Icc (1 / 5) (1 / 2) := by
  classical
  let qOpt : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
    if t ≤ 6 / 31 then oneBladeLowerWeights ex3Pi t
    else if t ≤ 1 / 5 then ex3MidWeights t
    else oneBladeUpperWeights ex3Pi t
  let sOpt : ℝ → ℝ := fun t ↦
    if t ≤ 6 / 31 then (7 - 16 * t) / 11
    else if t ≤ 1 / 5 then ex3MidSlem t
    else (1 - 2 * t) / Real.sqrt 3
  have hmain : fmrmcWeightObj (m := 1) ex3Pi '' {q | IsParetoOptimal (m := 1) ex3Pi q} =
      (fun t ↦ fmrmcObjVec (sOpt t) ![t / ex3Pi 1]) '' Set.Icc 0 (1 / 2) := by
    refine image_paretoOptimal_oneBlade_of_cutoff qOpt sOpt (1 / 2) ?_ ?_ ?_ ?_ ?_
    · intro t; dsimp [qOpt]; split_ifs
      · exact oneBladeLowerWeights_one_two ex3Pi t
      · exact ex3MidWeights_one_two t
      · exact oneBladeUpperWeights_one_two ex3Pi t
    · intro t ht0 ht2
      dsimp [qOpt]; split_ifs with h1 h2
      · exact isParetoOptimal_ex3Low ht0 h1
      · exact isParetoOptimal_ex3MidWeights (le_of_not_ge h1) h2
      · exact isParetoOptimal_ex3High (le_of_not_ge h2) ht2
    · intro t _ ht2
      dsimp [qOpt, sOpt]; split_ifs with h1 h2
      · exact slem_ex3Low h1
      · exact slem_ex3MidWeights (le_of_not_ge h1) h2
      · exact slem_ex3High ht2
    · intro t _ ht2 q hq
      dsimp [sOpt]; split_ifs with h1 h2
      · exact ex3Low_optimal t hq
      · exact ex3Mid_optimal (le_of_not_ge h1) h2 hq
      · have hup := ex3High_optimal t hq; rwa [abs_of_nonneg (by linarith)] at hup
    · intro q _ hgt; exact not_isParetoOptimal_ex3_of_gt_half hgt
  have hIcc : Set.Icc (0 : ℝ) (1 / 2) =
      Set.Icc 0 (6 / 31) ∪ Set.Icc (6 / 31) (1 / 5) ∪ Set.Icc (1 / 5) (1 / 2) := by
    ext t; simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · intro ⟨h0, h2⟩
      by_cases h1 : t ≤ 6 / 31
      · exact Or.inl (Or.inl ⟨h0, h1⟩)
      · by_cases h15 : t ≤ 1 / 5
        · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h15⟩)
        · exact Or.inr ⟨le_of_not_ge h15, h2⟩
    · rintro ((⟨h0, h1⟩ | ⟨h1, h15⟩) | ⟨h15, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hmain, hIcc, Set.image_union, Set.image_union]
  simp only [ex3Pi_one]
  congr 1
  · congr 1
    · refine Set.image_congr fun t ht ↦ ?_; dsimp [sOpt]; simp only [ht.2, ↓reduceIte]
    · refine Set.image_congr fun t ht ↦ ?_; dsimp [sOpt]; split_ifs with h1 h2
      · have hteq : t = 6 / 31 := le_antisymm h1 ht.1
        subst hteq
        have hbr := ex3_breakpoint_low
        rw [oneBladeLowerSlem_ex3Pi] at hbr; rw [hbr.1, hbr.2]
      · rfl
      · exact absurd ht.2 h2
  · refine Set.image_congr fun t ht ↦ ?_; dsimp [sOpt]; split_ifs with h1 h2
    · linarith [ht.1]
    · have hteq : t = 1 / 5 := le_antisymm h2 ht.1
      subst hteq
      have hbr := ex3_breakpoint_high
      rw [oneBladeUpperSlem_ex3Pi, abs_of_nonneg (by norm_num)] at hbr
      rw [hbr.1, hbr.2]
    · rfl

end Papers.arxiv_2501_02117
