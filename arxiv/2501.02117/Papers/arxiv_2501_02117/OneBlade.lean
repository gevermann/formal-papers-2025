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

public import Papers.arxiv_2501_02117.SpectralSlem
public import Mathlib.Data.Fin.VecNotation

/-!
# One-Blade Friendship Graph ($m = 1$): Sections 3.2.1–3.2.2, 4.3, and Fig. 2(a)

This module formalizes the general closed-form FMRMC analysis and Pareto frontier characterization
for the one-blade friendship graph $\mathcal{F}_1$ ($m = 1$, a triangle) in Saber Jafarizadeh,
*"Fastest mixing reversible Markov chain on friendship graph: Trade-off between transition
probabilities among friends and convergence rate"* (arXiv:2501.02117v1) under standard Lean
axioms. The symmetric case ($\pi_1 = \pi_2$) and Example 3 are formalized in
`Papers.arxiv_2501_02117.OneBladeSymmAndExamples`.

## Vertex Indexing Correspondence for $m = 1$

Sections 3.2 and 4.3 of the source paper index the three vertices by $\{1, 2, 3\}$ with vertex $3$
as center and $\{1, 2\}$ as the friend pair. On our canonical `Fin (2 * 1 + 1)` (= `Fin 3`):
* `centerVertex 1 = 0` corresponds to the paper's central vertex $3$ ($\pi(0) = \pi_3$,
  $q(0, 1) = q_{1,3}$, $q(0, 2) = q_{2,3}$);
* `bladeLeft (0 : Fin 1) = 1` corresponds to the paper's first leaf $1$ ($\pi(1) = \pi_1$,
  $q(1, 2) = q_{1,2}$);
* `bladeRight (0 : Fin 1) = 2` corresponds to the paper's second leaf $2$ ($\pi(2) = \pi_2$).

## Main declarations

* `Papers.arxiv_2501_02117.oneBladeWeights`, `isFeasibleFriendshipWeights_oneBladeWeights_iff`,
  `isFeasibleGivenFriends_oneBladeWeights_iff`: edge-weight parameterization on `Fin 3`.
* `Papers.arxiv_2501_02117.oneBladeUpperQ13`, `oneBladeUpperQ23`, `oneBladeUpperSlem`,
  `oneBladeUpperWeights`, `oneBladeUpper_feasible`, `slem_oneBladeUpperWeights`,
  `oneBladeUpper_optimal`, `isParetoOptimal_oneBladeUpperWeights`,
  `not_isParetoOptimal_of_gt_upperFrontier`, `image_paretoOptimal_oneBlade_of_sq_ge`: upper
  regime and Pareto frontier for $\pi_3^2 \ge \pi_1 \pi_2$ (Fig. 2(a)) and upper range of
  $\pi_3^2 < \pi_1 \pi_2$.
* `Papers.arxiv_2501_02117.oneBladeLowerB0`, `oneBladeLowerQ13`, `oneBladeLowerQ23`,
  `oneBladeLowerSlem`, `oneBladeLowerNegEig`, `oneBladeLowerWeights`,
  `oneBladeLower_feasible`, `slem_oneBladeLowerWeights`, `oneBladeLower_optimal`: lower regime
  for $\pi_3^2 < \pi_1 \pi_2$.

## Source correspondence

* Section 3.2.1 (`\pi_3^2 > \pi_1 \pi_2`) and Fig. 2(a) (`\pi_3^2 \ge \pi_1 \pi_2`), Eqs.
  `(eq:201809151209-main-result)` and `(eq:201809151244-main-result)`: `oneBladeUpperQ13`,
  `oneBladeUpperQ23`, `oneBladeUpperSlem`, `oneBladeUpper_feasible`, `slem_oneBladeUpperWeights`,
  `oneBladeUpper_optimal`, `isParetoOptimal_oneBladeUpperWeights`,
  `image_paretoOptimal_oneBlade_of_sq_ge`.
* Section 3.2.2 (`\pi_3^2 < \pi_1 \pi_2`), Eq. `(eq:201809302893-main-result)`, and Section 4.3.1,
  Eqs. `(eq:201809151364)` and `(eq:201809151355)`: `oneBladeLowerB0`, `oneBladeLowerQ13`,
  `oneBladeLowerQ23`, `oneBladeLowerSlem`, `oneBladeLowerNegEig`, `oneBladeLower_feasible`,
  `slem_oneBladeLowerWeights`, `oneBladeLower_optimal`.

## Formalization Notes

None.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

/-! ### Three-Vertex Edge-Weight Parameterization and Quadratic Forms -/

/-- Symmetric edge-weight matrix on the one-blade friendship graph (`Fin 3`), where `0` is the
central vertex and `1`, `2` are the two friend vertices. -/
def oneBladeWeights (q13 q23 q12 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, q13, q23; q13, 0, q12; q23, q12, 0]

/-- Definitional formula for `oneBladeWeights`. -/
theorem oneBladeWeights_def (q13 q23 q12 : ℝ) :
    oneBladeWeights q13 q23 q12 = !![0, q13, q23; q13, 0, q12; q23, q12, 0] := by rfl

@[simp, grind =] theorem oneBladeWeights_zero_zero (q13 q23 q12 : ℝ) :
    oneBladeWeights q13 q23 q12 0 0 = 0 := by rfl

@[simp, grind =] theorem oneBladeWeights_zero_one (q13 q23 q12 : ℝ) :
    oneBladeWeights q13 q23 q12 0 1 = q13 := by rfl

@[simp, grind =] theorem oneBladeWeights_zero_two (q13 q23 q12 : ℝ) :
    oneBladeWeights q13 q23 q12 0 2 = q23 := by rfl

@[simp, grind =] theorem oneBladeWeights_one_zero (q13 q23 q12 : ℝ) :
    oneBladeWeights q13 q23 q12 1 0 = q13 := by rfl

@[simp, grind =] theorem oneBladeWeights_one_one (q13 q23 q12 : ℝ) :
    oneBladeWeights q13 q23 q12 1 1 = 0 := by rfl

@[simp, grind =] theorem oneBladeWeights_one_two (q13 q23 q12 : ℝ) :
    oneBladeWeights q13 q23 q12 1 2 = q12 := by rfl

@[simp, grind =] theorem oneBladeWeights_two_zero (q13 q23 q12 : ℝ) :
    oneBladeWeights q13 q23 q12 2 0 = q23 := by rfl

@[simp, grind =] theorem oneBladeWeights_two_one (q13 q23 q12 : ℝ) :
    oneBladeWeights q13 q23 q12 2 1 = q12 := by rfl

@[simp, grind =] theorem oneBladeWeights_two_two (q13 q23 q12 : ℝ) :
    oneBladeWeights q13 q23 q12 2 2 = 0 := by rfl

/-- `oneBladeWeights q13 q23 q12` is symmetric. -/
theorem oneBladeWeights_isSymm (q13 q23 q12 : ℝ) : (oneBladeWeights q13 q23 q12).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem bladeLeft_eq_one (i : Fin 1) : bladeLeft i = 1 := by fin_cases i; rfl

private theorem bladeRight_eq_two (i : Fin 1) : bladeRight i = 2 := by fin_cases i; rfl

private theorem sum_fin3_eq {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three, add_assoc]

private theorem sum_filter_ne_fin3 (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ k with k ≠ i, f k) =
      if i = 0 then f 1 + f 2 else if i = 1 then f 0 + f 2 else f 0 + f 1 := by
  rw [Finset.sum_filter, sum_fin3_eq]
  fin_cases i <;> simp [add_comm]

/-- Exact feasibility characterization for `oneBladeWeights q13 q23 t` on the one-blade
friendship graph. -/
theorem isFeasibleFriendshipWeights_oneBladeWeights_iff (π : Fin 3 → ℝ) (q13 q23 t : ℝ) :
    IsFeasibleFriendshipWeights (m := 1) π (oneBladeWeights q13 q23 t) ↔
      0 ≤ q13 ∧ 0 ≤ q23 ∧ 0 ≤ t ∧ q13 + q23 ≤ π 0 ∧ q13 + t ≤ π 1 ∧ q23 + t ≤ π 2 := by
  constructor
  · intro h
    have hnn := h.nonneg; have hsum := h.sum_le_pi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hnn 0 1
    · simpa using hnn 0 2
    · simpa using hnn 1 2
    · have h0 := hsum 0; rw [sum_filter_ne_fin3] at h0; simpa using h0
    · have h1 := hsum 1; rw [sum_filter_ne_fin3] at h1; simpa using h1
    · have h2 := hsum 2; rw [sum_filter_ne_fin3] at h2; simpa using h2
  · rintro ⟨hq13, hq23, ht, h0, h1, h2⟩
    refine ⟨oneBladeWeights_isSymm q13 q23 t, fun i j ↦ ?_, fun i j hnadj ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [*]
    · have hij : i = j := by
        by_contra hne
        fin_cases i <;> fin_cases j
        · exact hne rfl
        · exact hnadj ((friendshipGraph_adj_iff _ _).mpr
            (Or.inl (isSpokeEdge_center_bladeLeft (0 : Fin 1))))
        · exact hnadj ((friendshipGraph_adj_iff _ _).mpr
            (Or.inl (isSpokeEdge_center_bladeRight (0 : Fin 1))))
        · exact hnadj ((friendshipGraph_adj_iff _ _).mpr
            (Or.inl (isSpokeEdge_symm (isSpokeEdge_center_bladeLeft (0 : Fin 1)))))
        · exact hne rfl
        · exact hnadj ((friendshipGraph_adj_iff _ _).mpr
            (Or.inr (isFriendEdge_bladeLeft_bladeRight (0 : Fin 1))))
        · exact hnadj ((friendshipGraph_adj_iff _ _).mpr
            (Or.inl (isSpokeEdge_symm (isSpokeEdge_center_bladeRight (0 : Fin 1)))))
        · exact hnadj ((friendshipGraph_adj_iff _ _).mpr
            (Or.inr (isFriendEdge_bladeRight_bladeLeft (0 : Fin 1))))
        · exact hne rfl
      subst hij; fin_cases i <;> simp
    · rw [sum_filter_ne_fin3]; fin_cases i <;> simp [*]

/-- Exact feasibility characterization for `oneBladeWeights q13 q23 t` with fixed friend weight
`t`. -/
theorem isFeasibleGivenFriends_oneBladeWeights_iff (π : Fin 3 → ℝ) (q13 q23 t : ℝ) :
    IsFeasibleGivenFriends π ![t] (oneBladeWeights q13 q23 t) ↔
      0 ≤ q13 ∧ 0 ≤ q23 ∧ 0 ≤ t ∧ q13 + q23 ≤ π 0 ∧ q13 + t ≤ π 1 ∧ q23 + t ≤ π 2 := by
  rw [isFeasibleGivenFriends_def, isFeasibleFriendshipWeights_oneBladeWeights_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ ?_⟩⟩
  fin_cases i; rw [bladeLeft_eq_one, bladeRight_eq_two, oneBladeWeights_one_two]; rfl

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

private theorem isFeasibleGivenFriends_m1_eq {π : Fin 3 → ℝ} {t : ℝ}
    {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : IsFeasibleGivenFriends π ![t] q) :
    q 1 2 = t := by
  have h := ((isFeasibleGivenFriends_def _ _ _).mp hq).2 (0 : Fin 1)
  rwa [bladeLeft_eq_one, bladeRight_eq_two] at h

private theorem isFeasibleGivenFriends_self {π : Fin 3 → ℝ} {q : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : IsFeasibleFriendshipWeights (m := 1) π q) :
    IsFeasibleGivenFriends π ![q 1 2] q :=
  (isFeasibleGivenFriends_def _ _ _).mpr
    ⟨hq, fun i ↦ by fin_cases i; rw [bladeLeft_eq_one, bladeRight_eq_two]; rfl⟩

private theorem dotProduct_symmLaplacian_mulVec_fin3 {q : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : q.IsSymm) (x : Fin 3 → ℝ) :
    dotProduct x (symmLaplacian q *ᵥ x) =
      q 0 1 * (x 0 - x 1) ^ 2 + q 0 2 * (x 0 - x 2) ^ 2 + q 1 2 * (x 1 - x 2) ^ 2 := by
  rw [dotProduct_symmLaplacian_mulVec hq x, sum_fin3_eq]
  simp only [sum_fin3_eq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add, add_zero]
  rw [hq.apply 1 0, hq.apply 2 0, hq.apply 2 1]
  ring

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
    (a b c : ℝ) :
    dotProduct ![a, b, c] (symmLaplacian q *ᵥ ![a, b, c]) =
      q 0 1 * (a - b) ^ 2 + q 0 2 * (a - c) ^ 2 + q 1 2 * (b - c) ^ 2 := by
  rw [dotProduct_symmLaplacian_mulVec_fin3 hq]; rfl

private theorem slem_le_of_rayleigh_fin3 {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : q.IsSymm) {s : ℝ} (hs : 0 ≤ s)
    (hbound : ∀ x : Fin 3 → ℝ, π 0 * x 0 + π 1 * x 1 + π 2 * x 2 = 0 →
      0 ≤ dotProduct x (symmLaplacian q *ᵥ x) - (1 - s) * (∑ v : Fin 3, π v * x v ^ 2) ∧
        0 ≤ (1 + s) * (∑ v : Fin 3, π v * x v ^ 2) - dotProduct x (symmLaplacian q *ᵥ x)) :
    slem π q ≤ s := by
  rw [slem_le_iff_rayleigh hπ hq hs]
  intro x hx
  rw [sum_pi_mul_fin3] at hx
  obtain ⟨h1, h2⟩ := hbound x hx
  exact ⟨sub_nonneg.mp h1, sub_nonneg.mp h2⟩

private theorem quad_form_nonneg_of_disc {a b c x1 x2 : ℝ} (ha : 0 < a)
    (hdisc : a * c = b ^ 2) : 0 ≤ a * x1 ^ 2 + 2 * b * x1 * x2 + c * x2 ^ 2 := by
  refine nonneg_of_mul_nonneg_right ?_ ha
  have hid : a * (a * x1 ^ 2 + 2 * b * x1 * x2 + c * x2 ^ 2) = (a * x1 + b * x2) ^ 2 := by
    calc a * (a * x1 ^ 2 + 2 * b * x1 * x2 + c * x2 ^ 2) =
          (a * x1) ^ 2 + 2 * (a * x1) * (b * x2) + (a * c) * x2 ^ 2 := by ring
      _ = (a * x1 + b * x2) ^ 2 := by rw [hdisc]; ring
  rw [hid]; exact sq_nonneg _

private theorem fmrmcWeightObj_eq_of_eq {π : Fin 3 → ℝ} {q1 q2 : Matrix (Fin 3) (Fin 3) ℝ}
    (hs : slem π q1 = slem π q2) (hq12 : q1 1 2 = q2 1 2) :
    fmrmcWeightObj (m := 1) π q1 = fmrmcWeightObj (m := 1) π q2 := by
  rw [fmrmcWeightObj_def, fmrmcWeightObj_def, hs]
  congr 1; ext i; fin_cases i
  rw [bladeLeft_eq_one, bladeRight_eq_two, hq12]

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
  have hq12_le : q' 1 2 ≤ q0 1 2 := (div_le_div_iff_of_pos_right hp1).mp hdiv
  rcases eq_or_lt_of_le hq12_le with hq12_eq | hlt
  · have hfeas' : IsFeasibleGivenFriends π ![q0 1 2] q' := by
      have h := isFeasibleGivenFriends_self hq'; rwa [hq12_eq] at h
    exact fmrmcWeightObj_eq_of_eq (le_antisymm hle.1 (h_eq q' hfeas')) hq12_eq
  · exact absurd (h_lt q' hq' hlt) (not_lt.mpr hle.1)

private theorem not_isParetoOptimal_of_zero_slem {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    {q0 q : Matrix (Fin 3) (Fin 3) ℝ} (hq0 : IsFeasibleFriendshipWeights (m := 1) π q0)
    (hs0 : slem π q0 = 0) (hgt : q0 1 2 < q 1 2) :
    ¬ IsParetoOptimal (m := 1) π q := by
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
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨q, hpo, rfl⟩
    have hfeas := (isParetoOptimal_def (m := 1) π q).mp hpo |>.1
    have hbnds := isFeasibleFriendshipWeights_m1_bounds hfeas
    have hle : q 1 2 ≤ T := by
      by_contra hgt; exact hnot q hfeas (lt_of_not_ge hgt) hpo
    have hfeas_opt := (isParetoOptimal_def (m := 1) π (qOpt (q 1 2))).mp
      (hpo_t (q 1 2) hbnds.2.2.1 hle) |>.1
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

/-! ### Upper Region and Pareto Frontier for $\pi_3^2 \ge \pi_1 \pi_2$ -/

/-- Optimal edge weight $q_{1,3}$ in the upper regime. -/
noncomputable def oneBladeUpperQ13 (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  π 0 * (π 1 - t) / (π 1 + π 0)

/-- Optimal edge weight $q_{2,3}$ in the upper regime. -/
noncomputable def oneBladeUpperQ23 (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  π 0 * (π 2 - t) / (π 2 + π 0)

/-- Optimal SLEM in the upper regime. -/
noncomputable def oneBladeUpperSlem (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  |π 1 * π 2 - (π 1 + π 2 + π 0) * t| /
    Real.sqrt (π 1 * π 2 * (π 1 + π 0) * (π 2 + π 0))

/-- Optimal weight matrix in the upper regime. -/
noncomputable def oneBladeUpperWeights (π : Fin 3 → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  oneBladeWeights (oneBladeUpperQ13 π t) (oneBladeUpperQ23 π t) t

/-- Definitional formula for `oneBladeUpperQ13`. -/
theorem oneBladeUpperQ13_def (π : Fin 3 → ℝ) (t : ℝ) :
    oneBladeUpperQ13 π t = π 0 * (π 1 - t) / (π 1 + π 0) := by rfl

/-- Definitional formula for `oneBladeUpperQ23`. -/
theorem oneBladeUpperQ23_def (π : Fin 3 → ℝ) (t : ℝ) :
    oneBladeUpperQ23 π t = π 0 * (π 2 - t) / (π 2 + π 0) := by rfl

/-- Definitional formula for `oneBladeUpperSlem`. -/
theorem oneBladeUpperSlem_def (π : Fin 3 → ℝ) (t : ℝ) :
    oneBladeUpperSlem π t = |π 1 * π 2 - (π 1 + π 2 + π 0) * t| /
      Real.sqrt (π 1 * π 2 * (π 1 + π 0) * (π 2 + π 0)) := by rfl

/-- Definitional formula for `oneBladeUpperWeights`. -/
theorem oneBladeUpperWeights_def (π : Fin 3 → ℝ) (t : ℝ) :
    oneBladeUpperWeights π t =
      oneBladeWeights (oneBladeUpperQ13 π t) (oneBladeUpperQ23 π t) t := by rfl

/-- `oneBladeUpperSlem` is always nonnegative. -/
theorem oneBladeUpperSlem_nonneg (π : Fin 3 → ℝ) (t : ℝ) : 0 ≤ oneBladeUpperSlem π t := by
  rw [oneBladeUpperSlem_def]; exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Feasibility of `oneBladeUpperWeights π t` on the upper regime. -/
theorem oneBladeUpper_feasible {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) {t : ℝ}
    (ht0 : 0 ≤ t) (htmin : t ≤ min (π 1) (π 2))
    (htlo : (π 1 * π 2 - π 0 ^ 2) / (2 * π 0 + π 1 + π 2) ≤ t) :
    IsFeasibleGivenFriends π ![t] (oneBladeUpperWeights π t) := by
  rw [oneBladeUpperWeights_def, isFeasibleGivenFriends_oneBladeWeights_iff]
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  have ht1 : t ≤ π 1 := le_trans htmin (min_le_left _ _)
  have ht2 : t ≤ π 2 := le_trans htmin (min_le_right _ _)
  have hden1 : 0 < π 1 + π 0 := by linarith
  have hden2 : 0 < π 2 + π 0 := by linarith
  have hlo : π 1 * π 2 - π 0 ^ 2 ≤ t * (2 * π 0 + π 1 + π 2) :=
    (div_le_iff₀ (by linarith)).mp htlo
  refine ⟨?_, ?_, ht0, ?_, ?_, ?_⟩
  · rw [oneBladeUpperQ13_def]
    exact div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr ht1)) hden1.le
  · rw [oneBladeUpperQ23_def]
    exact div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr ht2)) hden2.le
  · rw [oneBladeUpperQ13_def, oneBladeUpperQ23_def,
      div_add_div _ _ hden1.ne' hden2.ne', div_le_iff₀ (mul_pos hden1 hden2)]
    nlinarith
  · rw [oneBladeUpperQ13_def, div_add' _ _ _ hden1.ne', div_le_iff₀ hden1]; nlinarith
  · rw [oneBladeUpperQ23_def, div_add' _ _ _ hden2.ne', div_le_iff₀ hden2]; nlinarith

/-- Feasibility of `oneBladeUpperWeights π t` for all $0 \le t \le \min\{\pi_1, \pi_2\}$ when
$\pi_0^2 \ge \pi_1 \pi_2$. -/
theorem oneBladeUpper_feasible_of_sq_ge {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    (hsq : π 1 * π 2 ≤ π 0 ^ 2) {t : ℝ} (ht0 : 0 ≤ t) (htmin : t ≤ min (π 1) (π 2)) :
    IsFeasibleGivenFriends π ![t] (oneBladeUpperWeights π t) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  have hlo : (π 1 * π 2 - π 0 ^ 2) / (2 * π 0 + π 1 + π 2) ≤ t :=
    le_trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (by linarith)) ht0
  exact oneBladeUpper_feasible hπ ht0 htmin hlo

/-- Universal lower bound on SLEM over all symmetric weight matrices on `Fin 3` with
`q 1 2 = t`. -/
theorem oneBladeUpperSlem_le_slem_of_isSymm {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (t : ℝ)
    {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : q.IsSymm) (hq12 : q 1 2 = t) :
    oneBladeUpperSlem π t ≤ slem π q := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  let A1 : ℝ := π 1 + π 0; let A2 : ℝ := π 2 + π 0
  have hA1 : 0 < A1 := by linarith
  have hA2 : 0 < A2 := by linarith
  let R : ℝ := Real.sqrt (π 1 * π 2 * A1 * A2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = π 1 * π 2 * A1 * A2 := Real.sq_sqrt (by positivity)
  let u : ℝ := Real.sqrt (A2 / π 1); let v : ℝ := Real.sqrt (A1 / π 2)
  have hu_sq : u ^ 2 = A2 / π 1 := Real.sq_sqrt (div_pos hA2 hp1).le
  have hv_sq : v ^ 2 = A1 / π 2 := Real.sq_sqrt (div_pos hA1 hp2).le
  have huv : π 1 * π 2 * u * v = R := by
    have hsq_eq : (π 1 * π 2 * u * v) ^ 2 = R ^ 2 := by
      calc (π 1 * π 2 * u * v) ^ 2 = π 1 ^ 2 * π 2 ^ 2 * u ^ 2 * v ^ 2 := by ring
        _ = π 1 ^ 2 * π 2 ^ 2 * (A2 / π 1) * (A1 / π 2) := by rw [hu_sq, hv_sq]
        _ = R ^ 2 := by rw [hR_sq]; field_simp [hp1.ne', hp2.ne']
    have hlhs : 0 ≤ π 1 * π 2 * u * v := by positivity
    nlinarith [sq_nonneg (π 1 * π 2 * u * v - R)]
  let xp : Fin 3 → ℝ := ![-(π 1 * u - π 2 * v) / π 0, u, -v]
  let xm : Fin 3 → ℝ := ![-(π 1 * u + π 2 * v) / π 0, u, v]
  have hxp_orth : ∑ k : Fin 3, π k * xp k = 0 := by
    dsimp [xp]; rw [sum_pi_mul_vec3]; field_simp [hp0.ne']; ring
  have hxm_orth : ∑ k : Fin 3, π k * xm k = 0 := by
    dsimp [xm]; rw [sum_pi_mul_vec3]; field_simp [hp0.ne']; ring
  have hA1A2_gt : π 1 * π 2 < A1 * A2 := by dsimp [A1, A2]; nlinarith
  let Dp : ℝ := A1 * A2 + π 1 * π 2 - 2 * R
  let Dm : ℝ := A1 * A2 + π 1 * π 2 + 2 * R
  have hDp_pos : 0 < Dp := by
    have hsq : (2 * R) ^ 2 < (A1 * A2 + π 1 * π 2) ^ 2 := by
      rw [mul_pow, hR_sq]; linarith [sq_pos_of_pos (sub_pos.mpr hA1A2_gt)]
    nlinarith [hR_pos, (by positivity : 0 < A1 * A2 + π 1 * π 2)]
  have hDm_pos : 0 < Dm := by positivity
  have hNxp : (∑ k : Fin 3, π k * xp k ^ 2) = 2 * (A1 * A2 - R) / π 0 := by
    dsimp [xp]; rw [sum_pi_mul_sq_vec3]
    have hx : π 0 * (-(π 1 * u - π 2 * v) / π 0) ^ 2 + π 1 * u ^ 2 + π 2 * (-v) ^ 2 =
        ((π 1 ^ 2 + π 0 * π 1) * u ^ 2 - 2 * (π 1 * π 2 * u * v) +
          (π 2 ^ 2 + π 0 * π 2) * v ^ 2) / π 0 := by field_simp [hp0.ne']; ring
    rw [hx, hu_sq, hv_sq, huv]; dsimp [A1, A2]; field_simp [hp0.ne', hp1.ne', hp2.ne']; ring
  have hNxm : (∑ k : Fin 3, π k * xm k ^ 2) = 2 * (A1 * A2 + R) / π 0 := by
    dsimp [xm]; rw [sum_pi_mul_sq_vec3]
    have hx : π 0 * (-(π 1 * u + π 2 * v) / π 0) ^ 2 + π 1 * u ^ 2 + π 2 * v ^ 2 =
        ((π 1 ^ 2 + π 0 * π 1) * u ^ 2 + 2 * (π 1 * π 2 * u * v) +
          (π 2 ^ 2 + π 0 * π 2) * v ^ 2) / π 0 := by field_simp [hp0.ne']; ring
    rw [hx, hu_sq, hv_sq, huv]; dsimp [A1, A2]; field_simp [hp0.ne', hp1.ne', hp2.ne']; ring
  let Lq : ℝ := A1 / π 1 * q 0 1 + A2 / π 2 * q 0 2
  have hQxp : dotProduct xp (symmLaplacian q *ᵥ xp) = Dp * Lq / π 0 ^ 2 + t * (u + v) ^ 2 := by
    dsimp [xp]; rw [quad_symmLaplacian_vec3 hq, hq12]
    have h1 : (-(π 1 * u - π 2 * v) / π 0 - u) ^ 2 = (A1 / π 1) * Dp / π 0 ^ 2 := by
      have h0 : (-(π 1 * u - π 2 * v) / π 0 - u) ^ 2 = (A1 ^ 2 * u ^ 2 -
          2 * A1 * (π 1 * π 2 * u * v) / π 1 + π 2 ^ 2 * v ^ 2) / π 0 ^ 2 := by
        dsimp [A1]; field_simp [hp0.ne', hp1.ne']; ring
      rw [h0, hu_sq, hv_sq, huv]; dsimp [Dp]; field_simp [hp0.ne', hp1.ne', hp2.ne']; ring
    have h2 : (-(π 1 * u - π 2 * v) / π 0 - -v) ^ 2 = (A2 / π 2) * Dp / π 0 ^ 2 := by
      have h0 : (-(π 1 * u - π 2 * v) / π 0 - -v) ^ 2 = (π 1 ^ 2 * u ^ 2 -
          2 * A2 * (π 1 * π 2 * u * v) / π 2 + A2 ^ 2 * v ^ 2) / π 0 ^ 2 := by
        dsimp [A2]; field_simp [hp0.ne', hp2.ne']; ring
      rw [h0, hu_sq, hv_sq, huv]; dsimp [Dp]; field_simp [hp0.ne', hp1.ne', hp2.ne']; ring
    rw [h1, h2]; dsimp [Lq]; ring
  have hQxm : dotProduct xm (symmLaplacian q *ᵥ xm) = Dm * Lq / π 0 ^ 2 + t * (u - v) ^ 2 := by
    dsimp [xm]; rw [quad_symmLaplacian_vec3 hq, hq12]
    have h1 : (-(π 1 * u + π 2 * v) / π 0 - u) ^ 2 = (A1 / π 1) * Dm / π 0 ^ 2 := by
      have h0 : (-(π 1 * u + π 2 * v) / π 0 - u) ^ 2 = (A1 ^ 2 * u ^ 2 +
          2 * A1 * (π 1 * π 2 * u * v) / π 1 + π 2 ^ 2 * v ^ 2) / π 0 ^ 2 := by
        dsimp [A1]; field_simp [hp0.ne', hp1.ne']; ring
      rw [h0, hu_sq, hv_sq, huv]; dsimp [Dm]; field_simp [hp0.ne', hp1.ne', hp2.ne']; ring
    have h2 : (-(π 1 * u + π 2 * v) / π 0 - v) ^ 2 = (A2 / π 2) * Dm / π 0 ^ 2 := by
      have h0 : (-(π 1 * u + π 2 * v) / π 0 - v) ^ 2 = (π 1 ^ 2 * u ^ 2 +
          2 * A2 * (π 1 * π 2 * u * v) / π 2 + A2 ^ 2 * v ^ 2) / π 0 ^ 2 := by
        dsimp [A2]; field_simp [hp0.ne', hp2.ne']; ring
      rw [h0, hu_sq, hv_sq, huv]; dsimp [Dm]; field_simp [hp0.ne', hp1.ne', hp2.ne']; ring
    rw [h1, h2]; dsimp [Lq]; ring
  let s := slem π q
  have hray := (slem_le_iff_rayleigh hπ hq (slem_nonneg π q)).mp le_rfl
  obtain ⟨hxp_lo, hxp_hi⟩ := hray xp hxp_orth
  obtain ⟨hxm_lo, hxm_hi⟩ := hray xm hxm_orth
  let S : ℝ := π 1 + π 2 + π 0
  have hS_pos : 0 < S := by linarith
  have hN_sub : Dm * (∑ k : Fin 3, π k * xp k ^ 2) - Dp * (∑ k : Fin 3, π k * xm k ^ 2) =
      4 * R * S := by
    rw [hNxp, hNxm]; dsimp [Dp, Dm, A1, A2, S]; field_simp [hp0.ne']; ring
  have hN_add : Dm * (∑ k : Fin 3, π k * xp k ^ 2) + Dp * (∑ k : Fin 3, π k * xm k ^ 2) =
      4 * A1 * A2 * S := by
    rw [hNxp, hNxm]
    have h0 : (Dm * (2 * (A1 * A2 - R) / π 0) + Dp * (2 * (A1 * A2 + R) / π 0)) -
        4 * A1 * A2 * S = 8 * (π 1 * π 2 * A1 * A2 - R ^ 2) / π 0 := by
      dsimp [Dp, Dm, A1, A2, S]; field_simp [hp0.ne']; ring
    rw [hR_sq, sub_self, mul_zero, zero_div] at h0; exact sub_eq_zero.mp h0
  have hQ_sub : Dm * dotProduct xp (symmLaplacian q *ᵥ xp) -
      Dp * dotProduct xm (symmLaplacian q *ᵥ xm) = 4 * R * t * S ^ 2 / (π 1 * π 2) := by
    rw [hQxp, hQxm]
    have h1 : Dm * (Dp * Lq / π 0 ^ 2 + t * (u + v) ^ 2) -
        Dp * (Dm * Lq / π 0 ^ 2 + t * (u - v) ^ 2) =
        t * (4 * R * (u ^ 2 + v ^ 2) + 4 * (A1 * A2 + π 1 * π 2) * (u * v)) := by
      dsimp [Dp, Dm]; ring
    have huv' : u * v = R / (π 1 * π 2) := by field_simp [hp1.ne', hp2.ne']; linarith
    rw [h1, hu_sq, hv_sq, huv']; dsimp [A1, A2, S]; field_simp [hp1.ne', hp2.ne']; ring
  have hRS_pos : 0 < 4 * R * S := by positivity
  have hp12_pos : 0 < π 1 * π 2 := mul_pos hp1 hp2
  have hdiv_cancel : π 1 * π 2 * (4 * R * t * S ^ 2 / (π 1 * π 2)) = 4 * R * t * S ^ 2 :=
    mul_div_cancel₀ _ hp12_pos.ne'
  rw [oneBladeUpperSlem_def]
  change |π 1 * π 2 - S * t| / R ≤ s
  rw [div_le_iff₀ hR_pos, abs_le]
  constructor
  · have hcomb1 := mul_le_mul_of_nonneg_left hxm_lo hDp_pos.le
    have hcomb2 := mul_le_mul_of_nonneg_left hxp_hi hDm_pos.le
    have hcomb : -(4 * R * S) - s * (4 * A1 * A2 * S) ≤ -(4 * R * t * S ^ 2 / (π 1 * π 2)) := by
      rw [← hN_sub, ← hN_add, ← hQ_sub]; linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hp12_pos.le
    have hfac : 4 * R * S * (-(π 1 * π 2 - S * t) - s * R) ≤ 0 := by
      have hid : π 1 * π 2 * (-(4 * R * S) - s * (4 * A1 * A2 * S)) =
          -4 * R * S * (π 1 * π 2) - 4 * S * R ^ 2 * s := by rw [hR_sq]; ring
      have hrhs : π 1 * π 2 * -(4 * R * t * S ^ 2 / (π 1 * π 2)) = -(4 * R * t * S ^ 2) := by
        rw [mul_neg, hdiv_cancel]
      linarith
    linarith [nonpos_of_mul_nonpos_right hfac hRS_pos]
  · have hcomb1 := mul_le_mul_of_nonneg_left hxp_lo hDm_pos.le
    have hcomb2 := mul_le_mul_of_nonneg_left hxm_hi hDp_pos.le
    have hcomb : 4 * R * S - s * (4 * A1 * A2 * S) ≤ 4 * R * t * S ^ 2 / (π 1 * π 2) := by
      rw [← hN_sub, ← hN_add, ← hQ_sub]; linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hp12_pos.le
    have hfac : 4 * R * S * (π 1 * π 2 - S * t - s * R) ≤ 0 := by
      have hid : π 1 * π 2 * (4 * R * S - s * (4 * A1 * A2 * S)) =
          4 * R * S * (π 1 * π 2) - 4 * S * R ^ 2 * s := by rw [hR_sq]; ring
      linarith
    linarith [nonpos_of_mul_nonpos_right hfac hRS_pos]

/-- Optimality of `oneBladeUpperSlem` over all feasible weight matrices with `q 1 2 = t`. -/
theorem oneBladeUpper_optimal {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (t : ℝ)
    {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : IsFeasibleGivenFriends π ![t] q) :
    oneBladeUpperSlem π t ≤ slem π q :=
  oneBladeUpperSlem_le_slem_of_isSymm hπ t ((isFeasibleGivenFriends_def _ _ _).mp hq).1.isSymm
    (isFeasibleGivenFriends_m1_eq hq)

/-- Exact SLEM achieved by `oneBladeUpperWeights π t`. -/
theorem slem_oneBladeUpperWeights {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (t : ℝ) :
    slem π (oneBladeUpperWeights π t) = oneBladeUpperSlem π t := by
  rw [oneBladeUpperWeights_def]
  apply le_antisymm _ (oneBladeUpperSlem_le_slem_of_isSymm hπ t
    (oneBladeWeights_isSymm _ _ _) rfl)
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  let A1 : ℝ := π 1 + π 0; let A2 : ℝ := π 2 + π 0
  have hA1 : 0 < A1 := by linarith
  have hA2 : 0 < A2 := by linarith
  let R : ℝ := Real.sqrt (π 1 * π 2 * A1 * A2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = π 1 * π 2 * A1 * A2 := Real.sq_sqrt (by positivity)
  let c : ℝ := π 1 * π 2 - (π 1 + π 2 + π 0) * t
  refine slem_le_of_rayleigh_fin3 hπ (oneBladeWeights_isSymm _ _ _)
    (oneBladeUpperSlem_nonneg π t) fun x hx ↦ ?_
  have hx0 : x 0 = -(π 1 * x 1 + π 2 * x 2) / π 0 := by field_simp [hp0.ne']; linarith
  let N : ℝ := ∑ v : Fin 3, π v * x v ^ 2
  let Q : ℝ := dotProduct x (symmLaplacian (oneBladeWeights (oneBladeUpperQ13 π t)
    (oneBladeUpperQ23 π t) t) *ᵥ x)
  have hQN : π 0 * (Q - N) =
      c * ((π 1 / A2) * x 1 ^ 2 + 2 * x 1 * x 2 + (π 2 / A1) * x 2 ^ 2) := by
    dsimp [Q, N]
    rw [dotProduct_symmLaplacian_mulVec_fin3 (oneBladeWeights_isSymm _ _ _), sum_pi_mul_sq_fin3]
    simp only [oneBladeWeights_zero_one, oneBladeWeights_zero_two, oneBladeWeights_one_two,
      oneBladeUpperQ13_def, oneBladeUpperQ23_def, hx0]
    dsimp [A1, A2, c]; field_simp [hp0.ne', hA1.ne', hA2.ne']; ring
  let Fminus : ℝ := (π 1 / A2) * (A1 * A2 - R) * x 1 ^ 2 +
    2 * (π 1 * π 2 - R) * x 1 * x 2 + (π 2 / A1) * (A1 * A2 - R) * x 2 ^ 2
  let Fplus : ℝ := (π 1 / A2) * (A1 * A2 + R) * x 1 ^ 2 +
    2 * (π 1 * π 2 + R) * x 1 * x 2 + (π 2 / A1) * (A1 * A2 + R) * x 2 ^ 2
  have hR_lt : R < A1 * A2 := by
    have hA1A2_gt : π 1 * π 2 < A1 * A2 := by dsimp [A1, A2]; nlinarith
    have hsq_lt : R ^ 2 < (A1 * A2) ^ 2 := by
      rw [hR_sq, mul_assoc, sq]; exact mul_lt_mul_of_pos_right hA1A2_gt (mul_pos hA1 hA2)
    nlinarith [hR_pos, mul_pos hA1 hA2]
  have hFm_nonneg : 0 ≤ Fminus := by
    refine quad_form_nonneg_of_disc (mul_pos (div_pos hp1 hA2) (sub_pos.mpr hR_lt)) ?_
    field_simp [hA1.ne', hA2.ne']
    have hdiff : A2 * A1 * (π 1 * π 2 - R) ^ 2 - π 1 * (A2 * A1 - R) ^ 2 * π 2 =
        (R ^ 2 - π 1 * π 2 * A1 * A2) * (A1 * A2 - π 1 * π 2) := by ring
    rw [hR_sq, sub_self, zero_mul] at hdiff
    linarith
  have hFp_nonneg : 0 ≤ Fplus := by
    refine quad_form_nonneg_of_disc (by positivity) ?_
    field_simp [hA1.ne', hA2.ne']
    have hdiff : A2 * A1 * (π 1 * π 2 + R) ^ 2 - π 1 * (A2 * A1 + R) ^ 2 * π 2 =
        (R ^ 2 - π 1 * π 2 * A1 * A2) * (A1 * A2 - π 1 * π 2) := by ring
    rw [hR_sq, sub_self, zero_mul] at hdiff
    linarith
  have hN_form : π 0 * N =
      π 1 * A1 * x 1 ^ 2 + 2 * π 1 * π 2 * x 1 * x 2 + π 2 * A2 * x 2 ^ 2 := by
    dsimp [N]; rw [sum_pi_mul_sq_fin3, hx0]; dsimp [A1, A2]; field_simp [hp0.ne']; ring
  have hid_minus : R * π 0 * ((c / R) * N - (Q - N)) = c * Fminus := by
    calc R * π 0 * ((c / R) * N - (Q - N)) = c * (π 0 * N) - R * (π 0 * (Q - N)) := by
          field_simp [hR_pos.ne']
      _ = c * Fminus := by rw [hN_form, hQN]; dsimp [Fminus]; field_simp [hA1.ne', hA2.ne']; ring
  have hid_plus : R * π 0 * ((c / R) * N + (Q - N)) = c * Fplus := by
    calc R * π 0 * ((c / R) * N + (Q - N)) = c * (π 0 * N) + R * (π 0 * (Q - N)) := by
          field_simp [hR_pos.ne']
      _ = c * Fplus := by rw [hN_form, hQN]; dsimp [Fplus]; field_simp [hA1.ne', hA2.ne']; ring
  have hRpi0 : 0 < R * π 0 := mul_pos hR_pos hp0
  have hs_eq : oneBladeUpperSlem π t = |c| / R := by rw [oneBladeUpperSlem_def]
  change 0 ≤ Q - (1 - oneBladeUpperSlem π t) * N ∧ 0 ≤ (1 + oneBladeUpperSlem π t) * N - Q
  rw [hs_eq]
  have h1 : Q - (1 - |c| / R) * N = (|c| / R) * N + (Q - N) := by ring
  have h2 : (1 + |c| / R) * N - Q = (|c| / R) * N - (Q - N) := by ring
  rw [h1, h2]
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc]
    exact ⟨nonneg_of_mul_nonneg_right (hid_plus ▸ mul_nonneg hc hFp_nonneg) hRpi0,
      nonneg_of_mul_nonneg_right (hid_minus ▸ mul_nonneg hc hFm_nonneg) hRpi0⟩
  · have hc_neg : c ≤ 0 := le_of_not_ge hc
    rw [abs_of_nonpos hc_neg]
    have hneg1 : R * π 0 * ((-c / R) * N + (Q - N)) = (-c) * Fminus := by
      have : R * π 0 * ((-c / R) * N + (Q - N)) = -(R * π 0 * ((c / R) * N - (Q - N))) := by
        ring
      rw [this, hid_minus]; ring
    have hneg2 : R * π 0 * ((-c / R) * N - (Q - N)) = (-c) * Fplus := by
      have : R * π 0 * ((-c / R) * N - (Q - N)) = -(R * π 0 * ((c / R) * N + (Q - N))) := by
        ring
      rw [this, hid_plus]; ring
    exact ⟨nonneg_of_mul_nonneg_right
        (hneg1 ▸ mul_nonneg (neg_nonneg.mpr hc_neg) hFm_nonneg) hRpi0,
      nonneg_of_mul_nonneg_right
        (hneg2 ▸ mul_nonneg (neg_nonneg.mpr hc_neg) hFp_nonneg) hRpi0⟩

/-- In the regime $\pi_0^2 \ge \pi_1 \pi_2$, every `oneBladeUpperWeights π t` with
$0 \le t \le \frac{\pi_1 \pi_2}{\pi_1 + \pi_2 + \pi_0}$ is Pareto optimal. -/
theorem isParetoOptimal_oneBladeUpperWeights {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    (hsq : π 1 * π 2 ≤ π 0 ^ 2) {t : ℝ} (ht0 : 0 ≤ t)
    (htmax : t ≤ π 1 * π 2 / (π 1 + π 2 + π 0)) :
    IsParetoOptimal (m := 1) π (oneBladeUpperWeights π t) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  have hS_pos : 0 < π 1 + π 2 + π 0 := by linarith
  have ht1 : t ≤ π 1 := le_trans htmax ((div_le_iff₀ hS_pos).mpr (by nlinarith))
  have ht2 : t ≤ π 2 := le_trans htmax ((div_le_iff₀ hS_pos).mpr (by nlinarith))
  have hfeas := (isFeasibleGivenFriends_def _ _ _).mp
    (oneBladeUpper_feasible_of_sq_ge hπ hsq ht0 (le_min ht1 ht2))
  have h12 : oneBladeUpperWeights π t 1 2 = t := by rw [oneBladeUpperWeights_def]; rfl
  refine isParetoOptimal_oneBlade_of_strict hπ hfeas.1 (fun q' hq' hlt ↦ ?_) (fun q' hq' ↦ ?_)
  · rw [h12] at hlt
    have hlow := oneBladeUpper_optimal hπ (q' 1 2) (isFeasibleGivenFriends_self hq')
    rw [slem_oneBladeUpperWeights hπ t]
    rw [oneBladeUpperSlem_def] at hlow ⊢
    have hct : 0 ≤ π 1 * π 2 - (π 1 + π 2 + π 0) * t := by
      have := (le_div_iff₀ hS_pos).mp htmax; nlinarith
    have hcq' : 0 ≤ π 1 * π 2 - (π 1 + π 2 + π 0) * q' 1 2 := by nlinarith
    rw [abs_of_nonneg hct]
    rw [abs_of_nonneg hcq'] at hlow
    have hR_pos : 0 < Real.sqrt (π 1 * π 2 * (π 1 + π 0) * (π 2 + π 0)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hlt_div : (π 1 * π 2 - (π 1 + π 2 + π 0) * t) /
        Real.sqrt (π 1 * π 2 * (π 1 + π 0) * (π 2 + π 0)) <
        (π 1 * π 2 - (π 1 + π 2 + π 0) * q' 1 2) /
          Real.sqrt (π 1 * π 2 * (π 1 + π 0) * (π 2 + π 0)) :=
      (div_lt_div_iff_of_pos_right hR_pos).mpr (by nlinarith)
    exact lt_of_lt_of_le hlt_div hlow
  · rw [h12] at hq'
    rw [slem_oneBladeUpperWeights hπ t]
    exact oneBladeUpper_optimal hπ t hq'

/-- When $\pi_0^2 \ge \pi_1 \pi_2$, no weight matrix with
$q(1, 2) > \frac{\pi_1 \pi_2}{\pi_1 + \pi_2 + \pi_0}$ is Pareto optimal. -/
theorem not_isParetoOptimal_of_gt_upperFrontier {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    (hsq : π 1 * π 2 ≤ π 0 ^ 2) {q : Matrix (Fin 3) (Fin 3) ℝ}
    (hgt : π 1 * π 2 / (π 1 + π 2 + π 0) < q 1 2) :
    ¬ IsParetoOptimal (m := 1) π q := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  have hS_pos : 0 < π 1 + π 2 + π 0 := by linarith
  let t0 : ℝ := π 1 * π 2 / (π 1 + π 2 + π 0)
  have ht0_nonneg : 0 ≤ t0 := div_nonneg (mul_pos hp1 hp2).le hS_pos.le
  have ht0_1 : t0 ≤ π 1 := (div_le_iff₀ hS_pos).mpr (by nlinarith)
  have ht0_2 : t0 ≤ π 2 := (div_le_iff₀ hS_pos).mpr (by nlinarith)
  have hq0_feas := ((isFeasibleGivenFriends_def _ _ _).mp
    (oneBladeUpper_feasible_of_sq_ge hπ hsq ht0_nonneg (le_min ht0_1 ht0_2))).1
  have hs_zero : slem π (oneBladeUpperWeights π t0) = 0 := by
    rw [slem_oneBladeUpperWeights hπ t0, oneBladeUpperSlem_def]
    have hc0 : π 1 * π 2 - (π 1 + π 2 + π 0) * t0 = 0 := by
      dsimp [t0]; field_simp [hS_pos.ne']; ring
    rw [hc0, abs_zero, zero_div]
  have h12 : oneBladeUpperWeights π t0 1 2 < q 1 2 := by
    rw [oneBladeUpperWeights_def, oneBladeWeights_one_two]; exact hgt
  exact not_isParetoOptimal_of_zero_slem hπ hq0_feas hs_zero h12

/-- Exact image of the Pareto frontier in objective space when $\pi_0^2 \ge \pi_1 \pi_2$. -/
theorem image_paretoOptimal_oneBlade_of_sq_ge {π : Fin 3 → ℝ} (hπ : IsPositiveDist π)
    (hsq : π 1 * π 2 ≤ π 0 ^ 2) :
    fmrmcWeightObj (m := 1) π '' {q | IsParetoOptimal (m := 1) π q} =
      (fun t ↦ fmrmcObjVec ((π 1 * π 2 - (π 1 + π 2 + π 0) * t) /
        Real.sqrt (π 1 * π 2 * (π 1 + π 0) * (π 2 + π 0))) ![t / π 1]) ''
        Set.Icc 0 (π 1 * π 2 / (π 1 + π 2 + π 0)) := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  have hS_pos : 0 < π 1 + π 2 + π 0 := by linarith
  let T : ℝ := π 1 * π 2 / (π 1 + π 2 + π 0)
  let sOpt : ℝ → ℝ := fun t ↦ (π 1 * π 2 - (π 1 + π 2 + π 0) * t) /
    Real.sqrt (π 1 * π 2 * (π 1 + π 0) * (π 2 + π 0))
  have hs_eq : ∀ t, t ≤ T → oneBladeUpperSlem π t = sOpt t := fun t ht ↦ by
    rw [oneBladeUpperSlem_def]
    have hc : 0 ≤ π 1 * π 2 - (π 1 + π 2 + π 0) * t := by
      have := (le_div_iff₀ hS_pos).mp ht; nlinarith
    rw [abs_of_nonneg hc]
  exact image_paretoOptimal_oneBlade_of_cutoff (oneBladeUpperWeights π) sOpt T
    (fun t ↦ by rw [oneBladeUpperWeights_def]; rfl)
    (fun t ht0 ht1 ↦ isParetoOptimal_oneBladeUpperWeights hπ hsq ht0 ht1)
    (fun t _ ht1 ↦ by rw [slem_oneBladeUpperWeights hπ t, hs_eq t ht1])
    (fun t _ ht1 q hq ↦ by rw [← hs_eq t ht1]; exact oneBladeUpper_optimal hπ t hq)
    (fun q _ hgt ↦ not_isParetoOptimal_of_gt_upperFrontier hπ hsq hgt)

/-! ### Lower Region for $\pi_3^2 < \pi_1 \pi_2$ -/

/-- Denominator constant $B_0 = 4 \pi_1 \pi_2 + \pi_3 (\pi_1 + \pi_2)$ in the lower regime. -/
def oneBladeLowerB0 (π : Fin 3 → ℝ) : ℝ := 4 * π 1 * π 2 + π 0 * (π 1 + π 2)

/-- Optimal edge weight $q_{1,3}$ in the lower regime. -/
noncomputable def oneBladeLowerQ13 (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (π 1 * π 0 * (2 * π 2 + π 0 + 2 * t) - 2 * π 2 * π 0 * t) / oneBladeLowerB0 π

/-- Optimal edge weight $q_{2,3}$ in the lower regime. -/
noncomputable def oneBladeLowerQ23 (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (π 2 * π 0 * (2 * π 1 + π 0 + 2 * t) - 2 * π 1 * π 0 * t) / oneBladeLowerB0 π

/-- Optimal SLEM in the lower regime. -/
noncomputable def oneBladeLowerSlem (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (4 * π 1 * π 2 - π 0 ^ 2 - 4 * t * (π 1 + π 2 + π 0)) / oneBladeLowerB0 π

/-- Second non-stationary eigenvalue in the lower regime. -/
noncomputable def oneBladeLowerNegEig (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  π 0 * (-π 0 * π 1 * π 2 - π 1 ^ 2 * π 2 + π 1 ^ 2 * t - π 1 * π 2 ^ 2 -
    2 * π 1 * π 2 * t + π 2 ^ 2 * t) / (π 1 * π 2 * oneBladeLowerB0 π)

/-- Optimal weight matrix in the lower regime. -/
noncomputable def oneBladeLowerWeights (π : Fin 3 → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  oneBladeWeights (oneBladeLowerQ13 π t) (oneBladeLowerQ23 π t) t

/-- Definitional formula for `oneBladeLowerB0`. -/
theorem oneBladeLowerB0_def (π : Fin 3 → ℝ) :
    oneBladeLowerB0 π = 4 * π 1 * π 2 + π 0 * (π 1 + π 2) := by rfl

/-- Definitional formula for `oneBladeLowerQ13`. -/
theorem oneBladeLowerQ13_def (π : Fin 3 → ℝ) (t : ℝ) : oneBladeLowerQ13 π t =
    (π 1 * π 0 * (2 * π 2 + π 0 + 2 * t) - 2 * π 2 * π 0 * t) / oneBladeLowerB0 π := by rfl

/-- Definitional formula for `oneBladeLowerQ23`. -/
theorem oneBladeLowerQ23_def (π : Fin 3 → ℝ) (t : ℝ) : oneBladeLowerQ23 π t =
    (π 2 * π 0 * (2 * π 1 + π 0 + 2 * t) - 2 * π 1 * π 0 * t) / oneBladeLowerB0 π := by rfl

/-- Definitional formula for `oneBladeLowerSlem`. -/
theorem oneBladeLowerSlem_def (π : Fin 3 → ℝ) (t : ℝ) : oneBladeLowerSlem π t =
    (4 * π 1 * π 2 - π 0 ^ 2 - 4 * t * (π 1 + π 2 + π 0)) / oneBladeLowerB0 π := by rfl

/-- Definitional formula for `oneBladeLowerNegEig`. -/
theorem oneBladeLowerNegEig_def (π : Fin 3 → ℝ) (t : ℝ) : oneBladeLowerNegEig π t =
    π 0 * (-π 0 * π 1 * π 2 - π 1 ^ 2 * π 2 + π 1 ^ 2 * t - π 1 * π 2 ^ 2 -
      2 * π 1 * π 2 * t + π 2 ^ 2 * t) / (π 1 * π 2 * oneBladeLowerB0 π) := by rfl

/-- Definitional formula for `oneBladeLowerWeights`. -/
theorem oneBladeLowerWeights_def (π : Fin 3 → ℝ) (t : ℝ) :
    oneBladeLowerWeights π t =
      oneBladeWeights (oneBladeLowerQ13 π t) (oneBladeLowerQ23 π t) t := by rfl

/-- Positivity of $B_0$ for any positive equilibrium distribution. -/
theorem oneBladeLowerB0_pos {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) : 0 < oneBladeLowerB0 π := by
  rw [oneBladeLowerB0_def]
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  positivity

/-- The spoke weights in the lower regime saturate the central vertex capacity:
$q_{1,3} + q_{2,3} = \pi_3$. -/
theorem oneBladeLowerQ13_add_oneBladeLowerQ23 {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (t : ℝ) :
    oneBladeLowerQ13 π t + oneBladeLowerQ23 π t = π 0 := by
  rw [oneBladeLowerQ13_def, oneBladeLowerQ23_def, ← add_div,
    div_eq_iff (oneBladeLowerB0_pos hπ).ne', oneBladeLowerB0_def]
  ring

/-- Feasibility of `oneBladeLowerWeights π t` on its degree-constrained domain. -/
theorem oneBladeLower_feasible {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) {t : ℝ} (ht0 : 0 ≤ t)
    (hq13 : 0 ≤ oneBladeLowerQ13 π t) (hq23 : 0 ≤ oneBladeLowerQ23 π t)
    (h1 : oneBladeLowerQ13 π t + t ≤ π 1) (h2 : oneBladeLowerQ23 π t + t ≤ π 2) :
    IsFeasibleGivenFriends π ![t] (oneBladeLowerWeights π t) := by
  rw [oneBladeLowerWeights_def, isFeasibleGivenFriends_oneBladeWeights_iff]
  refine ⟨hq13, hq23, ht0, ?_, h1, h2⟩
  rw [oneBladeLowerQ13_add_oneBladeLowerQ23 hπ t]

/-- Universal lower bound on SLEM in the lower regime via the explicit test vector
$x^* = (\pi_1 - \pi_2, -\pi_3 - 2\pi_2, \pi_3 + 2\pi_1)$. -/
theorem oneBladeLower_optimal {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) (t : ℝ)
    {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : IsFeasibleGivenFriends π ![t] q) :
    oneBladeLowerSlem π t ≤ slem π q := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  have hB0_pos := oneBladeLowerB0_pos hπ
  let x : Fin 3 → ℝ := ![π 1 - π 2, -π 0 - 2 * π 2, π 0 + 2 * π 1]
  have horth : ∑ v : Fin 3, π v * x v = 0 := by
    dsimp [x]; rw [sum_pi_mul_vec3]; ring
  let S : ℝ := π 0 + π 1 + π 2
  have hS_pos : 0 < S := by linarith
  have hN : ∑ v : Fin 3, π v * x v ^ 2 = S * oneBladeLowerB0 π := by
    dsimp [x, S]; rw [sum_pi_mul_sq_vec3, oneBladeLowerB0_def]; ring
  have hN_pos : 0 < ∑ v : Fin 3, π v * x v ^ 2 := by rw [hN]; exact mul_pos hS_pos hB0_pos
  have hq' := (isFeasibleGivenFriends_def _ _ _).mp hq
  have hbnds := isFeasibleFriendshipWeights_m1_bounds hq'.1
  have hq12 := isFeasibleGivenFriends_m1_eq hq
  have hQ : dotProduct x (symmLaplacian q *ᵥ x) = S ^ 2 * (q 0 1 + q 0 2 + 4 * t) := by
    dsimp [x, S]; rw [quad_symmLaplacian_vec3 hq'.1.isSymm, hq12]; ring
  have hquad : dotProduct x (symmLaplacian q *ᵥ x) ≤
      (1 - oneBladeLowerSlem π t) * ∑ v : Fin 3, π v * x v ^ 2 := by
    rw [hQ, hN, oneBladeLowerSlem_def]
    have hS : π 1 + π 2 + π 0 = S := by dsimp [S]; ring
    have hone : (1 - (4 * π 1 * π 2 - π 0 ^ 2 - 4 * t * (π 1 + π 2 + π 0)) /
        oneBladeLowerB0 π) * (S * oneBladeLowerB0 π) = S ^ 2 * (π 0 + 4 * t) := by
      have hB0_ne := hB0_pos.ne'
      rw [hS]
      rw [oneBladeLowerB0_def] at hB0_ne ⊢
      field_simp [hB0_ne]; dsimp [S]; ring
    rw [hone]
    exact mul_le_mul_of_nonneg_left (by linarith [hbnds.2.2.2.1]) (sq_nonneg S)
  exact le_slem_of_test_vector_lower hπ hq'.1.isSymm x horth hN_pos hquad

/-- Exact SLEM achieved by `oneBladeLowerWeights π t` on its spectral validity domain. -/
theorem slem_oneBladeLowerWeights {π : Fin 3 → ℝ} (hπ : IsPositiveDist π) {t : ℝ}
    (ht_le : t ≤ (π 1 * π 2 - π 0 ^ 2) / (2 * π 0 + π 1 + π 2))
    (hneg : -oneBladeLowerSlem π t ≤ oneBladeLowerNegEig π t) :
    slem π (oneBladeLowerWeights π t) = oneBladeLowerSlem π t := by
  have hp0 := hπ.pos 0; have hp1 := hπ.pos 1; have hp2 := hπ.pos 2
  have hB0_pos := oneBladeLowerB0_pos hπ
  have hB0_ne := hB0_pos.ne'
  have hden2_pos : 0 < 2 * π 0 + π 1 + π 2 := by linarith
  have ht_mul : t * (2 * π 0 + π 1 + π 2) ≤ π 1 * π 2 - π 0 ^ 2 := (le_div_iff₀ hden2_pos).mp ht_le
  have hs_nonneg : 0 ≤ oneBladeLowerSlem π t := by
    rw [oneBladeLowerSlem_def]; refine div_nonneg ?_ hB0_pos.le
    have hsub : (4 * π 1 * π 2 - π 0 ^ 2) * (2 * π 0 + π 1 + π 2) -
        4 * (π 1 + π 2 + π 0) * (π 1 * π 2 - π 0 ^ 2) =
        π 0 * (4 * π 1 * π 2 + 2 * π 0 ^ 2 + 3 * π 0 * (π 1 + π 2)) := by ring
    have h4 : 4 * (π 1 + π 2 + π 0) * t * (2 * π 0 + π 1 + π 2) ≤
        (4 * π 1 * π 2 - π 0 ^ 2) * (2 * π 0 + π 1 + π 2) := by
      have hpos : 0 ≤ π 0 * (4 * π 1 * π 2 + 2 * π 0 ^ 2 + 3 * π 0 * (π 1 + π 2)) := by
        positivity
      nlinarith
    nlinarith
  have hcoeff_nonneg : 0 ≤ π 1 * π 2 - t * (π 1 + π 2) := by
    have h1 := mul_le_mul_of_nonneg_right ht_mul (by linarith : 0 ≤ π 1 + π 2)
    have h2 : 0 ≤ π 1 * π 2 * (2 * π 0 + π 1 + π 2) - (π 1 * π 2 - π 0 ^ 2) * (π 1 + π 2) := by
      have : π 1 * π 2 * (2 * π 0 + π 1 + π 2) - (π 1 * π 2 - π 0 ^ 2) * (π 1 + π 2) =
          2 * π 0 * π 1 * π 2 + π 0 ^ 2 * (π 1 + π 2) := by ring
      rw [this]; positivity
    nlinarith
  have hupper : slem π (oneBladeLowerWeights π t) ≤ oneBladeLowerSlem π t := by
    rw [oneBladeLowerWeights_def]
    refine slem_le_of_rayleigh_fin3 hπ (oneBladeWeights_isSymm _ _ _) hs_nonneg fun x hx ↦ ?_
    have hx0 : x 0 = -(π 1 * x 1 + π 2 * x 2) / π 0 := by field_simp [hp0.ne']; linarith
    let u : ℝ := π 2 * x 2 - π 1 * x 1
    let w : ℝ := (π 0 + 2 * π 1) * x 1 + (π 0 + 2 * π 2) * x 2
    let S : ℝ := π 0 + π 1 + π 2
    let N : ℝ := ∑ v : Fin 3, π v * x v ^ 2
    let Q : ℝ := dotProduct x (symmLaplacian (oneBladeWeights (oneBladeLowerQ13 π t)
      (oneBladeLowerQ23 π t) t) *ᵥ x)
    have hN_id : π 0 * oneBladeLowerB0 π * N = π 0 * S * u ^ 2 + π 1 * π 2 * w ^ 2 := by
      dsimp [N, u, w, S]
      rw [sum_pi_mul_sq_fin3, hx0, oneBladeLowerB0_def]; field_simp [hp0.ne']; ring
    have hQ_sub_id : π 0 * oneBladeLowerB0 π * (Q - (1 - oneBladeLowerSlem π t) * N) =
        (π 1 * π 2 - t * (π 1 + π 2)) * w ^ 2 := by
      dsimp [Q, N, w]
      rw [dotProduct_symmLaplacian_mulVec_fin3 (oneBladeWeights_isSymm _ _ _), sum_pi_mul_sq_fin3,
        hx0, oneBladeLowerQ13_def, oneBladeLowerQ23_def, oneBladeLowerSlem_def,
        oneBladeLowerB0_def]
      simp only [oneBladeWeights_zero_one, oneBladeWeights_zero_two, oneBladeWeights_one_two]
      rw [oneBladeLowerB0_def] at hB0_ne; field_simp [hp0.ne', hB0_ne]; ring
    have hQ_add_id : π 0 * oneBladeLowerB0 π * ((1 + oneBladeLowerSlem π t) * N - Q) =
        2 * oneBladeLowerSlem π t * π 0 * S * u ^ 2 +
          π 1 * π 2 * (oneBladeLowerSlem π t + oneBladeLowerNegEig π t) * w ^ 2 := by
      have hid : 2 * oneBladeLowerSlem π t * π 1 * π 2 - (π 1 * π 2 - t * (π 1 + π 2)) =
          π 1 * π 2 * (oneBladeLowerSlem π t + oneBladeLowerNegEig π t) := by
        rw [oneBladeLowerSlem_def, oneBladeLowerNegEig_def, oneBladeLowerB0_def]
        rw [oneBladeLowerB0_def] at hB0_ne; field_simp [hp1.ne', hp2.ne', hB0_ne]; ring
      calc π 0 * oneBladeLowerB0 π * ((1 + oneBladeLowerSlem π t) * N - Q) =
            2 * oneBladeLowerSlem π t * (π 0 * oneBladeLowerB0 π * N) -
              π 0 * oneBladeLowerB0 π * (Q - (1 - oneBladeLowerSlem π t) * N) := by ring
        _ = 2 * oneBladeLowerSlem π t * (π 0 * S * u ^ 2 + π 1 * π 2 * w ^ 2) -
              (π 1 * π 2 - t * (π 1 + π 2)) * w ^ 2 := by rw [hN_id, hQ_sub_id]
        _ = _ := by rw [← hid]; ring
    have hden_pos : 0 < π 0 * oneBladeLowerB0 π := mul_pos hp0 hB0_pos
    have hS_pos : 0 < S := by linarith
    exact ⟨nonneg_of_mul_nonneg_right
        (hQ_sub_id ▸ mul_nonneg hcoeff_nonneg (sq_nonneg w)) hden_pos,
      nonneg_of_mul_nonneg_right (hQ_add_id ▸ add_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg w))) hden_pos⟩
  have hlower : oneBladeLowerSlem π t ≤ slem π (oneBladeLowerWeights π t) := by
    let x : Fin 3 → ℝ := ![π 1 - π 2, -π 0 - 2 * π 2, π 0 + 2 * π 1]
    have horth : ∑ v : Fin 3, π v * x v = 0 := by
      dsimp [x]; rw [sum_pi_mul_vec3]; ring
    let S : ℝ := π 0 + π 1 + π 2
    have hS_pos : 0 < S := by linarith
    have hN : ∑ v : Fin 3, π v * x v ^ 2 = S * oneBladeLowerB0 π := by
      dsimp [x, S]; rw [sum_pi_mul_sq_vec3, oneBladeLowerB0_def]; ring
    have hN_pos : 0 < ∑ v : Fin 3, π v * x v ^ 2 := by rw [hN]; exact mul_pos hS_pos hB0_pos
    have hQ : dotProduct x (symmLaplacian (oneBladeLowerWeights π t) *ᵥ x) =
        (1 - oneBladeLowerSlem π t) * ∑ v : Fin 3, π v * x v ^ 2 := by
      dsimp [x]
      rw [oneBladeLowerWeights_def, quad_symmLaplacian_vec3 (oneBladeWeights_isSymm _ _ _), hN]
      simp only [oneBladeWeights_zero_one, oneBladeWeights_zero_two, oneBladeWeights_one_two,
        oneBladeLowerQ13_def, oneBladeLowerQ23_def, oneBladeLowerSlem_def, oneBladeLowerB0_def, S]
      rw [oneBladeLowerB0_def] at hB0_ne; field_simp [hB0_ne]; ring
    rw [oneBladeLowerWeights_def]
    exact le_slem_of_test_vector_lower hπ (oneBladeWeights_isSymm _ _ _) x horth hN_pos hQ.le
  exact le_antisymm hupper hlower

end Papers.arxiv_2501_02117
