module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeming Wei, Yiwen Guo, and Yisen Wang,
   "Identifying and Understanding Cross-Class Features in Adversarial Training",
   arXiv:2506.05032 (v1), https://arxiv.org/abs/2506.05032. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05032.SyntheticRisks

/-!
# Constrained Quadratic Minimization and Threshold Elimination of Cross-Class Weights

This module formalizes constrained quadratic minimization over nonnegative orthants and the
critical perturbation threshold governing elimination of cross-class weights from Section 4.2
and Appendix E.2 (`proof.tex`) of Zeming Wei, Yiwen Guo, and
Yisen Wang, *"Identifying and Understanding Cross-Class Features in Adversarial Training"*
(`arXiv:2506.05032v1`):

1. **Constrained quadratic minimization on nonnegative orthants**:
   - `Papers.arxiv_2506_05032.quad1d_opt_le`,
     `Papers.arxiv_2506_05032.quad1d_opt_lt_of_ne`, and
     `Papers.arxiv_2506_05032.isMinOn_quad2d_iff`: exact closed-form unique global minimizers
     of separable strictly convex quadratics on `Set.Ici 0` and `Set.Ici 0 ×ˢ Set.Ici 0`.
2. **Threshold elimination of cross-class weights (`Section 4.2`)**:
   - `Papers.arxiv_2506_05032.robustThreshold`: critical perturbation radius
     $\epsilon_0 = \frac{1}{2}(\mu - \sigma / \sqrt{\pi}) \in (0, \mu / 2)$.
   - `Papers.arxiv_2506_05032.robustOptW1`, `Papers.arxiv_2506_05032.robustOptW2`,
     `Papers.arxiv_2506_05032.isMinOn_robustRisk_iff`, and
     `Papers.arxiv_2506_05032.existsUnique_isMinOn_robustRisk`: unique constrained global
     minimizer of `robustRisk` on `Set.Ici 0 ×ˢ Set.Ici 0`.
   - `Papers.arxiv_2506_05032.train_robust_threshold`: for $\epsilon \in (0, \epsilon_0)$ the
     minimizer retains $w_2 > 0$, for $\epsilon \in (\epsilon_0, \mu / 2)$ it collapses to
     $w_2 = 0$, while $w_1 > 0$ throughout $(0, \mu / 2)$.

## Main declarations

- `Papers.arxiv_2506_05032.quad1d_opt_lt_of_ne`,
  `Papers.arxiv_2506_05032.quad1d_opt_le`,
  `Papers.arxiv_2506_05032.isMinOn_quad1d_iff`,
  `Papers.arxiv_2506_05032.isMinOn_quad2d_iff`.
- `Papers.arxiv_2506_05032.robustThreshold`,
  `Papers.arxiv_2506_05032.robustOptW1`,
  `Papers.arxiv_2506_05032.robustOptW2`,
  `Papers.arxiv_2506_05032.robustThreshold_mem_Ioo`,
  `Papers.arxiv_2506_05032.robustOptW1_eq_of_lt`,
  `Papers.arxiv_2506_05032.robustOptW1_pos_of_lt`,
  `Papers.arxiv_2506_05032.robustOptW2_eq_of_lt`,
  `Papers.arxiv_2506_05032.robustOptW2_pos_of_lt`,
  `Papers.arxiv_2506_05032.robustOptW2_eq_zero_of_le`,
  `Papers.arxiv_2506_05032.isMinOn_robustRisk_iff`,
  `Papers.arxiv_2506_05032.existsUnique_isMinOn_robustRisk`,
  `Papers.arxiv_2506_05032.train_robust_threshold`.

## Source correspondence

- Section 4.2 & Appendix E.2 (`\label{th:train robust}`, Eq. (29)–(34)):
  `robustThreshold`, `robustOptW1`, `robustOptW2`, `isMinOn_robustRisk_iff`,
  `existsUnique_isMinOn_robustRisk`, `train_robust_threshold`.

## Formalization Notes

None.
-/

@[expose] public section

open Real
open scoped NNReal

namespace Papers.arxiv_2506_05032

/-! ### Constrained quadratic minimization on nonnegative orthants -/

section ConstrainedQuadratic

private lemma quad1d_sub_opt (a lam t t0 : ℝ) :
    (a * t + (lam / 2) * t ^ 2) - (a * t0 + (lam / 2) * t0 ^ 2) =
      (a + lam * t0) * (t - t0) + (lam / 2) * (t - t0) ^ 2 := by
  ring

/-- Strict optimality of `max (-a / lam) 0` for `t ↦ a * t + (lam / 2) * t ^ 2` on `Set.Ici 0`
whenever `0 < lam`. -/
theorem quad1d_opt_lt_of_ne (a : ℝ) {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t)
    (hne : t ≠ max (-a / lam) 0) :
    a * max (-a / lam) 0 + (lam / 2) * (max (-a / lam) 0) ^ 2 <
      a * t + (lam / 2) * t ^ 2 := by
  set t0 : ℝ := max (-a / lam) 0
  have hdiff : (a * t + (lam / 2) * t ^ 2) - (a * t0 + (lam / 2) * t0 ^ 2) =
      (a + lam * t0) * (t - t0) + (lam / 2) * (t - t0) ^ 2 :=
    quad1d_sub_opt a lam t t0
  have hlin : 0 ≤ (a + lam * t0) * (t - t0) := by
    by_cases ha : a < 0
    · have hpos : 0 ≤ -a / lam := div_nonneg (neg_nonneg.mpr ha.le) hlam.le
      have ht0 : t0 = -a / lam := max_eq_left hpos
      have hzero : a + lam * t0 = 0 := by
        rw [ht0]
        field_simp [hlam.ne']
        ring
      rw [hzero, zero_mul]
    · have ha' : 0 ≤ a := le_of_not_gt ha
      have hle : -a / lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha') hlam.le
      have ht0 : t0 = 0 := max_eq_right hle
      rw [ht0, mul_zero, add_zero, sub_zero]
      exact mul_nonneg ha' ht
  have hquad : 0 < (lam / 2) * (t - t0) ^ 2 := by
    have hsq : 0 < (t - t0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact mul_pos (half_pos hlam) hsq
  linarith

/-- Nonnegative optimality bound for `t ↦ a * t + (lam / 2) * t ^ 2` at `max (-a / lam) 0` when
`0 < lam`. -/
theorem quad1d_opt_le (a : ℝ) {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    a * max (-a / lam) 0 + (lam / 2) * (max (-a / lam) 0) ^ 2 ≤
      a * t + (lam / 2) * t ^ 2 := by
  by_cases hne : t = max (-a / lam) 0
  · rw [hne]
  · exact (quad1d_opt_lt_of_ne a hlam ht hne).le

/-- Characterization of the unique global minimizer of `x ↦ a * x + (lam / 2) * x ^ 2` on
`Set.Ici 0` when `0 < lam`. -/
theorem isMinOn_quad1d_iff (a : ℝ) {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    IsMinOn (fun x : ℝ ↦ a * x + (lam / 2) * x ^ 2) (Set.Ici 0) t ↔ t = max (-a / lam) 0 := by
  constructor
  · intro hmin
    by_contra hne
    have hle : a * t + (lam / 2) * t ^ 2 ≤
        a * max (-a / lam) 0 + (lam / 2) * (max (-a / lam) 0) ^ 2 :=
      isMinOn_iff.mp hmin (max (-a / lam) 0) (Set.mem_Ici.mpr (le_max_right _ 0))
    exact (quad1d_opt_lt_of_ne a hlam ht hne).not_ge hle
  · rintro rfl
    refine isMinOn_iff.mpr fun s hs ↦ ?_
    exact quad1d_opt_le a hlam (Set.mem_Ici.mp hs)

/-- Characterization of the unique global minimizer of a separable strictly convex two-variable
quadratic on `Set.Ici 0 ×ˢ Set.Ici 0`. -/
theorem isMinOn_quad2d_iff (a b : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {w : ℝ × ℝ} (hw : w ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :
    IsMinOn (fun p : ℝ × ℝ ↦ (a * p.1 + (lam / 2) * p.1 ^ 2) +
        (b * p.2 + (lam / 2) * p.2 ^ 2))
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) w ↔
      w = (max (-a / lam) 0, max (-b / lam) 0) := by
  rcases w with ⟨w₁, w₂⟩
  obtain ⟨hw₁, hw₂⟩ := Set.mem_prod.mp hw
  rw [Set.mem_Ici] at hw₁ hw₂
  constructor
  · intro hmin
    have hmin1 : IsMinOn (fun x : ℝ ↦ a * x + (lam / 2) * x ^ 2) (Set.Ici 0) w₁ := by
      refine isMinOn_iff.mpr fun x hx ↦ ?_
      have hle := isMinOn_iff.mp hmin (x, w₂)
        (Set.mk_mem_prod hx (Set.mem_Ici.mpr hw₂))
      dsimp only at hle
      linarith
    have hmin2 : IsMinOn (fun y : ℝ ↦ b * y + (lam / 2) * y ^ 2) (Set.Ici 0) w₂ := by
      refine isMinOn_iff.mpr fun y hy ↦ ?_
      have hle := isMinOn_iff.mp hmin (w₁, y)
        (Set.mk_mem_prod (Set.mem_Ici.mpr hw₁) hy)
      dsimp only at hle
      linarith
    ext
    · exact (isMinOn_quad1d_iff a hlam hw₁).mp hmin1
    · exact (isMinOn_quad1d_iff b hlam hw₂).mp hmin2
  · intro heq
    rw [heq]
    refine isMinOn_iff.mpr fun p hp ↦ ?_
    obtain ⟨hp₁, hp₂⟩ := Set.mem_prod.mp hp
    rw [Set.mem_Ici] at hp₁ hp₂
    dsimp only
    exact add_le_add (quad1d_opt_le a hlam hp₁) (quad1d_opt_le b hlam hp₂)

end ConstrainedQuadratic

/-! ### Sensitivity of cross-class weights to perturbation radius -/

section TheoremOne

/-- Critical adversarial perturbation threshold $\epsilon_0 = \frac{1}{2}(\mu - \sigma/\sqrt{\pi})$
separating positive and zero optimal cross-class weight $w_2^*(\epsilon)$ under `robustRisk`. -/
noncomputable def robustThreshold (μ σ : ℝ) : ℝ :=
  (μ - σ / √π) / 2

/-- Definitional expansion of `robustThreshold`. -/
lemma robustThreshold_def (μ σ : ℝ) :
    robustThreshold μ σ = (μ - σ / √π) / 2 :=
  rfl

/-- Unique optimal class-specific weight `w₁^*` minimizing `robustRisk` on `Set.Ici 0 ×ˢ Set.Ici 0`
for `lam > 0` and `ε ≥ 0`. -/
noncomputable def robustOptW1 (μ lam ε : ℝ) : ℝ :=
  max ((μ - 2 * ε) / lam) 0

/-- Definitional expansion of `robustOptW1`. -/
lemma robustOptW1_def (μ lam ε : ℝ) :
    robustOptW1 μ lam ε = max ((μ - 2 * ε) / lam) 0 :=
  rfl

/-- Unique optimal cross-class weight `w₂^*` minimizing `robustRisk` on `Set.Ici 0 ×ˢ Set.Ici 0`
for `lam > 0`, `σ ≥ 0`, and `ε ≥ 0`. -/
noncomputable def robustOptW2 (μ σ lam ε : ℝ) : ℝ :=
  max ((μ - 2 * ε - σ / √π) / lam) 0

/-- Definitional expansion of `robustOptW2`. -/
lemma robustOptW2_def (μ σ lam ε : ℝ) :
    robustOptW2 μ σ lam ε = max ((μ - 2 * ε - σ / √π) / lam) 0 :=
  rfl

/-- Under `0 < σ` and `σ < √π * μ`, the threshold `robustThreshold μ σ` lies strictly between `0`
and `μ / 2`. -/
theorem robustThreshold_mem_Ioo {μ σ : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < √π * μ) :
    robustThreshold μ σ ∈ Set.Ioo 0 (μ / 2) := by
  have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have hdiv : σ / √π < μ := (div_lt_iff₀ hpi).mpr (by linarith)
  have hpos : 0 < σ / √π := div_pos hσ_pos hpi
  rw [robustThreshold_def, Set.mem_Ioo]
  constructor <;> linarith

/-- Closed-form positive formula for `robustOptW1` whenever `ε < μ / 2` and `0 < lam`. -/
theorem robustOptW1_eq_of_lt {μ lam ε : ℝ} (hlam : 0 < lam) (hε : ε < μ / 2) :
    robustOptW1 μ lam ε = (μ - 2 * ε) / lam := by
  rw [robustOptW1_def]
  exact max_eq_left (div_nonneg (by linarith) hlam.le)

/-- Strict positivity of `robustOptW1` whenever `ε < μ / 2` and `0 < lam`. -/
theorem robustOptW1_pos_of_lt {μ lam ε : ℝ} (hlam : 0 < lam) (hε : ε < μ / 2) :
    0 < robustOptW1 μ lam ε := by
  rw [robustOptW1_eq_of_lt hlam hε]
  exact div_pos (by linarith) hlam

/-- Closed-form positive formula for `robustOptW2` whenever `ε < robustThreshold μ σ` and
`0 < lam`. -/
theorem robustOptW2_eq_of_lt {μ σ lam ε : ℝ} (hlam : 0 < lam)
    (hε : ε < robustThreshold μ σ) :
    robustOptW2 μ σ lam ε = (μ - 2 * ε - σ / √π) / lam := by
  rw [robustThreshold_def] at hε
  rw [robustOptW2_def]
  exact max_eq_left (div_nonneg (by linarith) hlam.le)

/-- Strict positivity of `robustOptW2` whenever `ε < robustThreshold μ σ` and `0 < lam`. -/
theorem robustOptW2_pos_of_lt {μ σ lam ε : ℝ} (hlam : 0 < lam)
    (hε : ε < robustThreshold μ σ) :
    0 < robustOptW2 μ σ lam ε := by
  rw [robustThreshold_def] at hε
  rw [robustOptW2_eq_of_lt hlam (by rwa [robustThreshold_def])]
  exact div_pos (by linarith) hlam

/-- Vanishing of `robustOptW2` whenever `robustThreshold μ σ ≤ ε` and `0 < lam`. -/
theorem robustOptW2_eq_zero_of_le {μ σ lam ε : ℝ} (hlam : 0 < lam)
    (hε : robustThreshold μ σ ≤ ε) :
    robustOptW2 μ σ lam ε = 0 := by
  rw [robustThreshold_def] at hε
  rw [robustOptW2_def]
  exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hlam.le)

/-- Exact characterization of global minimizers of `robustRisk` on `Set.Ici 0 ×ˢ Set.Ici 0`. -/
theorem isMinOn_robustRisk_iff (μ : ℝ) {σ lam ε : ℝ} (hσ : 0 ≤ σ) (hlam : 0 < lam) (hε : 0 ≤ ε)
    {w : ℝ × ℝ} (hw : w ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :
    IsMinOn (fun p : ℝ × ℝ ↦ robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) w ↔
      w = (robustOptW1 μ lam ε, robustOptW2 μ σ lam ε) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2
  let q : ℝ × ℝ → ℝ := fun p ↦
    ((-μ + 2 * ε) * p.1 + (lam / 2) * p.1 ^ 2) +
      ((-μ + 2 * ε + σ / √π) * p.2 + (lam / 2) * p.2 ^ 2)
  have heqOn : Set.EqOn f q (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Set.mem_prod.mp hp
    rw [Set.mem_Ici] at hp₁ hp₂
    dsimp only [f, q]
    rw [robustRisk_eq_std μ hσ lam hp₁ hp₂ hε]
    ring
  have hmin_iff : IsMinOn f (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) w ↔
      IsMinOn q (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) w :=
    ⟨fun h ↦ isMinOn_iff.mpr fun p hp ↦
        (heqOn hw).symm.trans_le ((isMinOn_iff.mp h p hp).trans_eq (heqOn hp)),
     fun h ↦ isMinOn_iff.mpr fun p hp ↦
        (heqOn hw).trans_le ((isMinOn_iff.mp h p hp).trans_eq (heqOn hp).symm)⟩
  rw [hmin_iff]
  change IsMinOn q (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) w ↔ _
  rw [isMinOn_quad2d_iff (-μ + 2 * ε) (-μ + 2 * ε + σ / √π) hlam hw, robustOptW1_def,
    robustOptW2_def]
  have h1 : -(-μ + 2 * ε) / lam = (μ - 2 * ε) / lam := by ring
  have h2 : -(-μ + 2 * ε + σ / √π) / lam = (μ - 2 * ε - σ / √π) / lam := by ring
  rw [h1, h2]

/-- Existence and uniqueness of the constrained minimizer of `robustRisk` on
`Set.Ici 0 ×ˢ Set.Ici 0`. -/
theorem existsUnique_isMinOn_robustRisk (μ : ℝ) {σ lam ε : ℝ} (hσ : 0 ≤ σ) (hlam : 0 < lam)
    (hε : 0 ≤ ε) :
    ∃! w : ℝ × ℝ, w ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) w := by
  refine ⟨(robustOptW1 μ lam ε, robustOptW2 μ σ lam ε), ⟨?_, ?_⟩, ?_⟩
  · exact Set.mk_mem_prod (Set.mem_Ici.mpr (le_max_right _ 0))
      (Set.mem_Ici.mpr (le_max_right _ 0))
  · exact (isMinOn_robustRisk_iff μ hσ hlam hε
      (Set.mk_mem_prod (Set.mem_Ici.mpr (le_max_right _ 0))
        (Set.mem_Ici.mpr (le_max_right _ 0)))).mpr rfl
  · rintro w ⟨hw, hmin⟩
    exact (isMinOn_robustRisk_iff μ hσ hlam hε hw).mp hmin

/-- **Threshold collapse of cross-class weights**: Under `0 < σ < √π * μ` and `0 < lam`, there
exists a threshold `ε₀ ∈ (0, μ / 2)` (namely `robustThreshold μ σ`) such that optimizing
`robustRisk` on `Set.Ici 0 ×ˢ Set.Ici 0` yields `w₂ > 0` for `ε ∈ (0, ε₀)` and `w₂ = 0` for
`ε ∈ (ε₀, μ / 2)`, while `w₁ > 0` for every `ε ∈ (0, μ / 2)`. -/
theorem train_robust_threshold {μ σ lam : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < √π * μ)
    (hlam : 0 < lam) :
    ∃ ε₀ ∈ Set.Ioo 0 (μ / 2),
      (∀ ε ∈ Set.Ioo 0 ε₀, ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ →
        IsMinOn (fun p : ℝ × ℝ ↦ robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
          (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁, w₂) → 0 < w₂) ∧
      (∀ ε ∈ Set.Ioo ε₀ (μ / 2), ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ →
        IsMinOn (fun p : ℝ × ℝ ↦ robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
          (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁, w₂) → w₂ = 0) ∧
      (∀ ε ∈ Set.Ioo 0 (μ / 2), ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ →
        IsMinOn (fun p : ℝ × ℝ ↦ robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
          (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁, w₂) → 0 < w₁) := by
  refine ⟨robustThreshold μ σ, robustThreshold_mem_Ioo hσ_pos hσ_lt, ?_, ?_, ?_⟩
  · intro ε hε w₁ w₂ hw₁ hw₂ hmin
    have hw := (isMinOn_robustRisk_iff μ hσ_pos.le hlam hε.1.le
      (Set.mk_mem_prod (Set.mem_Ici.mpr hw₁) (Set.mem_Ici.mpr hw₂))).mp hmin
    obtain ⟨_, rfl⟩ := Prod.ext_iff.mp hw
    exact robustOptW2_pos_of_lt hlam hε.2
  · intro ε hε w₁ w₂ hw₁ hw₂ hmin
    have hε0 : 0 ≤ ε :=
      (robustThreshold_mem_Ioo hσ_pos hσ_lt).1.le.trans hε.1.le
    have hw := (isMinOn_robustRisk_iff μ hσ_pos.le hlam hε0
      (Set.mk_mem_prod (Set.mem_Ici.mpr hw₁) (Set.mem_Ici.mpr hw₂))).mp hmin
    obtain ⟨_, rfl⟩ := Prod.ext_iff.mp hw
    exact robustOptW2_eq_zero_of_le hlam hε.1.le
  · intro ε hε w₁ w₂ hw₁ hw₂ hmin
    have hw := (isMinOn_robustRisk_iff μ hσ_pos.le hlam hε.1.le
      (Set.mk_mem_prod (Set.mem_Ici.mpr hw₁) (Set.mem_Ici.mpr hw₂))).mp hmin
    obtain ⟨rfl, _⟩ := Prod.ext_iff.mp hw
    exact robustOptW1_pos_of_lt hlam hε.2

end TheoremOne

end Papers.arxiv_2506_05032
