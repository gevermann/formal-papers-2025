module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mack Dowell Komba Moudoumou, Fulgence Eyi
   Obiang, Octave Moutsinga, "Generalized variational principle for an accelerated pressureless
   gas model", arXiv:2509.07207, https://arxiv.org/abs/2509.07207. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quadratic Comparison and Barycenter Lemmas for Accelerated Sticky Particles

Elementary quadratic comparison lemmas, closed-form first positive root characterization for
quadratic trajectories, and weighted-average / barycenter inequalities supporting the generalized
variational principle for accelerated pressureless gas dynamics (`arXiv:2509.07207`).

## Main declarations
- `quadraticEval`, `quadraticEval_def`, `quadraticEval_zero`, `quadraticEval_eq`,
  `quadraticEval_sub`: evaluation of a quadratic trajectory `c + b * t + (1 / 2) * a * t ^ 2`.
- `quadratic_gt_of_le_of_ge`, `quadratic_gt_of_lt_of_ge`: quadratic comparison lemma
  (if `a₂ ≤ a₁`, `Q₁(t₀) ≤ Q₂(t₀)`, and `Q₂(t₁) ≤ Q₁(t₁)` for `t₀ < t₁`, then `Q₂(s) < Q₁(s)`
  for all `s > t₁`).
- `quadratic_neg_of_pos_of_eq_zero`: transversal crossing lemma for non-positive acceleration.
- `firstCollisionDelta`, `firstCollisionDelta_def`, `firstCollisionDelta_pos`,
  `firstCollisionDelta_root`, `firstCollisionDelta_lt`, `firstCollisionDelta_none`: exact
  closed-form smallest positive root of `a₀ + a₁ * τ + a₂ * τ ^ 2` for `0 < a₀`.
- `div_add_div_le_max`, `min_le_div_add_div`, `div_lt_div_add_of_lt`, `div_add_lt_div_of_lt`,
  `div_le_div_add_of_le`, `div_add_le_div_of_le`, `barycenter_three_left`,
  `barycenter_three_right`, `barycenter_three_outer`, `barycenter_three_step`,
  `finset_weighted_avg_mono_split`: weighted-average and three-block barycenter inequalities.
-/

@[expose] public section

namespace Papers.arxiv_2509_07207

/-- Evaluate a quadratic trajectory `c + b * t + (1 / 2) * a * t ^ 2` with initial position `c`,
initial velocity `b`, and constant acceleration `a` at time `t`. -/
noncomputable def quadraticEval (a b c t : ℝ) : ℝ :=
  c + b * t + (1 / 2 : ℝ) * a * t ^ 2

/-- Definitional unfolding of `quadraticEval`. -/
theorem quadraticEval_def (a b c t : ℝ) :
    quadraticEval a b c t = c + b * t + (1 / 2 : ℝ) * a * t ^ 2 :=
  rfl

@[simp]
theorem quadraticEval_zero (a b c : ℝ) : quadraticEval a b c 0 = c := by
  simp [quadraticEval]

/-- Alternative fraction form of `quadraticEval`. -/
theorem quadraticEval_eq (a b c t : ℝ) :
    quadraticEval a b c t = c + b * t + a * t ^ 2 / 2 := by
  rw [quadraticEval_def]
  ring

/-- Difference of two quadratic trajectories is the quadratic trajectory of differences. -/
theorem quadraticEval_sub (a₁ b₁ c₁ a₂ b₂ c₂ t : ℝ) :
    quadraticEval a₁ b₁ c₁ t - quadraticEval a₂ b₂ c₂ t =
      quadraticEval (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) t := by
  simp only [quadraticEval_def]
  ring

/-- Quadratic comparison lemma: if two distinct quadratic trajectories satisfy `a₂ ≤ a₁`,
`Q₁(t₀) ≤ Q₂(t₀)`, and `Q₂(t₁) ≤ Q₁(t₁)` with `t₀ < t₁`, then `Q₂(s) < Q₁(s)` for all
`s > t₁`. -/
theorem quadratic_gt_of_le_of_ge {a₁ b₁ c₁ a₂ b₂ c₂ t₀ t₁ : ℝ}
    (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂ ∨ c₁ ≠ c₂) (ha : a₂ ≤ a₁) (ht : t₀ < t₁)
    (h₀ : quadraticEval a₁ b₁ c₁ t₀ ≤ quadraticEval a₂ b₂ c₂ t₀)
    (h₁ : quadraticEval a₂ b₂ c₂ t₁ ≤ quadraticEval a₁ b₁ c₁ t₁) :
    ∀ s : ℝ, t₁ < s → quadraticEval a₂ b₂ c₂ s < quadraticEval a₁ b₁ c₁ s := by
  intro s hs
  rw [← sub_pos, quadraticEval_sub]
  set da := a₁ - a₂
  set db := b₁ - b₂
  set dc := c₁ - c₂
  have hd₀ : quadraticEval da db dc t₀ ≤ 0 := by
    rw [← quadraticEval_sub]
    exact sub_nonpos.mpr h₀
  have hd₁ : 0 ≤ quadraticEval da db dc t₁ := by
    rw [← quadraticEval_sub]
    exact sub_nonneg.mpr h₁
  rcases eq_or_lt_of_le ha with ha_eq | ha_lt
  · have hda : da = 0 := sub_eq_zero.mpr ha_eq.symm
    have hdb_ne : db ≠ 0 := by
      intro hdb
      have hb_eq : b₁ = b₂ := sub_eq_zero.mp hdb
      have hc_eq : c₁ = c₂ := by
        simp only [quadraticEval_def, hda, hdb] at hd₀ hd₁
        have hdc : dc = 0 := by linarith
        exact sub_eq_zero.mp hdc
      rcases hne with h | h | h
      · exact h ha_eq.symm
      · exact h hb_eq
      · exact h hc_eq
    have hdb_pos : 0 < db := by
      have hmul : 0 ≤ db * (t₁ - t₀) := by
        have hid : db * (t₁ - t₀) =
            quadraticEval da db dc t₁ - quadraticEval da db dc t₀ := by
          simp only [quadraticEval_def, hda]
          ring
        linarith
      rcases lt_or_gt_of_ne hdb_ne with hneg | hpos
      · exfalso
        have hlt_zero : db * (t₁ - t₀) < 0 := mul_neg_of_neg_of_pos hneg (sub_pos.mpr ht)
        linarith
      · exact hpos
    have hdiff : quadraticEval da db dc s =
        quadraticEval da db dc t₁ + db * (s - t₁) := by
      simp only [quadraticEval_def, hda]
      ring
    nlinarith [sub_pos.mpr hs]
  · have hda_pos : 0 < da := sub_pos.mpr ha_lt
    have hid : (t₁ - t₀) * quadraticEval da db dc s =
        (s - t₀) * quadraticEval da db dc t₁ - (s - t₁) * quadraticEval da db dc t₀ +
          (1 / 2 : ℝ) * da * (s - t₀) * (s - t₁) * (t₁ - t₀) := by
      simp only [quadraticEval_def]
      ring
    have hterm1 : 0 ≤ (s - t₀) * quadraticEval da db dc t₁ :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_trans ht hs))) hd₁
    have hterm2 : 0 ≤ -((s - t₁) * quadraticEval da db dc t₀) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_lt hs)) hd₀)
    have h1 : 0 < s - t₀ := sub_pos.mpr (lt_trans ht hs)
    have h2 : 0 < s - t₁ := sub_pos.mpr hs
    have h3 : 0 < t₁ - t₀ := sub_pos.mpr ht
    have hterm3 : 0 < (1 / 2 : ℝ) * da * (s - t₀) * (s - t₁) * (t₁ - t₀) :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hda_pos) h1) h2) h3
    have hprod_pos : 0 < (t₁ - t₀) * quadraticEval da db dc s := by
      linarith
    exact pos_of_mul_pos_right hprod_pos (sub_nonneg.mpr (le_of_lt ht))

/-- Quadratic comparison lemma when strict inequality holds at `t₀`. -/
theorem quadratic_gt_of_lt_of_ge {a₁ b₁ c₁ a₂ b₂ c₂ t₀ t₁ : ℝ}
    (ha : a₂ ≤ a₁) (ht : t₀ < t₁)
    (h₀ : quadraticEval a₁ b₁ c₁ t₀ < quadraticEval a₂ b₂ c₂ t₀)
    (h₁ : quadraticEval a₂ b₂ c₂ t₁ ≤ quadraticEval a₁ b₁ c₁ t₁) :
    ∀ s : ℝ, t₁ < s → quadraticEval a₂ b₂ c₂ s < quadraticEval a₁ b₁ c₁ s := by
  have hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂ ∨ c₁ ≠ c₂ := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact lt_irrefl _ h₀
  exact quadratic_gt_of_le_of_ge hne ha ht (le_of_lt h₀) h₁

/-- Transversal crossing lemma: if acceleration `a ≤ 0`, a quadratic trajectory is strictly
positive at `t₀` and vanishes at `t₁ > t₀`, then it is strictly negative for all `s > t₁`. -/
theorem quadratic_neg_of_pos_of_eq_zero {a b c t₀ t₁ : ℝ}
    (ha : a ≤ 0) (ht : t₀ < t₁)
    (h₀ : 0 < quadraticEval a b c t₀) (h₁ : quadraticEval a b c t₁ = 0) :
    ∀ s : ℝ, t₁ < s → quadraticEval a b c s < 0 := by
  have h₀' : quadraticEval 0 0 0 t₀ < quadraticEval a b c t₀ := by
    simpa [quadraticEval_def] using h₀
  have h₁' : quadraticEval a b c t₁ ≤ quadraticEval 0 0 0 t₁ := by
    have h1val : c + b * t₁ + (1 / 2 : ℝ) * a * t₁ ^ 2 = 0 := h₁
    rw [quadraticEval_def, quadraticEval_def]
    linarith
  intro s hs
  have hlt := quadratic_gt_of_lt_of_ge ha ht h₀' h₁' s hs
  rw [quadraticEval_def, quadraticEval_def] at hlt
  rw [quadraticEval_def]
  linarith

/-- Exact closed-form smallest positive root of `a₀ + a₁ * τ + a₂ * τ ^ 2` when `0 < a₀`,
returning `none` if the quadratic remains strictly positive on `[0, ∞)`. -/
noncomputable def firstCollisionDelta (a₀ a₁ a₂ : ℝ) : Option ℝ :=
  let discr := a₁ ^ 2 - 4 * a₂ * a₀
  if 0 ≤ discr ∧ 0 < Real.sqrt discr - a₁ then
    some (2 * a₀ / (Real.sqrt discr - a₁))
  else
    none

/-- Definitional unfolding of `firstCollisionDelta`. -/
theorem firstCollisionDelta_def (a₀ a₁ a₂ : ℝ) :
    firstCollisionDelta a₀ a₁ a₂ =
      let discr := a₁ ^ 2 - 4 * a₂ * a₀
      if 0 ≤ discr ∧ 0 < Real.sqrt discr - a₁ then
        some (2 * a₀ / (Real.sqrt discr - a₁))
      else
        none :=
  rfl

/-- If `0 < a₀` and `firstCollisionDelta a₀ a₁ a₂ = some τ`, then `0 < τ`. -/
theorem firstCollisionDelta_pos {a₀ a₁ a₂ τ : ℝ} (ha₀ : 0 < a₀)
    (h : firstCollisionDelta a₀ a₁ a₂ = some τ) : 0 < τ := by
  rw [firstCollisionDelta_def] at h
  dsimp only at h
  split_ifs at h with hcond
  simp only [Option.some.injEq] at h
  rw [← h]
  exact div_pos (by linarith) hcond.2

/-- If `0 < a₀` and `firstCollisionDelta a₀ a₁ a₂ = some τ`, then `τ` is a root of
`a₀ + a₁ * τ + a₂ * τ ^ 2 = 0`. -/
theorem firstCollisionDelta_root {a₀ a₁ a₂ τ : ℝ} (ha₀ : 0 < a₀)
    (h : firstCollisionDelta a₀ a₁ a₂ = some τ) :
    a₀ + a₁ * τ + a₂ * τ ^ 2 = 0 := by
  rw [firstCollisionDelta_def] at h
  dsimp only at h
  split_ifs at h with hcond
  simp only [Option.some.injEq] at h
  set d := Real.sqrt (a₁ ^ 2 - 4 * a₂ * a₀)
  have hd_sq : d ^ 2 = a₁ ^ 2 - 4 * a₂ * a₀ := Real.sq_sqrt hcond.1
  have hdenom : d - a₁ ≠ 0 := ne_of_gt hcond.2
  rw [← h]
  have halg : a₀ + a₁ * (2 * a₀ / (d - a₁)) + a₂ * (2 * a₀ / (d - a₁)) ^ 2 =
      a₀ * ((d - a₁) ^ 2 + 2 * a₁ * (d - a₁) + 4 * a₂ * a₀) / (d - a₁) ^ 2 := by
    field_simp
    ring
  rw [halg]
  have hnum : (d - a₁) ^ 2 + 2 * a₁ * (d - a₁) + 4 * a₂ * a₀ = 0 := by
    linarith
  simp [hnum]

/-- If `0 < a₀` and `firstCollisionDelta a₀ a₁ a₂ = some τ`, then `a₀ + a₁ * s + a₂ * s ^ 2 > 0`
for all `0 ≤ s < τ`. -/
theorem firstCollisionDelta_lt {a₀ a₁ a₂ τ : ℝ} (ha₀ : 0 < a₀)
    (h : firstCollisionDelta a₀ a₁ a₂ = some τ) :
    ∀ s : ℝ, 0 ≤ s → s < τ → 0 < a₀ + a₁ * s + a₂ * s ^ 2 := by
  rw [firstCollisionDelta_def] at h
  dsimp only at h
  split_ifs at h with hcond
  simp only [Option.some.injEq] at h
  intro s hs₀ hsτ
  set d := Real.sqrt (a₁ ^ 2 - 4 * a₂ * a₀)
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq : d ^ 2 = a₁ ^ 2 - 4 * a₂ * a₀ := Real.sq_sqrt hcond.1
  have hdenom : 0 < d - a₁ := hcond.2
  have hfac : a₀ + a₁ * s + a₂ * s ^ 2 =
      a₀ * (1 - (d - a₁) / (2 * a₀) * s) * (1 + (d + a₁) / (2 * a₀) * s) := by
    have hid : (d - a₁) * (d + a₁) = -(4 * a₂ * a₀) := by
      calc (d - a₁) * (d + a₁) = d ^ 2 - a₁ ^ 2 := by ring
        _ = (a₁ ^ 2 - 4 * a₂ * a₀) - a₁ ^ 2 := by rw [hd_sq]
        _ = -(4 * a₂ * a₀) := by ring
    field_simp
    nlinarith
  rw [hfac]
  have hf1 : 0 < 1 - (d - a₁) / (2 * a₀) * s := by
    have hlt1 : (d - a₁) / (2 * a₀) * s < 1 := by
      have hs' : s < 2 * a₀ / (d - a₁) := h ▸ hsτ
      have hmul : s * (d - a₁) < 2 * a₀ := (lt_div_iff₀ hdenom).mp hs'
      rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
      linarith
    linarith
  have hf2 : 0 < 1 + (d + a₁) / (2 * a₀) * s := by
    rcases le_or_gt 0 (d + a₁) with hnonneg | hneg
    · have hprod : 0 ≤ (d + a₁) / (2 * a₀) * s :=
        mul_nonneg (div_nonneg hnonneg (by linarith)) hs₀
      linarith
    · have hle : -(d + a₁) ≤ d - a₁ := by
        linarith
      have hlt1 : -(d + a₁) / (2 * a₀) * s < 1 := by
        have hs' : s < 2 * a₀ / (d - a₁) := h ▸ hsτ
        have hmul1 : -(d + a₁) * s ≤ (d - a₁) * s :=
          mul_le_mul_of_nonneg_right hle hs₀
        have hmul2 : (d - a₁) * s < 2 * a₀ := by
          have := (lt_div_iff₀ hdenom).mp hs'
          linarith
        rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
        linarith
      have heq : (d + a₁) / (2 * a₀) * s = -(-(d + a₁) / (2 * a₀) * s) := by
        ring
      linarith
  exact mul_pos (mul_pos ha₀ hf1) hf2

/-- If `0 < a₀` and `firstCollisionDelta a₀ a₁ a₂ = none`, then `a₀ + a₁ * s + a₂ * s ^ 2 > 0`
for all `0 ≤ s`. -/
theorem firstCollisionDelta_none {a₀ a₁ a₂ : ℝ} (ha₀ : 0 < a₀)
    (h : firstCollisionDelta a₀ a₁ a₂ = none) :
    ∀ s : ℝ, 0 ≤ s → 0 < a₀ + a₁ * s + a₂ * s ^ 2 := by
  rw [firstCollisionDelta_def] at h
  dsimp only at h
  split_ifs at h with hcond
  intro s hs₀
  set discr := a₁ ^ 2 - 4 * a₂ * a₀
  rcases lt_or_ge discr 0 with hdiscr_neg | hdiscr_nonneg
  · have ha₂_pos : 0 < a₂ := by
      have h4 : 0 < 4 * a₂ * a₀ := by
        have hsq : 0 ≤ a₁ ^ 2 := sq_nonneg a₁
        linarith
      nlinarith
    have hid : 4 * a₂ * (a₀ + a₁ * s + a₂ * s ^ 2) =
        (2 * a₂ * s + a₁) ^ 2 - discr := by
      dsimp [discr]
      ring
    have hprod_pos : 0 < 4 * a₂ * (a₀ + a₁ * s + a₂ * s ^ 2) := by
      have hsq : 0 ≤ (2 * a₂ * s + a₁) ^ 2 := sq_nonneg _
      linarith
    nlinarith
  · have hle : Real.sqrt discr ≤ a₁ := by
      by_contra hlt
      push Not at hlt
      exact hcond ⟨hdiscr_nonneg, sub_pos.mpr hlt⟩
    have ha₁_nonneg : 0 ≤ a₁ := le_trans (Real.sqrt_nonneg discr) hle
    have hsq_le : Real.sqrt discr ^ 2 ≤ a₁ ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg discr]) hle
    rw [Real.sq_sqrt hdiscr_nonneg] at hsq_le
    have ha₂_nonneg : 0 ≤ a₂ := by
      have h4 : 0 ≤ 4 * a₂ * a₀ := by
        dsimp [discr] at hsq_le
        linarith
      nlinarith
    nlinarith

/-- Weighted average of two ratios is at most the maximum of the two ratios. -/
theorem div_add_div_le_max {s₁ s₂ m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (s₁ + s₂) / (m₁ + m₂) ≤ max (s₁ / m₁) (s₂ / m₂) := by
  set M := max (s₁ / m₁) (s₂ / m₂)
  have h₁ : s₁ ≤ M * m₁ := (div_le_iff₀ hm₁).mp (le_max_left _ _)
  have h₂ : s₂ ≤ M * m₂ := (div_le_iff₀ hm₂).mp (le_max_right _ _)
  rw [div_le_iff₀ (add_pos hm₁ hm₂)]
  linarith

/-- Weighted average of two ratios is at least the minimum of the two ratios. -/
theorem min_le_div_add_div {s₁ s₂ m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    min (s₁ / m₁) (s₂ / m₂) ≤ (s₁ + s₂) / (m₁ + m₂) := by
  set m := min (s₁ / m₁) (s₂ / m₂)
  have h₁ : m * m₁ ≤ s₁ := (le_div_iff₀ hm₁).mp (min_le_left _ _)
  have h₂ : m * m₂ ≤ s₂ := (le_div_iff₀ hm₂).mp (min_le_right _ _)
  rw [le_div_iff₀ (add_pos hm₁ hm₂)]
  linarith

/-- If `s₁ / m₁ < s₂ / m₂` with positive weights, then `s₁ / m₁ < (s₁ + s₂) / (m₁ + m₂)`. -/
theorem div_lt_div_add_of_lt {s₁ s₂ m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h : s₁ / m₁ < s₂ / m₂) :
    s₁ / m₁ < (s₁ + s₂) / (m₁ + m₂) := by
  have hcross : s₁ * m₂ < s₂ * m₁ := (div_lt_div_iff₀ hm₁ hm₂).mp h
  rw [div_lt_div_iff₀ hm₁ (add_pos hm₁ hm₂)]
  linarith

/-- If `s₁ / m₁ < s₂ / m₂` with positive weights, then `(s₁ + s₂) / (m₁ + m₂) < s₂ / m₂`. -/
theorem div_add_lt_div_of_lt {s₁ s₂ m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h : s₁ / m₁ < s₂ / m₂) :
    (s₁ + s₂) / (m₁ + m₂) < s₂ / m₂ := by
  have hcross : s₁ * m₂ < s₂ * m₁ := (div_lt_div_iff₀ hm₁ hm₂).mp h
  rw [div_lt_div_iff₀ (add_pos hm₁ hm₂) hm₂]
  linarith

/-- Non-strict left barycenter inequality: if `s₁ / m₁ ≤ s₂ / m₂` with positive weights, then
`s₁ / m₁ ≤ (s₁ + s₂) / (m₁ + m₂)`. -/
theorem div_le_div_add_of_le {s₁ s₂ m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h : s₁ / m₁ ≤ s₂ / m₂) :
    s₁ / m₁ ≤ (s₁ + s₂) / (m₁ + m₂) := by
  have hcross : s₁ * m₂ ≤ s₂ * m₁ := (div_le_div_iff₀ hm₁ hm₂).mp h
  rw [div_le_div_iff₀ hm₁ (add_pos hm₁ hm₂)]
  linarith

/-- Non-strict right barycenter inequality: if `s₁ / m₁ ≤ s₂ / m₂` with positive weights, then
`(s₁ + s₂) / (m₁ + m₂) ≤ s₂ / m₂`. -/
theorem div_add_le_div_of_le {s₁ s₂ m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h : s₁ / m₁ ≤ s₂ / m₂) :
    (s₁ + s₂) / (m₁ + m₂) ≤ s₂ / m₂ := by
  have hcross : s₁ * m₂ ≤ s₂ * m₁ := (div_le_div_iff₀ hm₁ hm₂).mp h
  rw [div_le_div_iff₀ (add_pos hm₁ hm₂) hm₂]
  linarith

/-- Three-block left barycenter inequality: if `s₁ / m₁ ≥ (s₂ + s₃) / (m₂ + m₃)` and
`(s₁ + s₂) / (m₁ + m₂) ≤ s₃ / m₃` with positive weights, then `s₁ / m₁ ≥ s₂ / m₂`. -/
theorem barycenter_three_left {s₁ s₂ s₃ m₁ m₂ m₃ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (h₁ : (s₂ + s₃) / (m₂ + m₃) ≤ s₁ / m₁)
    (h₂ : (s₁ + s₂) / (m₁ + m₂) ≤ s₃ / m₃) :
    s₂ / m₂ ≤ s₁ / m₁ := by
  have hc₁ : (s₂ + s₃) * m₁ ≤ s₁ * (m₂ + m₃) :=
    (div_le_div_iff₀ (add_pos hm₂ hm₃) hm₁).mp h₁
  have hc₂ : (s₁ + s₂) * m₃ ≤ s₃ * (m₁ + m₂) :=
    (div_le_div_iff₀ (add_pos hm₁ hm₂) hm₃).mp h₂
  rw [div_le_div_iff₀ hm₂ hm₁]
  have hid : (m₁ + m₂ + m₃) * (s₁ * m₂ - s₂ * m₁) =
      (m₁ + m₂) * (s₁ * (m₂ + m₃) - (s₂ + s₃) * m₁) +
        m₁ * (s₃ * (m₁ + m₂) - (s₁ + s₂) * m₃) := by
    ring
  have hrhs : 0 ≤ (m₁ + m₂) * (s₁ * (m₂ + m₃) - (s₂ + s₃) * m₁) +
      m₁ * (s₃ * (m₁ + m₂) - (s₁ + s₂) * m₃) := by
    nlinarith
  have hpos : 0 < m₁ + m₂ + m₃ := by linarith
  nlinarith

/-- Three-block right barycenter inequality: if `s₁ / m₁ ≤ (s₂ + s₃) / (m₂ + m₃)` and
`(s₁ + s₂) / (m₁ + m₂) ≥ s₃ / m₃` with positive weights, then `s₂ / m₂ ≥ s₃ / m₃`. -/
theorem barycenter_three_right {s₁ s₂ s₃ m₁ m₂ m₃ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (h₁ : s₁ / m₁ ≤ (s₂ + s₃) / (m₂ + m₃))
    (h₂ : s₃ / m₃ ≤ (s₁ + s₂) / (m₁ + m₂)) :
    s₃ / m₃ ≤ s₂ / m₂ := by
  have hc₁ : s₁ * (m₂ + m₃) ≤ (s₂ + s₃) * m₁ :=
    (div_le_div_iff₀ hm₁ (add_pos hm₂ hm₃)).mp h₁
  have hc₂ : s₃ * (m₁ + m₂) ≤ (s₁ + s₂) * m₃ :=
    (div_le_div_iff₀ hm₃ (add_pos hm₁ hm₂)).mp h₂
  rw [div_le_div_iff₀ hm₃ hm₂]
  have hid : (m₁ + m₂ + m₃) * (s₂ * m₃ - s₃ * m₂) =
      m₃ * ((s₂ + s₃) * m₁ - s₁ * (m₂ + m₃)) +
        (m₂ + m₃) * ((s₁ + s₂) * m₃ - s₃ * (m₁ + m₂)) := by
    ring
  have hrhs : 0 ≤ m₃ * ((s₂ + s₃) * m₁ - s₁ * (m₂ + m₃)) +
      (m₂ + m₃) * ((s₁ + s₂) * m₃ - s₃ * (m₁ + m₂)) := by
    nlinarith
  have hpos : 0 < m₁ + m₂ + m₃ := by linarith
  nlinarith

/-- Three-block outer barycenter inequality: if `s₁ / m₁ ≥ (s₂ + s₃) / (m₂ + m₃)` and
`(s₁ + s₂) / (m₁ + m₂) ≥ s₃ / m₃` with positive weights, then `s₁ / m₁ ≥ s₃ / m₃`. -/
theorem barycenter_three_outer {s₁ s₂ s₃ m₁ m₂ m₃ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (h₁ : (s₂ + s₃) / (m₂ + m₃) ≤ s₁ / m₁)
    (h₂ : s₃ / m₃ ≤ (s₁ + s₂) / (m₁ + m₂)) :
    s₃ / m₃ ≤ s₁ / m₁ := by
  have hmid₁ : (s₁ + s₂ + s₃) / (m₁ + m₂ + m₃) ≤ s₁ / m₁ := by
    have hle := div_add_le_div_of_le (add_pos hm₂ hm₃) hm₁ h₁
    have heq : (s₂ + s₃ + s₁) / (m₂ + m₃ + m₁) = (s₁ + s₂ + s₃) / (m₁ + m₂ + m₃) := by
      ring
    linarith
  have hmid₂ : s₃ / m₃ ≤ (s₁ + s₂ + s₃) / (m₁ + m₂ + m₃) := by
    have hle := div_le_div_add_of_le hm₃ (add_pos hm₁ hm₂) h₂
    have heq : (s₃ + (s₁ + s₂)) / (m₃ + (m₁ + m₂)) = (s₁ + s₂ + s₃) / (m₁ + m₂ + m₃) := by
      ring
    linarith
  exact le_trans hmid₂ hmid₁

/-- Three-block barycenter step for cluster merging: if the left prefix has the same average as
the remaining two parts (`s₁ / m₁ = (s₂ + s₃) / (m₂ + m₃)`) and the middle part has average at
least `s₁ / m₁`, then `(s₁ + s₂) / (m₁ + m₂) ≥ s₃ / m₃`. -/
theorem barycenter_three_step {s₁ s₂ s₃ m₁ m₂ m₃ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (h₁ : s₁ / m₁ = (s₂ + s₃) / (m₂ + m₃))
    (h₂ : s₁ / m₁ ≤ s₂ / m₂) :
    s₃ / m₃ ≤ (s₁ + s₂) / (m₁ + m₂) := by
  have hc₁ : s₁ * (m₂ + m₃) = (s₂ + s₃) * m₁ :=
    (div_eq_div_iff (ne_of_gt hm₁) (ne_of_gt (add_pos hm₂ hm₃))).mp h₁
  have hc₂ : s₁ * m₂ ≤ s₂ * m₁ := (div_le_div_iff₀ hm₁ hm₂).mp h₂
  rw [div_le_div_iff₀ hm₃ (add_pos hm₁ hm₂)]
  have hid : m₁ * ((s₁ + s₂) * m₃ - s₃ * (m₁ + m₂)) =
      (m₁ + m₂ + m₃) * (s₂ * m₁ - s₁ * m₂) +
        (m₁ + m₂) * (s₁ * (m₂ + m₃) - (s₂ + s₃) * m₁) := by
    ring
  have hrhs : 0 ≤ (m₁ + m₂ + m₃) * (s₂ * m₁ - s₁ * m₂) +
      (m₁ + m₂) * (s₁ * (m₂ + m₃) - (s₂ + s₃) * m₁) := by
    nlinarith
  nlinarith

/-- Weighted average over `A` dominates the weighted average over `B` whenever `w ≥ 0`, both
total weights are positive, and every value on `A` dominates every value on `B`. -/
theorem finset_weighted_avg_mono_split {ι : Type*} {A B : Finset ι} {w f : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hA : 0 < ∑ i ∈ A, w i) (hB : 0 < ∑ j ∈ B, w j)
    (hf : ∀ i ∈ A, ∀ j ∈ B, f i ≥ f j) :
    (∑ i ∈ A, w i * f i) / (∑ i ∈ A, w i) ≥ (∑ j ∈ B, w j * f j) / (∑ j ∈ B, w j) := by
  rw [ge_iff_le, div_le_div_iff₀ hB hA, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hterm : w i * w j * f j ≤ w i * w j * f i :=
    mul_le_mul_of_nonneg_left (hf i hi j hj) (mul_nonneg (hw i) (hw j))
  linarith

end Papers.arxiv_2509_07207
