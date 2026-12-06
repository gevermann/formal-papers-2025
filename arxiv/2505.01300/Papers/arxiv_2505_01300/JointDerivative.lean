module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.JointIncrement

/-!
# Joint Derivatives and Quadrant Cube Endpoints

This module defines the `h`-cube corners `quadrantLower` and `quadrantUpper`, the multivariate
joint derivative `HasJointDerivAt`, `JointDifferentiableAt`, and `jointDeriv`, together with
uniqueness, linearity, local congruence, and nonnegativity for jointly monotone functions.

## Main declarations

* `Papers.arxiv_2505_01300.quadrantLower`, `Papers.arxiv_2505_01300.quadrantUpper`,
  `Papers.arxiv_2505_01300.quadrantLower_le_quadrantUpper`,
  `Papers.arxiv_2505_01300.quadrant_Icc_subset_ball`.
* `Papers.arxiv_2505_01300.HasJointDerivAt`,
  `Papers.arxiv_2505_01300.JointDifferentiableAt`,
  `Papers.arxiv_2505_01300.jointDeriv`.
* `Papers.arxiv_2505_01300.HasJointDerivAt.nonneg_of_isJointMonotoneOn`,
  `Papers.arxiv_2505_01300.HasJointDerivAt.congr_of_eqOn`,
  `Papers.arxiv_2505_01300.jointDeriv_nonneg_of_isJointMonotoneOn`.

## Source correspondence

Formalized from `main.tex` (Section 1, Definition 1.2 at
lines 62–66 and quadrant rectangle convention at lines 124–130).
-/

public section

open Filter Set MeasureTheory
open scoped Topology Function

namespace Papers.arxiv_2505_01300

section QuadrantDefs

variable {n : ℕ}

/-! ### Quadrant corners -/

/-- Lower corner of the `h`-cube at `x` in quadrant `ε : Fin n → Bool`. -/
def quadrantLower (x : Fin n → ℝ) (ε : Fin n → Bool) (h : ℝ) : Fin n → ℝ :=
  fun i ↦ if ε i then x i else x i - h

/-- Upper corner of the `h`-cube at `x` in quadrant `ε : Fin n → Bool`. -/
def quadrantUpper (x : Fin n → ℝ) (ε : Fin n → Bool) (h : ℝ) : Fin n → ℝ :=
  fun i ↦ if ε i then x i + h else x i

@[simp, grind =]
theorem quadrantLower_apply (x : Fin n → ℝ) (ε : Fin n → Bool) (h : ℝ) (i : Fin n) :
    quadrantLower x ε h i = if ε i then x i else x i - h := by
  rw [quadrantLower]

@[simp, grind =]
theorem quadrantUpper_apply (x : Fin n → ℝ) (ε : Fin n → Bool) (h : ℝ) (i : Fin n) :
    quadrantUpper x ε h i = if ε i then x i + h else x i := by
  rw [quadrantUpper]

@[simp]
theorem quadrantLower_true (x : Fin n → ℝ) (h : ℝ) :
    quadrantLower x (fun _ ↦ true) h = x := by ext i; simp

@[simp]
theorem quadrantUpper_true (x : Fin n → ℝ) (h : ℝ) :
    quadrantUpper x (fun _ ↦ true) h = x + fun _ ↦ h := by ext i; simp

/-- For `0 ≤ h`, `quadrantLower x ε h ≤ quadrantUpper x ε h` coordinatewise. -/
theorem quadrantLower_le_quadrantUpper (x : Fin n → ℝ) (ε : Fin n → Bool)
    {h : ℝ} (hh : 0 ≤ h) : quadrantLower x ε h ≤ quadrantUpper x ε h := fun i ↦ by
  cases hε : ε i <;> simp [hε] <;> linarith

/-- Any quadrant `h`-cube at `x` with `0 < h < r` is contained in the open ball `Metric.ball x r`.
-/
theorem quadrant_Icc_subset_ball (x : Fin n → ℝ) (ε : Fin n → Bool)
    {h r : ℝ} (hh0 : 0 < h) (hhr : h < r) :
    Icc (quadrantLower x ε h) (quadrantUpper x ε h) ⊆ Metric.ball x r := by
  intro y hy
  rw [Metric.mem_ball, dist_pi_lt_iff (hh0.trans hhr)]
  intro i; have h1 := hy.1 i; have h2 := hy.2 i; rw [Real.dist_eq, abs_lt]
  cases hε : ε i <;> simp only [quadrantLower_apply, quadrantUpper_apply, hε,
    Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> constructor <;> linarith

end QuadrantDefs

section JointDeriv

variable {n : ℕ}

/-! ### Joint derivative -/

/-- `f` has joint derivative `d` at `x` if `jointIncrement f x (x + fun _ ↦ h) / h ^ n` tends
to `d` as `h → 0⁺`. -/
def HasJointDerivAt (f : (Fin n → ℝ) → ℝ) (d : ℝ) (x : Fin n → ℝ) : Prop :=
  Tendsto (fun h : ℝ ↦ jointIncrement f x (x + fun _ ↦ h) / h ^ n) (𝓝[>] (0 : ℝ)) (𝓝 d)

theorem hasJointDerivAt_def (f : (Fin n → ℝ) → ℝ) (d : ℝ) (x : Fin n → ℝ) :
    HasJointDerivAt f d x ↔
      Tendsto (fun h : ℝ ↦ jointIncrement f x (x + fun _ ↦ h) / h ^ n) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
  Iff.rfl

@[simp, grind =]
theorem hasJointDerivAt_iff (f : (Fin n → ℝ) → ℝ) (d : ℝ) (x : Fin n → ℝ) :
    HasJointDerivAt f d x ↔
      Tendsto (fun h : ℝ ↦ jointIncrement f x (x + fun _ ↦ h) / h ^ n) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
  Iff.rfl

/-- `f` is jointly differentiable at `x` if it has a joint derivative at `x`. -/
def JointDifferentiableAt (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ d, HasJointDerivAt f d x

theorem jointDifferentiableAt_def (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    JointDifferentiableAt f x ↔ ∃ d, HasJointDerivAt f d x := Iff.rfl

@[simp, grind =]
theorem jointDifferentiableAt_iff (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    JointDifferentiableAt f x ↔ ∃ d, HasJointDerivAt f d x := Iff.rfl

/-- The joint derivative of `f` at `x`, taking the default value `0` when `f` is not jointly
differentiable at `x`. -/
noncomputable def jointDeriv (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ := by
  classical exact if h : JointDifferentiableAt f x then h.choose else 0

/-- Uniqueness of the joint derivative at a point. -/
theorem HasJointDerivAt.unique {f : (Fin n → ℝ) → ℝ} {d₁ d₂ : ℝ} {x : Fin n → ℝ}
    (hf₁ : HasJointDerivAt f d₁ x) (hf₂ : HasJointDerivAt f d₂ x) : d₁ = d₂ :=
  tendsto_nhds_unique hf₁ hf₂

/-- A function satisfying `HasJointDerivAt f d x` is jointly differentiable at `x`. -/
theorem HasJointDerivAt.jointDifferentiableAt {f : (Fin n → ℝ) → ℝ} {d : ℝ} {x : Fin n → ℝ}
    (hf : HasJointDerivAt f d x) : JointDifferentiableAt f x := ⟨d, hf⟩

/-- If `f` is jointly differentiable at `x`, then `jointDeriv f x` is its joint derivative. -/
theorem JointDifferentiableAt.hasJointDerivAt {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : JointDifferentiableAt f x) : HasJointDerivAt f (jointDeriv f x) x := by
  classical
  have h : ∃ d, HasJointDerivAt f d x := hf
  rw [jointDeriv, dite_eq_left hf]
  exact h.choose_spec

/-- If `HasJointDerivAt f d x`, then `jointDeriv f x = d`. -/
theorem HasJointDerivAt.jointDeriv_eq {f : (Fin n → ℝ) → ℝ} {d : ℝ} {x : Fin n → ℝ}
    (hf : HasJointDerivAt f d x) : jointDeriv f x = d :=
  hf.jointDifferentiableAt.hasJointDerivAt.unique hf

/-- At points where `f` is not jointly differentiable, `jointDeriv f x = 0`. -/
theorem jointDeriv_zero_of_not_jointDifferentiableAt {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ¬JointDifferentiableAt f x) : jointDeriv f x = 0 := by
  classical rw [jointDeriv, dite_eq_right hf]

/-- Joint derivatives add under pointwise addition. -/
theorem HasJointDerivAt.add {f g : (Fin n → ℝ) → ℝ} {d₁ d₂ : ℝ} {x : Fin n → ℝ}
    (hf : HasJointDerivAt f d₁ x) (hg : HasJointDerivAt g d₂ x) :
    HasJointDerivAt (f + g) (d₁ + d₂) x := by
  simpa only [HasJointDerivAt, jointIncrement_add, add_div] using Filter.Tendsto.add hf hg

/-- Joint derivatives subtract under pointwise subtraction. -/
theorem HasJointDerivAt.sub {f g : (Fin n → ℝ) → ℝ} {d₁ d₂ : ℝ} {x : Fin n → ℝ}
    (hf : HasJointDerivAt f d₁ x) (hg : HasJointDerivAt g d₂ x) :
    HasJointDerivAt (f - g) (d₁ - d₂) x := by
  simpa only [HasJointDerivAt, jointIncrement_sub, sub_div] using Filter.Tendsto.sub hf hg

/-- Negation negates the joint derivative. -/
theorem HasJointDerivAt.neg {f : (Fin n → ℝ) → ℝ} {d : ℝ} {x : Fin n → ℝ}
    (hf : HasJointDerivAt f d x) : HasJointDerivAt (-f) (-d) x := by
  simpa only [HasJointDerivAt, jointIncrement_neg, neg_div] using Filter.Tendsto.neg hf

/-- Scalar multiplication scales the joint derivative. -/
theorem HasJointDerivAt.smul {f : (Fin n → ℝ) → ℝ} {d : ℝ} {x : Fin n → ℝ}
    (hf : HasJointDerivAt f d x) (c : ℝ) : HasJointDerivAt (c • f) (c * d) x := by
  simpa only [HasJointDerivAt, jointIncrement_smul, mul_div_assoc] using hf.const_mul c

/-- Constant functions have joint derivative `0` when `0 < n`. -/
theorem HasJointDerivAt.const (hn : 0 < n) (c : ℝ) (x : Fin n → ℝ) :
    HasJointDerivAt (fun _ ↦ c) 0 x := by
  simpa only [HasJointDerivAt, jointIncrement_const hn, zero_div] using tendsto_const_nhds

/-- Joint derivative of a jointly monotone function is nonnegative at interior points. -/
theorem HasJointDerivAt.nonneg_of_isJointMonotoneOn {f : (Fin n → ℝ) → ℝ} {d : ℝ}
    {x : Fin n → ℝ} {s : Set (Fin n → ℝ)} (hd : HasJointDerivAt f d x)
    (hf : IsJointMonotoneOn f s) (hx : x ∈ interior s) : 0 ≤ d := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ge_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with h hh
  have hsub : Icc x (x + fun _ ↦ h) ⊆ s := by
    simpa [quadrantLower_true, quadrantUpper_true] using
      (quadrant_Icc_subset_ball x (fun _ ↦ true) hh.1 hh.2).trans hball
  have hle : x ≤ x + fun _ ↦ h := fun i ↦ le_add_of_nonneg_right hh.1.le
  exact div_nonneg (hf.nonneg (hsub (left_mem_Icc.mpr hle)) (hsub (right_mem_Icc.mpr hle)) hle)
    (pow_pos hh.1 n).le

/-- Local equality on a neighborhood (e.g. `s = Icc a b` with `x ∈ interior (Icc a b)`) preserves
`HasJointDerivAt`. -/
theorem HasJointDerivAt.congr_of_eqOn {f g : (Fin n → ℝ) → ℝ} {d : ℝ}
    {x : Fin n → ℝ} {s : Set (Fin n → ℝ)} (hf : HasJointDerivAt f d x)
    (hfg : EqOn f g s) (hx : x ∈ interior s) : HasJointDerivAt g d x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine hf.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with h hh
  have hsub : Icc x (x + fun _ ↦ h) ⊆ s := by
    simpa [quadrantLower_true, quadrantUpper_true] using
      (quadrant_Icc_subset_ball x (fun _ ↦ true) hh.1 hh.2).trans hball
  have hle : x ≤ x + fun _ ↦ h := fun i ↦ le_add_of_nonneg_right hh.1.le
  rw [jointIncrement_congr hle (hfg.mono hsub)]

/-- Sum of jointly differentiable functions is jointly differentiable. -/
theorem JointDifferentiableAt.add {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : JointDifferentiableAt f x) (hg : JointDifferentiableAt g x) :
    JointDifferentiableAt (f + g) x :=
  (hf.hasJointDerivAt.add hg.hasJointDerivAt).jointDifferentiableAt

/-- Difference of jointly differentiable functions is jointly differentiable. -/
theorem JointDifferentiableAt.sub {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : JointDifferentiableAt f x) (hg : JointDifferentiableAt g x) :
    JointDifferentiableAt (f - g) x :=
  (hf.hasJointDerivAt.sub hg.hasJointDerivAt).jointDifferentiableAt

/-- Negation preserves joint differentiability. -/
theorem JointDifferentiableAt.neg {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : JointDifferentiableAt f x) : JointDifferentiableAt (-f) x :=
  hf.hasJointDerivAt.neg.jointDifferentiableAt

/-- Scalar multiplication preserves joint differentiability. -/
theorem JointDifferentiableAt.smul {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : JointDifferentiableAt f x) (c : ℝ) : JointDifferentiableAt (c • f) x :=
  (hf.hasJointDerivAt.smul c).jointDifferentiableAt

/-- Constant functions are jointly differentiable when `0 < n`. -/
theorem JointDifferentiableAt.const (hn : 0 < n) (c : ℝ) (x : Fin n → ℝ) :
    JointDifferentiableAt (fun _ ↦ c) x :=
  (HasJointDerivAt.const hn c x).jointDifferentiableAt

/-- Local equality on a neighborhood preserves `JointDifferentiableAt`. -/
theorem JointDifferentiableAt.congr_of_eqOn {f g : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hf : JointDifferentiableAt f x) (hfg : EqOn f g s) (hx : x ∈ interior s) :
    JointDifferentiableAt g x :=
  (hf.hasJointDerivAt.congr_of_eqOn hfg hx).jointDifferentiableAt

/-- `jointDeriv` is additive on jointly differentiable functions. -/
theorem jointDeriv_add {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : JointDifferentiableAt f x) (hg : JointDifferentiableAt g x) :
    jointDeriv (f + g) x = jointDeriv f x + jointDeriv g x :=
  (hf.hasJointDerivAt.add hg.hasJointDerivAt).jointDeriv_eq

/-- `jointDeriv` distributes over subtraction on jointly differentiable functions. -/
theorem jointDeriv_sub {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : JointDifferentiableAt f x) (hg : JointDifferentiableAt g x) :
    jointDeriv (f - g) x = jointDeriv f x - jointDeriv g x :=
  (hf.hasJointDerivAt.sub hg.hasJointDerivAt).jointDeriv_eq

@[simp]
theorem jointDeriv_neg (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    jointDeriv (-f) x = -jointDeriv f x := by
  by_cases hf : JointDifferentiableAt f x
  · exact hf.hasJointDerivAt.neg.jointDeriv_eq
  · have hneg : ¬JointDifferentiableAt (-f) x := fun ⟨d, hd⟩ ↦ hf ⟨-d, by simpa using hd.neg⟩
    rw [jointDeriv_zero_of_not_jointDifferentiableAt hf,
      jointDeriv_zero_of_not_jointDifferentiableAt hneg, neg_zero]

@[simp]
theorem jointDeriv_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    jointDeriv (c • f) x = c * jointDeriv f x := by
  by_cases hc : c = 0
  · subst hc
    have hz : HasJointDerivAt ((0 : ℝ) • f) 0 x := by
      simp only [HasJointDerivAt, zero_smul, jointIncrement_def, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_div]
      exact tendsto_const_nhds
    rw [hz.jointDeriv_eq, zero_mul]
  · by_cases hf : JointDifferentiableAt f x
    · exact (hf.hasJointDerivAt.smul c).jointDeriv_eq
    · have hsmul : ¬JointDifferentiableAt (c • f) x := by
        rintro ⟨d, hd⟩; refine hf ⟨c⁻¹ * d, ?_⟩
        have hfun : (c⁻¹ • (c • f)) = f := by ext y; simp [inv_mul_cancel_left₀ hc]
        simpa [hfun] using hd.smul c⁻¹
      rw [jointDeriv_zero_of_not_jointDifferentiableAt hf,
        jointDeriv_zero_of_not_jointDifferentiableAt hsmul, mul_zero]

@[simp]
theorem jointDeriv_const (hn : 0 < n) (c : ℝ) (x : Fin n → ℝ) :
    jointDeriv (fun _ ↦ c) x = 0 :=
  (HasJointDerivAt.const hn c x).jointDeriv_eq

/-- `jointDeriv` agrees for functions coinciding on a neighborhood of `x`. -/
theorem jointDeriv_congr_of_eqOn {f g : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hfg : EqOn f g s) {x : Fin n → ℝ} (hx : x ∈ interior s) :
    jointDeriv f x = jointDeriv g x := by
  by_cases hf : JointDifferentiableAt f x
  · exact (hf.hasJointDerivAt.congr_of_eqOn hfg hx).jointDeriv_eq.symm
  · have hg : ¬JointDifferentiableAt g x := fun ⟨d, hd⟩ ↦ hf ⟨d, hd.congr_of_eqOn hfg.symm hx⟩
    rw [jointDeriv_zero_of_not_jointDifferentiableAt hf,
      jointDeriv_zero_of_not_jointDifferentiableAt hg]

/-- `jointDeriv` of a jointly monotone function is nonnegative at interior points. -/
theorem jointDeriv_nonneg_of_isJointMonotoneOn {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hf : IsJointMonotoneOn f s) {x : Fin n → ℝ} (hx : x ∈ interior s) :
    0 ≤ jointDeriv f x := by
  by_cases hd : JointDifferentiableAt f x
  · exact hd.hasJointDerivAt.nonneg_of_isJointMonotoneOn hf hx
  · rw [jointDeriv_zero_of_not_jointDifferentiableAt hd]

end JointDeriv

end Papers.arxiv_2505_01300
