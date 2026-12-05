module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Volkov, Oleksandr Volkov, Nataliia
   Voinalovych, "Mixed exponential statistical structures and their approximation operators",
   arXiv:2512.07870, https://arxiv.org/abs/2512.07870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Korovkin
public import Papers.arxiv_2512_07870.ExamplesB
public import Papers.arxiv_2512_07870.ExamplesH
public import Papers.arxiv_2512_07870.PhillipsQuadratic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Approximation Properties of Phillips-Type Operators (`arXiv:2512.07870`, Section 4)

Formalizes Section 4 of `arXiv:2512.07870` (`matstud__6_.tex:511-595`):
- The modulus-of-continuity class `H^ω` (`IsModulusOfContinuity`, `MemModulusClass`), its floor
  and quadratic dilation inequalities (`isModulusOfContinuity_le_one_add_floor`,
  `isModulusOfContinuity_le_one_add_sq_div_sq`), and its bridge to `Metric.modulusOfContinuity`
  from `PaperLib.Analysis.Approximation.Korovkin`.
- General `δ`-modulus error bound (`abs_phillipsOp_sub_le_of_delta`) and Theorem 2
  (`abs_phillipsOp_sub_le_quadratic`, `abs_phillipsOp_sub_le_quadratic_of_bdd`), including the
  constant term `c` in `h(t) = a t^2 + b t + c`.
- Remarks 1–4 (`matstud__6_.tex:548-595`): quantitative error estimates for the Modified Phillips
  (`poissonStructureB` + `gammaStructureH`), Bernstein–Durrmeyer (`binomialStructureB` +
  `betaStructureH`), Szász–Baskakov (`poissonStructureB` + `betaPrimeStructureH`), and
  Durrmeyer–Beta (`negBinomialStructureB` + `betaPrimeStructureH`) operators.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2512_07870

open scoped Topology

public section

/-! ### Modulus of Continuity Class `H^ω` (`arXiv:2512.07870`, Section 4) -/

/-- Axiomatic modulus of continuity `ω : ℝ → ℝ`: vanishes at `0`, monotone, and subadditive on
`[0, ∞)` (`arXiv:2512.07870`, Section 4). -/
def IsModulusOfContinuity (ω : ℝ → ℝ) : Prop :=
  ω 0 = 0 ∧ Monotone ω ∧ ∀ δ₁ δ₂ : ℝ, 0 ≤ δ₁ → 0 ≤ δ₂ → ω (δ₁ + δ₂) ≤ ω δ₁ + ω δ₂

/-- Membership `f ∈ H^ω` in the modulus class `|f(s) - f(t)| ≤ ω(|s - t|)`
(`arXiv:2512.07870`, Section 4). -/
def MemModulusClass (ω : ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, |f s - f t| ≤ ω |s - t|

/-- Unfolding lemma for `IsModulusOfContinuity`. -/
theorem isModulusOfContinuity_def (ω : ℝ → ℝ) :
    IsModulusOfContinuity ω ↔
      ω 0 = 0 ∧ Monotone ω ∧ ∀ δ₁ δ₂ : ℝ, 0 ≤ δ₁ → 0 ≤ δ₂ → ω (δ₁ + δ₂) ≤ ω δ₁ + ω δ₂ :=
  Iff.rfl

/-- Unfolding lemma for `MemModulusClass`. -/
theorem memModulusClass_def (ω : ℝ → ℝ) (f : ℝ → ℝ) :
    MemModulusClass ω f ↔ ∀ s t : ℝ, |f s - f t| ≤ ω |s - t| :=
  Iff.rfl

/-- The identity map `id : ℝ → ℝ` is a modulus of continuity. -/
theorem isModulusOfContinuity_id : IsModulusOfContinuity id :=
  ⟨rfl, fun _ _ h ↦ h, fun _ _ _ _ ↦ le_rfl⟩

/-- `t ↦ |t - a|` belongs to `H^{id}`. -/
theorem memModulusClass_id_abs_sub (a : ℝ) : MemModulusClass id (fun t : ℝ ↦ |t - a|) := by
  intro s t
  simp only [id_eq]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := abs_sub_abs_le_abs_sub (s - a) (t - a)
    simp only [sub_sub_sub_cancel_right] at h
    exact h
  · have h := abs_sub_abs_le_abs_sub (t - a) (s - a)
    simp only [sub_sub_sub_cancel_right] at h
    rwa [abs_sub_comm t s] at h

/-- Non-negativity `0 ≤ ω(δ)` for `0 ≤ δ`. -/
theorem isModulusOfContinuity_nonneg {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ ω δ :=
  hω.1 ▸ hω.2.1 hδ

/-- Natural-number dilation inequality `ω(m δ) ≤ m ω(δ)` for `0 ≤ δ`. -/
theorem isModulusOfContinuity_nat_mul_le {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ω ((m : ℝ) * δ) ≤ (m : ℝ) * ω δ := by
  induction m with
  | zero => simp [hω.1]
  | succ m ih =>
    push_cast
    rw [add_one_mul, add_one_mul]
    exact (hω.2.2 ((m : ℝ) * δ) δ (mul_nonneg (Nat.cast_nonneg m) hδ) hδ).trans
      (add_le_add ih le_rfl)

/-- Floor dilation inequality `ω(t) ≤ (1 + ⌊t / δ⌋₊) ω(δ)` for `0 < δ`
(`matstud__6_.tex:534`). -/
theorem isModulusOfContinuity_le_one_add_floor {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {t δ : ℝ} (hδ : 0 < δ) :
    ω t ≤ (1 + (⌊t / δ⌋₊ : ℝ)) * ω δ := by
  have hlt : t ≤ ((1 + ⌊t / δ⌋₊ : ℕ) : ℝ) * δ := by
    have h1 : t / δ ≤ (1 + ⌊t / δ⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (t / δ)]
    have h2 := (div_le_iff₀ hδ).mp h1
    simpa [Nat.cast_add, Nat.cast_one, add_comm] using h2
  calc ω t ≤ ω (((1 + ⌊t / δ⌋₊ : ℕ) : ℝ) * δ) := hω.2.1 hlt
    _ ≤ ((1 + ⌊t / δ⌋₊ : ℕ) : ℝ) * ω δ :=
        isModulusOfContinuity_nat_mul_le hω (1 + ⌊t / δ⌋₊) hδ.le
    _ = (1 + (⌊t / δ⌋₊ : ℝ)) * ω δ := by push_cast; ring

/-- Quadratic dilation inequality `ω(t) ≤ (1 + t^2 / δ^2) ω(δ)` for `0 < δ` and `0 ≤ t`
(`matstud__6_.tex:540`). -/
theorem isModulusOfContinuity_le_one_add_sq_div_sq {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    ω t ≤ (1 + t ^ 2 / δ ^ 2) * ω δ := by
  refine (isModulusOfContinuity_le_one_add_floor hω hδ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (isModulusOfContinuity_nonneg hω hδ.le)
  let m : ℕ := ⌊t / δ⌋₊
  have hm_sq : (m : ℝ) ≤ t ^ 2 / δ ^ 2 :=
    (by exact_mod_cast (sq m ▸ Nat.le_mul_self m) : (m : ℝ) ≤ (m : ℝ) ^ 2).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg m)
        (Nat.floor_le (div_nonneg ht hδ.le)) 2).trans (by rw [div_pow]))
  linarith

/-- Bridge to `PaperLib.Analysis.Approximation.Korovkin`: the uniform modulus of continuity
`Metric.modulusOfContinuity f` of any bounded function `f : ℝ → ℝ` satisfies
`IsModulusOfContinuity`. -/
theorem isModulusOfContinuity_modulusOfContinuity {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) :
    IsModulusOfContinuity (Metric.modulusOfContinuity f) := by
  have hf_univ : Bornology.IsBounded (f '' Set.univ) := by simpa using hf
  refine ⟨Metric.modulusOfContinuity_of_nonpos f le_rfl, ?_, ?_⟩
  · intro δ₁ δ₂ hδ
    rw [Metric.modulusOfContinuity_apply, Metric.modulusOfContinuity_apply]
    exact Metric.modulusOfContinuityOn_mono hf_univ hδ
  · intro δ₁ δ₂ h₁ h₂
    rw [Metric.modulusOfContinuity_apply, Metric.modulusOfContinuity_apply,
      Metric.modulusOfContinuity_apply]
    exact Metric.modulusOfContinuityOn_scale_add_le convex_univ hf_univ h₁ h₂

/-- Bridge to `PaperLib.Analysis.Approximation.Korovkin`: every bounded function `f : ℝ → ℝ`
belongs to `H^{Metric.modulusOfContinuity f}`. -/
theorem memModulusClass_modulusOfContinuity {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) :
    MemModulusClass (Metric.modulusOfContinuity f) f := by
  have hf_univ : Bornology.IsBounded (f '' Set.univ) := by simpa using hf
  intro s t
  rw [Metric.modulusOfContinuity_apply]
  exact Metric.norm_sub_le_modulusOfContinuityOn hf_univ (Set.mem_univ s) (Set.mem_univ t)
    (by rw [Real.dist_eq])

/-! ### General `δ`-Bound and Theorem 2 (`arXiv:2512.07870`, Section 4) -/

private theorem integrable_abs_sub_mul_density (H : StatisticalStructureH)
    {n k : ℕ} (hnH : H.minOrder ≤ n) (hk : H.validIndex n k) {f : ℝ → ℝ} (c : ℝ)
    (hf_int : MeasureTheory.Integrable (fun t ↦ f t * H.density n k t)) :
    MeasureTheory.Integrable (fun t ↦ |f t - c| * H.density n k t) := by
  have hsub : MeasureTheory.Integrable (fun t ↦ (f t - c) * H.density n k t) := by
    have hfn : (fun t ↦ (f t - c) * H.density n k t) =
        fun t ↦ f t * H.density n k t - c * H.density n k t := by ext t; ring
    rw [hfn]
    exact hf_int.sub ((H.integrable_density hnH hk).const_mul c)
  refine hsub.norm.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.density_nonneg hnH)]

/-- General `δ`-modulus error bound
`|P_n(f, x) - f(x)| ≤ ω(δ) (1 + δ⁻² μ_2(x)) + ω(|α(x) - x|)`
(`arXiv:2512.07870`, Section 4, proof of Theorem 2, `matstud__6_.tex:524-543`). -/
theorem abs_phillipsOp_sub_le_of_delta
    (B : StatisticalStructureB) (H : StatisticalStructureH) (α : ℝ → ℝ)
    {n : ℕ} {x δ : ℝ} {ω f : ℝ → ℝ}
    (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k)
    (hadm : H.momentAdmissible n 2)
    (hω : IsModulusOfContinuity ω) (hf : MemModulusClass ω f) (hδ : 0 < δ)
    (hf_int : ∀ k, H.validIndex n k → MeasureTheory.Integrable (fun t ↦ f t * H.density n k t))
    (hsum_two : Summable (fun k ↦ B.prob n k x * ∫ t, (t - α x) ^ 2 * H.density n k t)) :
    |phillipsOp B H n f x - f x| ≤
      ω δ * (1 + δ⁻¹ ^ 2 * phillipsCentralMoment B H α n 2 x) + ω |α x - x| := by
  have hω0 : 0 ≤ ω δ := isModulusOfContinuity_nonneg hω hδ.le
  have hterm_major : ∀ k : ℕ,
      ‖B.prob n k x * ∫ t, (f t - f (α x)) * H.density n k t‖ ≤
        B.prob n k x * (ω δ * (1 + δ⁻¹ ^ 2 * ∫ t, (t - α x) ^ 2 * H.density n k t)) := by
    intro k
    rcases hvalid k with hp | hk
    · simp [hp]
    · have hp0 : 0 ≤ B.prob n k x := B.prob_nonneg hnB hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0]
      refine mul_le_mul_of_nonneg_left ?_ hp0
      have hint_abs := integrable_abs_sub_mul_density H hnH hk (f (α x)) (hf_int k hk)
      have hint_sq : MeasureTheory.Integrable (fun t ↦ (t - α x) ^ 2 * H.density n k t) := by
        have hfn : (fun t ↦ (t - α x) ^ 2 * H.density n k t) =
            fun t ↦ t ^ 2 * H.density n k t - 2 * α x * (t ^ 1 * H.density n k t) +
              (α x) ^ 2 * (t ^ 0 * H.density n k t) := by ext t; ring
        rw [hfn]
        exact ((H.integrable_pow_mul_density hnH hk hadm).sub
          ((H.integrable_pow_mul_density hnH hk
            (H.momentAdmissible_anti (by omega : 1 ≤ 2) hadm)).const_mul _)).add
          ((H.integrable_pow_mul_density hnH hk
            (H.momentAdmissible_anti (by omega : 0 ≤ 2) hadm)).const_mul _)
      have hint_rhs : MeasureTheory.Integrable
          (fun t ↦ (ω δ * (1 + δ⁻¹ ^ 2 * (t - α x) ^ 2)) * H.density n k t) := by
        have hfn : (fun t ↦ (ω δ * (1 + δ⁻¹ ^ 2 * (t - α x) ^ 2)) * H.density n k t) =
            fun t ↦ ω δ * H.density n k t +
              (ω δ * δ⁻¹ ^ 2) * ((t - α x) ^ 2 * H.density n k t) := by ext t; ring
        rw [hfn]
        exact ((H.integrable_density hnH hk).const_mul _).add (hint_sq.const_mul _)
      have habs_int : |∫ t, (f t - f (α x)) * H.density n k t| ≤
          ∫ t, |f t - f (α x)| * H.density n k t := by
        refine (MeasureTheory.abs_integral_le_integral_abs).trans_eq ?_
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (H.density_nonneg hnH)]
      have hpoint_le : ∀ t : ℝ, |f t - f (α x)| * H.density n k t ≤
          (ω δ * (1 + δ⁻¹ ^ 2 * (t - α x) ^ 2)) * H.density n k t := by
        intro t
        refine mul_le_mul_of_nonneg_right ?_ (H.density_nonneg hnH)
        refine (hf t (α x)).trans ?_
        refine (isModulusOfContinuity_le_one_add_sq_div_sq hω hδ (abs_nonneg _)).trans_eq ?_
        rw [sq_abs, div_eq_mul_inv, inv_pow]
        ring
      have hrhs_eval : (∫ t, (ω δ * (1 + δ⁻¹ ^ 2 * (t - α x) ^ 2)) * H.density n k t) =
          ω δ * (1 + δ⁻¹ ^ 2 * ∫ t, (t - α x) ^ 2 * H.density n k t) := by
        have hfn : (fun t ↦ (ω δ * (1 + δ⁻¹ ^ 2 * (t - α x) ^ 2)) * H.density n k t) =
            fun t ↦ ω δ * H.density n k t +
              (ω δ * δ⁻¹ ^ 2) * ((t - α x) ^ 2 * H.density n k t) := by ext t; ring
        rw [hfn, MeasureTheory.integral_add ((H.integrable_density hnH hk).const_mul _)
              (hint_sq.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            H.integral_density_eq_one hnH hk]
        ring
      exact habs_int.trans ((MeasureTheory.integral_mono hint_abs hint_rhs hpoint_le).trans_eq
        hrhs_eval)
  have hsum_major : Summable
      (fun k ↦ B.prob n k x * (ω δ * (1 + δ⁻¹ ^ 2 * ∫ t, (t - α x) ^ 2 * H.density n k t))) := by
    have hfn : (fun k ↦ B.prob n k x *
        (ω δ * (1 + δ⁻¹ ^ 2 * ∫ t, (t - α x) ^ 2 * H.density n k t))) =
        fun k ↦ ω δ * B.prob n k x +
          (ω δ * δ⁻¹ ^ 2) * (B.prob n k x * ∫ t, (t - α x) ^ 2 * H.density n k t) := by
      ext k; ring
    rw [hfn]
    exact ((B.hasSum_prob_one hnB hx).summable.mul_left _).add (hsum_two.mul_left _)
  have hsum_norm : Summable
      (fun k ↦ ‖B.prob n k x * ∫ t, (f t - f (α x)) * H.density n k t‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_major hsum_major
  have hdiff_eq : phillipsOp B H n f x - f (α x) =
      ∑' k : ℕ, B.prob n k x * ∫ t, (f t - f (α x)) * H.density n k t := by
    have hconst_sum : Summable (fun k ↦ B.prob n k x * ∫ t, f (α x) * H.density n k t) := by
      have hfn : (fun k ↦ B.prob n k x * ∫ t, f (α x) * H.density n k t) =
          fun k ↦ f (α x) * B.prob n k x := by
        ext k
        rcases hvalid k with hp | hk
        · simp [hp]
        · rw [MeasureTheory.integral_const_mul, H.integral_density_eq_one hnH hk]; ring
      rw [hfn]
      exact (B.hasSum_prob_one hnB hx).summable.mul_left _
    have hf_sum : Summable (fun k ↦ B.prob n k x * ∫ t, f t * H.density n k t) := by
      refine (hsum_norm.of_norm.add hconst_sum).congr fun k ↦ ?_
      rcases hvalid k with hp | hk
      · simp [hp]
      · have hfn : (fun t ↦ (f t - f (α x)) * H.density n k t) =
            fun t ↦ f t * H.density n k t - f (α x) * H.density n k t := by ext t; ring
        rw [hfn, MeasureTheory.integral_sub (hf_int k hk)
          ((H.integrable_density hnH hk).const_mul _)]
        ring
    have hone := phillipsOp_const B H hnB hnH hx hvalid (f (α x))
    conv_lhs => rw [← hone]
    rw [← phillipsOp_sub B H hvalid hf_int
      (fun k hk ↦ (H.integrable_density hnH hk).const_mul _) hf_sum hconst_sum, phillipsOp_def]
  have hfirst : |phillipsOp B H n f x - f (α x)| ≤
      ω δ * (1 + δ⁻¹ ^ 2 * phillipsCentralMoment B H α n 2 x) := by
    rw [hdiff_eq, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
    refine (hsum_norm.tsum_le_tsum hterm_major hsum_major).trans_eq ?_
    have hfn : (fun k ↦ B.prob n k x *
        (ω δ * (1 + δ⁻¹ ^ 2 * ∫ t, (t - α x) ^ 2 * H.density n k t))) =
        fun k ↦ ω δ * B.prob n k x +
          (ω δ * δ⁻¹ ^ 2) * (B.prob n k x * ∫ t, (t - α x) ^ 2 * H.density n k t) := by
      ext k; ring
    rw [hfn, ((B.hasSum_prob_one hnB hx).summable.mul_left _).tsum_add (hsum_two.mul_left _),
      tsum_mul_left, (B.hasSum_prob_one hnB hx).tsum_eq, mul_one, tsum_mul_left,
      phillipsCentralMoment_def]
    ring
  calc |phillipsOp B H n f x - f x|
      = |(phillipsOp B H n f x - f (α x)) + (f (α x) - f x)| := by ring_nf
    _ ≤ |phillipsOp B H n f x - f (α x)| + |f (α x) - f x| := abs_add_le _ _
    _ ≤ ω δ * (1 + δ⁻¹ ^ 2 * phillipsCentralMoment B H α n 2 x) + ω |α x - x| :=
        add_le_add hfirst (hf (α x) x)

/-- Theorem 2 (`arXiv:2512.07870`, Section 4): quantitative modulus-of-continuity
error estimate for Phillips-type operators with quadratic `h(t) = a t^2 + b t + c` (including the
constant term `c`), obtained by setting `δ = 1 / √n`. -/
theorem abs_phillipsOp_sub_le_quadratic
    (B : StatisticalStructureB) (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n : ℕ} {x : ℝ} {ω f : ℝ → ℝ}
    (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    (hvalid : ∀ k, (∀ y ∈ B.domain, B.prob n k y = 0) ∨ H.validIndex n k)
    (hadm : H.momentAdmissible n 2)
    (hna2 : (n : ℝ) - 2 * a ≠ 0) (hna3 : (n : ℝ) - 3 * a ≠ 0)
    (hω : IsModulusOfContinuity ω) (hf : MemModulusClass ω f)
    (hf_int : ∀ k, H.validIndex n k → MeasureTheory.Integrable (fun t ↦ f t * H.density n k t)) :
    |phillipsOp B H n f x - f x| ≤
      ω (1 / Real.sqrt n) *
        (1 + ((n : ℝ) / ((n : ℝ) - 3 * a)) *
          (a * (((n : ℝ) * x + b) / ((n : ℝ) - 2 * a)) ^ 2 +
            b * (((n : ℝ) * x + b) / ((n : ℝ) - 2 * a)) + c +
            B.covChar x * ((n : ℝ) / ((n : ℝ) - 2 * a)))) +
      ω |(2 * a * x + b) / ((n : ℝ) - 2 * a)| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hδ : 0 < 1 / Real.sqrt n := one_div_pos.mpr hsqrt_pos
  have hvalid_x : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k := fun k ↦
    (hvalid k).imp (fun h0 ↦ h0 x hx) id
  have hna : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → (n : ℝ) - ((j + 1 : ℕ) : ℝ) * a ≠ 0 := by
    intro j hj1 hj2
    have hcase : j = 1 ∨ j = 2 := by omega
    rcases hcase with rfl | rfl <;> push_cast <;> assumption
  have hraw := quadratic_rawMomentH_isPoly H hcov hnH hadm hna
  obtain ⟨P₀, hP₀⟩ := hraw 0 (by omega)
  obtain ⟨P₁, hP₁⟩ := hraw 1 (by omega)
  obtain ⟨P₂, hP₂⟩ := hraw 2 (by omega)
  let α := phillipsMean a b n
  let Q : Polynomial ℝ := P₂ - Polynomial.C (2 * α x) * P₁ + Polynomial.C ((α x) ^ 2) * P₀
  have hsum_pow : ∀ i : ℕ, Summable (fun k : ℕ ↦ B.prob n k x * (k : ℝ) ^ i) := by
    intro i
    have hfn : (fun k : ℕ ↦ B.prob n k x * (k : ℝ) ^ i) =
        fun k ↦ ∑ j ∈ Finset.range (i + 1),
          ((n : ℝ) * x) ^ (i - j) * (Nat.choose i j : ℝ) *
            (B.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ j) := by
      ext k
      have hk_eq : (k : ℝ) ^ i = ∑ j ∈ Finset.range (i + 1),
          ((n : ℝ) * x) ^ (i - j) * (Nat.choose i j : ℝ) * ((k : ℝ) - (n : ℝ) * x) ^ j := by
        calc (k : ℝ) ^ i = (((k : ℝ) - (n : ℝ) * x) + (n : ℝ) * x) ^ i := by ring
          _ = ∑ j ∈ Finset.range (i + 1),
                ((k : ℝ) - (n : ℝ) * x) ^ j * ((n : ℝ) * x) ^ (i - j) *
                  (Nat.choose i j : ℝ) := add_pow _ _ i
          _ = ∑ j ∈ Finset.range (i + 1),
                ((n : ℝ) * x) ^ (i - j) * (Nat.choose i j : ℝ) *
                  ((k : ℝ) - (n : ℝ) * x) ^ j :=
              Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hk_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfn]
    exact summable_sum fun j _ ↦ (B.summable_moment hnB hx j).mul_left _
  have hsum_poly : Summable (fun k : ℕ ↦ B.prob n k x * Q.eval (k : ℝ)) := by
    have hfn : (fun k : ℕ ↦ B.prob n k x * Q.eval (k : ℝ)) =
        fun k ↦ ∑ i ∈ Finset.range (Q.natDegree + 1),
          Q.coeff i * (B.prob n k x * (k : ℝ) ^ i) := by
      ext k
      rw [Q.eval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfn]
    exact summable_sum fun i _ ↦ (hsum_pow i).mul_left _
  have hsum_two : Summable (fun k ↦ B.prob n k x * ∫ t, (t - α x) ^ 2 * H.density n k t) := by
    refine hsum_poly.congr fun k ↦ ?_
    rcases hvalid_x k with hp | hk
    · simp [hp]
    · congr 1
      symm
      have hint1 : MeasureTheory.Integrable
          (fun t ↦ t ^ 2 * H.density n k t - 2 * α x * (t ^ 1 * H.density n k t)) :=
        (H.integrable_pow_mul_density hnH hk hadm).sub
          ((H.integrable_pow_mul_density hnH hk
            (H.momentAdmissible_anti (by omega : 1 ≤ 2) hadm)).const_mul _)
      have hint2 : MeasureTheory.Integrable
          (fun t ↦ (α x) ^ 2 * (t ^ 0 * H.density n k t)) :=
        (H.integrable_pow_mul_density hnH hk
          (H.momentAdmissible_anti (by omega : 0 ≤ 2) hadm)).const_mul _
      have hfn : (fun t : ℝ ↦ (t - α x) ^ 2 * H.density n k t) =
          fun t ↦ (t ^ 2 * H.density n k t - 2 * α x * (t ^ 1 * H.density n k t)) +
            (α x) ^ 2 * (t ^ 0 * H.density n k t) := by ext t; ring
      rw [hfn, MeasureTheory.integral_add hint1 hint2,
          MeasureTheory.integral_sub (H.integrable_pow_mul_density hnH hk hadm)
            ((H.integrable_pow_mul_density hnH hk
              (H.momentAdmissible_anti (by omega : 1 ≤ 2) hadm)).const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          hP₂ k hk, hP₁ k hk, hP₀ k hk]
      simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C]
  have hmain := abs_phillipsOp_sub_le_of_delta B H α hnB hnH hx hvalid_x hadm hω hf hδ hf_int
    hsum_two
  have hinv_sq : (1 / Real.sqrt n)⁻¹ ^ 2 = (n : ℝ) := by
    rw [one_div, inv_inv, Real.sq_sqrt hn_pos.le]
  have hdiff_mean : |α x - x| = |(2 * a * x + b) / ((n : ℝ) - 2 * a)| := by
    congr 1
    dsimp [α]
    rw [phillipsMean_def]
    field_simp [hna2]
    ring
  rw [hinv_sq, phillipsCentralMoment_two_expanded B H hcov hnB hnH hvalid hadm hna2 hna3 hx,
    hdiff_mean] at hmain
  refine hmain.trans_eq ?_
  ring

/-- Bounded continuous specialization of Theorem 2 (`arXiv:2512.07870`, Section 4):
automatically discharges the integrability condition `hf_int` when `f` is continuous and
bounded (`|f(t)| ≤ M`). -/
theorem abs_phillipsOp_sub_le_quadratic_of_bdd
    (B : StatisticalStructureB) (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n : ℕ} {x M : ℝ} {ω f : ℝ → ℝ}
    (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    (hvalid : ∀ k, (∀ y ∈ B.domain, B.prob n k y = 0) ∨ H.validIndex n k)
    (hadm : H.momentAdmissible n 2)
    (hna2 : (n : ℝ) - 2 * a ≠ 0) (hna3 : (n : ℝ) - 3 * a ≠ 0)
    (hω : IsModulusOfContinuity ω) (hf : MemModulusClass ω f)
    (hf_cont : Continuous f) (hf_bdd : ∀ t : ℝ, |f t| ≤ M) :
    |phillipsOp B H n f x - f x| ≤
      ω (1 / Real.sqrt n) *
        (1 + ((n : ℝ) / ((n : ℝ) - 3 * a)) *
          (a * (((n : ℝ) * x + b) / ((n : ℝ) - 2 * a)) ^ 2 +
            b * (((n : ℝ) * x + b) / ((n : ℝ) - 2 * a)) + c +
            B.covChar x * ((n : ℝ) / ((n : ℝ) - 2 * a)))) +
      ω |(2 * a * x + b) / ((n : ℝ) - 2 * a)| := by
  refine abs_phillipsOp_sub_le_quadratic B H hcov hnB hnH hx hvalid hadm hna2 hna3 hω hf ?_
  intro k hk
  refine ((H.integrable_density hnH hk).const_mul (max 0 M)).mono'
    (hf_cont.aestronglyMeasurable.mul (H.integrable_density hnH hk).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.density_nonneg hnH)]
  exact mul_le_mul_of_nonneg_right ((hf_bdd t).trans (le_max_right 0 M))
    (H.density_nonneg hnH)

/-! ### Special Cases: Remarks 1–4 (`arXiv:2512.07870`, Section 4, `matstud__6_.tex:548-595`) -/

/-- Remark 1 (`arXiv:2512.07870`, Section 4, `matstud__6_.tex:548-558`): quantitative error
estimate for the Modified Phillips operator (`poissonStructureB` + `gammaStructureH`,
`(a, b, c) = (0, 1, 0)`). -/
theorem abs_phillipsOp_poisson_gamma_sub_le
    {n : ℕ} {x : ℝ} {ω f : ℝ → ℝ}
    (hn : 1 ≤ n) (hx : 0 < x)
    (hω : IsModulusOfContinuity ω) (hf : MemModulusClass ω f)
    (hf_int : ∀ k, MeasureTheory.Integrable (fun t ↦ f t * gammaStructureH.density n k t)) :
    |phillipsOp poissonStructureB gammaStructureH n f x - f x| ≤
      ω (1 / Real.sqrt n) * (1 + 2 * x + 1 / (n : ℝ)) + ω (1 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_dom : x ∈ poissonStructureB.domain := by rw [poissonStructureB_domain]; exact hx
  have hmain := abs_phillipsOp_sub_le_quadratic poissonStructureB gammaStructureH
    (a := 0) (b := 1) (c := 0) (fun t _ ↦ by simp) hn (by simp [hn])
    hx_dom (fun _ ↦ Or.inr (by simp)) (by simp)
    (by simp [hn0]) (by simp [hn0]) hω hf (fun k _ ↦ hf_int k)
  simp only [poissonStructureB_covChar, zero_mul, mul_zero, sub_zero, zero_add, add_zero,
    one_mul] at hmain
  rw [div_self hn0, mul_one, abs_of_pos (one_div_pos.mpr hn_pos)] at hmain
  refine hmain.trans_eq ?_
  field_simp [hn0]
  ring

/-- Remark 2, sharp form (`arXiv:2512.07870`, Section 4, `matstud__6_.tex:562-575`):
exact Theorem 2 error estimate for the Bernstein–Durrmeyer operator (`binomialStructureB` +
`betaStructureH`, `(a, b, c) = (-1, 1, 0)`). -/
theorem abs_phillipsOp_binomial_beta_sub_le_exact
    {n : ℕ} {x : ℝ} {ω f : ℝ → ℝ}
    (hn : 1 ≤ n) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hω : IsModulusOfContinuity ω) (hf : MemModulusClass ω f)
    (hf_int : ∀ k, k ≤ n → MeasureTheory.Integrable (fun t ↦ f t * betaStructureH.density n k t)) :
    |phillipsOp binomialStructureB betaStructureH n f x - f x| ≤
      ω (1 / Real.sqrt n) *
        (1 + (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) * x * (1 - x) + 1) /
          (((n : ℝ) + 3) * ((n : ℝ) + 2) ^ 2)) +
      ω (|1 - 2 * x| / ((n : ℝ) + 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2 : (n : ℝ) - 2 * (-1 : ℝ) ≠ 0 := by linarith
  have hn3 : (n : ℝ) - 3 * (-1 : ℝ) ≠ 0 := by linarith
  have hx_dom : x ∈ binomialStructureB.domain := by rw [binomialStructureB_domain]; exact hx
  have hvalid : ∀ k, (∀ y ∈ binomialStructureB.domain, binomialStructureB.prob n k y = 0) ∨
      betaStructureH.validIndex n k := by
    intro k
    by_cases hkn : k ≤ n
    · exact Or.inr (by simpa using hkn)
    · left
      intro y _
      simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]
  have hmain := abs_phillipsOp_sub_le_quadratic binomialStructureB betaStructureH
    (a := -1) (b := 1) (c := 0) (fun t _ ↦ by simp; ring) hn (by simp [hn])
    hx_dom hvalid (by simp) hn2 hn3 hω hf
    (fun k hk ↦ hf_int k (by simpa using hk))
  simp only [binomialStructureB_covChar] at hmain
  refine hmain.trans_eq ?_
  have hnp2 : (n : ℝ) + 2 ≠ 0 := by linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by linarith
  have habs : |(2 * (-1 : ℝ) * x + 1) / ((n : ℝ) - 2 * (-1 : ℝ))| =
      |1 - 2 * x| / ((n : ℝ) + 2) := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) - 2 * (-1 : ℝ))]
    congr 1 <;> ring_nf
  rw [habs]
  congr 1
  congr 1
  field_simp [hnp2, hnp3]
  ring

/-- Remark 2, uniform bound (`arXiv:2512.07870`, Section 4, `matstud__6_.tex:574`):
uniform estimate `|P_n(f, x) - f(x)| ≤ (3 / 2) ω(1 / √n) + ω(1 / n)` for the Bernstein–Durrmeyer
operator (`binomialStructureB` + `betaStructureH`) on `(0, 1)`. -/
theorem abs_phillipsOp_binomial_beta_sub_le
    {n : ℕ} {x : ℝ} {ω f : ℝ → ℝ}
    (hn : 1 ≤ n) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hω : IsModulusOfContinuity ω) (hf : MemModulusClass ω f)
    (hf_int : ∀ k, k ≤ n → MeasureTheory.Integrable (fun t ↦ f t * betaStructureH.density n k t)) :
    |phillipsOp binomialStructureB betaStructureH n f x - f x| ≤
      (3 / 2 : ℝ) * ω (1 / Real.sqrt n) + ω (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hω_sqrt : 0 ≤ ω (1 / Real.sqrt n) :=
    isModulusOfContinuity_nonneg hω (one_div_nonneg.mpr hsqrt_pos.le)
  have hexact := abs_phillipsOp_binomial_beta_sub_le_exact hn hx hω hf hf_int
  have hx1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (1 - 2 * x)]
  have hnum_le : (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) * x * (1 - x) + 1) ≤
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) / 2 + 1) := by
    have hinner : 2 * (n : ℝ) * x * (1 - x) + 1 ≤ (n : ℝ) / 2 + 1 := by nlinarith
    exact mul_le_mul_of_nonneg_left hinner (by positivity)
  have hfrac_le : (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) * x * (1 - x) + 1) /
      (((n : ℝ) + 3) * ((n : ℝ) + 2) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hfirst : ω (1 / Real.sqrt n) *
      (1 + (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) * x * (1 - x) + 1) /
        (((n : ℝ) + 3) * ((n : ℝ) + 2) ^ 2)) ≤ (3 / 2 : ℝ) * ω (1 / Real.sqrt n) := by
    calc ω (1 / Real.sqrt n) *
          (1 + (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) * x * (1 - x) + 1) /
            (((n : ℝ) + 3) * ((n : ℝ) + 2) ^ 2))
        ≤ ω (1 / Real.sqrt n) * (1 + 1 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hω_sqrt
      _ = (3 / 2 : ℝ) * ω (1 / Real.sqrt n) := by ring
  have habs_le : |1 - 2 * x| / ((n : ℝ) + 2) ≤ 1 / (n : ℝ) := by
    have habs1 : |1 - 2 * x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    calc |1 - 2 * x| / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
          div_le_div_of_nonneg_right habs1 (by positivity)
      _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos (by linarith)
  exact hexact.trans (add_le_add hfirst (hω.2.1 habs_le))

/-- Remark 3 (`arXiv:2512.07870`, Section 4, `matstud__6_.tex:576-583`): quantitative error
estimate for the Szász–Baskakov operator (`poissonStructureB` + `betaPrimeStructureH`,
`(a, b, c) = (1, 1, 0)`, `4 ≤ n`, `0 < x`). -/
theorem abs_phillipsOp_poisson_betaPrime_sub_le
    {n : ℕ} {x : ℝ} {ω f : ℝ → ℝ}
    (hn : 4 ≤ n) (hx : 0 < x)
    (hω : IsModulusOfContinuity ω) (hf : MemModulusClass ω f)
    (hf_int : ∀ k, MeasureTheory.Integrable (fun t ↦ f t * betaPrimeStructureH.density n k t)) :
    |phillipsOp poissonStructureB betaPrimeStructureH n f x - f x| ≤
      ω (1 / Real.sqrt n) *
        (1 + ((n : ℝ) ^ 2 * x ^ 2 + 2 * (n : ℝ) ^ 2 * x - 2 * (n : ℝ) * x + (n : ℝ) - 1) /
          (((n : ℝ) - 2) ^ 2 * ((n : ℝ) - 3)) * (n : ℝ)) +
      ω ((2 * x + 1) / ((n : ℝ) - 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn2 : (n : ℝ) - 2 * (1 : ℝ) ≠ 0 := by linarith
  have hn3 : (n : ℝ) - 3 * (1 : ℝ) ≠ 0 := by linarith
  have hn2' : (n : ℝ) - 2 ≠ 0 := by linarith
  have hn3' : (n : ℝ) - 3 ≠ 0 := by linarith
  have hx_dom : x ∈ poissonStructureB.domain := by rw [poissonStructureB_domain]; exact hx
  have hmain := abs_phillipsOp_sub_le_quadratic poissonStructureB betaPrimeStructureH
    (a := 1) (b := 1) (c := 0) (fun t _ ↦ by simp; ring) hn1 (by simp [hn])
    hx_dom (fun _ ↦ Or.inr (by simp)) (by simp [hn])
    hn2 hn3 hω hf (fun k _ ↦ hf_int k)
  simp only [poissonStructureB_covChar] at hmain
  have habs : |(2 * (1 : ℝ) * x + 1) / ((n : ℝ) - 2 * (1 : ℝ))| =
      (2 * x + 1) / ((n : ℝ) - 2) := by
    rw [abs_of_pos (div_pos (by linarith) (by linarith))]
    ring_nf
  rw [habs] at hmain
  refine hmain.trans_eq ?_
  congr 1
  congr 1
  field_simp [hn2', hn3']
  ring

/-- Remark 4 (`arXiv:2512.07870`, Section 4, `matstud__6_.tex:584-594`): quantitative error
estimate for the Durrmeyer–Beta operator (`negBinomialStructureB` + `betaPrimeStructureH`,
`(a, b, c) = (1, 1, 0)`, `4 ≤ n`, `0 < x`). -/
theorem abs_phillipsOp_negBinomial_betaPrime_sub_le
    {n : ℕ} {x : ℝ} {ω f : ℝ → ℝ}
    (hn : 4 ≤ n) (hx : 0 < x)
    (hω : IsModulusOfContinuity ω) (hf : MemModulusClass ω f)
    (hf_int : ∀ k, MeasureTheory.Integrable (fun t ↦ f t * betaPrimeStructureH.density n k t)) :
    |phillipsOp negBinomialStructureB betaPrimeStructureH n f x - f x| ≤
      ω (1 / Real.sqrt n) *
        (1 + ((n : ℝ) / ((n : ℝ) - 3)) *
          ((((n : ℝ) * x + 1) / ((n : ℝ) - 2)) ^ 2 +
            ((n : ℝ) * x ^ 2 + 2 * (n : ℝ) * x + 1) / ((n : ℝ) - 2))) +
      ω (|(2 * x + 1) / ((n : ℝ) - 2)|) := by
  have hn1 : 1 ≤ n := by omega
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn2 : (n : ℝ) - 2 * (1 : ℝ) ≠ 0 := by linarith
  have hn3 : (n : ℝ) - 3 * (1 : ℝ) ≠ 0 := by linarith
  have hn2' : (n : ℝ) - 2 ≠ 0 := by linarith
  have hn3' : (n : ℝ) - 3 ≠ 0 := by linarith
  have hx_dom : x ∈ negBinomialStructureB.domain := by
    rw [negBinomialStructureB_domain]; exact hx
  have hmain := abs_phillipsOp_sub_le_quadratic negBinomialStructureB betaPrimeStructureH
    (a := 1) (b := 1) (c := 0) (fun t _ ↦ by simp; ring) hn1 (by simp [hn])
    hx_dom (fun _ ↦ Or.inr (by simp)) (by simp [hn])
    hn2 hn3 hω hf (fun k _ ↦ hf_int k)
  simp only [negBinomialStructureB_covChar] at hmain
  have habs : |(2 * (1 : ℝ) * x + 1) / ((n : ℝ) - 2 * (1 : ℝ))| =
      |(2 * x + 1) / ((n : ℝ) - 2)| := by
    congr 1
    ring_nf
  rw [habs] at hmain
  refine hmain.trans_eq ?_
  congr 1
  congr 1
  field_simp [hn2', hn3']
  ring

end

end Papers.arxiv_2512_07870
