module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Johannes Jaerisch,
   "Equality of Hölder exponents for distribution functions of Gibbs measures",
   arXiv:2509.11527 (v1), https://arxiv.org/abs/2509.11527. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11527.ConjugacyMaps

/-!
# Conjugacy Examples 5.3–5.4 and Boundary Counterexamples (`arXiv:2509.11527v1`)

Completes the Section 5 examples and formalization-note counterexamples of `arXiv:2509.11527v1`
(`Equality-of-Holder-exponents-revised.tex:767-881`):

1. **Branch-boundary & Eq. (18) counterexample**:
   `Papers.«arxiv-2509.11527».example53_branch_boundary_and_sets_counterexample` proves that in
   Example 5.3, `Θ (f (1 / 3)) ≠ g (Θ (1 / 3))` (`1 ≠ 0`) and
   `π_g⁻¹((-\infty, Θ(1/3)]) ≠ π_f⁻¹((-\infty, 1/3])` because `(1, 0, 0, ...)` lies in the
   former preimage but not the latter.
2. **Example 5.3 literal formula counterexample & full repaired proof**:
   - `Papers.«arxiv-2509.11527».example53_literal_second_branch_not_full_branches` proves that the
     literal formulas `4 - 3x` on `[2/3, 1]` and `3 - 2x` on `[1/2, 1]` map onto `[1, 2] ≠ [0, 1]`
     and fail `IsExpandingPiecewiseC1AlphaFullBranches`.
   - `Papers.«arxiv-2509.11527».isExpandingPiecewiseC1AlphaFullBranches_doubling_reversed`,
     `Papers.«arxiv-2509.11527».isExpandingPiecewiseC1AlphaFullBranches_nonuniformCantor_reversed`,
     and `Papers.«arxiv-2509.11527».example53_reversed_conjugacy_eq` establish that the repaired
     second-branch-reversed maps (`3 - 3x` on `[2/3, 1]` and `2 - 2x` on `[1/2, 1]`) satisfy
     `IsExpandingPiecewiseC1AlphaFullBranches` and `SameBranchSignature` and have the exact same
     unique branch conjugacy map `Θ̃ = Θ` (and `dimH` spectrum).
3. **Example 5.4 (`(m, n)` Cantor maps, `m, n ≥ 3`, `m ≠ n`)**:
   - `Papers.«arxiv-2509.11527».nonuniformCantor_birkhoffRatio_endpoints`:
     `α_- = min (log 2 / log m) (log 2 / log n)` and
     `α_+ = max (log 2 / log m) (log 2 / log n)`.
   - `Papers.«arxiv-2509.11527».nonuniformCantor_holder_spectrum`: complete Corollary 5.1 spectrum
     for general `(m, n)` Cantor maps (`m, n ≥ 3`, `m ≠ n`).
   - `Papers.«arxiv-2509.11527».nonuniformCantor_reversed_holder_spectrum_invariant`: reversing the
     second branch of both `f` and `g` preserves `α_-`, `α_+`, `β*(α)`, and
     `dimH E_{Θ̃}(α) = dimH E_Θ(α)`.

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Dynamics Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2509_11527

/-! ### Section 1: Helpers for Reversed-Second-Branch Affine IFSs -/

section Helpers

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  obtain ⟨v, hv⟩ := i
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma isExpandingPiecewiseC1AlphaFullBranches_twoBranchRevSecond
    {f : ℝ → ℝ} {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀_lt : c₀ < 1)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hsum : c₀ + c₁ ≤ 1)
    (hf0 : EqOn f (fun x ↦ x / c₀) (Ioo 0 c₀))
    (hf1 : EqOn f (fun x ↦ (1 - x) / c₁) (Ioo (1 - c₁) 1)) :
    IsExpandingPiecewiseC1AlphaFullBranches f ![0, 1 - c₁] ![c₀, 1]
      (fun i x ↦ if i = 0 then c₀ * x else 1 - c₁ * x) := by
  let g₁ : ℝ → ℝ := fun x ↦ (1 - x) / c₁
  have hg₁_eq : g₁ = fun x ↦ (1 + (-1 : ℝ) * x) * c₁⁻¹ := by
    ext x; dsimp only [g₁]; rw [div_eq_mul_inv]; ring
  have hdiff₀ : DifferentiableOn ℝ (fun x : ℝ ↦ x / c₀) (Ioo (0 - 1) (c₀ + 1)) :=
    (differentiable_id.div_const c₀).differentiableOn
  have hdiff₁ : DifferentiableOn ℝ g₁ (Ioo (1 - c₁ - 1) (1 + 1)) :=
    (((differentiable_const 1).sub differentiable_id).div_const c₁).differentiableOn
  let Φ_ext : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x / c₀ else g₁ x
  have g_deriv : ∀ i : Fin 2, ∀ y : ℝ, deriv (Φ_ext i) y = if i = 0 then c₀⁻¹ else -c₁⁻¹ := by
    intro i y; rcases fin2_cases i with rfl | rfl
    · change deriv (fun x : ℝ ↦ x / c₀) y = c₀⁻¹
      simp only [div_eq_mul_inv]
      exact ((hasDerivAt_id y).mul_const c₀⁻¹).deriv.trans (one_mul _)
    · change deriv g₁ y = -c₁⁻¹
      rw [hg₁_eq]
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + (-1 : ℝ) * x) (-1) y := by
        simpa using ((hasDerivAt_id y).const_mul (-1 : ℝ)).const_add 1
      exact (h1.mul_const c₁⁻¹).deriv.trans (by ring)
  refine isExpandingPiecewiseC1AlphaFullBranches_of_components le_rfl ?_ ?_
    ⟨1, one_pos, 1, one_pos, ?_⟩
  · intro i; rcases fin2_cases i with rfl | rfl
    · simp only [Matrix.cons_val_zero]; exact ⟨le_rfl, hc₀, hc₀_lt.le⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by linarith, by linarith, le_rfl⟩
  · intro i hi; rcases fin2_cases i with rfl | rfl
    · change c₀ ≤ 1 - c₁; linarith
    · exfalso; simp at hi
  · intro i; rcases fin2_cases i with rfl | rfl
    · refine ⟨Φ_ext 0, fun x hx ↦ hf0 hx, hdiff₀,
        ⟨0, fun x _ y _ ↦ by simp [g_deriv 0 x, g_deriv 0 y]⟩, fun y _ ↦ ?_, ?_, ?_, ?_⟩
      · simp only [g_deriv 0 y, ↓reduceIte, abs_of_pos (inv_pos.mpr hc₀)]
        exact (one_lt_inv₀ hc₀).mpr hc₀_lt
      · simp only [Matrix.cons_val_zero, Φ_ext]
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨div_nonneg hx.1 hc₀.le, (div_le_one hc₀).mpr hx.2⟩
        · intro hz
          exact ⟨c₀ * z, ⟨mul_nonneg hc₀.le hz.1, by nlinarith [hz.2]⟩,
            mul_div_cancel_left₀ _ hc₀.ne'⟩
      · intro x hx
        simp only [Matrix.cons_val_zero, ↓reduceIte, Φ_ext]
        exact ⟨⟨mul_nonneg hc₀.le hx.1, by nlinarith [hx.2]⟩, mul_div_cancel_left₀ _ hc₀.ne'⟩
      · intro y _
        simp only [↓reduceIte, Φ_ext]
        exact mul_div_cancel₀ _ hc₀.ne'
    · refine ⟨Φ_ext 1, fun x hx ↦ hf1 hx, hdiff₁,
        ⟨0, fun x _ y _ ↦ by simp [g_deriv 1 x, g_deriv 1 y]⟩, fun y _ ↦ ?_, ?_, ?_, ?_⟩
      · simp only [g_deriv 1 y, one_ne_zero, ↓reduceIte, abs_neg, abs_of_pos (inv_pos.mpr hc₁)]
        exact (one_lt_inv₀ hc₁).mpr hc₁_lt
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Φ_ext, one_ne_zero, ↓reduceIte,
          g₁]
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨div_nonneg (sub_nonneg.mpr hx.2) hc₁.le, (div_le_one hc₁).mpr (by linarith [hx.1])⟩
        · intro hz
          exact ⟨1 - c₁ * z, ⟨by nlinarith [hz.2], by nlinarith [hz.1]⟩,
            by field_simp [hc₁.ne']; ring⟩
      · intro x hx
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, ↓reduceIte, Φ_ext,
          g₁]
        refine ⟨⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩, ?_⟩
        field_simp [hc₁.ne']; ring
      · intro y _
        simp only [one_ne_zero, ↓reduceIte, Φ_ext, g₁]
        field_simp [hc₁.ne']; ring

private lemma exists_revSecondAffine_isConformalIFS {a₀ a₁ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hsum : a₀ + a₁ ≤ 1) :
    ∃ δ > 0, IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ a₀ * x else fun x ↦ 1 - a₁ * x)
      (Icc 0 1) (Ioo (-δ) (1 + δ)) := by
  let Φ : Fin 2 → ℝ → ℝ := fun i ↦ if i = 0 then fun x ↦ a₀ * x else fun x ↦ 1 - a₁ * x
  have hmaps : ∀ i : Fin 2, MapsTo (Φ i) (Icc 0 1) (Icc 0 1) := by
    intro i x hx
    rcases fin2_cases i with rfl | rfl
    · simp only [Φ, ↓reduceIte]; refine ⟨mul_nonneg ha₀.le hx.1, ?_⟩; nlinarith [hx.2, hsum]
    · simp only [Φ, one_ne_zero, ↓reduceIte]; refine ⟨?_, ?_⟩ <;> nlinarith [hx.1, hx.2, hsum]
  have hdisj : Pairwise fun i j : Fin 2 ↦ Disjoint (Φ i '' Ioo 0 1) (Φ j '' Ioo 0 1) := by
    intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact absurd rfl hij
    · refine Set.disjoint_left.mpr ?_; rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hy⟩
      simp only [Φ, ↓reduceIte, one_ne_zero] at hy ⊢; nlinarith [hx.2, hz.2, hsum]
    · refine Set.disjoint_left.mpr ?_; rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hy⟩
      simp only [Φ, ↓reduceIte, one_ne_zero] at hy ⊢; nlinarith [hx.2, hz.2, hsum]
    · exact absurd rfl hij
  have hdiff : ∀ i : Fin 2, DifferentiableOn ℝ (Φ i) (Ioo (0 - 1) (1 + 1)) := fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · exact (differentiable_const a₀ |>.mul differentiable_id).differentiableOn
    · exact ((differentiable_const 1).sub
        (differentiable_const a₁ |>.mul differentiable_id)).differentiableOn
  have hderiv : ∀ i : Fin 2, ∀ x : ℝ, deriv (Φ i) x = if i = 0 then a₀ else -a₁ := fun i x ↦ by
    rcases fin2_cases i with rfl | rfl
    · simp [Φ]
    · have heq : Φ 1 = fun y : ℝ ↦ 1 + (-a₁) * y := by ext y; simp [Φ]; ring
      rw [heq]
      have hd : HasDerivAt (fun y : ℝ ↦ 1 + (-a₁) * y) (-a₁) x := by
        simpa using ((hasDerivAt_id x).const_mul (-a₁)).const_add 1
      simp only [one_ne_zero, ↓reduceIte, hd.deriv]
  have hhold : ∀ i : Fin 2, ∃ C : ℝ≥0,
      HolderOnWith C (Real.toNNReal 1) (deriv (Φ i)) (Ioo (0 - 1) (1 + 1)) := fun i ↦
    ⟨0, fun x _ y _ ↦ by simp [hderiv i x, hderiv i y]⟩
  have hbd : ∀ i : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 < |deriv (Φ i) x| ∧ |deriv (Φ i) x| < 1 := by
    intro i x _; rw [hderiv i x]
    rcases fin2_cases i with rfl | rfl
    · simp only [↓reduceIte]; exact ⟨abs_pos.mpr ha₀.ne', by rw [abs_of_pos ha₀]; linarith⟩
    · simp only [one_ne_zero, ↓reduceIte, abs_neg]
      exact ⟨abs_pos.mpr ha₁.ne', by rw [abs_of_pos ha₁]; linarith⟩
  have hC1 : IsOneDimC1AlphaIFS Φ 0 1 :=
    ⟨zero_lt_one, hmaps, hdisj, 1, one_pos, 1, one_pos, hdiff, hhold, hbd⟩
  obtain ⟨δ', hδ', hIFS⟩ := hC1.exists_isConformalIFS
  refine ⟨δ', hδ', by simpa [Φ, zero_sub, zero_add] using hIFS⟩

private lemma exists_affineTwoBranch_isConformalIFS' {a₀ a₁ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hsum : a₀ + a₁ ≤ 1) :
    ∃ δ > 0, IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ a₀ * x else fun x ↦ a₁ * x + (1 - a₁))
      (Icc 0 1) (Ioo (-δ) (1 + δ)) := by
  let Φ : Fin 2 → ℝ → ℝ := fun i ↦ if i = 0 then fun x ↦ a₀ * x else fun x ↦ a₁ * x + (1 - a₁)
  have hmaps : ∀ i : Fin 2, MapsTo (Φ i) (Icc 0 1) (Icc 0 1) := by
    intro i x hx
    rcases fin2_cases i with rfl | rfl
    · simp only [Φ, ↓reduceIte]; refine ⟨mul_nonneg ha₀.le hx.1, ?_⟩; nlinarith [hx.2, hsum]
    · simp only [Φ, one_ne_zero, ↓reduceIte]; refine ⟨?_, ?_⟩ <;> nlinarith [hx.1, hx.2, hsum]
  have hdisj : Pairwise fun i j : Fin 2 ↦ Disjoint (Φ i '' Ioo 0 1) (Φ j '' Ioo 0 1) := by
    intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact absurd rfl hij
    · refine Set.disjoint_left.mpr ?_; rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hy⟩
      simp only [Φ, ↓reduceIte, one_ne_zero] at hy ⊢; nlinarith [hx.2, hz.1, hsum]
    · refine Set.disjoint_left.mpr ?_; rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hy⟩
      simp only [Φ, ↓reduceIte, one_ne_zero] at hy ⊢; nlinarith [hx.1, hz.2, hsum]
    · exact absurd rfl hij
  have hdiff : ∀ i : Fin 2, DifferentiableOn ℝ (Φ i) (Ioo (0 - 1) (1 + 1)) := fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · exact (differentiable_const a₀ |>.mul differentiable_id).differentiableOn
    · exact ((differentiable_const a₁ |>.mul differentiable_id).add_const (1 - a₁)).differentiableOn
  have hderiv : ∀ i : Fin 2, ∀ x : ℝ, deriv (Φ i) x = if i = 0 then a₀ else a₁ := fun i x ↦ by
    rcases fin2_cases i with rfl | rfl <;> simp [Φ]
  have hhold : ∀ i : Fin 2, ∃ C : ℝ≥0,
      HolderOnWith C (Real.toNNReal 1) (deriv (Φ i)) (Ioo (0 - 1) (1 + 1)) := fun i ↦
    ⟨0, fun x _ y _ ↦ by simp [hderiv i x, hderiv i y]⟩
  have hbd : ∀ i : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 < |deriv (Φ i) x| ∧ |deriv (Φ i) x| < 1 := by
    intro i x _; rw [hderiv i x]
    rcases fin2_cases i with rfl | rfl
    · simp only [↓reduceIte]; exact ⟨abs_pos.mpr ha₀.ne', by rw [abs_of_pos ha₀]; linarith⟩
    · simp only [one_ne_zero, ↓reduceIte]
      exact ⟨abs_pos.mpr ha₁.ne', by rw [abs_of_pos ha₁]; linarith⟩
  have hC1 : IsOneDimC1AlphaIFS Φ 0 1 :=
    ⟨zero_lt_one, hmaps, hdisj, 1, one_pos, 1, one_pos, hdiff, hhold, hbd⟩
  obtain ⟨δ', hδ', hIFS⟩ := hC1.exists_isConformalIFS
  refine ⟨δ', hδ', by simpa [Φ, zero_sub, zero_add] using hIFS⟩

private lemma twoBranch_half_limitSet_eq_Icc01 {Φ : Fin 2 → ℝ → ℝ} {V : Set ℝ}
    (h_g : IsConformalIFS Φ (Icc 0 1) V)
    (hd : ∀ w : Word (Fin 2), derivSupNorm Φ V w = (1 / 2 : ℝ) ^ w.length) :
    h_g.limitSet = Icc 0 1 := by
  have hsum1 : ∀ n : ℕ, cifsPressureSum Φ V n 1 = 1 := fun n ↦ by
    let he : (Fin n → Fin 2) ≃ {w : Word (Fin 2) // w.length = n} :=
      ⟨fun f ↦ ⟨List.ofFn f, by simp⟩, fun w j ↦ w.1[j.1]'(by rw [w.2]; exact j.2),
        fun f ↦ by ext j; simp,
        fun w ↦ Subtype.ext (List.ext_getElem (by simp [w.2]) fun j _ _ ↦ by simp)⟩
    rw [cifsPressureSum_def, ← he.tsum_eq, tsum_fintype]
    have hterm : ∀ f : Fin n → Fin 2,
        ENNReal.ofReal (derivSupNorm Φ V (List.ofFn f) ^ (1 : ℝ)) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun f ↦ by
      rw [Real.rpow_one, hd, List.length_ofFn]
    simp only [he, Equiv.coe_fn_mk, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ n),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have htend : Tendsto (fun _ : ℕ ↦ (0 : EReal)) atTop (𝓝 (cifsPressure Φ V 1)) := by
    refine (h_g.tendsto_cifsPressure 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have _ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum1 n]
    simp
  have hP1 : cifsPressure Φ V 1 = 0 := tendsto_nhds_unique htend tendsto_const_nhds
  exact h_g.limitSet_eq_Icc_iff_cifsPressure_one_eq_zero.mpr hP1

private lemma wordMap_half_derivSupNorm {Φ : Fin 2 → ℝ → ℝ} {V : Set ℝ}
    (h_g : IsConformalIFS Φ (Icc 0 1) V)
    (haff : ∀ u : Word (Fin 2), ∃ sgn c : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∀ x : ℝ,
      wordMap Φ u x = sgn * (1 / 2 : ℝ) ^ u.length * x + c)
    (w : Word (Fin 2)) :
    derivSupNorm Φ V w = (1 / 2 : ℝ) ^ w.length := by
  obtain ⟨sgn, c, hsgn, hc⟩ := haff w
  have hnorm : ∀ x : ℝ, ‖fderiv ℝ (wordMap Φ w) x‖ = (1 / 2 : ℝ) ^ w.length := fun x ↦ by
    have heq : wordMap Φ w = fun y : ℝ ↦ (sgn * (1 / 2 : ℝ) ^ w.length) * y + c := funext hc
    have hd : HasDerivAt (wordMap Φ w) (sgn * (1 / 2 : ℝ) ^ w.length) x := by
      rw [heq]
      simpa using ((hasDerivAt_id x).const_mul (sgn * (1 / 2 : ℝ) ^ w.length)).add_const c
    rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_mul]
    have habs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [habs, one_mul, abs_of_nonneg (by positivity)]
  let _ : Nonempty V := h_g.isConnected_V.nonempty.to_subtype
  rw [derivSupNorm_def]
  change (⨆ x : V, ‖fderiv ℝ (wordMap Φ w) x‖) = _
  simp_rw [hnorm]
  exact ciSup_const

private lemma doubling_rev_limitSet_eq_Icc01 {V : Set ℝ}
    (h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ 1 - x / 2)
      (Icc 0 1) V) :
    h_g.limitSet = Icc 0 1 := by
  refine twoBranch_half_limitSet_eq_Icc01 h_g (wordMap_half_derivSupNorm h_g fun u ↦ ?_)
  induction u with
  | nil => exact ⟨1, 0, Or.inl rfl, fun x ↦ by simp [wordMap_nil]⟩
  | cons i u ih =>
    obtain ⟨sgn, c, hsgn, hc⟩ := ih
    rcases fin2_cases i with rfl | rfl
    · refine ⟨sgn, c / 2, hsgn, fun x ↦ ?_⟩
      rw [wordMap_cons, Function.comp_apply, hc x, List.length_cons, pow_succ']
      simp only [↓reduceIte]; ring
    · refine ⟨-sgn, 1 - c / 2, by rcases hsgn with rfl | rfl <;> simp, fun x ↦ ?_⟩
      rw [wordMap_cons, Function.comp_apply, hc x, List.length_cons, pow_succ']
      simp only [one_ne_zero, ↓reduceIte]; ring

private lemma doubling_limitSet_eq_Icc01' {V : Set ℝ}
    (h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) V) :
    h_g.limitSet = Icc 0 1 := by
  refine twoBranch_half_limitSet_eq_Icc01 h_g (wordMap_half_derivSupNorm h_g fun u ↦ ?_)
  induction u with
  | nil => exact ⟨1, 0, Or.inl rfl, fun x ↦ by simp [wordMap_nil]⟩
  | cons i u ih =>
    obtain ⟨sgn, c, hsgn, hc⟩ := ih
    rcases fin2_cases i with rfl | rfl
    · refine ⟨sgn, c / 2, hsgn, fun x ↦ ?_⟩
      rw [wordMap_cons, Function.comp_apply, hc x, List.length_cons, pow_succ']
      simp only [↓reduceIte]; ring
    · refine ⟨sgn, (c + 1) / 2, hsgn, fun x ↦ ?_⟩
      rw [wordMap_cons, Function.comp_apply, hc x, List.length_cons, pow_succ']
      simp only [one_ne_zero, ↓reduceIte]; ring

private lemma ordered_twoBranch_of_le (Φ : Fin 2 → ℝ → ℝ)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, Φ 0 x ≤ Φ 1 y) :
    ∀ i : Fin 2, (hi : i.1 + 1 < 2) →
      sSup (Φ i '' Icc (0 : ℝ) 1) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc (0 : ℝ) 1) := fun i hi ↦ by
  have hi0 : i = 0 := Fin.ext (by omega); subst hi0
  rw [show (⟨(0 : Fin 2).1 + 1, hi⟩ : Fin 2) = 1 from rfl]
  refine csSup_le ⟨Φ 0 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  refine le_csInf ⟨Φ 1 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h x hx y hy

private lemma parityFlipSeq_surjective : Function.Surjective parityFlipSeq := fun ω ↦ by
  let ω₀ : ℕ → Fin 2 := fun k ↦
    if Even ((Finset.range k).filter (fun i ↦ ω i = 1)).card then ω k else 1 - ω k
  refine ⟨ω₀, funext fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hfilt : (Finset.range k).filter (fun i ↦ parityFlipSeq ω₀ i = 1) =
        (Finset.range k).filter (fun i ↦ ω i = 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨hi, hpi⟩ ↦ ⟨hi, by rwa [← ih i hi]⟩,
        fun ⟨hi, hpi⟩ ↦ ⟨hi, by rwa [ih i hi]⟩⟩
    rw [parityFlipSeq_eq, hfilt]
    dsimp only [ω₀]
    split_ifs <;> [rfl; (rcases fin2_cases (ω k) with h0 | h0 <;> simp [h0])]

private lemma abs_deriv_div_const {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |deriv (fun y : ℝ ↦ y / c) x| = c⁻¹ := by
  rw [show deriv (fun y : ℝ ↦ y / c) x = c⁻¹ by simp [div_eq_mul_inv], abs_of_pos (inv_pos.mpr hc)]

private lemma abs_deriv_add_div_const {c : ℝ} (hc : 0 < c) (b x : ℝ) :
    |deriv (fun y : ℝ ↦ (y + b) / c) x| = c⁻¹ := by
  have heq : (fun y : ℝ ↦ (y + b) / c) = fun y ↦ (y + b) * c⁻¹ := by ext y; ring
  have hd : deriv (fun y : ℝ ↦ (y + b) / c) x = c⁻¹ := by
    rw [heq]; exact (((hasDerivAt_id x).add_const b).mul_const c⁻¹).deriv.trans (one_mul _)
  rw [hd, abs_of_pos (inv_pos.mpr hc)]

private lemma abs_deriv_one_sub_div_const {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |deriv (fun y : ℝ ↦ 1 - y / c) x| = c⁻¹ := by
  have heq : (fun y : ℝ ↦ 1 - y / c) = fun y ↦ 1 + (-c⁻¹) * y := by ext y; ring
  have hd : deriv (fun y : ℝ ↦ 1 - y / c) x = -c⁻¹ := by
    rw [heq]
    have hda : HasDerivAt (fun y : ℝ ↦ 1 + (-c⁻¹) * y) (-c⁻¹) x := by
      simpa using ((hasDerivAt_id x).const_mul (-c⁻¹)).const_add 1
    exact hda.deriv
  rw [hd, abs_neg, abs_of_pos (inv_pos.mpr hc)]

end Helpers

/-! ### Section 2: Counterexamples for Branch Boundaries (Eq. (18)) and Example 5.3 -/

section Example53

/-- **Section 5 branch-boundary and Eq. (18) counterexample**: in Example 5.3
(`Equality-of-Holder-exponents-revised.tex:767-771, 824-834`), for the middle-thirds Cantor map
`f` and the doubling map `g` (`2x` on `[0, 1/2)`, `2x - 1` on `[1/2, 1]`), with conjugacy `Θ`:
1. Pointwise semiconjugacy fails at the branch boundary `1 / 3`:
   `Θ (f (1 / 3)) = 1 ≠ 0 = g (Θ (1 / 3))`.
2. Literal Eq. (18) fails at `1 / 3`: `(1, 0, 0, ...)` lies in `π_g⁻¹((-\infty, Θ(1/3)])`
   (`π_g(1, 0, 0, ...) = 1/2 = Θ(1/3)`) but not `π_f⁻¹((-\infty, 1/3])` (`2/3 > 1/3`). -/
theorem example53_branch_boundary_and_sets_counterexample :
    let f : ℝ → ℝ := fun x ↦ if x ≤ 1 / 3 then 3 * x else 3 * x - 2
    let g : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 2 * x else 2 * x - 1
    ∃ (V_f V_g : Set ℝ)
      (h_f : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3) (Icc 0 1) V_f)
      (h_g : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) (Icc 0 1) V_g)
      (Θ : ℝ → ℝ),
      IsBranchConjugacyMap h_f h_g Θ ∧
      Θ (f (1 / 3)) = 1 ∧ g (Θ (1 / 3)) = 0 ∧ Θ (f (1 / 3)) ≠ g (Θ (1 / 3)) ∧
      ((fun ω : ℕ → Fin 2 ↦ h_g.codingMap ω) ⁻¹' Iic (Θ (1 / 3)) ≠
        (fun ω : ℕ → Fin 2 ↦ h_f.codingMap ω) ⁻¹' Iic (1 / 3)) := by
  intro f g
  obtain ⟨δ_f, _, h_f'⟩ := exists_affineTwoBranch_isConformalIFS'
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  obtain ⟨δ_g, _, h_g'⟩ := exists_affineTwoBranch_isConformalIFS'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq_f : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 3 : ℝ) * x else
      fun x ↦ (1 / 3 : ℝ) * x + (1 - 1 / 3)) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3) := by
    ext i x; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
  have heq_g : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 2 : ℝ) * x else
      fun x ↦ (1 / 2 : ℝ) * x + (1 - 1 / 2)) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) := by
    ext i x; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
  let h_f : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3)
      (Icc 0 1) (Ioo (-δ_f) (1 + δ_f)) := heq_f ▸ h_f'
  let h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) (Ioo (-δ_g) (1 + δ_g)) := heq_g ▸ h_g'
  have hord_f := ordered_twoBranch_of_le
    (fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 3 else fun x : ℝ ↦ (x + 2) / 3)
    fun x hx y hy ↦ by simp only [↓reduceIte, one_ne_zero]; linarith [hx.1, hx.2, hy.1, hy.2]
  have hord_g := ordered_twoBranch_of_le
    (fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 2 else fun x : ℝ ↦ (x + 1) / 2)
    fun x hx y hy ↦ by simp only [↓reduceIte, one_ne_zero]; linarith [hx.1, hx.2, hy.1, hy.2]
  have hsig : SameBranchSignature
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3)
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) := by
    rw [sameBranchSignature_iff]; intro i
    rcases fin2_cases i with rfl | rfl <;> simp; norm_num
  obtain ⟨⟨Θ, hΘ, _⟩, _⟩ := existsUnique_isBranchConjugacyMap_and_eq_cdf
    (by norm_num) h_f h_g (doubling_limitSet_eq_Icc01' h_g) hord_f hord_g hsig
  let ω₀₁ : ℕ → Fin 2 := fun k ↦ if k = 0 then 0 else 1
  let ω₁₀ : ℕ → Fin 2 := fun k ↦ if k = 0 then 1 else 0
  let ω₁₁ : ℕ → Fin 2 := fun _ ↦ 1
  have hfix_map : ∀ {Φ : Fin 2 → ℝ → ℝ} {V : Set ℝ} (hΦ : IsConformalIFS Φ (Icc 0 1) V)
      (d : Fin 2) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hdz : Φ d z = z),
      hΦ.codingMap (fun _ ↦ d) = z := fun {Φ V} hΦ d {z} hz hdz ↦ by
    have hmem := hΦ.codingMap_mem_wordMap_image (fun _ ↦ d)
    have hconst : ∀ n : ℕ, wordMap Φ (seqRestrict (fun _ ↦ d) n) z = z := fun n ↦ by
      induction n with
      | zero => simp [wordMap_nil]
      | succ k ih =>
        have hr : seqRestrict (fun _ : ℕ ↦ d) (k + 1) = d :: seqRestrict (fun _ ↦ d) k := by
          rw [seqRestrict_succ]; rfl
        rw [hr, wordMap_cons, Function.comp_apply, ih, hdz]
    obtain ⟨C, _, ξ, hξ, hdiam⟩ := hΦ.exists_diam_wordMap_le_pow
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    have ht : Tendsto (fun n : ℕ ↦ C * ξ ^ n) atTop (𝓝 0) := by
      simpa [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2)
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    have h1 : z ∈ wordMap Φ (seqRestrict (fun _ ↦ d) n) '' Icc 0 1 :=
      ⟨z, hz, hconst n⟩
    have hd := dist_le_diam_of_mem (hΦ.isCompact_wordMap_image_X _).isBounded
      (hmem n) h1
    have hd' : diam (wordMap Φ (seqRestrict (fun _ ↦ d) n) '' Icc 0 1) ≤ C * ξ ^ n := by
      simpa [length_seqRestrict] using hdiam (seqRestrict (fun _ ↦ d) n)
    exact hd.trans (hd'.trans hn.le)
  have hf1 : h_f.codingMap ω₁₁ = 1 :=
    hfix_map h_f 1 (right_mem_Icc.mpr zero_le_one) <| by
      simp only [one_ne_zero, ↓reduceIte]; norm_num
  have hg1 : h_g.codingMap ω₁₁ = 1 :=
    hfix_map h_g 1 (right_mem_Icc.mpr zero_le_one) <| by
      simp only [one_ne_zero, ↓reduceIte]; norm_num
  have hf0 : h_f.codingMap (fun _ ↦ 0) = 0 :=
    hfix_map h_f 0 (left_mem_Icc.mpr zero_le_one) (by simp only [↓reduceIte, zero_div])
  have hg0 : h_g.codingMap (fun _ ↦ 0) = 0 :=
    hfix_map h_g 0 (left_mem_Icc.mpr zero_le_one) (by simp only [↓reduceIte, zero_div])
  have hf_ω01 : h_f.codingMap ω₀₁ = 1 / 3 := by
    have hpre : ω₀₁ = seqPrepend 0 ω₁₁ := by ext k; cases k <;> rfl
    rw [hpre, h_f.codingMap_seqPrepend, hf1]
    simp only [↓reduceIte, one_div]
  have hg_ω01 : h_g.codingMap ω₀₁ = 1 / 2 := by
    have hpre : ω₀₁ = seqPrepend 0 ω₁₁ := by ext k; cases k <;> rfl
    rw [hpre, h_g.codingMap_seqPrepend, hg1]
    simp only [↓reduceIte, one_div]
  have hf_ω10 : h_f.codingMap ω₁₀ = 2 / 3 := by
    have hpre : ω₁₀ = seqPrepend 1 (fun _ ↦ 0) := by ext k; cases k <;> rfl
    rw [hpre, h_f.codingMap_seqPrepend, hf0]
    simp only [one_ne_zero, ↓reduceIte, zero_add]
  have hg_ω10 : h_g.codingMap ω₁₀ = 1 / 2 := by
    have hpre : ω₁₀ = seqPrepend 1 (fun _ ↦ 0) := by ext k; cases k <;> rfl
    rw [hpre, h_g.codingMap_seqPrepend, hg0]
    simp only [one_ne_zero, ↓reduceIte, zero_add]
  have hΘ_map : ∀ ω : ℕ → Fin 2, Θ (h_f.codingMap ω) = h_g.codingMap ω :=
    isBranchConjugacyMap_intertwine hΘ
  have hΘ13 : Θ (1 / 3) = 1 / 2 := by
    rw [← hf_ω01, hΘ_map ω₀₁, hg_ω01]
  have hΘ1 : Θ 1 = 1 := by
    have h := hΘ_map ω₁₁
    rw [hf1, hg1] at h
    exact h
  have hf13 : f (1 / 3) = 1 := by simp only [f, le_refl, ↓reduceIte]; norm_num
  have hΘf13 : Θ (f (1 / 3)) = 1 := by rw [hf13, hΘ1]
  have hgΘ13 : g (Θ (1 / 3)) = 0 := by rw [hΘ13]; simp [g]
  have hset_ne : (fun ω : ℕ → Fin 2 ↦ h_g.codingMap ω) ⁻¹' Iic (Θ (1 / 3)) ≠
      (fun ω : ℕ → Fin 2 ↦ h_f.codingMap ω) ⁻¹' Iic (1 / 3) := by
    intro heq
    have hmem_g : ω₁₀ ∈ (fun ω : ℕ → Fin 2 ↦ h_g.codingMap ω) ⁻¹' Iic (Θ (1 / 3)) := by
      simp only [mem_preimage, mem_Iic, hg_ω10, hΘ13, le_refl]
    rw [heq, mem_preimage, mem_Iic, hf_ω10] at hmem_g
    norm_num at hmem_g
  refine ⟨_, _, h_f, h_g, Θ, hΘ, hΘf13, hgΘ13, by rw [hΘf13, hgΘ13]; norm_num, hset_ne⟩

/-- **Example 5.3 (`Equality-of-Holder-exponents-revised.tex:837-843`) literal-formula
counterexample**: the formulas printed in Example 5.3 for the second-branch-inverted
maps (`f̃_lit(x) = 4 - 3x` on `[2/3, 1]` and `g̃_lit(x) = 3 - 2x` on `[1/2, 1]`) map onto
`[1, 2]` rather than `[0, 1]` (`2 ∉ [0, 1]`), so neither satisfies
`IsExpandingPiecewiseC1AlphaFullBranches` onto `[0, 1]` (`3 - 3x` and `2 - 2x` are the unique affine
full-branch reversals onto `[0, 1]`). -/
theorem example53_literal_second_branch_not_full_branches :
    let f_lit : ℝ → ℝ := fun x ↦ if x ≤ 1 / 3 then 3 * x else 4 - 3 * x
    let g_lit : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 2 * x else 3 - 2 * x
    f_lit '' Icc (2 / 3 : ℝ) 1 = Icc 1 2 ∧
    g_lit '' Icc (1 / 2 : ℝ) 1 = Icc 1 2 ∧
    f_lit (2 / 3) = 2 ∧ g_lit (1 / 2) = 2 ∧
    (¬ ∃ φ_inv : Fin 2 → ℝ → ℝ,
      IsExpandingPiecewiseC1AlphaFullBranches f_lit ![0, 2 / 3] ![1 / 3, 1] φ_inv) ∧
    (¬ ∃ φ_inv : Fin 2 → ℝ → ℝ,
      IsExpandingPiecewiseC1AlphaFullBranches g_lit ![0, 1 / 2] ![1 / 2, 1] φ_inv) := by
  intro f_lit g_lit
  have himg_f : f_lit '' Icc (2 / 3 : ℝ) 1 = Icc 1 2 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have hgt : ¬ x ≤ 1 / 3 := by linarith [hx.1]
      simp only [f_lit, hgt, ↓reduceIte]; constructor <;> linarith [hx.1, hx.2]
    · intro hy
      refine ⟨(4 - y) / 3, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
      have hgt : ¬ (4 - y) / 3 ≤ 1 / 3 := by linarith [hy.2]
      simp only [f_lit, hgt, ↓reduceIte]; ring
  have himg_g : g_lit '' Icc (1 / 2 : ℝ) 1 = Icc 1 2 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have hge : ¬ x < 1 / 2 := not_lt.mpr hx.1
      simp only [g_lit, hge, ↓reduceIte]; constructor <;> linarith [hx.1, hx.2]
    · intro hy
      refine ⟨(3 - y) / 2, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
      have hge : ¬ (3 - y) / 2 < 1 / 2 := not_lt.mpr (by linarith [hy.2])
      simp only [g_lit, hge, ↓reduceIte]; ring
  have hf23 : f_lit (2 / 3) = 2 := by
    simp [f_lit]; norm_num
  have hg12 : g_lit (1 / 2) = 2 := by
    simp [g_lit]; norm_num
  have hnot_f : ¬ ∃ φ_inv : Fin 2 → ℝ → ℝ,
      IsExpandingPiecewiseC1AlphaFullBranches f_lit ![0, 2 / 3] ![1 / 3, 1] φ_inv := by
    rintro ⟨φ_inv, hf⟩
    obtain ⟨_, _, _, _, hbr⟩ := hf.branch_data
    obtain ⟨f_ext, heq, _, _, _, himg, _, _⟩ := hbr 1
    have heq_Ioo : EqOn f_ext (fun x ↦ 4 - 3 * x) (Ioo (2 / 3 : ℝ) 1) := fun x hx ↦ by
      have hgt : ¬ x ≤ 1 / 3 := by linarith [hx.1]
      have hx' := heq (by simpa using hx)
      dsimp only [f_lit] at hx'
      simp only [hgt, ↓reduceIte] at hx'
      exact hx'.symm
    have hval : f_ext (5 / 6) = 3 / 2 := by
      have h56 : (5 / 6 : ℝ) ∈ Ioo (2 / 3 : ℝ) 1 := by constructor <;> norm_num
      linarith [heq_Ioo h56]
    have hmem : f_ext (5 / 6) ∈ f_ext '' Icc (2 / 3 : ℝ) 1 :=
      mem_image_of_mem _ (by constructor <;> norm_num)
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at himg
    rw [himg, hval] at hmem
    norm_num at hmem
  have hnot_g : ¬ ∃ φ_inv : Fin 2 → ℝ → ℝ,
      IsExpandingPiecewiseC1AlphaFullBranches g_lit ![0, 1 / 2] ![1 / 2, 1] φ_inv := by
    rintro ⟨φ_inv, hg⟩
    obtain ⟨_, _, _, _, hbr⟩ := hg.branch_data
    obtain ⟨g_ext, heq, _, _, _, himg, _, _⟩ := hbr 1
    have heq_Ioo : EqOn g_ext (fun x ↦ 3 - 2 * x) (Ioo (1 / 2 : ℝ) 1) := fun x hx ↦ by
      have hge : ¬ x < 1 / 2 := not_lt.mpr hx.1.le
      have hx' := heq (by simpa using hx)
      dsimp only [g_lit] at hx'
      simp only [hge, ↓reduceIte] at hx'
      exact hx'.symm
    have hval : g_ext (3 / 4) = 3 / 2 := by
      have h34 : (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by constructor <;> norm_num
      linarith [heq_Ioo h34]
    have hmem : g_ext (3 / 4) ∈ g_ext '' Icc (1 / 2 : ℝ) 1 :=
      mem_image_of_mem _ (by constructor <;> norm_num)
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at himg
    rw [himg, hval] at hmem
    norm_num at hmem
  exact ⟨himg_f, himg_g, hf23, hg12, hnot_f, hnot_g⟩

/-- **Example 5.3 repaired reversed doubling map**: `g̃(x) = 2x` on `[0, 1/2)`
and `2 - 2x` on `[1/2, 1]` satisfies `IsExpandingPiecewiseC1AlphaFullBranches`. -/
theorem isExpandingPiecewiseC1AlphaFullBranches_doubling_reversed :
    IsExpandingPiecewiseC1AlphaFullBranches
      (fun x : ℝ ↦ if x < 1 / 2 then 2 * x else 2 - 2 * x) ![0, 1 / 2] ![1 / 2, 1]
      (fun i x ↦ if i = 0 then x / 2 else 1 - x / 2) := by
  have h := isExpandingPiecewiseC1AlphaFullBranches_twoBranchRevSecond
    (f := fun x : ℝ ↦ if x < 1 / 2 then 2 * x else 2 - 2 * x)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by norm_num)
    (fun x hx ↦ by dsimp only; simp only [hx.2, ↓reduceIte]; ring)
    (fun x hx ↦ by
      have hge : ¬ x < 1 / 2 := not_lt.mpr (by linarith [hx.1])
      dsimp only; simp only [hge, ↓reduceIte]; ring)
  have ha : (![0, 1 - 1 / 2] : Fin 2 → ℝ) = ![0, 1 / 2] := by
    ext i; fin_cases i <;> norm_num
  have hinv : (fun (i : Fin 2) (x : ℝ) ↦ if i = 0 then 1 / 2 * x else 1 - 1 / 2 * x) =
      fun i x ↦ if i = 0 then x / 2 else 1 - x / 2 := by
    ext i x; split_ifs <;> ring
  rwa [ha, hinv] at h

/-- **Example 5.3 repaired reversed `(m, n)` Cantor map**: `f̃(x) = m x` on
`[0, 1/m]` and `n - n x` on `[(n - 1)/n, 1]` satisfies `IsExpandingPiecewiseC1AlphaFullBranches`. -/
theorem isExpandingPiecewiseC1AlphaFullBranches_nonuniformCantor_reversed {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    IsExpandingPiecewiseC1AlphaFullBranches
      (fun x : ℝ ↦ if x ≤ (m : ℝ)⁻¹ then (m : ℝ) * x else (n : ℝ) * (1 - x))
      ![0, 1 - (n : ℝ)⁻¹] ![(m : ℝ)⁻¹, 1]
      (fun i x ↦ if i = 0 then x / (m : ℝ) else 1 - x / (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcm0 : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
  have hcn0 : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hcm1 : (m : ℝ)⁻¹ < 1 := (inv_lt_one₀ hm_pos).mpr (by linarith)
  have hcn1 : (n : ℝ)⁻¹ < 1 := (inv_lt_one₀ hn_pos).mpr (by linarith)
  have hsum : (m : ℝ)⁻¹ + (n : ℝ)⁻¹ ≤ 1 := by
    have h1 : (m : ℝ)⁻¹ ≤ 1 / 3 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h2 : (n : ℝ)⁻¹ ≤ 1 / 3 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  have h := isExpandingPiecewiseC1AlphaFullBranches_twoBranchRevSecond
    (f := fun x : ℝ ↦ if x ≤ (m : ℝ)⁻¹ then (m : ℝ) * x else (n : ℝ) * (1 - x))
    hcm0 hcm1 hcn0 hcn1 hsum
    (fun x hx ↦ by
      dsimp only; split_ifs with hle
      · rw [div_inv_eq_mul, mul_comm]
      · exact absurd hx.2.le hle)
    (fun x hx ↦ by
      have hgt : ¬ x ≤ (m : ℝ)⁻¹ := by linarith [hx.1, hsum]
      dsimp only; simp only [hgt, ↓reduceIte]; field_simp [hn_pos.ne'])
  have hinv : (fun (i : Fin 2) (x : ℝ) ↦
        if i = 0 then (m : ℝ)⁻¹ * x else 1 - (n : ℝ)⁻¹ * x) =
      fun i x ↦ if i = 0 then x / (m : ℝ) else 1 - x / (n : ℝ) := by
    ext i x; split_ifs <;> ring
  rwa [hinv] at h

/-- **Example 5.3**: the repaired second-branch-reversed ternary Cantor map
`f̃` (`3x` on `[0, 1/3]`, `3 - 3x` on `[2/3, 1]`) and doubling map `g̃` (`2x` on `[0, 1/2)`,
`2 - 2x` on `[1/2, 1]`) satisfy `IsExpandingPiecewiseC1AlphaFullBranches`, have
`SameBranchSignature`, and their unique branch conjugacy map `Θ̃` equals the original ternary Cantor
conjugacy map `Θ`. -/
theorem example53_reversed_conjugacy_eq :
    ∃ (V_f V_g V_f' V_g' : Set ℝ)
      (h_f : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3) (Icc 0 1) V_f)
      (h_g : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) (Icc 0 1) V_g)
      (h_f' : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ 1 - x / 3) (Icc 0 1) V_f')
      (h_g' : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ 1 - x / 2) (Icc 0 1) V_g')
      (Θ Θ_tilde : ℝ → ℝ),
      SameBranchSignature
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ 1 - x / 3)
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ 1 - x / 2) ∧
      IsBranchConjugacyMap h_f h_g Θ ∧
      IsBranchConjugacyMap h_f' h_g' Θ_tilde ∧
      Θ_tilde = Θ := by
  obtain ⟨δ_f, _, h_f0⟩ := exists_affineTwoBranch_isConformalIFS'
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  obtain ⟨δ_g, _, h_g0⟩ := exists_affineTwoBranch_isConformalIFS'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨δ_f', _, h_f0'⟩ := exists_revSecondAffine_isConformalIFS
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  obtain ⟨δ_g', _, h_g0'⟩ := exists_revSecondAffine_isConformalIFS
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq_f : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 3 : ℝ) * x else
      fun x ↦ (1 / 3 : ℝ) * x + (1 - 1 / 3)) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3) := by
    ext i x; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
  have heq_g : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 2 : ℝ) * x else
      fun x ↦ (1 / 2 : ℝ) * x + (1 - 1 / 2)) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) := by
    ext i x; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
  have heq_f' : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 3 : ℝ) * x else
      fun x ↦ 1 - (1 / 3 : ℝ) * x) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ 1 - x / 3) := by
    ext i x; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
  have heq_g' : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 2 : ℝ) * x else
      fun x ↦ 1 - (1 / 2 : ℝ) * x) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ 1 - x / 2) := by
    ext i x; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
  let h_f : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3)
      (Icc 0 1) (Ioo (-δ_f) (1 + δ_f)) := heq_f ▸ h_f0
  let h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) (Ioo (-δ_g) (1 + δ_g)) := heq_g ▸ h_g0
  let h_f' : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ 1 - x / 3)
      (Icc 0 1) (Ioo (-δ_f') (1 + δ_f')) := heq_f' ▸ h_f0'
  let h_g' : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ 1 - x / 2)
      (Icc 0 1) (Ioo (-δ_g') (1 + δ_g')) := heq_g' ▸ h_g0'
  have hord_f := ordered_twoBranch_of_le
    (fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 3 else fun x : ℝ ↦ (x + 2) / 3)
    fun x hx y hy ↦ by simp only [↓reduceIte, one_ne_zero]; linarith [hx.1, hx.2, hy.1, hy.2]
  have hord_g := ordered_twoBranch_of_le
    (fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 2 else fun x : ℝ ↦ (x + 1) / 2)
    fun x hx y hy ↦ by simp only [↓reduceIte, one_ne_zero]; linarith [hx.1, hx.2, hy.1, hy.2]
  have hord_f' := ordered_twoBranch_of_le
    (fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 3 else fun x : ℝ ↦ 1 - x / 3)
    fun x hx y hy ↦ by simp only [↓reduceIte, one_ne_zero]; linarith [hx.1, hx.2, hy.1, hy.2]
  have hord_g' := ordered_twoBranch_of_le
    (fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 2 else fun x : ℝ ↦ 1 - x / 2)
    fun x hx y hy ↦ by simp only [↓reduceIte, one_ne_zero]; linarith [hx.1, hx.2, hy.1, hy.2]
  have hsig : SameBranchSignature
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3)
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) := by
    rw [sameBranchSignature_iff]; intro i
    rcases fin2_cases i with rfl | rfl <;> simp; norm_num
  have hsig' : SameBranchSignature
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ 1 - x / 3)
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ 1 - x / 2) := by
    rw [sameBranchSignature_iff]; intro i
    rcases fin2_cases i with rfl | rfl <;> simp; norm_num
  obtain ⟨⟨Θ, hΘ, _⟩, _⟩ := existsUnique_isBranchConjugacyMap_and_eq_cdf
    (by norm_num) h_f h_g (doubling_limitSet_eq_Icc01' h_g) hord_f hord_g hsig
  obtain ⟨⟨Θ', _, huniq'⟩, _⟩ := existsUnique_isBranchConjugacyMap_and_eq_cdf
    (by norm_num) h_f' h_g' (doubling_rev_limitSet_eq_Icc01 h_g') hord_f' hord_g' hsig'
  have h13 : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hcov_f_eq : ∀ ω : ℕ → Fin 2, h_f'.codingMap (parityFlipSeq ω) = h_f.codingMap ω := fun ω ↦ by
    have hcov := codingMap_reversedSecondBranch_parityFlipSeq h13 h_f0 h_f0' ω
    have htrans : ∀ {Φ₁ Φ₂ : Fin 2 → ℝ → ℝ} (he : Φ₁ = Φ₂) {V : Set ℝ}
        (h : IsConformalIFS Φ₁ (Icc 0 1) V) (σ : ℕ → Fin 2),
        (he ▸ h).codingMap σ = h.codingMap σ := by
      rintro Φ₁ Φ₂ rfl V h σ; rfl
    rw [show h_f' = (heq_f' ▸ h_f0') from rfl, show h_f = (heq_f ▸ h_f0) from rfl,
      htrans heq_f' h_f0' _, htrans heq_f h_f0 _, hcov]
  have hcov_g_eq : ∀ ω : ℕ → Fin 2, h_g'.codingMap (parityFlipSeq ω) = h_g.codingMap ω := fun ω ↦ by
    have hcov := codingMap_reversedSecondBranch_parityFlipSeq h12 h_g0 h_g0' ω
    have htrans : ∀ {Φ₁ Φ₂ : Fin 2 → ℝ → ℝ} (he : Φ₁ = Φ₂) {V : Set ℝ}
        (h : IsConformalIFS Φ₁ (Icc 0 1) V) (σ : ℕ → Fin 2),
        (he ▸ h).codingMap σ = h.codingMap σ := by
      rintro Φ₁ Φ₂ rfl V h σ; rfl
    rw [show h_g' = (heq_g' ▸ h_g0') from rfl, show h_g = (heq_g ▸ h_g0) from rfl,
      htrans heq_g' h_g0' _, htrans heq_g h_g0 _, hcov]
  have hlimit_eq : h_f'.limitSet = h_f.limitSet := by
    ext x; constructor
    · rintro ⟨ω, rfl⟩
      obtain ⟨ω₀, rfl⟩ := parityFlipSeq_surjective ω
      exact ⟨ω₀, (hcov_f_eq ω₀).symm⟩
    · rintro ⟨ω, rfl⟩
      exact ⟨parityFlipSeq ω, hcov_f_eq ω⟩
  have hΘ_is' : IsBranchConjugacyMap h_f' h_g' Θ :=
    isBranchConjugacyMap_of_components (isBranchConjugacyMap_continuous hΘ)
      (fun x hx ↦ isBranchConjugacyMap_locallyConstant hΘ x (hlimit_eq ▸ hx))
      fun ω ↦ by
        obtain ⟨ω₀, rfl⟩ := parityFlipSeq_surjective ω
        rw [hcov_f_eq ω₀, hcov_g_eq ω₀, isBranchConjugacyMap_intertwine hΘ ω₀]
  exact ⟨_, _, _, _, h_f, h_g, h_f', h_g', Θ, Θ, hsig', hΘ, hΘ_is', rfl⟩

end Example53

/-! ### Section 3: Example 5.4 — $(m, n)$ Cantor Maps and Reversed-Branch Invariance -/

section Example54

private lemma twoBranch_const_deriv_potential_vals {a₀ a₁ : ℝ}
    {Φ_f Φ_g : Fin 2 → ℝ → ℝ} {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (hdf0 : ∀ x ∈ Icc (0 : ℝ) 1, |deriv (Φ_f 0) x| = a₀)
    (hdf1 : ∀ x ∈ Icc (0 : ℝ) 1, |deriv (Φ_f 1) x| = a₁)
    (hdg : ∀ i : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, |deriv (Φ_g i) x| = (2 : ℝ)⁻¹) :
    ∀ ω : OneSidedMarkovSpace (FullRel (Fin 2)),
      oneDimGeometricPotential h_f ω = (if ω.1 0 = 0 then Real.log a₀ else Real.log a₁) ∧
      oneDimGeometricPotential h_g ω = Real.log (2 : ℝ)⁻¹ := fun ω ↦ by
  have hx_f := h_f.codingMap_mem_X (oneSidedMarkovShift (FullRel (Fin 2)) ω).1
  have hx_g := h_g.codingMap_mem_X (oneSidedMarkovShift (FullRel (Fin 2)) ω).1
  rw [oneDimGeometricPotential_apply, oneDimGeometricPotential_apply]
  refine ⟨?_, ?_⟩
  · rcases fin2_cases (ω.1 0) with h0 | h0
    · simp only [h0, ↓reduceIte, hdf0 _ hx_f]
    · simp only [h0, one_ne_zero, ↓reduceIte, hdf1 _ hx_f]
  · simp only [hdg (ω.1 0) _ hx_g]

private lemma twoBranch_birkhoffRatio_endpoints {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {Φ_f Φ_g : Fin 2 → ℝ → ℝ} {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (hdf0 : ∀ x ∈ Icc (0 : ℝ) 1, |deriv (Φ_f 0) x| = (m : ℝ)⁻¹)
    (hdf1 : ∀ x ∈ Icc (0 : ℝ) 1, |deriv (Φ_f 1) x| = (n : ℝ)⁻¹)
    (hdg : ∀ i : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, |deriv (Φ_g i) x| = (2 : ℝ)⁻¹) :
    let α_lo := min (Real.log 2 / Real.log m) (Real.log 2 / Real.log n)
    let α_hi := max (Real.log 2 / Real.log m) (Real.log 2 / Real.log n)
    birkhoffRatioLower (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) = α_lo ∧
    birkhoffRatioUpper (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) = α_hi := by
  intro α_lo α_hi
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlm_pos : 0 < Real.log m := Real.log_pos hm1
  have hln_pos : 0 < Real.log n := Real.log_pos hn1
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let φ := oneDimGeometricPotential h_f
  let ψ := oneDimGeometricPotential h_g
  let σ := oneSidedMarkovShift (FullRel (Fin 2))
  have hpot := twoBranch_const_deriv_potential_vals h_f h_g hdf0 hdf1 hdg
  have hS_bounds : ∀ (ω : OneSidedMarkovSpace (FullRel (Fin 2))) (k : ℕ), 1 ≤ k →
      α_lo ≤ birkhoffSum σ ψ k ω / birkhoffSum σ φ k ω ∧
      birkhoffSum σ ψ k ω / birkhoffSum σ φ k ω ≤ α_hi := fun ω k hk ↦ by
    let c₀ : ℕ := ((Finset.range k).filter (fun i ↦ (σ^[i] ω).1 0 = 0)).card
    let c₁ : ℕ := ((Finset.range k).filter (fun i ↦ (σ^[i] ω).1 0 ≠ 0)).card
    have hsplit : c₀ + c₁ = k := by
      dsimp [c₀, c₁]
      rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
    have hSψ : birkhoffSum σ ψ k ω = (k : ℝ) * (-Real.log 2) := by
      rw [birkhoffSum]
      calc ∑ i ∈ Finset.range k, ψ (σ^[i] ω)
          = ∑ _i ∈ Finset.range k, Real.log (2 : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun i _ ↦ (hpot (σ^[i] ω)).2
        _ = (k : ℝ) * Real.log (2 : ℝ)⁻¹ := by simp
        _ = (k : ℝ) * (-Real.log 2) := by rw [Real.log_inv]
    have hSφ : birkhoffSum σ φ k ω =
        -((c₀ : ℝ) * Real.log m + (c₁ : ℝ) * Real.log n) := by
      rw [birkhoffSum]
      have hterm : ∀ i ∈ Finset.range k,
          φ (σ^[i] ω) =
            (if (σ^[i] ω).1 0 = 0 then (-Real.log m) else 0) +
            (if (σ^[i] ω).1 0 ≠ 0 then (-Real.log n) else 0) := fun i _ ↦ by
        change oneDimGeometricPotential h_f (σ^[i] ω) = _
        rw [(hpot (σ^[i] ω)).1]
        by_cases h0 : (σ^[i] ω).1 0 = 0
        · simp [h0, Real.log_inv]
        · simp [h0, Real.log_inv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      change (c₀ : ℝ) * (-Real.log m) + (c₁ : ℝ) * (-Real.log n) = _
      ring
    have hden_pos : 0 < (c₀ : ℝ) * Real.log m + (c₁ : ℝ) * Real.log n := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hc01 : (0 : ℝ) < (c₀ : ℝ) + (c₁ : ℝ) := by exact_mod_cast hsplit ▸ hk
      have hmin_pos : 0 < min (Real.log m) (Real.log n) := lt_min hlm_pos hln_pos
      calc (0 : ℝ) < ((c₀ : ℝ) + (c₁ : ℝ)) * min (Real.log m) (Real.log n) := mul_pos hc01 hmin_pos
        _ ≤ (c₀ : ℝ) * Real.log m + (c₁ : ℝ) * Real.log n := by
          nlinarith [min_le_left (Real.log m) (Real.log n),
            min_le_right (Real.log m) (Real.log n)]
    have hratio_eq : birkhoffSum σ ψ k ω / birkhoffSum σ φ k ω =
        ((k : ℝ) * Real.log 2) / ((c₀ : ℝ) * Real.log m + (c₁ : ℝ) * Real.log n) := by
      rw [hSψ, hSφ, mul_neg, neg_div_neg_eq]
    rw [hratio_eq]
    have hmax_pos : 0 < max (Real.log m) (Real.log n) := lt_max_of_lt_left hlm_pos
    have hmin_pos : 0 < min (Real.log m) (Real.log n) := lt_min hlm_pos hln_pos
    have hden_le : (c₀ : ℝ) * Real.log m + (c₁ : ℝ) * Real.log n ≤
        (k : ℝ) * max (Real.log m) (Real.log n) := by
      have hk_eq : (k : ℝ) = (c₀ : ℝ) + (c₁ : ℝ) := by exact_mod_cast hsplit.symm
      rw [hk_eq]
      nlinarith [le_max_left (Real.log m) (Real.log n), le_max_right (Real.log m) (Real.log n)]
    have hden_ge : (k : ℝ) * min (Real.log m) (Real.log n) ≤
        (c₀ : ℝ) * Real.log m + (c₁ : ℝ) * Real.log n := by
      have hk_eq : (k : ℝ) = (c₀ : ℝ) + (c₁ : ℝ) := by exact_mod_cast hsplit.symm
      rw [hk_eq]
      nlinarith [min_le_left (Real.log m) (Real.log n), min_le_right (Real.log m) (Real.log n)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlo_frac : Real.log 2 / max (Real.log m) (Real.log n) ≤
        ((k : ℝ) * Real.log 2) / ((c₀ : ℝ) * Real.log m + (c₁ : ℝ) * Real.log n) := by
      calc Real.log 2 / max (Real.log m) (Real.log n)
          = ((k : ℝ) * Real.log 2) / ((k : ℝ) * max (Real.log m) (Real.log n)) :=
            (mul_div_mul_left _ _ hk_pos.ne').symm
        _ ≤ ((k : ℝ) * Real.log 2) / ((c₀ : ℝ) * Real.log m + (c₁ : ℝ) * Real.log n) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hhi_frac : ((k : ℝ) * Real.log 2) / ((c₀ : ℝ) * Real.log m + (c₁ : ℝ) * Real.log n) ≤
        Real.log 2 / min (Real.log m) (Real.log n) := by
      calc ((k : ℝ) * Real.log 2) / ((c₀ : ℝ) * Real.log m + (c₁ : ℝ) * Real.log n)
          ≤ ((k : ℝ) * Real.log 2) / ((k : ℝ) * min (Real.log m) (Real.log n)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hk_pos hmin_pos) hden_ge
        _ = Real.log 2 / min (Real.log m) (Real.log n) := mul_div_mul_left _ _ hk_pos.ne'
    have hlo_eq : α_lo = Real.log 2 / max (Real.log m) (Real.log n) := by
      dsimp only [α_lo]
      rcases le_total (Real.log m) (Real.log n) with hmn' | hmn'
      · rw [max_eq_right hmn', min_eq_right (div_le_div_of_nonneg_left hl2_pos.le hlm_pos hmn')]
      · rw [max_eq_left hmn', min_eq_left (div_le_div_of_nonneg_left hl2_pos.le hln_pos hmn')]
    have hhi_eq : α_hi = Real.log 2 / min (Real.log m) (Real.log n) := by
      dsimp only [α_hi]
      rcases le_total (Real.log m) (Real.log n) with hmn' | hmn'
      · rw [min_eq_left hmn', max_eq_left (div_le_div_of_nonneg_left hl2_pos.le hlm_pos hmn')]
      · rw [min_eq_right hmn', max_eq_right (div_le_div_of_nonneg_left hl2_pos.le hln_pos hmn')]
    rw [hlo_eq, hhi_eq]
    exact ⟨hlo_frac, hhi_frac⟩
  let ω₀ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 0, fun _ ↦ trivial⟩
  let ω₁ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 1, fun _ ↦ trivial⟩
  have hconst_0 : ∀ k : ℕ, 1 ≤ k →
      birkhoffSum σ ψ k ω₀ / birkhoffSum σ φ k ω₀ = Real.log 2 / Real.log m := fun k hk ↦ by
    rw [birkhoffSum, birkhoffSum]
    have h0' : ∀ i : ℕ, (σ^[i] ω₀).1 0 = 0 := fun i ↦ by
      rw [oneSidedMarkovShift_iterate_val_apply]
    have hψk : ∑ i ∈ Finset.range k, ψ (σ^[i] ω₀) = (k : ℝ) * (-Real.log 2) := by
      calc ∑ i ∈ Finset.range k, ψ (σ^[i] ω₀)
          = ∑ _ ∈ Finset.range k, Real.log (2 : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun i _ ↦ (hpot (σ^[i] ω₀)).2
        _ = (k : ℝ) * (-Real.log 2) := by simp [Real.log_inv]
    have hφk : ∑ i ∈ Finset.range k, φ (σ^[i] ω₀) = (k : ℝ) * (-Real.log m) := by
      calc ∑ i ∈ Finset.range k, φ (σ^[i] ω₀)
          = ∑ _ ∈ Finset.range k, Real.log (m : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun i _ ↦ by
              change oneDimGeometricPotential h_f (σ^[i] ω₀) = _
              have := (hpot (σ^[i] ω₀)).1; simpa [h0' i] using this
        _ = (k : ℝ) * (-Real.log m) := by simp [Real.log_inv]
    rw [hψk, hφk, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega)), neg_div_neg_eq]
  have hconst_1 : ∀ k : ℕ, 1 ≤ k →
      birkhoffSum σ ψ k ω₁ / birkhoffSum σ φ k ω₁ = Real.log 2 / Real.log n := fun k hk ↦ by
    rw [birkhoffSum, birkhoffSum]
    have h1' : ∀ i : ℕ, (σ^[i] ω₁).1 0 = 1 := fun i ↦ by
      rw [oneSidedMarkovShift_iterate_val_apply]
    have hψk : ∑ i ∈ Finset.range k, ψ (σ^[i] ω₁) = (k : ℝ) * (-Real.log 2) := by
      calc ∑ i ∈ Finset.range k, ψ (σ^[i] ω₁)
          = ∑ _ ∈ Finset.range k, Real.log (2 : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun i _ ↦ (hpot (σ^[i] ω₁)).2
        _ = (k : ℝ) * (-Real.log 2) := by simp [Real.log_inv]
    have hφk : ∑ i ∈ Finset.range k, φ (σ^[i] ω₁) = (k : ℝ) * (-Real.log n) := by
      calc ∑ i ∈ Finset.range k, φ (σ^[i] ω₁)
          = ∑ _ ∈ Finset.range k, Real.log (n : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun i _ ↦ by
              change oneDimGeometricPotential h_f (σ^[i] ω₁) = _
              have := (hpot (σ^[i] ω₁)).1; simp only [h1' i, one_ne_zero, ↓reduceIte] at this
              exact this
        _ = (k : ℝ) * (-Real.log n) := by simp [Real.log_inv]
    rw [hψk, hφk, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega)), neg_div_neg_eq]
  have hlim_0 : Filter.liminf (fun k ↦ birkhoffSum σ ψ k ω₀ / birkhoffSum σ φ k ω₀) atTop =
      Real.log 2 / Real.log m :=
    (Filter.liminf_congr (eventually_atTop.mpr ⟨1, hconst_0⟩)).trans (Filter.liminf_const _)
  have hlim_1 : Filter.liminf (fun k ↦ birkhoffSum σ ψ k ω₁ / birkhoffSum σ φ k ω₁) atTop =
      Real.log 2 / Real.log n :=
    (Filter.liminf_congr (eventually_atTop.mpr ⟨1, hconst_1⟩)).trans (Filter.liminf_const _)
  have hsup_0 : Filter.limsup (fun k ↦ birkhoffSum σ ψ k ω₀ / birkhoffSum σ φ k ω₀) atTop =
      Real.log 2 / Real.log m :=
    (Filter.limsup_congr (eventually_atTop.mpr ⟨1, hconst_0⟩)).trans (Filter.limsup_const _)
  have hsup_1 : Filter.limsup (fun k ↦ birkhoffSum σ ψ k ω₁ / birkhoffSum σ φ k ω₁) atTop =
      Real.log 2 / Real.log n :=
    (Filter.limsup_congr (eventually_atTop.mpr ⟨1, hconst_1⟩)).trans (Filter.limsup_const _)
  have hlo_all : ∀ ω : OneSidedMarkovSpace (FullRel (Fin 2)),
      α_lo ≤ Filter.liminf (fun k ↦ birkhoffSum σ ψ k ω / birkhoffSum σ φ k ω) atTop := fun ω ↦
    le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge ⟨α_hi, by
      simp only [eventually_map, eventually_atTop]
      exact ⟨1, fun k hk ↦ (hS_bounds ω k hk).2⟩⟩)
      (eventually_atTop.mpr ⟨1, fun k hk ↦ (hS_bounds ω k hk).1⟩)
  have hhi_all : ∀ ω : OneSidedMarkovSpace (FullRel (Fin 2)),
      Filter.limsup (fun k ↦ birkhoffSum σ ψ k ω / birkhoffSum σ φ k ω) atTop ≤ α_hi := fun ω ↦
    limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le ⟨α_lo, by
      simp only [eventually_map, eventually_atTop]
      exact ⟨1, fun k hk ↦ (hS_bounds ω k hk).1⟩⟩)
      (eventually_atTop.mpr ⟨1, fun k hk ↦ (hS_bounds ω k hk).2⟩)
  refine ⟨le_antisymm ?_ (le_csInf (Set.range_nonempty _) (by rintro _ ⟨ω, rfl⟩; exact hlo_all ω)),
    le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨ω, rfl⟩; exact hhi_all ω)) ?_⟩
  · rw [birkhoffRatioLower_def]; dsimp only [α_lo]
    rcases le_total (Real.log 2 / Real.log m) (Real.log 2 / Real.log n) with hle | hle
    · rw [min_eq_left hle, ← hlim_0]
      exact csInf_le ⟨α_lo, by rintro _ ⟨ω, rfl⟩; exact hlo_all ω⟩ ⟨ω₀, rfl⟩
    · rw [min_eq_right hle, ← hlim_1]
      exact csInf_le ⟨α_lo, by rintro _ ⟨ω, rfl⟩; exact hlo_all ω⟩ ⟨ω₁, rfl⟩
  · rw [birkhoffRatioUpper_def]; dsimp only [α_hi]
    rcases le_total (Real.log 2 / Real.log m) (Real.log 2 / Real.log n) with hle | hle
    · rw [max_eq_right hle, ← hsup_1]
      exact le_csSup ⟨α_hi, by rintro _ ⟨ω, rfl⟩; exact hhi_all ω⟩ ⟨ω₁, rfl⟩
    · rw [max_eq_left hle, ← hsup_0]
      exact le_csSup ⟨α_hi, by rintro _ ⟨ω, rfl⟩; exact hhi_all ω⟩ ⟨ω₀, rfl⟩

/-- **Example 5.4 (`Equality-of-Holder-exponents-revised.tex:860-881`) spectrum endpoints**:
for any `m, n ≥ 3`, the `(m, n)` Cantor inverse-branch IFS paired with the doubling IFS has exact
spectrum range
`[α_-, α_+] = [min (log 2 / log m) (log 2 / log n), max (log 2 / log m) (log 2 / log n)]`
(for both the original branches and the second-branch-reversed maps). -/
theorem nonuniformCantor_birkhoffRatio_endpoints {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else fun x ↦ (x + (n : ℝ) - 1) / (n : ℝ))
      (Icc 0 1) V_f)
    (h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) V_g) :
    birkhoffRatioLower (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) =
      min (Real.log 2 / Real.log m) (Real.log 2 / Real.log n) ∧
    birkhoffRatioUpper (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) =
      max (Real.log 2 / Real.log m) (Real.log 2 / Real.log n) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine twoBranch_birkhoffRatio_endpoints hm hn h_f h_g
    (fun x _ ↦ abs_deriv_div_const hm_pos x)
    (fun x _ ↦ by
      change |deriv (fun y : ℝ ↦ (y + (n : ℝ) - 1) / (n : ℝ)) x| = (n : ℝ)⁻¹
      simpa only [add_sub_assoc] using abs_deriv_add_div_const hn_pos ((n : ℝ) - 1) x)
    (fun i x _ ↦ by
      rcases fin2_cases i with rfl | rfl
      · exact abs_deriv_div_const two_pos x
      · exact abs_deriv_add_div_const two_pos 1 x)

/-- **Example 5.4 (`Equality-of-Holder-exponents-revised.tex:860-881`) full Corollary 5.1**:
for all `m, n ≥ 3` with `m ≠ n`, the `(m, n)` Cantor map paired with the doubling map admits a
unique branch conjugacy map `Θ` whose pointwise and simple Hölder spectra coincide with `β*(α)` on
`[min (log 2 / log m) (log 2 / log n), max (log 2 / log m) (log 2 / log n)]` (empty outside). -/
theorem nonuniformCantor_holder_spectrum {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ n) :
    let α_min := min (Real.log 2 / Real.log m) (Real.log 2 / Real.log n)
    let α_max := max (Real.log 2 / Real.log m) (Real.log 2 / Real.log n)
    ∃ (V_f V_g : Set ℝ)
      (h_f : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else fun x ↦ (x + (n : ℝ) - 1) / (n : ℝ))
        (Icc 0 1) V_f)
      (h_g : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
        (Icc 0 1) V_g)
      (Θ : ℝ → ℝ),
      IsBranchConjugacyMap h_f h_g Θ ∧
      α_min < α_max ∧
      (∀ α ∈ Icc α_min α_max,
        dimH (Real.pointwiseHolderLevelSet Θ α) =
          ENNReal.ofReal (sftBetaStar (FullRel (Fin 2))
            (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) α) ∧
        dimH (Real.simplePointwiseHolderLevelSet Θ α) =
          ENNReal.ofReal (sftBetaStar (FullRel (Fin 2))
            (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) α)) ∧
      (∀ α ∉ Icc α_min α_max,
        Real.pointwiseHolderLevelSet Θ α = ∅ ∧
        Real.simplePointwiseHolderLevelSet Θ α = ∅) := by
  intro α_min α_max
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum : (m : ℝ)⁻¹ + (n : ℝ)⁻¹ ≤ 1 := by
    have h1 : (m : ℝ)⁻¹ ≤ 1 / 3 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h2 : (n : ℝ)⁻¹ ≤ 1 / 3 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  obtain ⟨δ_f, _, h_f0⟩ := exists_affineTwoBranch_isConformalIFS'
    (inv_pos.mpr hm_pos) (inv_pos.mpr hn_pos) hsum
  obtain ⟨δ_g, _, h_g0⟩ := exists_affineTwoBranch_isConformalIFS'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq_f : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (m : ℝ)⁻¹ * x else
      fun x ↦ (n : ℝ)⁻¹ * x + (1 - (n : ℝ)⁻¹)) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else
        fun x ↦ (x + (n : ℝ) - 1) / (n : ℝ)) := by
    ext i x; rcases fin2_cases i with rfl | rfl <;> simp
    · ring
    · field_simp [hn_pos.ne']; ring
  have heq_g : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 2 : ℝ) * x else
      fun x ↦ (1 / 2 : ℝ) * x + (1 - 1 / 2)) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) := by
    ext i x; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
  let h_f : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else
        fun x ↦ (x + (n : ℝ) - 1) / (n : ℝ))
      (Icc 0 1) (Ioo (-δ_f) (1 + δ_f)) := heq_f ▸ h_f0
  let h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) (Ioo (-δ_g) (1 + δ_g)) := heq_g ▸ h_g0
  have hord_f := ordered_twoBranch_of_le
    (fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / (m : ℝ) else
      fun x : ℝ ↦ (x + (n : ℝ) - 1) / (n : ℝ)) fun x hx y hy ↦ by
    simp only [↓reduceIte, one_ne_zero]
    have h1 : x / (m : ℝ) ≤ (m : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hm_pos.le) hx.2
    have h2 : 1 - (n : ℝ)⁻¹ ≤ (y + (n : ℝ) - 1) / (n : ℝ) := by
      have hsub : 1 - (n : ℝ)⁻¹ = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
      rw [hsub]
      exact div_le_div_of_nonneg_right (by linarith [hy.1]) hn_pos.le
    linarith [h1, h2, hsum]
  have hord_g := ordered_twoBranch_of_le
    (fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 2 else fun x : ℝ ↦ (x + 1) / 2)
    fun x hx y hy ↦ by simp only [↓reduceIte, one_ne_zero]; linarith [hx.1, hx.2, hy.1, hy.2]
  have hsig : SameBranchSignature
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else
        fun x ↦ (x + (n : ℝ) - 1) / (n : ℝ))
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) := by
    rw [sameBranchSignature_iff]; intro i
    rcases fin2_cases i with rfl | rfl <;> simp only [↓reduceIte, one_ne_zero, zero_div, zero_add]
    · exact ⟨fun _ ↦ by norm_num, fun _ ↦ by rw [one_div]; exact inv_pos.mpr hm_pos⟩
    · have hlt1 : ((n : ℝ) - 1) / (n : ℝ) < (1 + (n : ℝ) - 1) / (n : ℝ) := by
        apply div_lt_div_of_pos_right _ hn_pos; linarith
      exact ⟨fun _ ↦ by norm_num, fun _ ↦ hlt1⟩
  have h_g_lim := doubling_limitSet_eq_Icc01' h_g
  obtain ⟨⟨Θ, hΘ, _⟩, _⟩ :=
    existsUnique_isBranchConjugacyMap_and_eq_cdf (by norm_num) h_f h_g h_g_lim hord_f hord_g hsig
  obtain ⟨hgap, hspec, hemp⟩ := branchConjugacyMap_holder_spectrum (by norm_num) h_f h_g h_g_lim
    hord_f hord_g hsig (nonuniformCantor_not_cohomologous_smul_of_ne hm hn hmn h_f h_g) hΘ
  obtain ⟨hlo_eq, hhi_eq⟩ := nonuniformCantor_birkhoffRatio_endpoints hm hn h_f h_g
  rw [hlo_eq, hhi_eq] at hgap hspec hemp
  exact ⟨_, _, h_f, h_g, Θ, hΘ, hgap, hspec, hemp⟩

/-- **Example 5.4 (`Equality-of-Holder-exponents-revised.tex:873-881`) reversed-branch spectrum
invariance**: reversing the second branch of both the `(m, n)` Cantor map `f` and the doubling map
`g` (`m, n ≥ 3`, `m ≠ n`) yields a new conjugacy map `Θ̃` with the exact same `α_-`, `α_+`,
scaling function `β`, Legendre transform `β*`, and pointwise Hölder spectrum
`dimH (pointwiseHolderLevelSet Θ̃ α) = dimH (pointwiseHolderLevelSet Θ α)` for every `α : ℝ`. -/
theorem nonuniformCantor_reversed_holder_spectrum_invariant {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ n) :
    ∃ (V_f V_g V_f' V_g' : Set ℝ)
      (h_f : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else fun x ↦ (x + (n : ℝ) - 1) / (n : ℝ))
        (Icc 0 1) V_f)
      (h_g : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
        (Icc 0 1) V_g)
      (h_f' : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else fun x ↦ 1 - x / (n : ℝ))
        (Icc 0 1) V_f')
      (h_g' : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ 1 - x / 2)
        (Icc 0 1) V_g')
      (Θ Θ_tilde : ℝ → ℝ),
      IsBranchConjugacyMap h_f h_g Θ ∧
      IsBranchConjugacyMap h_f' h_g' Θ_tilde ∧
      birkhoffRatioLower (oneDimGeometricPotential h_f') (oneDimGeometricPotential h_g') =
        birkhoffRatioLower (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) ∧
      birkhoffRatioUpper (oneDimGeometricPotential h_f') (oneDimGeometricPotential h_g') =
        birkhoffRatioUpper (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) ∧
      (∀ α : ℝ,
        sftBetaStar (FullRel (Fin 2)) (oneDimGeometricPotential h_f')
          (oneDimGeometricPotential h_g') α =
        sftBetaStar (FullRel (Fin 2)) (oneDimGeometricPotential h_f)
          (oneDimGeometricPotential h_g) α) ∧
      (∀ α : ℝ,
        dimH (Real.pointwiseHolderLevelSet Θ_tilde α) =
          dimH (Real.pointwiseHolderLevelSet Θ α) ∧
        dimH (Real.simplePointwiseHolderLevelSet Θ_tilde α) =
          dimH (Real.simplePointwiseHolderLevelSet Θ α)) := by
  obtain ⟨V_f, V_g, h_f, h_g, Θ, hΘ, _, hspec, hemp⟩ :=
    nonuniformCantor_holder_spectrum hm hn hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum : (m : ℝ)⁻¹ + (n : ℝ)⁻¹ ≤ 1 := by
    have h1 : (m : ℝ)⁻¹ ≤ 1 / 3 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h2 : (n : ℝ)⁻¹ ≤ 1 / 3 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  obtain ⟨δ_f', _, h_f0'⟩ := exists_revSecondAffine_isConformalIFS
    (inv_pos.mpr hm_pos) (inv_pos.mpr hn_pos) hsum
  obtain ⟨δ_g', _, h_g0'⟩ := exists_revSecondAffine_isConformalIFS
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq_f' : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (m : ℝ)⁻¹ * x else
      fun x ↦ 1 - (n : ℝ)⁻¹ * x) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else fun x ↦ 1 - x / (n : ℝ)) := by
    ext i x; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
  have heq_g' : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 2 : ℝ) * x else
      fun x ↦ 1 - (1 / 2 : ℝ) * x) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ 1 - x / 2) := by
    ext i x; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
  let h_f' : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else fun x ↦ 1 - x / (n : ℝ))
      (Icc 0 1) (Ioo (-δ_f') (1 + δ_f')) := heq_f' ▸ h_f0'
  let h_g' : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ 1 - x / 2)
      (Icc 0 1) (Ioo (-δ_g') (1 + δ_g')) := heq_g' ▸ h_g0'
  have hord_f' := ordered_twoBranch_of_le
    (fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / (m : ℝ) else fun x : ℝ ↦ 1 - x / (n : ℝ))
    fun x hx y hy ↦ by
    simp only [↓reduceIte, one_ne_zero]
    have h1 : x / (m : ℝ) ≤ (m : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hm_pos.le) hx.2
    have h2 : y / (n : ℝ) ≤ (n : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hn_pos.le) hy.2
    linarith [h1, h2, hsum]
  have hord_g' := ordered_twoBranch_of_le
    (fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 2 else fun x : ℝ ↦ 1 - x / 2)
    fun x hx y hy ↦ by simp only [↓reduceIte, one_ne_zero]; linarith [hx.1, hx.2, hy.1, hy.2]
  have hsig' : SameBranchSignature
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else fun x ↦ 1 - x / (n : ℝ))
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ 1 - x / 2) := by
    rw [sameBranchSignature_iff]; intro i
    rcases fin2_cases i with rfl | rfl <;> simp only [↓reduceIte, one_ne_zero, zero_div,
      sub_zero, one_div]
    · exact ⟨fun _ ↦ by norm_num, fun _ ↦ inv_pos.mpr hm_pos⟩
    · have hn0 : 1 - (n : ℝ)⁻¹ < 1 := by linarith [inv_pos.mpr hn_pos]
      have h20 : (1 : ℝ) - 2⁻¹ < 1 := by norm_num
      exact ⟨fun h ↦ absurd h (not_lt.mpr hn0.le), fun h ↦ absurd h (not_lt.mpr h20.le)⟩
  have h_g_lim' := doubling_rev_limitSet_eq_Icc01 h_g'
  obtain ⟨⟨Θ', hΘ', _⟩, _⟩ := existsUnique_isBranchConjugacyMap_and_eq_cdf
    (by norm_num) h_f' h_g' h_g_lim' hord_f' hord_g' hsig'
  have hpot_fg := twoBranch_const_deriv_potential_vals
    h_f h_g (fun x _ ↦ abs_deriv_div_const hm_pos x)
    (fun x _ ↦ by
      change |deriv (fun y : ℝ ↦ (y + (n : ℝ) - 1) / (n : ℝ)) x| = (n : ℝ)⁻¹
      simpa only [add_sub_assoc] using abs_deriv_add_div_const hn_pos ((n : ℝ) - 1) x)
    (fun i x _ ↦ by
      rcases fin2_cases i with rfl | rfl
      · exact abs_deriv_div_const two_pos x
      · exact abs_deriv_add_div_const two_pos 1 x)
  have hpot_fg' := twoBranch_const_deriv_potential_vals
    h_f' h_g' (fun x _ ↦ abs_deriv_div_const hm_pos x)
    (fun x _ ↦ abs_deriv_one_sub_div_const hn_pos x)
    (fun i x _ ↦ by
      rcases fin2_cases i with rfl | rfl
      · exact abs_deriv_div_const two_pos x
      · exact abs_deriv_one_sub_div_const two_pos x)
  have hφ_eq : oneDimGeometricPotential h_f' = oneDimGeometricPotential h_f := by
    ext ω; rw [(hpot_fg' ω).1, (hpot_fg ω).1]
  have hψ_eq : oneDimGeometricPotential h_g' = oneDimGeometricPotential h_g := by
    ext ω; rw [(hpot_fg' ω).2, (hpot_fg ω).2]
  have hnotcoh_scale' : ¬ ∃ c : ℝ, IsFullShiftCohomologous (oneDimGeometricPotential h_g')
      (c • oneDimGeometricPotential h_f') := by
    rw [hφ_eq, hψ_eq]
    exact nonuniformCantor_not_cohomologous_smul_of_ne hm hn hmn h_f h_g
  obtain ⟨_, hspec', hemp'⟩ := branchConjugacyMap_holder_spectrum (by norm_num) h_f' h_g' h_g_lim'
    hord_f' hord_g' hsig' hnotcoh_scale' hΘ'
  obtain ⟨hlo_eq, hhi_eq⟩ := nonuniformCantor_birkhoffRatio_endpoints hm hn h_f h_g
  have hlo_eq' : birkhoffRatioLower (oneDimGeometricPotential h_f')
      (oneDimGeometricPotential h_g') =
      birkhoffRatioLower (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) := by
    rw [hφ_eq, hψ_eq]
  have hhi_eq' : birkhoffRatioUpper (oneDimGeometricPotential h_f')
      (oneDimGeometricPotential h_g') =
      birkhoffRatioUpper (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) := by
    rw [hφ_eq, hψ_eq]
  have hbeta_eq : ∀ α : ℝ,
      sftBetaStar (FullRel (Fin 2)) (oneDimGeometricPotential h_f')
        (oneDimGeometricPotential h_g') α =
      sftBetaStar (FullRel (Fin 2)) (oneDimGeometricPotential h_f)
        (oneDimGeometricPotential h_g) α := fun α ↦ by
    rw [hφ_eq, hψ_eq]
  have hdim_eq : ∀ α : ℝ,
      dimH (Real.pointwiseHolderLevelSet Θ' α) = dimH (Real.pointwiseHolderLevelSet Θ α) ∧
      dimH (Real.simplePointwiseHolderLevelSet Θ' α) =
        dimH (Real.simplePointwiseHolderLevelSet Θ α) := fun α ↦ by
    by_cases hα : α ∈ Icc
        (min (Real.log 2 / Real.log m) (Real.log 2 / Real.log n))
        (max (Real.log 2 / Real.log m) (Real.log 2 / Real.log n))
    · have hα' : α ∈ Icc
          (birkhoffRatioLower (oneDimGeometricPotential h_f') (oneDimGeometricPotential h_g'))
          (birkhoffRatioUpper (oneDimGeometricPotential h_f') (oneDimGeometricPotential h_g')) := by
        rw [hlo_eq', hhi_eq', hlo_eq, hhi_eq]; exact hα
      have hs := hspec α hα
      have hs' := hspec' α hα'
      rw [hφ_eq, hψ_eq] at hs'
      exact ⟨hs'.1.trans hs.1.symm, hs'.2.trans hs.2.symm⟩
    · have hα' : α ∉ Icc
          (birkhoffRatioLower (oneDimGeometricPotential h_f') (oneDimGeometricPotential h_g'))
          (birkhoffRatioUpper (oneDimGeometricPotential h_f') (oneDimGeometricPotential h_g')) := by
        rw [hlo_eq', hhi_eq', hlo_eq, hhi_eq]; exact hα
      have he := hemp α hα
      have he' := hemp' α hα'
      rw [he'.1, he.1, he'.2, he.2]; exact ⟨rfl, rfl⟩
  exact ⟨_, _, _, _, h_f, h_g, h_f', h_g', Θ, Θ', hΘ, hΘ', hlo_eq', hhi_eq', hbeta_eq, hdim_eq⟩

end Example54

end Papers.arxiv_2509_11527
