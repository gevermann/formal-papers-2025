module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Blank, "Inheritance of shadowing
   for dynamical semigroups", arXiv:2501.00834, https://arxiv.org/abs/2501.00834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00834.Defs

import Mathlib.Analysis.PSeries

/-!
# Single-Perturbation Approximation, Monotone Envelopes, and Non-Autonomous Systems

Single-perturbation approximation properties, monotone envelope analysis, `(S, L)`-shadowing
(Theorem `t:main`(a)), and non-autonomous dynamical system definitions from Sections 2 and 5 of
Michael Blank, *Inheritance of shadowing for dynamical semigroups* (`arXiv:2501.00834v1`).

## Main declarations

- **Monotone envelope**: `monotoneEnvelope`, monotonicity (`antitoneOn_monotoneEnvelope_Ici`,
  `monotoneOn_monotoneEnvelope_Iic`), decay preservation
  (`tendsto_monotoneEnvelope_cocompact_zero`), and summability counterexample
  (`exists_summable_not_summable_monotoneEnvelope`).
- **Single-perturbation approximation**: `ApproximatesStrongly`, `ApproximatesWeakly`,
  `HasStrongSinglePerturbation`, `HasWeakSinglePerturbation`,
  `hasStrongSinglePerturbation_iff_at_zero`, `hasWeakSinglePerturbation_iff_at_zero`, and
  Theorem `t:main`(a) (`HasStrongSinglePerturbation.hasShadowingProp_single_limit`,
  `HasWeakSinglePerturbation.hasShadowingProp_single_limit`).
- **Non-autonomous dynamical systems**: `NonAutonomousSystem`, `IsNATrajectory`,
  `IsNATrajectoryFrom`, `naStepGap`, `naPerturbationSet`, `HasNABoundedGaps`,
  `IsNAPseudoTrajectory`, `HasNAShadowingProp`, `NAApproximatesStrongly`,
  `HasNAStrongSinglePerturbation`, and `hasNAShadowingProp_const_iff`.

## Source correspondence

- Section 2: `\cA_{s/w}(\phi)`,
  `\tilde\phi` (lines 394–398), time-shift reduction (Remark on lines 413–420), and
  Theorem `\ref{t:main}`(a).
- Section 5: non-autonomous trajectories, pseudo-trajectories, shadowing,
  and single-perturbation approximation.

## Formalization Notes

- Lines 394–398 introduce the monotone envelope `\tilde\phi`; while `\tilde\phi` preserves decay to
  `0` at `±∞`, summability of a nonnegative `φ` does not imply summability of `monotoneEnvelope φ`
  (`exists_summable_not_summable_monotoneEnvelope`).
-/

public section

namespace Papers.arxiv_2501_00834

open Filter Set
open scoped Topology

/-! ### 1. Monotone envelope -/

section MonotoneEnvelope

/-- Two-ray monotone envelope `\tilde\phi(k) = sup_{i ≤ k} φ(i)` for `k < 0` and
`sup_{i ≥ k} φ(i)` for `k ≥ 0`. -/
noncomputable def monotoneEnvelope (φ : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k < 0 then sSup (φ '' Iic k) else sSup (φ '' Ici k)
lemma monotoneEnvelope_def (φ : ℤ → ℝ) (k : ℤ) :
    monotoneEnvelope φ k = if k < 0 then sSup (φ '' Iic k) else sSup (φ '' Ici k) := by rfl
lemma monotoneEnvelope_of_neg {φ : ℤ → ℝ} {k : ℤ} (hk : k < 0) :
    monotoneEnvelope φ k = sSup (φ '' Iic k) := ite_eq_left hk
lemma monotoneEnvelope_of_nonneg {φ : ℤ → ℝ} {k : ℤ} (hk : 0 ≤ k) :
    monotoneEnvelope φ k = sSup (φ '' Ici k) := ite_eq_right hk.not_gt

/-- When `φ` is bounded above, `φ k ≤ monotoneEnvelope φ k` for all `k : ℤ`. -/
theorem le_monotoneEnvelope {φ : ℤ → ℝ} (hbdd : BddAbove (range φ)) (k : ℤ) :
    φ k ≤ monotoneEnvelope φ k := by
  by_cases hk : k < 0
  · rw [monotoneEnvelope_of_neg hk]
    exact le_csSup (hbdd.mono (image_subset_range φ _)) ⟨k, mem_Iic.mpr le_rfl, rfl⟩
  · rw [monotoneEnvelope_def, ite_eq_right hk]
    exact le_csSup (hbdd.mono (image_subset_range φ _)) ⟨k, mem_Ici.mpr le_rfl, rfl⟩

theorem monotoneEnvelope_nonneg {φ : ℤ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k) (hbdd : BddAbove (range φ))
    (k : ℤ) : 0 ≤ monotoneEnvelope φ k :=
  (hφ0 k).trans (le_monotoneEnvelope hbdd k)

/-- `monotoneEnvelope φ` is antitone on `{k : ℤ | 0 ≤ k}`. -/
theorem antitoneOn_monotoneEnvelope_Ici {φ : ℤ → ℝ} (hbdd : BddAbove (range φ)) :
    AntitoneOn (monotoneEnvelope φ) (Ici 0) := fun k₁ hk₁ k₂ hk₂ hk₁₂ ↦ by
  rw [monotoneEnvelope_of_nonneg hk₁, monotoneEnvelope_of_nonneg hk₂]
  exact csSup_le_csSup (hbdd.mono (image_subset_range φ _))
    ⟨φ k₂, k₂, mem_Ici.mpr le_rfl, rfl⟩ (image_mono (Ici_subset_Ici.mpr hk₁₂))

/-- `monotoneEnvelope φ` is monotone on `{k : ℤ | k ≤ -1}` (`k < 0`). -/
theorem monotoneOn_monotoneEnvelope_Iic {φ : ℤ → ℝ} (hbdd : BddAbove (range φ)) :
    MonotoneOn (monotoneEnvelope φ) (Iic (-1)) := fun k₁ hk₁ k₂ hk₂ hk₁₂ ↦ by
  rw [mem_Iic] at hk₁ hk₂
  rw [monotoneEnvelope_of_neg (by omega), monotoneEnvelope_of_neg (by omega)]
  exact csSup_le_csSup (hbdd.mono (image_subset_range φ _))
    ⟨φ k₁, k₁, mem_Iic.mpr le_rfl, rfl⟩ (image_mono (Iic_subset_Iic.mpr hk₁₂))

/-- If `φ ≥ 0` and `φ(n) → 0` as `n → ±∞`, then `monotoneEnvelope φ n → 0` as `n → ±∞`. -/
theorem tendsto_monotoneEnvelope_cocompact_zero {φ : ℤ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφ : Tendsto φ (cocompact ℤ) (nhds 0)) :
    Tendsto (monotoneEnvelope φ) (cocompact ℤ) (nhds 0) := by
  have hbdd : BddAbove (range φ) := by
    have hfin : {k : ℤ | ¬ dist (φ k) 0 < 1}.Finite := by
      have hcof : {k : ℤ | dist (φ k) 0 < 1} ∈ (cofinite : Filter ℤ) := by
        rw [← cocompact_eq_cofinite]; exact Metric.tendsto_nhds.mp hφ 1 zero_lt_one
      exact hcof
    rcases (hfin.image φ).bddAbove with ⟨M, hM⟩
    refine ⟨max M 1, ?_⟩; rintro _ ⟨k, rfl⟩
    by_cases hk : dist (φ k) 0 < 1
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ0 k)] at hk
      exact hk.le.trans (le_max_right M 1)
    · exact (hM ⟨k, hk, rfl⟩).trans (le_max_left M 1)
  rw [tendsto_cocompact_int_iff] at hφ ⊢
  rcases hφ with ⟨hpos, hneg⟩
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · rcases mem_atTop_sets.mp (Metric.tendsto_nhds.mp hpos (ε / 2) (half_pos hε)) with ⟨N, hN⟩
    refine mem_atTop_sets.mpr ⟨N, fun n hn ↦ ?_⟩
    have hle : monotoneEnvelope φ (n : ℤ) ≤ ε / 2 := by
      rw [monotoneEnvelope_of_nonneg (Nat.cast_nonneg n)]
      refine csSup_le ⟨φ n, n, mem_Ici.mpr le_rfl, rfl⟩ ?_; rintro _ ⟨i, hi, rfl⟩
      rw [mem_Ici] at hi
      have hdist : dist (φ (i.toNat : ℤ)) 0 < ε / 2 := hN i.toNat (by omega)
      rw [Int.toNat_of_nonneg ((Nat.cast_nonneg n).trans hi), Real.dist_eq, sub_zero,
        abs_of_nonneg (hφ0 i)] at hdist
      exact hdist.le
    change dist (monotoneEnvelope φ (n : ℤ)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (monotoneEnvelope_nonneg hφ0 hbdd n)]; linarith
  · rcases mem_atTop_sets.mp (Metric.tendsto_nhds.mp hneg (ε / 2) (half_pos hε)) with ⟨N, hN⟩
    refine mem_atTop_sets.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hle : monotoneEnvelope φ (-(n : ℤ)) ≤ ε / 2 := by
      rw [monotoneEnvelope_of_neg (by omega)]
      refine csSup_le ⟨φ (-(n : ℤ)), -(n : ℤ), mem_Iic.mpr le_rfl, rfl⟩ ?_; rintro _ ⟨i, hi, rfl⟩
      rw [mem_Iic] at hi
      have hdist : dist (φ (-((-i).toNat : ℤ))) 0 < ε / 2 := hN (-i).toNat (by omega)
      have hcast : -((-i).toNat : ℤ) = i := by rw [Int.toNat_of_nonneg (by omega), neg_neg]
      rw [hcast, Real.dist_eq, sub_zero, abs_of_nonneg (hφ0 i)] at hdist
      exact hdist.le
    change dist (monotoneEnvelope φ (-(n : ℤ))) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (monotoneEnvelope_nonneg hφ0 hbdd (-(n : ℤ)))]
    linarith

private lemma sq_add_two_le_two_pow : ∀ m : ℕ, 7 ≤ m → (m + 2) ^ 2 ≤ 2 ^ m
  | 0, hm | 1, hm | 2, hm | 3, hm | 4, hm | 5, hm | 6, hm => by omega
  | m + 7, _ => by
    induction m with
    | zero => decide
    | succ k ih =>
      calc (k + 8 + 2) ^ 2 ≤ 2 * (k + 7 + 2) ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ (k + 7) := Nat.mul_le_mul_left 2 (ih (by omega))
        _ = 2 ^ (k + 8) := by ring

/-- There exists a nonnegative summable sequence `φ : ℤ → ℝ` (`φ(2^m) = 1 / (m + 1)^2` for `m : ℕ`
and `0` elsewhere) whose monotone envelope `monotoneEnvelope φ` is not summable. -/
theorem exists_summable_not_summable_monotoneEnvelope :
    ∃ φ : ℤ → ℝ, (∀ k, 0 ≤ φ k) ∧ Summable φ ∧ ¬ Summable (monotoneEnvelope φ) := by
  let ι : ℕ → ℤ := fun m ↦ (2 : ℤ) ^ m
  have hι : Function.Injective ι := fun m₁ m₂ h ↦ by
    dsimp only [ι] at h
    have hnat : (2 : ℕ) ^ m₁ = 2 ^ m₂ := by exact_mod_cast h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hnat
  let g : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℝ) ^ 2)
  let φ : ℤ → ℝ := Function.extend ι g 0
  have hφ_nonneg : ∀ k, 0 ≤ φ k := fun k ↦ by
    dsimp only [φ]
    by_cases hk : ∃ m, ι m = k
    · rcases hk with ⟨m, rfl⟩; rw [hι.extend_apply]; positivity
    · rw [Function.extend_apply' _ _ _ hk]; rfl
  have hφ_le_one : ∀ k, φ k ≤ 1 := fun k ↦ by
    dsimp only [φ]
    by_cases hk : ∃ m, ι m = k
    · rcases hk with ⟨m, rfl⟩; rw [hι.extend_apply]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    · rw [Function.extend_apply' _ _ _ hk]; exact zero_le_one
  have hg_sum : Summable g := (((Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
    |>.comp_injective (add_left_injective 1))).congr fun m ↦ by simp [g, Nat.cast_add, Nat.cast_one]
  refine ⟨φ, hφ_nonneg, (summable_extend_zero hι).mpr hg_sum, fun hs ↦ ?_⟩
  have hbdd : BddAbove (range φ) := ⟨1, by rintro _ ⟨k, rfl⟩; exact hφ_le_one k⟩
  have hS := (hs.comp_injective Nat.cast_injective).hasSum.tendsto_sum_nat
  have hu : Tendsto (fun m : ℕ ↦ 2 ^ m + 1) atTop atTop := tendsto_atTop.mpr fun N ↦
    eventually_atTop.mpr ⟨N, fun m hm ↦ hm.trans (Nat.lt_two_pow_self.le.trans (Nat.le_succ _))⟩
  have hv : Tendsto (fun m : ℕ ↦ 2 ^ (m + 1) + 1) atTop atTop := tendsto_atTop.mpr fun N ↦
    eventually_atTop.mpr ⟨N, fun m hm ↦
      hm.trans ((Nat.le_succ m).trans (Nat.lt_two_pow_self.le.trans (Nat.le_succ _)))⟩
  have hdiff : Tendsto (fun m : ℕ ↦ (∑ n ∈ Finset.range (2 ^ (m + 1) + 1), monotoneEnvelope φ n) -
      ∑ n ∈ Finset.range (2 ^ m + 1), monotoneEnvelope φ n) atTop (nhds 0) := by
    simpa only [Function.comp_def, sub_self] using (hS.comp hv).sub (hS.comp hu)
  rcases ((Metric.tendsto_nhds.mp hdiff (1 / 2) (by norm_num)).and (eventually_ge_atTop 7)).exists
    with ⟨m, hm_lt, hm7⟩
  set blk := Finset.Ico (2 ^ m + 1) (2 ^ (m + 1) + 1)
  have hunion : Finset.range (2 ^ m + 1) ∪ blk = Finset.range (2 ^ (m + 1) + 1) := by
    ext x; simp only [blk, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (2 ^ m + 1)) blk := by
    rw [Finset.disjoint_left]; simp only [blk, Finset.mem_range, Finset.mem_Ico]; omega
  have hsplit := Finset.sum_union hdisj (f := fun n : ℕ ↦ monotoneEnvelope φ n)
  rw [hunion] at hsplit
  have hterm : ∀ n ∈ blk, g (m + 1) ≤ monotoneEnvelope φ n := fun n hn ↦ by
    simp only [blk, Finset.mem_Ico] at hn
    rw [monotoneEnvelope_of_nonneg (Nat.cast_nonneg n)]
    have hext : φ (ι (m + 1)) = g (m + 1) := hι.extend_apply g 0 (m + 1)
    rw [← hext]
    refine le_csSup (hbdd.mono (image_subset_range φ _)) ⟨ι (m + 1), mem_Ici.mpr ?_, rfl⟩
    change (n : ℤ) ≤ (2 : ℤ) ^ (m + 1); exact_mod_cast Nat.le_of_lt_succ hn.2
  have hcard : blk.card = 2 ^ m := by simp only [blk, Nat.card_Ico]; ring_nf; omega
  have hblock : (1 : ℝ) ≤ ∑ n ∈ blk, monotoneEnvelope φ n :=
    calc (1 : ℝ) ≤ (2 ^ m : ℝ) * g (m + 1) := by
          have hpow : ((m + 2 : ℝ) ^ 2) ≤ (2 : ℝ) ^ m :=
            by exact_mod_cast sq_add_two_le_two_pow m hm7
          have hg_eq : g (m + 1) = 1 / ((m + 2 : ℝ) ^ 2) := by
            simp only [g, Nat.cast_add, Nat.cast_one]; ring
          rw [hg_eq, mul_one_div, one_le_div (by positivity)]; exact hpow
      _ = ∑ _ ∈ blk, g (m + 1) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ n ∈ blk, monotoneEnvelope φ n := Finset.sum_le_sum hterm
  rw [Real.dist_eq, sub_zero] at hm_lt
  linarith [le_abs_self ((∑ n ∈ Finset.range (2 ^ (m + 1) + 1), monotoneEnvelope φ n) -
    ∑ n ∈ Finset.range (2 ^ m + 1), monotoneEnvelope φ n)]

end MonotoneEnvelope

/-! ### 2. Single-perturbation approximation and `(S, L)`-shadowing (Theorem `t:main`(a)) -/

section SinglePerturbation
variable {X : Type*} [PseudoMetricSpace X]

/-- Strong single-perturbation approximation at time `t₀` with rate `φ : ℤ → ℝ`. -/
def ApproximatesStrongly (G : Set (X → X)) (φ : ℤ → ℝ) (t₀ : ℤ) (x y : ℤ → X) : Prop :=
  ∀ k : ℤ, dist (x k) (y k) ≤ φ (k - t₀) * stepGap G (y (t₀ - 1)) (y t₀)
lemma approximatesStrongly_def (G : Set (X → X)) (φ : ℤ → ℝ) (t₀ : ℤ) (x y : ℤ → X) :
    ApproximatesStrongly G φ t₀ x y =
      ∀ k : ℤ, dist (x k) (y k) ≤ φ (k - t₀) * stepGap G (y (t₀ - 1)) (y t₀) := by rfl
@[simp, grind =] lemma approximatesStrongly_iff {G : Set (X → X)} {φ : ℤ → ℝ} {t₀ : ℤ}
    {x y : ℤ → X} : ApproximatesStrongly G φ t₀ x y ↔
      ∀ k : ℤ, dist (x k) (y k) ≤ φ (k - t₀) * stepGap G (y (t₀ - 1)) (y t₀) := by exact Iff.rfl

/-- Weak single-perturbation approximation at time `t₀` with rate `φ : ℤ → ℝ`. -/
def ApproximatesWeakly (φ : ℤ → ℝ) (t₀ : ℤ) (x y : ℤ → X) : Prop :=
  ∀ k : ℤ, dist (x k) (y k) ≤ φ (k - t₀)
lemma approximatesWeakly_def (φ : ℤ → ℝ) (t₀ : ℤ) (x y : ℤ → X) :
    ApproximatesWeakly φ t₀ x y = ∀ k : ℤ, dist (x k) (y k) ≤ φ (k - t₀) := by rfl
@[simp, grind =] lemma approximatesWeakly_iff {φ : ℤ → ℝ} {t₀ : ℤ} {x y : ℤ → X} :
    ApproximatesWeakly φ t₀ x y ↔ ∀ k : ℤ, dist (x k) (y k) ≤ φ (k - t₀) := by exact Iff.rfl

/-- Strong single-perturbation approximation property `G ∈ 𝒜_s(φ)`. -/
def HasStrongSinglePerturbation (G : Set (X → X)) (φ : ℤ → ℝ) : Prop :=
  (∀ k, 0 ≤ φ k) ∧ ∀ (t₀ : ℤ) (y : ℤ → X), perturbationSet G y = {t₀ - 1} →
    ∃ x : ℤ → X, IsTrajectory G x ∧ ApproximatesStrongly G φ t₀ x y
lemma hasStrongSinglePerturbation_def (G : Set (X → X)) (φ : ℤ → ℝ) :
    HasStrongSinglePerturbation G φ =
      ((∀ k, 0 ≤ φ k) ∧ ∀ (t₀ : ℤ) (y : ℤ → X), perturbationSet G y = {t₀ - 1} →
        ∃ x : ℤ → X, IsTrajectory G x ∧ ApproximatesStrongly G φ t₀ x y) := by rfl
@[simp, grind =] lemma hasStrongSinglePerturbation_iff {G : Set (X → X)} {φ : ℤ → ℝ} :
    HasStrongSinglePerturbation G φ ↔
      (∀ k, 0 ≤ φ k) ∧ ∀ (t₀ : ℤ) (y : ℤ → X), perturbationSet G y = {t₀ - 1} →
        ∃ x : ℤ → X, IsTrajectory G x ∧ ApproximatesStrongly G φ t₀ x y := by exact Iff.rfl

/-- Weak single-perturbation approximation property `G ∈ 𝒜_w(φ)`. -/
def HasWeakSinglePerturbation (G : Set (X → X)) (φ : ℤ → ℝ) : Prop :=
  (∀ k, 0 ≤ φ k) ∧ ∀ (t₀ : ℤ) (y : ℤ → X), perturbationSet G y = {t₀ - 1} →
    ∃ x : ℤ → X, IsTrajectory G x ∧ ApproximatesWeakly φ t₀ x y
lemma hasWeakSinglePerturbation_def (G : Set (X → X)) (φ : ℤ → ℝ) :
    HasWeakSinglePerturbation G φ =
      ((∀ k, 0 ≤ φ k) ∧ ∀ (t₀ : ℤ) (y : ℤ → X), perturbationSet G y = {t₀ - 1} →
        ∃ x : ℤ → X, IsTrajectory G x ∧ ApproximatesWeakly φ t₀ x y) := by rfl
@[simp, grind =] lemma hasWeakSinglePerturbation_iff {G : Set (X → X)} {φ : ℤ → ℝ} :
    HasWeakSinglePerturbation G φ ↔
      (∀ k, 0 ≤ φ k) ∧ ∀ (t₀ : ℤ) (y : ℤ → X), perturbationSet G y = {t₀ - 1} →
        ∃ x : ℤ → X, IsTrajectory G x ∧ ApproximatesWeakly φ t₀ x y := by exact Iff.rfl

/-- For an autonomous semigroup `G`, `HasStrongSinglePerturbation G φ` reduces via time-shifts to
checking single perturbations at `t₀ = 0` (`perturbationSet G y = {-1}`). -/
theorem hasStrongSinglePerturbation_iff_at_zero {G : Set (X → X)} {φ : ℤ → ℝ} :
    HasStrongSinglePerturbation G φ ↔ (∀ k, 0 ≤ φ k) ∧
      ∀ y : ℤ → X, perturbationSet G y = {-1} →
        ∃ x : ℤ → X, IsTrajectory G x ∧ ApproximatesStrongly G φ 0 x y := by
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ h 0 y (by simpa using hy), fun h t₀ y hy ↦ ?_⟩
  have hy' : perturbationSet G (fun i ↦ y (i + t₀)) = {-1} := by
    ext i; simp only [mem_perturbationSet_iff, mem_singleton_iff]
    rw [show i + 1 + t₀ = i + t₀ + 1 by ring, ← mem_perturbationSet_iff, hy, mem_singleton_iff]
    omega
  rcases h (fun i ↦ y (i + t₀)) hy' with ⟨x', hx', happr⟩
  refine ⟨fun k ↦ x' (k - t₀),
    isTrajectory_iff.mpr fun k ↦ by
      simpa only [show k + 1 - t₀ = k - t₀ + 1 by ring] using isTrajectory_iff.mp hx' (k - t₀),
    fun k ↦ ?_⟩
  have hstep := happr (k - t₀)
  simpa only [sub_zero, sub_add_cancel, show (0 : ℤ) - 1 + t₀ = t₀ - 1 by ring, zero_add]
    using hstep

/-- For an autonomous semigroup `G`, `HasWeakSinglePerturbation G φ` reduces via time-shifts to
checking single perturbations at `t₀ = 0` (`perturbationSet G y = {-1}`). -/
theorem hasWeakSinglePerturbation_iff_at_zero {G : Set (X → X)} {φ : ℤ → ℝ} :
    HasWeakSinglePerturbation G φ ↔ (∀ k, 0 ≤ φ k) ∧
      ∀ y : ℤ → X, perturbationSet G y = {-1} →
        ∃ x : ℤ → X, IsTrajectory G x ∧ ApproximatesWeakly φ 0 x y := by
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ h 0 y (by simpa using hy), fun h t₀ y hy ↦ ?_⟩
  have hy' : perturbationSet G (fun i ↦ y (i + t₀)) = {-1} := by
    ext i; simp only [mem_perturbationSet_iff, mem_singleton_iff]
    rw [show i + 1 + t₀ = i + t₀ + 1 by ring, ← mem_perturbationSet_iff, hy, mem_singleton_iff]
    omega
  rcases h (fun i ↦ y (i + t₀)) hy' with ⟨x', hx', happr⟩
  refine ⟨fun k ↦ x' (k - t₀),
    isTrajectory_iff.mpr fun k ↦ by
      simpa only [show k + 1 - t₀ = k - t₀ + 1 by ring] using isTrajectory_iff.mp hx' (k - t₀),
    fun k ↦ by simpa only [sub_zero, sub_add_cancel] using happr (k - t₀)⟩

private lemma tendsto_sub_const_cocompact_int (t₀ : ℤ) :
    Tendsto (fun k : ℤ ↦ k - t₀) (cocompact ℤ) (cocompact ℤ) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨Tendsto.mono_right (fun s hs ↦ ?_) le_sup_left,
    Tendsto.mono_right (fun s hs ↦ ?_) le_sup_right⟩
  · rcases mem_atBot_sets.mp hs with ⟨M, hM⟩
    exact mem_atBot_sets.mpr ⟨M + t₀, fun k hk ↦ hM (k - t₀) (by omega)⟩
  · rcases mem_atTop_sets.mp hs with ⟨N, hN⟩
    exact mem_atTop_sets.mpr ⟨N + t₀, fun k hk ↦ hN (k - t₀) (by omega)⟩

/-- Strong single-perturbation approximation with `φ(n) → 0` as `n → ±∞` implies
`(S, L)`-shadowing (Theorem `t:main`(a)). -/
theorem HasStrongSinglePerturbation.hasShadowingProp_single_limit {G : Set (X → X)} {φ : ℤ → ℝ}
    (hG : HasStrongSinglePerturbation G φ) (hφ : Tendsto φ (cocompact ℤ) (nhds 0)) :
    HasShadowingProp G .single .limit := by
  rw [hasShadowingProp_iff]
  refine fun δ _ ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
  rcases isPseudoTrajectory_single_iff.mp hy with ⟨s₀, hs₀⟩
  rcases hG.2 (s₀ + 1) y (by simpa using hs₀) with ⟨x, hx, happr⟩
  refine ⟨x, hx, shadows_limit_iff_tendsto_cocompact.mpr ?_⟩
  have hbound : Tendsto (fun k : ℤ ↦ φ (k - (s₀ + 1)) * stepGap G (y (s₀ + 1 - 1)) (y (s₀ + 1)))
      (cocompact ℤ) (nhds 0) := by
    simpa using (hφ.comp (tendsto_sub_const_cocompact_int (s₀ + 1))).mul_const
      (stepGap G (y (s₀ + 1 - 1)) (y (s₀ + 1)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ dist_nonneg) happr

/-- Strong single-perturbation approximation with `φ(n) → 0` as `n → ±∞` also implies
`(S_ε, L)`-shadowing (`HasShadowingProp G .singleBounded .limit`). -/
theorem HasStrongSinglePerturbation.hasShadowingProp_singleBounded_limit {G : Set (X → X)}
    {φ : ℤ → ℝ} (hG : HasStrongSinglePerturbation G φ) (hφ : Tendsto φ (cocompact ℤ) (nhds 0)) :
    HasShadowingProp G .singleBounded .limit :=
  (hG.hasShadowingProp_single_limit hφ).singleBounded_of_single

/-- Weak single-perturbation approximation with `φ(n) → 0` as `n → ±∞` implies
`(S, L)`-shadowing (Theorem `t:main`(a)). -/
theorem HasWeakSinglePerturbation.hasShadowingProp_single_limit {G : Set (X → X)} {φ : ℤ → ℝ}
    (hG : HasWeakSinglePerturbation G φ) (hφ : Tendsto φ (cocompact ℤ) (nhds 0)) :
    HasShadowingProp G .single .limit := by
  rw [hasShadowingProp_iff]
  refine fun δ _ ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
  rcases isPseudoTrajectory_single_iff.mp hy with ⟨s₀, hs₀⟩
  rcases hG.2 (s₀ + 1) y (by simpa using hs₀) with ⟨x, hx, happr⟩
  exact ⟨x, hx, shadows_limit_iff_tendsto_cocompact.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hφ.comp (tendsto_sub_const_cocompact_int (s₀ + 1))) (fun _ ↦ dist_nonneg) happr)⟩

/-- Weak single-perturbation approximation with `φ(n) → 0` as `n → ±∞` also implies
`(S_ε, L)`-shadowing (`HasShadowingProp G .singleBounded .limit`). -/
theorem HasWeakSinglePerturbation.hasShadowingProp_singleBounded_limit {G : Set (X → X)}
    {φ : ℤ → ℝ} (hG : HasWeakSinglePerturbation G φ) (hφ : Tendsto φ (cocompact ℤ) (nhds 0)) :
    HasShadowingProp G .singleBounded .limit :=
  (hG.hasShadowingProp_single_limit hφ).singleBounded_of_single

end SinglePerturbation

/-! ### 3. Non-autonomous dynamical systems -/

/-- A discrete-time non-autonomous dynamical system `{F_k}_{k ∈ ℤ}` on `X`. -/
abbrev NonAutonomousSystem (X : Type*) := ℤ → X → X

section NATrajectories
variable {X : Type*}

/-- A bi-infinite trajectory `x : ℤ → X` of a non-autonomous system `F`, satisfying
`x (k + 1) = F k (x k)` for all `k : ℤ`. -/
def IsNATrajectory (F : NonAutonomousSystem X) (x : ℤ → X) : Prop := ∀ k : ℤ, x (k + 1) = F k (x k)
lemma isNATrajectory_def (F : NonAutonomousSystem X) (x : ℤ → X) :
    IsNATrajectory F x = ∀ k : ℤ, x (k + 1) = F k (x k) := by rfl
@[simp, grind =] lemma isNATrajectory_iff {F : NonAutonomousSystem X} {x : ℤ → X} :
    IsNATrajectory F x ↔ ∀ k : ℤ, x (k + 1) = F k (x k) := by exact Iff.rfl

/-- A bi-infinite trajectory of `F` starting at `x 0 = x₀`. -/
def IsNATrajectoryFrom (F : NonAutonomousSystem X) (x₀ : X) (x : ℤ → X) : Prop :=
  x 0 = x₀ ∧ IsNATrajectory F x
lemma isNATrajectoryFrom_def (F : NonAutonomousSystem X) (x₀ : X) (x : ℤ → X) :
    IsNATrajectoryFrom F x₀ x = (x 0 = x₀ ∧ IsNATrajectory F x) := by rfl
@[simp, grind =] lemma isNATrajectoryFrom_iff {F : NonAutonomousSystem X} {x₀ : X} {x : ℤ → X} :
    IsNATrajectoryFrom F x₀ x ↔ x 0 = x₀ ∧ IsNATrajectory F x := by exact Iff.rfl

lemma IsNATrajectory.isTrajectory {F : NonAutonomousSystem X} {G : Set (X → X)}
    (hFG : ∀ k, F k ∈ G) {x : ℤ → X} (hx : IsNATrajectory F x) : IsTrajectory G x :=
  isTrajectory_iff.mpr fun k ↦ mem_stepSet_iff.mpr ⟨F k, hFG k, (hx k).symm⟩

lemma isNATrajectory_const_iff (g : X → X) (x : ℤ → X) :
    IsNATrajectory (fun _ ↦ g) x ↔ IsTrajectory {g} x := by simp

end NATrajectories

section NonAutonomousMetric
variable {X : Type*} [PseudoMetricSpace X]

/-- One-step gap `dist (F k x) y` of a non-autonomous system `F` at time `k : ℤ`. -/
def naStepGap (F : NonAutonomousSystem X) (k : ℤ) (x y : X) : ℝ := dist (F k x) y
lemma naStepGap_def (F : NonAutonomousSystem X) (k : ℤ) (x y : X) :
    naStepGap F k x y = dist (F k x) y := by rfl
@[simp, grind =] lemma naStepGap_apply (F : NonAutonomousSystem X) (k : ℤ) (x y : X) :
    naStepGap F k x y = dist (F k x) y := by rfl
lemma naStepGap_nonneg (F : NonAutonomousSystem X) (k : ℤ) (x y : X) : 0 ≤ naStepGap F k x y :=
  dist_nonneg

/-- Set of perturbation moments `{k : ℤ | 0 < naStepGap F k (y k) (y (k + 1))}` for `F`. -/
def naPerturbationSet (F : NonAutonomousSystem X) (y : ℤ → X) : Set ℤ :=
  {k : ℤ | 0 < naStepGap F k (y k) (y (k + 1))}
lemma naPerturbationSet_def (F : NonAutonomousSystem X) (y : ℤ → X) :
    naPerturbationSet F y = {k : ℤ | 0 < naStepGap F k (y k) (y (k + 1))} := by rfl
@[simp, grind =] lemma mem_naPerturbationSet_iff {F : NonAutonomousSystem X} {y : ℤ → X} {k : ℤ} :
    k ∈ naPerturbationSet F y ↔ 0 < dist (F k (y k)) (y (k + 1)) := by exact Iff.rfl

/-- Uniform upper-bound condition on 1-step gaps of `y : ℤ → X` under `F`. -/
def HasNABoundedGaps (F : NonAutonomousSystem X) (y : ℤ → X) : Prop :=
  ∃ B ≥ 0, ∀ k : ℤ, naStepGap F k (y k) (y (k + 1)) ≤ B
lemma hasNABoundedGaps_def (F : NonAutonomousSystem X) (y : ℤ → X) :
    HasNABoundedGaps F y = ∃ B ≥ 0, ∀ k : ℤ, naStepGap F k (y k) (y (k + 1)) ≤ B := by rfl
@[simp, grind =] lemma hasNABoundedGaps_iff {F : NonAutonomousSystem X} {y : ℤ → X} :
    HasNABoundedGaps F y ↔ ∃ B ≥ 0, ∀ k : ℤ, dist (F k (y k)) (y (k + 1)) ≤ B := by exact Iff.rfl

/-- Two-sided `ε`-pseudo-trajectory of a non-autonomous system `F` of class `α : PseudoType`. -/
def IsNAPseudoTrajectory (F : NonAutonomousSystem X) (α : PseudoType) (ε : ℝ) (y : ℤ → X) : Prop :=
  match α with
  | .uniform => ∀ k : ℤ, naStepGap F k (y k) (y (k + 1)) ≤ ε
  | .average => HasNABoundedGaps F y ∧ HasCesaroLimsupLe (fun k ↦ naStepGap F k (y k) (y (k + 1))) ε
  | .single => ∃ t₀ : ℤ, naPerturbationSet F y = {t₀}
  | .singleBounded =>
      ∃ t₀ : ℤ, naPerturbationSet F y = {t₀} ∧ naStepGap F t₀ (y t₀) (y (t₀ + 1)) ≤ ε

lemma isNAPseudoTrajectory_def (F : NonAutonomousSystem X) (α : PseudoType) (ε : ℝ) (y : ℤ → X) :
    IsNAPseudoTrajectory F α ε y = match α with
      | .uniform => ∀ k : ℤ, naStepGap F k (y k) (y (k + 1)) ≤ ε
      | .average =>
          HasNABoundedGaps F y ∧ HasCesaroLimsupLe (fun k ↦ naStepGap F k (y k) (y (k + 1))) ε
      | .single => ∃ t₀ : ℤ, naPerturbationSet F y = {t₀}
      | .singleBounded =>
          ∃ t₀ : ℤ, naPerturbationSet F y = {t₀} ∧ naStepGap F t₀ (y t₀) (y (t₀ + 1)) ≤ ε := by rfl

@[simp, grind =] lemma isNAPseudoTrajectory_uniform_iff {F : NonAutonomousSystem X} {ε : ℝ}
    {y : ℤ → X} : IsNAPseudoTrajectory F .uniform ε y ↔
      ∀ k : ℤ, dist (F k (y k)) (y (k + 1)) ≤ ε := by exact Iff.rfl
@[simp, grind =] lemma isNAPseudoTrajectory_average_iff {F : NonAutonomousSystem X} {ε : ℝ}
    {y : ℤ → X} : IsNAPseudoTrajectory F .average ε y ↔
      HasNABoundedGaps F y ∧ HasCesaroLimsupLe (fun k ↦ dist (F k (y k)) (y (k + 1))) ε := by
  exact Iff.rfl
@[simp, grind =] lemma isNAPseudoTrajectory_single_iff {F : NonAutonomousSystem X} {ε : ℝ}
    {y : ℤ → X} : IsNAPseudoTrajectory F .single ε y ↔ ∃ t₀ : ℤ, naPerturbationSet F y = {t₀} := by
  exact Iff.rfl
@[simp, grind =] lemma isNAPseudoTrajectory_singleBounded_iff {F : NonAutonomousSystem X} {ε : ℝ}
    {y : ℤ → X} : IsNAPseudoTrajectory F .singleBounded ε y ↔
      ∃ t₀ : ℤ, naPerturbationSet F y = {t₀} ∧ dist (F t₀ (y t₀)) (y (t₀ + 1)) ≤ ε := by
  exact Iff.rfl

/-- The `(α + β)`-shadowing property `F ∈ 𝒮(α, β)` for a non-autonomous system `F`. -/
def HasNAShadowingProp (F : NonAutonomousSystem X) (α : PseudoType) (β : ShadowType) : Prop :=
  ∀ δ > 0, ∃ ε > 0, ∀ y : ℤ → X, IsNAPseudoTrajectory F α ε y →
    ∃ x : ℤ → X, IsNATrajectory F x ∧ Shadows β δ x y
lemma hasNAShadowingProp_def (F : NonAutonomousSystem X) (α : PseudoType) (β : ShadowType) :
    HasNAShadowingProp F α β = ∀ δ > 0, ∃ ε > 0, ∀ y : ℤ → X, IsNAPseudoTrajectory F α ε y →
      ∃ x : ℤ → X, IsNATrajectory F x ∧ Shadows β δ x y := by rfl
@[simp, grind =] lemma hasNAShadowingProp_iff {F : NonAutonomousSystem X} {α : PseudoType}
    {β : ShadowType} : HasNAShadowingProp F α β ↔ ∀ δ > 0, ∃ ε > 0, ∀ y : ℤ → X,
      IsNAPseudoTrajectory F α ε y → ∃ x : ℤ → X, IsNATrajectory F x ∧ Shadows β δ x y := by
  exact Iff.rfl

/-- Strong single-perturbation approximation at time `t₀` for a non-autonomous system `F`. -/
def NAApproximatesStrongly (F : NonAutonomousSystem X) (φ : ℤ → ℝ) (t₀ : ℤ) (x y : ℤ → X) : Prop :=
  ∀ k : ℤ, dist (x k) (y k) ≤ φ (k - t₀) * naStepGap F (t₀ - 1) (y (t₀ - 1)) (y t₀)
lemma naApproximatesStrongly_def (F : NonAutonomousSystem X) (φ : ℤ → ℝ) (t₀ : ℤ) (x y : ℤ → X) :
    NAApproximatesStrongly F φ t₀ x y =
      ∀ k : ℤ, dist (x k) (y k) ≤ φ (k - t₀) * naStepGap F (t₀ - 1) (y (t₀ - 1)) (y t₀) := by rfl
@[simp, grind =] lemma naApproximatesStrongly_iff {F : NonAutonomousSystem X} {φ : ℤ → ℝ} {t₀ : ℤ}
    {x y : ℤ → X} : NAApproximatesStrongly F φ t₀ x y ↔
      ∀ k : ℤ, dist (x k) (y k) ≤ φ (k - t₀) * dist (F (t₀ - 1) (y (t₀ - 1))) (y t₀) := by
  exact Iff.rfl

/-- Non-autonomous strong single-perturbation approximation property `F ∈ 𝒜_s(φ)` (uniformly across
all perturbation moments `t₀ : ℤ`). -/
def HasNAStrongSinglePerturbation (F : NonAutonomousSystem X) (φ : ℤ → ℝ) : Prop :=
  (∀ k, 0 ≤ φ k) ∧ ∀ (t₀ : ℤ) (y : ℤ → X), naPerturbationSet F y = {t₀ - 1} →
    ∃ x : ℤ → X, IsNATrajectory F x ∧ NAApproximatesStrongly F φ t₀ x y
lemma hasNAStrongSinglePerturbation_def (F : NonAutonomousSystem X) (φ : ℤ → ℝ) :
    HasNAStrongSinglePerturbation F φ =
      ((∀ k, 0 ≤ φ k) ∧ ∀ (t₀ : ℤ) (y : ℤ → X), naPerturbationSet F y = {t₀ - 1} →
        ∃ x : ℤ → X, IsNATrajectory F x ∧ NAApproximatesStrongly F φ t₀ x y) := by rfl
@[simp, grind =] lemma hasNAStrongSinglePerturbation_iff {F : NonAutonomousSystem X} {φ : ℤ → ℝ} :
    HasNAStrongSinglePerturbation F φ ↔
      (∀ k, 0 ≤ φ k) ∧ ∀ (t₀ : ℤ) (y : ℤ → X), naPerturbationSet F y = {t₀ - 1} →
        ∃ x : ℤ → X, IsNATrajectory F x ∧ NAApproximatesStrongly F φ t₀ x y := by exact Iff.rfl

lemma stepGap_le_naStepGap {F : NonAutonomousSystem X} {G : Set (X → X)} (hFG : ∀ k, F k ∈ G)
    (k : ℤ) (x y : X) : stepGap G x y ≤ naStepGap F k x y :=
  stepGap_le_dist (hFG k) x y

@[simp] lemma naPerturbationSet_const_eq (g : X → X) (y : ℤ → X) :
    naPerturbationSet (fun _ ↦ g) y = perturbationSet {g} y := by ext k; simp

@[simp] lemma isNAPseudoTrajectory_const_iff (g : X → X) (α : PseudoType) (ε : ℝ) (y : ℤ → X) :
    IsNAPseudoTrajectory (fun _ ↦ g) α ε y ↔ IsPseudoTrajectory {g} α ε y := by cases α <;> simp

/-- For a constant system `(fun _ ↦ g)`, non-autonomous shadowing coincides with single-generator
semigroup shadowing for `{g}`. -/
theorem hasNAShadowingProp_const_iff (g : X → X) (α : PseudoType) (β : ShadowType) :
    HasNAShadowingProp (fun _ ↦ g) α β ↔ HasShadowingProp {g} α β := by simp

lemma hasNAStrongSinglePerturbation_const_iff (g : X → X) (φ : ℤ → ℝ) :
    HasNAStrongSinglePerturbation (fun _ ↦ g) φ ↔ HasStrongSinglePerturbation {g} φ := by simp

end NonAutonomousMetric

end Papers.arxiv_2501_00834
