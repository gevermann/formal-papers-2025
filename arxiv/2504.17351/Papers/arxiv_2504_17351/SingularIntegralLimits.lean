module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17351.SingularIntegrals

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Integral Boundary Limits and Boundary Oscillation Bounds

This module formalizes Lemmas 1 and 2 of Section 3.1 of S. V. Gryshchuk and S. A. Plaksa, "A
hypercomplex method for solving piecewise continuous biharmonic problem in domains with corner
points" (`arXiv:2504.17351`), proved under standard Lean axioms, together with circle
integrability criteria on the unit circle with corner singularities.

## Main declarations

* `sphere_sdiff_cornerSet_nonempty`: nonemptiness of `Metric.sphere (0 : ℂ) 1 \ cornerSet X`.
* `circleIntegrable_div_sub_of_mem_ball`, `circleIntegrable_div_sub_of_mem_sphere`: circle
  integrability and Cauchy principal value existence on `C(0, 1)` for kernels with integrable
  corner power singularities and boundary Dini moduli.
* `tendsto_circleIntegral_boundary_limit` (`\label{contBikhIntCorPs}`, `\eqref{limChOmeg-CP}`):
  interior boundary limit to the Cauchy principal value along `𝓝[ball 0 1] Z₀`.
* `exists_bound_diff_circleIntegral_sdiff_cornerNbhd` (`\label{BoDiffBikhIntCorPs}`,
  `\eqref{DiffBoudIntCo}`), `continuousOn_circleIntegral_sdiff_cornerSet`: quantitative modulus of
  continuity on `sphere 0 1 \ cornerNbhd (sphere 0 1) r X` and continuity on
  `sphere 0 1 \ cornerSet X`.

## Source correspondence

Formalizes Lemmas 1–2 of Section 3.1 of `main.tex`
(`arXiv:2504.17351v1`):
* Lemma 1 (`\label{contBikhIntCorPs}`, `\eqref{limChOmeg-CP}`):
  `tendsto_circleIntegral_boundary_limit`.
* Lemma 2 (`\label{BoDiffBikhIntCorPs}`, `\eqref{DiffBoudIntCo}`):
  `exists_bound_diff_circleIntegral_sdiff_cornerNbhd`,
  `continuousOn_circleIntegral_sdiff_cornerSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

/-! ### Section 1: Circle Integrability and Geometry Helpers -/

section Helpers

private lemma sphere_sdiff_finite_nonempty {s : Set ℂ} (hs : s.Finite) :
    (sphere (0 : ℂ) 1 \ s).Nonempty := by
  have hinj : InjOn (circleMap 0 1) (Ioo (0 : ℝ) 1) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
    simp only [circleMap_zero, Complex.ofReal_one, one_mul,
      Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have hmul : (θ₁ : ℂ) * I - (θ₂ : ℂ) * I = (k : ℂ) * (2 * ↑π * I) := by linear_combination hk
    have hreal : θ₁ - θ₂ = (k : ℝ) * (2 * π) := by
      simpa [mul_comm (2 * (π : ℂ)) I] using congrArg Complex.im hmul
    have hlt : |θ₁ - θ₂| < 1 :=
      abs_sub_lt_iff.2 ⟨by linarith [h₁.2, h₂.1], by linarith [h₂.2, h₁.1]⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have h2pi : 1 < 2 * π := by linarith [Real.two_le_pi]
      rw [hreal, abs_mul, abs_of_pos Real.two_pi_pos] at hlt; nlinarith
    subst hk0; simp at hreal; linarith
  exact ((((Ioo_infinite zero_lt_one).image hinj).mono (by
    rintro _ ⟨θ, _, rfl⟩; exact circleMap_mem_sphere 0 zero_le_one θ)).sdiff hs).nonempty

/-- The unit circle minus any finite corner set `cornerSet X` is nonempty. -/
theorem sphere_sdiff_cornerSet_nonempty {m : ℕ} (X : Fin m → ℂ) :
    (sphere (0 : ℂ) 1 \ cornerSet X).Nonempty := by
  rw [cornerSet_def]; exact sphere_sdiff_finite_nonempty (Set.finite_range X)

/-- Almost every angle `θ` maps under `circleMap 0 1` outside any finite subset of `ℂ`. -/
theorem ae_circleMap_notMem_finite {s : Set ℂ} (hs : s.Finite) :
    ∀ᵐ θ ∂volume, circleMap 0 1 θ ∉ s :=
  (hs.countable.preimage_circleMap 0 one_ne_zero).ae_notMem volume

/-- Almost every angle `θ` maps under `circleMap 0 1` outside `cornerSet X`. -/
theorem ae_circleMap_notMem_cornerSet {m : ℕ} (X : Fin m → ℂ) :
    ∀ᵐ θ ∂volume, circleMap 0 1 θ ∉ cornerSet X := by
  rw [cornerSet_def]; exact ae_circleMap_notMem_finite (Set.finite_range X)

private lemma exists_eq_norm_sub_mathcalR {m : ℕ} (hm : 0 < m) (X : Fin m → ℂ) (S : ℂ) :
    ∃ k : Fin m, mathcalR X S = ‖S - X k‖ := by
  by_contra hnot; push Not at hnot
  exact lt_irrefl _ (lt_mathcalR_of_mem_sdiff_cornerNbhd hm ⟨Set.mem_singleton S, fun hmem ↦ by
    obtain ⟨k, hk⟩ := mem_cornerNbhd_iff.1 hmem
    exact hnot k (le_antisymm (mathcalR_le_norm_sub X S k) (mem_closedDiskAt_iff.1 hk).2)⟩)

/-- For `0 < m`, `(mathcalR X S) ^ (-p)` is bounded by `∑ j, ‖S - X j‖ ^ (-p)`. -/
theorem mathcalR_rpow_neg_le_sum {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ} (S : ℂ) {p : ℝ} :
    (mathcalR X S) ^ (-p) ≤ ∑ j : Fin m, ‖S - X j‖ ^ (-p) := by
  obtain ⟨k, hk⟩ := exists_eq_norm_sub_mathcalR hm X S
  rw [hk]; exact Finset.single_le_sum (f := fun j ↦ ‖S - X j‖ ^ (-p))
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ k)

/-- For `0 < m`, `mathcalR X Z ≤ 2` on `Metric.closedBall (0 : ℂ) 1` when `X j ∈ sphere 0 1`. -/
theorem mathcalR_le_two {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {Z : ℂ} (hZ : Z ∈ closedBall (0 : ℂ) 1) :
    mathcalR X Z ≤ 2 := by
  let j₀ : Fin m := ⟨0, hm⟩
  linarith [mathcalR_le_norm_sub X Z j₀, norm_sub_le Z (X j₀),
    mem_closedBall_zero_iff.1 hZ, mem_sphere_zero_iff_norm.1 (hX j₀)]

/-- Finite sums of circle-integrable real functions are circle integrable and commute with
`∫ θ in 0..2π`. -/
theorem circleIntegrable_finset_sum {m : ℕ} (f : Fin m → ℂ → ℝ)
    (hf : ∀ j, CircleIntegrable (f j) 0 1) :
    CircleIntegrable (fun S ↦ ∑ j : Fin m, f j S) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π), (∑ j : Fin m, f j (circleMap 0 1 θ)) =
        ∑ j : Fin m, ∫ θ in (0 : ℝ)..(2 * π), f j (circleMap 0 1 θ) := by
  have h : ∀ s : Finset (Fin m), CircleIntegrable (fun S ↦ ∑ j ∈ s, f j S) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π), (∑ j ∈ s, f j (circleMap 0 1 θ)) =
        ∑ j ∈ s, ∫ θ in (0 : ℝ)..(2 * π), f j (circleMap 0 1 θ) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => refine ⟨by simp [CircleIntegrable, intervalIntegrable_const], by simp⟩
    | @insert a s ha ih =>
      refine ⟨(IntervalIntegrable.add (hf a) ih.1).congr fun θ _ ↦ by
        simp [Finset.sum_insert ha], ?_⟩
      simpa [Finset.sum_insert ha, ih.2] using intervalIntegral.integral_add (hf a) ih.1
  exact h Finset.univ

/-- The sum of negative corner powers `∑ j, ‖S - X j‖ ^ (-p)` (`0 ≤ p < 1`) is circle integrable. -/
theorem circleIntegrable_sum_rpow_neg {m : ℕ} {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    CircleIntegrable (fun S ↦ ∑ j : Fin m, ‖S - X j‖ ^ (-p)) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π), (∑ j : Fin m, ‖circleMap 0 1 θ - X j‖ ^ (-p)) =
        ∑ j : Fin m, ∫ θ in (0 : ℝ)..(2 * π), ‖circleMap 0 1 θ - X j‖ ^ (-p) :=
  circleIntegrable_finset_sum _ fun j ↦ circleIntegrable_norm_sub_rpow_neg (hX j) hp₀ hp₁

private lemma circleIntegrable_sum_ind_rpow_neg_le {m : ℕ} {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {p r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    (hr_pos : 0 < r) :
    CircleIntegrable (fun S ↦ ∑ j : Fin m, if ‖S - X j‖ ≤ r / 2 then ‖S - X j‖ ^ (-p) else 0)
      0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π), (∑ j : Fin m,
        if ‖circleMap 0 1 θ - X j‖ ≤ r / 2 then ‖circleMap 0 1 θ - X j‖ ^ (-p) else 0) ≤
        (m * π / (1 - p)) * r ^ (1 - p) := by
  have hr2 : 0 ≤ r / 2 := (half_pos hr_pos).le
  have h := circleIntegrable_finset_sum
    (fun j S ↦ if ‖S - X j‖ ≤ r / 2 then ‖S - X j‖ ^ (-p) else 0)
    fun j ↦ (integral_indicator_closedDiskAt_norm_sub_rpow_neg_le (hX j) hp₀ hp₁ hr2).1
  refine ⟨h.1, h.2.le.trans ((Finset.sum_le_sum fun j _ ↦
    (integral_indicator_closedDiskAt_norm_sub_rpow_neg_le (hX j) hp₀ hp₁ hr2).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr2 (by linarith : r / 2 ≤ r)
        (sub_nonneg.2 hp₁.le)) (div_nonneg Real.pi_pos.le (sub_pos.2 hp₁).le))).trans_eq ?_)⟩
  simp; ring

/-- Almost-everywhere norm majorization bound for unit circle integrals. -/
theorem norm_circleIntegral_le_of_ae_bound {f : ℂ → ℂ} {g : ℂ → ℝ}
    (hf : CircleIntegrable f 0 1) (hg : CircleIntegrable g 0 1)
    (hle : ∀ᵐ θ ∂volume, ‖f (circleMap 0 1 θ)‖ ≤ g (circleMap 0 1 θ)) :
    ‖∮ S in C(0, 1), f S‖ ≤ ∫ θ in (0 : ℝ)..(2 * π), g (circleMap 0 1 θ) :=
  norm_circleIntegral_le_integral_norm.trans
    (intervalIntegral.integral_mono_ae Real.two_pi_pos.le (by simpa using hf.out.norm) hg hle)

private lemma intervalIntegrable_modulus_div_sq_local {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    {M a b : ℝ} (hω_bdd : ∀ η > 0, ω η ≤ M) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun η ↦ ω η / η ^ 2) volume a b := by
  have hmono : Monotone fun η ↦ if 0 < η then ω η else 0 := fun x y hxy ↦ by
    by_cases hx : 0 < x <;> by_cases hy : 0 < y
    · simp [hx, hy, hω_mono hx hy hxy]
    · exact absurd (hx.trans_le hxy) hy
    · simp [hx, hy, (hω_pos y hy).le]
    · simp [hx, hy]
  have hcont : IntervalIntegrable (fun η : ℝ ↦ M / η ^ 2) volume a b :=
    (continuousOn_const.div (continuousOn_id.pow 2) fun η hη ↦ by
      rw [uIcc_of_le hab] at hη; exact pow_ne_zero 2 (ha.trans_le hη.1).ne').intervalIntegrable
  have hae : ∀ᵐ η ∂volume.restrict (Ι a b), ‖(if 0 < η then ω η else 0) / η ^ 2‖ ≤ M / η ^ 2 := by
    rw [uIoc_of_le hab, ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun η hη ↦ ?_
    have hη0 : 0 < η := ha.trans hη.1
    rw [Real.norm_of_nonneg (div_nonneg (by simp [hη0, (hω_pos η hη0).le]) (sq_nonneg η))]
    simpa [hη0] using div_le_div_of_nonneg_right (hω_bdd η hη0) (sq_nonneg η)
  refine (hcont.mono_fun' (hmono.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
    hae).congr fun η hη ↦ by rw [uIoc_of_le hab] at hη; simp [ha.trans hη.1]

private lemma integral_modulus_div_sq_mono_left {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    {M a b c : ℝ} (hω_bdd : ∀ η > 0, ω η ≤ M) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ η in b..c, ω η / η ^ 2 ≤ ∫ η in a..c, ω η / η ^ 2 := by
  have h1 := intervalIntegrable_modulus_div_sq_local hω_pos hω_mono hω_bdd ha hab
  have h2 := intervalIntegrable_modulus_div_sq_local hω_pos hω_mono hω_bdd (ha.trans_le hab) hbc
  have hnn : 0 ≤ ∫ η in a..b, ω η / η ^ 2 := intervalIntegral.integral_nonneg hab fun η hη ↦
    div_nonneg (hω_pos η (ha.trans_le hη.1)).le (sq_nonneg η)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; linarith

private lemma mul_ite_nonneg {A : ℝ} {p : Prop} [Decidable p] {b : ℝ}
    (hA : 0 ≤ A) (hb : p → 0 ≤ b) : 0 ≤ A * (if p then b else 0) :=
  mul_nonneg hA (by split_ifs with hp <;> [exact hb hp; exact le_rfl])

private lemma nonneg_ite_div {A a b : ℝ} (p : Prop) [Decidable p]
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ A * (if p then a / b else 0) :=
  mul_nonneg hA (by split_ifs <;> [exact div_nonneg ha hb; exact le_rfl])

/-- Nonnegative scalar multiplication for circle-integrable majorants with upper integral bounds. -/
theorem mul_circleInt_le {f : ℂ → ℝ} {K B : ℝ} (hK : 0 ≤ K)
    (hf : CircleIntegrable f 0 1 ∧ ∫ θ in (0 : ℝ)..(2 * π), f (circleMap 0 1 θ) ≤ B) :
    CircleIntegrable (fun S ↦ K * f S) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π), K * f (circleMap 0 1 θ) ≤ K * B :=
  ⟨hf.1.const_mul K,
    by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hf.2 hK⟩

/-- Pairwise addition for circle-integrable majorants with upper integral bounds. -/
theorem circleInt_pair {g₁ g₂ : ℂ → ℝ} {B₁ B₂ : ℝ}
    (h₁ : CircleIntegrable g₁ 0 1 ∧ ∫ θ in (0 : ℝ)..(2 * π), g₁ (circleMap 0 1 θ) ≤ B₁)
    (h₂ : CircleIntegrable g₂ 0 1 ∧ ∫ θ in (0 : ℝ)..(2 * π), g₂ (circleMap 0 1 θ) ≤ B₂) :
    CircleIntegrable (fun S ↦ g₁ S + g₂ S) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π), (g₁ (circleMap 0 1 θ) + g₂ (circleMap 0 1 θ)) ≤ B₁ + B₂ :=
  ⟨IntervalIntegrable.add h₁.1 h₂.1,
    by rw [intervalIntegral.integral_add h₁.1 h₂.1]; linarith [h₁.2, h₂.2]⟩

/-- Normalized indicator majorant bound on `closedDiskAt (sphere 0 1) (2 * δ) Z₀`. -/
theorem circleInt_closedDiskAt_inv_le {Z₀ : ℂ} (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1)
    {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    CircleIntegrable (fun S ↦ K * (if ‖S - Z₀‖ ≤ 2 * δ then 1 / (2 * π * δ) else 0)) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π),
        K * (if ‖circleMap 0 1 θ - Z₀‖ ≤ 2 * δ then 1 / (2 * π * δ) else 0) ≤ K := by
  have hc1 := integral_indicator_closedDiskAt_le hZ₀ (r := 2 * δ) (by positivity)
  have h1 : CircleIntegrable (fun S ↦ if ‖S - Z₀‖ ≤ 2 * δ then 1 / (2 * π * δ) else 0) 0 1 :=
    (hc1.1.div_const (2 * π * δ)).congr fun θ _ ↦ by dsimp only; split_ifs <;> simp
  have hc : ∫ θ in (0 : ℝ)..(2 * π),
      (if ‖circleMap 0 1 θ - Z₀‖ ≤ 2 * δ then 1 / (2 * π * δ) else 0) = (1 / (2 * π * δ)) *
      ∫ θ in (0 : ℝ)..(2 * π), (if ‖circleMap 0 1 θ - Z₀‖ ≤ 2 * δ then (1 : ℝ) else 0) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by split_ifs <;> ring
  have h2 : ∫ θ in (0 : ℝ)..(2 * π),
      (if ‖circleMap 0 1 θ - Z₀‖ ≤ 2 * δ then 1 / (2 * π * δ) else 0) ≤ 1 := by
    rw [hc]
    calc _ ≤ (1 / (2 * π * δ)) * (π * (2 * δ)) := mul_le_mul_of_nonneg_left hc1.2 (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero, hδ.ne']
  simpa only [mul_one] using mul_circleInt_le (B := 1) hK ⟨h1, h2⟩

private lemma integral_modulus_div_split {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    {M ε : ℝ} (hω_bdd : ∀ η > 0, ω η ≤ M) (hω_int : IntervalIntegrable (fun η ↦ ω η / η) volume 0 2)
    (hε_pos : 0 < ε) (h3ε_le : 3 * ε ≤ 2) :
    ∫ η in (0 : ℝ)..(3 * ε), ω η / η ≤
      3 * ((∫ η in (0 : ℝ)..ε, ω η / η) + ε * ∫ η in ε..2, ω η / η ^ 2) := by
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 2 →
      IntervalIntegrable (fun η ↦ ω η / η) volume a b := fun ha hab hb ↦ hω_int.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]; exact Icc_subset_Icc ha hb)
  have hsq1 := intervalIntegrable_modulus_div_sq_local hω_pos hω_mono hω_bdd hε_pos
    (by linarith : ε ≤ 3 * ε)
  have hsq2 := intervalIntegrable_modulus_div_sq_local hω_pos hω_mono hω_bdd (by positivity) h3ε_le
  have hle1 : ∫ η in ε..(3 * ε), ω η / η ≤ (3 * ε) * ∫ η in ε..(3 * ε), ω η / η ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) (hsub hε_pos.le (by linarith) h3ε_le)
      (hsq1.const_mul (3 * ε)) fun η hη ↦ ?_
    have hη_pos : 0 < η := hε_pos.trans_le hη.1
    calc ω η / η = η * (ω η / η ^ 2) := by field_simp [hη_pos.ne']
      _ ≤ (3 * ε) * (ω η / η ^ 2) :=
          mul_le_mul_of_nonneg_right hη.2 (div_nonneg (hω_pos η hη_pos).le (sq_nonneg η))
  have hle2 : ∫ η in ε..(3 * ε), ω η / η ^ 2 ≤ ∫ η in ε..2, ω η / η ^ 2 := by
    have hnn : 0 ≤ ∫ η in (3 * ε)..2, ω η / η ^ 2 := intervalIntegral.integral_nonneg h3ε_le
      fun η hη ↦ div_nonneg (hω_pos η (by linarith [hη.1])).le (sq_nonneg η)
    rw [← intervalIntegral.integral_add_adjacent_intervals hsq1 hsq2]; linarith
  have hnn0 : 0 ≤ ∫ η in (0 : ℝ)..ε, ω η / η :=
    intervalIntegral.integral_nonneg hε_pos.le fun η hη ↦ by
      by_cases h0 : η = 0
      · simp [h0]
      · exact div_nonneg (hω_pos η (lt_of_le_of_ne hη.1 (Ne.symm h0))).le hη.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hε_pos.le (by linarith))
    (hsub hε_pos.le (by linarith) h3ε_le)]; nlinarith

private lemma tendsto_mul_integral_div_sq_scaled {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_bdd : BddAbove (ω '' Ioi 0))
    (hω_lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε ↦ ε * ∫ η in (a * ε)..2, ω η / η ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hω_bdd
  have hbase := tendsto_mul_integral_div_sq (fun η hη ↦ (hω_pos η hη.1).le)
    ⟨M, fun y ⟨η, hη, hy⟩ ↦ hM ⟨η, hη.1, hy⟩⟩ hω_lim
  have hcont : Tendsto (fun ε : ℝ ↦ (a / 2) * ε) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul (a / 2)).continuousAt.tendsto (x := (0 : ℝ))
  have hmap : Tendsto (fun ε : ℝ ↦ (a / 2) * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hcont.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ mul_pos (by positivity) hε⟩
  have hcomp := (hbase.comp hmap).const_mul (2 / a)
  rw [mul_zero] at hcomp
  refine hcomp.congr fun ε ↦ ?_
  dsimp only [Function.comp_def]
  rw [show 2 * ((a / 2) * ε) = a * ε by ring]; field_simp [ha.ne']

private lemma tendsto_integral_zero_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 2) {α : Type*} {l : Filter α} {r : α → ℝ}
    (hr_lim : Tendsto r l (𝓝 0)) (hr_mem : ∀ᶠ x in l, r x ∈ Icc (0 : ℝ) 2) :
    Tendsto (fun x ↦ ∫ η in (0 : ℝ)..(r x), f η) l (𝓝 0) := by
  have hIcc : IntegrableOn f (Icc 0 2) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc (f := f) (a := 0) (b := 2)).2
      (by simpa [uIoc_of_le] using hf.1)
  have hcont : ContinuousOn (fun u : ℝ ↦ ∫ η in (0 : ℝ)..u, f η) (Icc 0 2) := by
    simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] using
      intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 2)
        (by simpa [uIcc_of_le] using hIcc)
  have h0 : ContinuousWithinAt (fun u : ℝ ↦ ∫ η in (0 : ℝ)..u, f η) (Icc 0 2) 0 :=
    hcont 0 ⟨le_rfl, by norm_num⟩
  rw [ContinuousWithinAt, intervalIntegral.integral_same] at h0
  exact h0.comp (tendsto_nhdsWithin_iff.2 ⟨hr_lim, hr_mem⟩)

private lemma aestronglyMeasurable_div_sub {Ω : ℂ → ℂ → ℂ} {Z : ℂ}
    (hΩ_meas : AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z) volume) :
    AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z / (circleMap 0 1 θ - Z)) volume :=
  (hΩ_meas.mul ((continuous_circleMap 0 1).sub
    continuous_const).measurable.inv.aestronglyMeasurable).congr
      (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)

private lemma nonneg_of_min_bound {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ} {f : ℂ → ℂ}
    {c β r : ℝ} {ω : ℝ → ℝ} (hr : 0 < r) (hω_pos : ∀ η > 0, 0 < ω η) (T : ℂ)
    (hf : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
      ‖f S‖ ≤ (c / (mathcalR X S) ^ β) * min (ω ‖S - T‖ / ω r) 1) : 0 ≤ c := by
  have hfin : (insert T (cornerSet X)).Finite := by
    rw [cornerSet_def]; exact (Set.finite_range X).insert T
  obtain ⟨S, hS_sph, hS_not⟩ := sphere_sdiff_finite_nonempty hfin
  have hR_S : 0 < (mathcalR X S) ^ β :=
    Real.rpow_pos_of_pos ((mathcalR_pos_iff hm S).2 fun h ↦ hS_not (Or.inr h)) β
  have hmin : 0 < min (ω ‖S - T‖ / ω r) 1 := lt_min (div_pos (hω_pos _
    (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hS_not (Or.inl h)))) (hω_pos _ hr)) one_pos
  have hc_div := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (hf S ⟨hS_sph, fun h ↦ hS_not (Or.inr h)⟩ fun h ↦ hS_not (Or.inl h))) hmin
  exact (div_nonneg_iff.1 hc_div).elim (fun h ↦ h.1) (fun h ↦ absurd hR_S (not_lt_of_ge h.2))

private lemma nonneg_of_bdry_bound {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ} {Ω : ℂ → ℂ → ℂ}
    {c β : ℝ} {ω₁ : ℝ → ℝ} (hω₁_pos : ∀ η > 0, 0 < ω₁ η)
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - T‖ / ω₁ (mathcalR X T / 2)) 1) :
    0 ≤ c := by
  obtain ⟨T, hT⟩ := sphere_sdiff_cornerSet_nonempty X
  exact nonneg_of_min_bound hm (half_pos ((mathcalR_pos_iff hm T).2 hT.2)) hω₁_pos T
    fun S hS _ ↦ h_bdry S hS T hT

private lemma bdry_modulus_bound {c β rS rT d ωd ωT M_num : ℝ}
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hrS_pos : 0 < rS) (hrS_le : rS ≤ M_num)
    (hωd_nn : 0 ≤ ωd) (hωT_pos : 0 < ωT) (hd_pos : 0 < d)
    {v : ℝ} (hv_le : v ≤ (c / M_num ^ β) * min (ωd / ωT) 1) (hω_le : ωd / ωT ≤ rT) :
    v / d ≤ (c / (rS ^ β * d)) * rT := by
  have hv1 := hv_le.trans (mul_le_mul (div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos hrS_pos β)
    (Real.rpow_le_rpow hrS_pos.le hrS_le hβ)) ((min_le_left _ _).trans hω_le)
    (le_min (div_nonneg hωd_nn hωT_pos.le) zero_le_one)
    (div_nonneg hc (Real.rpow_nonneg hrS_pos.le _)))
  calc v / d ≤ ((c / rS ^ β) * rT) / d := div_le_div_of_nonneg_right hv1 hd_pos.le
    _ = (c / (rS ^ β * d)) * rT := by ring

private lemma diff_modulus_bound {c β β₀ rS rZ₀ M_S M_Z₀ ωS ωT dz ds : ℝ}
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ₀ : 0 ≤ β₀) (hrS_pos : 0 < rS) (hrS_le : rS ≤ M_S)
    (hrZ₀_pos : 0 < rZ₀) (hrZ₀_le : rZ₀ ≤ M_Z₀) (hωS_nn : 0 ≤ ωS) (hωT_pos : 0 < ωT)
    (hdz_nn : 0 ≤ dz) (hds_pos : 0 < ds)
    {v : ℝ} (hv_le : v ≤ (c / (M_S ^ β * M_Z₀ ^ β₀)) * min (ωS / ωT) 1 * (dz / ds)) :
    v ≤ (c / (rS ^ β * rZ₀ ^ β₀ * ωT)) * dz * (ωS / ds) := by
  have hcoef := div_le_div_of_nonneg_left hc (mul_pos (Real.rpow_pos_of_pos hrS_pos β)
    (Real.rpow_pos_of_pos hrZ₀_pos β₀)) (mul_le_mul (Real.rpow_le_rpow hrS_pos.le hrS_le hβ)
    (Real.rpow_le_rpow hrZ₀_pos.le hrZ₀_le hβ₀) (Real.rpow_nonneg hrZ₀_pos.le _)
    (Real.rpow_nonneg (hrS_pos.trans_le hrS_le).le _))
  refine (hv_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul hcoef (min_le_left _ _)
    (le_min (div_nonneg hωS_nn hωT_pos.le) zero_le_one) (div_nonneg hc (mul_nonneg
    (Real.rpow_nonneg hrS_pos.le _) (Real.rpow_nonneg hrZ₀_pos.le _))))
    (div_nonneg hdz_nn hds_pos.le))).trans_eq (by ring)

private lemma diff_div_sub_of_denom {c β β₀ rZ₀ D RS RZ₀ ω₂S ω₂Z₀ ω₁S ω₁Z₀ : ℝ}
    {ΩSZ ΩSZ₀ S Z Z₀ : ℂ}
    (hc : 0 ≤ c) (hβ₀ : 0 ≤ β₀) (hrZ₀ : 0 < rZ₀) (hrZ₀_le : rZ₀ ≤ RZ₀)
    (hRS : 0 < RS) (hD : 0 < D) (hD_le : D ≤ ‖S - Z‖ * ‖S - Z₀‖)
    (hS_ne_Z : S ≠ Z) (hS_ne_Z₀ : S ≠ Z₀)
    (hd_diff : ‖ΩSZ - ΩSZ₀‖ ≤ (c / (RS ^ β * RZ₀ ^ β₀)) * min (ω₂S / ω₂Z₀) 1 *
      (‖Z - Z₀‖ / ‖S - Z₀‖))
    (hb_bdry : ‖ΩSZ₀‖ ≤ (c / RS ^ β) * min (ω₁S / ω₁Z₀) 1) :
    ‖ΩSZ / (S - Z) - ΩSZ₀ / (S - Z₀)‖ ≤
      (c / (rZ₀ ^ β₀ * D) + c / D) * ‖Z - Z₀‖ * RS ^ (-β) := by
  have hd1 := hd_diff.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (div_nonneg hc (mul_nonneg (Real.rpow_nonneg hRS.le _) (Real.rpow_nonneg (hrZ₀.trans_le
      hrZ₀_le).le _))) (min_le_right _ _)) (div_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hj1 : ‖(ΩSZ - ΩSZ₀) / (S - Z)‖ ≤ (c / (rZ₀ ^ β₀ * D)) * ‖Z - Z₀‖ * RS ^ (-β) := by
    rw [norm_div]
    calc ‖ΩSZ - ΩSZ₀‖ / ‖S - Z‖
        ≤ ((c / (RS ^ β * RZ₀ ^ β₀)) * (‖Z - Z₀‖ / ‖S - Z₀‖)) / ‖S - Z‖ :=
          div_le_div_of_nonneg_right hd1 (norm_nonneg _)
      _ = (c * ‖Z - Z₀‖ * RS ^ (-β)) / (RZ₀ ^ β₀ * (‖S - Z‖ * ‖S - Z₀‖)) := by
          rw [Real.rpow_neg hRS.le]; ring
      _ ≤ (c * ‖Z - Z₀‖ * RS ^ (-β)) / (rZ₀ ^ β₀ * D) := div_le_div_of_nonneg_left (by positivity)
          (mul_pos (Real.rpow_pos_of_pos hrZ₀ β₀) hD) (mul_le_mul (Real.rpow_le_rpow hrZ₀.le
          hrZ₀_le hβ₀) hD_le hD.le (Real.rpow_nonneg (hrZ₀.trans_le hrZ₀_le).le _))
      _ = _ := by ring
  have hb1 : ‖ΩSZ₀‖ ≤ c * RS ^ (-β) := by
    simpa [Real.rpow_neg hRS.le, div_eq_mul_inv] using hb_bdry.trans
      (mul_le_of_le_one_right (div_nonneg hc (Real.rpow_nonneg hRS.le _)) (min_le_right _ _))
  have hj2 : ‖ΩSZ₀ * ((Z - Z₀) / ((S - Z) * (S - Z₀)))‖ ≤ (c / D) * ‖Z - Z₀‖ * RS ^ (-β) := by
    rw [norm_mul, norm_div, norm_mul]
    exact (mul_le_mul hb1 (div_le_div_of_nonneg_left (norm_nonneg _) hD hD_le)
      (by positivity) (by positivity)).trans_eq (by ring)
  rw [show ΩSZ / (S - Z) - ΩSZ₀ / (S - Z₀) =
    (ΩSZ - ΩSZ₀) / (S - Z) + ΩSZ₀ * ((Z - Z₀) / ((S - Z) * (S - Z₀))) by
      field_simp [sub_ne_zero.2 hS_ne_Z, sub_ne_zero.2 hS_ne_Z₀]; ring]
  exact ((norm_add_le _ _).trans (add_le_add hj1 hj2)).trans_eq (by ring)

private lemma diff_div_sub_outside_disk {c β β₀ rS rZ₀ RS RZ₀ ε a₁ a₂ : ℝ}
    {ω₁ ω₂ : ℝ → ℝ} {ΩSW ΩSZ₀ S W Z Z₀ : ℂ}
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ₀ : 0 ≤ β₀)
    (hrS : 0 < rS) (hrS_le : rS ≤ RS) (hrZ₀ : 0 < rZ₀) (hrZ₀_le : rZ₀ ≤ RZ₀)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₂_pos : ∀ η > 0, 0 < ω₂ η) (hω₂_mono : MonotoneOn ω₂ (Ioi 0))
    (hW_le : ‖W - Z₀‖ ≤ a₁ * ε) (hZ_le : ‖Z - Z₀‖ ≤ a₂ * ε)
    (hSZ₀ : 0 < ‖S - Z₀‖) (hSZ_lb : (1 / 2) * ‖S - Z₀‖ ≤ ‖S - Z‖)
    (hS_ne_Z : S ≠ Z) (hS_ne_Z₀ : S ≠ Z₀)
    (hd_diff : ‖ΩSW - ΩSZ₀‖ ≤ (c / (RS ^ β * RZ₀ ^ β₀)) * min (ω₂ ‖S - Z₀‖ / ω₂ (RZ₀ / 2)) 1 *
      (‖W - Z₀‖ / ‖S - Z₀‖))
    (hb_bdry : ‖ΩSZ₀‖ ≤ (c / RS ^ β) * min (ω₁ ‖S - Z₀‖ / ω₁ (RZ₀ / 2)) 1) :
    ‖ΩSW / (S - Z) - ΩSZ₀ / (S - Z₀)‖ ≤
      (2 * a₁ * c / (rS ^ β * rZ₀ ^ β₀ * ω₂ (rZ₀ / 2))) * ε * (ω₂ ‖S - Z₀‖ / ‖S - Z₀‖ ^ 2) +
      (2 * a₂ * c / (rS ^ β * ω₁ (rZ₀ / 2))) * ε * (ω₁ ‖S - Z₀‖ / ‖S - Z₀‖ ^ 2) := by
  have hr2 : 0 < rZ₀ / 2 := half_pos hrZ₀
  have hRZ2 : 0 < RZ₀ / 2 := half_pos (hrZ₀.trans_le hrZ₀_le)
  have hω₂_S := hω₂_pos _ hSZ₀; have hω₁_S := hω₁_pos _ hSZ₀; have hω₁_r := hω₁_pos _ hr2
  have hd := diff_modulus_bound hc hβ hβ₀ hrS hrS_le hrZ₀ hrZ₀_le hω₂_S.le
    (hω₂_pos _ hRZ2) (norm_nonneg _) hSZ₀ hd_diff
  have hcoef2 : c / (rS ^ β * rZ₀ ^ β₀ * ω₂ (RZ₀ / 2)) ≤
      c / (rS ^ β * rZ₀ ^ β₀ * ω₂ (rZ₀ / 2)) :=
    div_le_div_of_nonneg_left hc (mul_pos (mul_pos (Real.rpow_pos_of_pos hrS β)
      (Real.rpow_pos_of_pos hrZ₀ β₀)) (hω₂_pos _ hr2)) (mul_le_mul_of_nonneg_left
      (hω₂_mono hr2 hRZ2 (by linarith)) (by positivity))
  have h1 : ‖ΩSW - ΩSZ₀‖ ≤ (c / (rS ^ β * rZ₀ ^ β₀ * ω₂ (rZ₀ / 2))) * (a₁ * ε) *
      (ω₂ ‖S - Z₀‖ / ‖S - Z₀‖) :=
    hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul hcoef2 hW_le (norm_nonneg _)
      (by have := hω₂_pos _ hr2; positivity)) (by positivity))
  have hi3 : ‖(ΩSW - ΩSZ₀) / (S - Z)‖ ≤
      (2 * a₁ * c / (rS ^ β * rZ₀ ^ β₀ * ω₂ (rZ₀ / 2))) * ε * (ω₂ ‖S - Z₀‖ / ‖S - Z₀‖ ^ 2) := by
    rw [norm_div]
    have h1_nn : 0 ≤ (c / (rS ^ β * rZ₀ ^ β₀ * ω₂ (rZ₀ / 2))) * (a₁ * ε) *
        (ω₂ ‖S - Z₀‖ / ‖S - Z₀‖) := by
      have := hω₂_pos _ hr2; have : 0 ≤ a₁ * ε := (norm_nonneg _).trans hW_le; positivity
    exact (div_le_div₀ h1_nn h1 (mul_pos (by norm_num) hSZ₀) hSZ_lb).trans_eq (by ring)
  have hbd := bdry_modulus_bound hc hβ hrS hrS_le hω₁_S.le (hω₁_pos _ hRZ2) one_pos hb_bdry
    (div_le_div_of_nonneg_left hω₁_S.le hω₁_r (hω₁_mono hr2 hRZ2 (by linarith)))
  rw [div_one, mul_one] at hbd
  have hi4 : ‖ΩSZ₀ * ((Z - Z₀) / ((S - Z) * (S - Z₀)))‖ ≤
      (2 * a₂ * c / (rS ^ β * ω₁ (rZ₀ / 2))) * ε * (ω₁ ‖S - Z₀‖ / ‖S - Z₀‖ ^ 2) := by
    rw [norm_mul, norm_div, norm_mul]
    exact (mul_le_mul hbd (div_le_div₀ (le_trans (norm_nonneg _) hZ_le) hZ_le (by positivity)
      (mul_le_mul_of_nonneg_right hSZ_lb hSZ₀.le)) (by positivity) (by positivity)).trans_eq
      (by ring)
  rw [show ΩSW / (S - Z) - ΩSZ₀ / (S - Z₀) =
    (ΩSW - ΩSZ₀) / (S - Z) + ΩSZ₀ * ((Z - Z₀) / ((S - Z) * (S - Z₀))) by
      field_simp [sub_ne_zero.2 hS_ne_Z, sub_ne_zero.2 hS_ne_Z₀]; ring]
  exact (norm_add_le _ _).trans (add_le_add hi3 hi4)

/-- Inside `Metric.ball 0 1`, any kernel `Ω S Z` bounded by `c / (mathcalR X S) ^ β` (`0 ≤ β < 1`)
makes `S ↦ Ω S Z / (S - Z)` circle integrable on `C(0, 1)`. -/
theorem circleIntegrable_div_sub_of_mem_ball {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ} {Z : ℂ} (hZ : Z ∈ ball (0 : ℂ) 1)
    (hΩ_meas : AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z) volume)
    {c β : ℝ} (hβ_nn : 0 ≤ β) (hβ_lt : β < 1)
    (hΩ_bound : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ‖Ω S Z‖ ≤ c / (mathcalR X S) ^ β) :
    CircleIntegrable (fun S ↦ Ω S Z / (S - Z)) 0 1 := by
  have hd_pos : 0 < 1 - ‖Z‖ := sub_pos.2 (mem_ball_zero_iff.1 hZ)
  obtain ⟨S₀, hS₀⟩ := sphere_sdiff_cornerSet_nonempty X
  have hc : 0 ≤ c := by
    have hRS₀ : 0 < (mathcalR X S₀) ^ β :=
      Real.rpow_pos_of_pos ((mathcalR_pos_iff hm S₀).2 hS₀.2) β
    exact (div_nonneg_iff.1 ((norm_nonneg _).trans (hΩ_bound S₀ hS₀))).elim
      (fun h ↦ h.1) (fun h ↦ absurd hRS₀ (not_lt_of_ge h.2))
  have hh : CircleIntegrable (fun S ↦ (c / (1 - ‖Z‖)) * ∑ j : Fin m, ‖S - X j‖ ^ (-β)) 0 1 :=
    (circleIntegrable_sum_rpow_neg hX hβ_nn hβ_lt).1.const_mul (c / (1 - ‖Z‖))
  refine circleIntegrable_of_norm_bound (aestronglyMeasurable_div_sub hΩ_meas) hh ?_
  filter_upwards [ae_circleMap_notMem_cornerSet X] with θ hθ
  have hS_sph : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
  have hlow : 1 - ‖Z‖ ≤ ‖circleMap 0 1 θ - Z‖ := by
    simpa [mem_sphere_zero_iff_norm.1 hS_sph] using norm_sub_norm_le (circleMap 0 1 θ) Z
  have hRS : 0 < mathcalR X (circleMap 0 1 θ) := (mathcalR_pos_iff hm _).2 hθ
  have hbound : ‖Ω (circleMap 0 1 θ) Z‖ ≤ c * (mathcalR X (circleMap 0 1 θ)) ^ (-β) := by
    simpa [Real.rpow_neg hRS.le, div_eq_mul_inv] using hΩ_bound _ ⟨hS_sph, hθ⟩
  rw [norm_div]
  calc ‖Ω (circleMap 0 1 θ) Z‖ / ‖circleMap 0 1 θ - Z‖
      ≤ (c * (mathcalR X (circleMap 0 1 θ)) ^ (-β)) / (1 - ‖Z‖) :=
        div_le_div₀ (by positivity) hbound hd_pos hlow
    _ = (c / (1 - ‖Z‖)) * (mathcalR X (circleMap 0 1 θ)) ^ (-β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mathcalR_rpow_neg_le_sum hm _) (by positivity)

/-- At a boundary point `Z₀ ∈ sphere 0 1 \ cornerSet X`, a Dini boundary modulus `ω₁` plus
integrable corner weight `(mathcalR X S) ^ (-β)` ensures both `CircleIntegrable` and Cauchy
principal value existence for `S ↦ Ω S Z₀ / (S - Z₀)`. -/
theorem circleIntegrable_div_sub_of_mem_sphere {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ}
    {Z₀ : ℂ} (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hΩ_meas : AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z₀) volume)
    {c β : ℝ} (hβ_nn : 0 ≤ β) (hβ_lt : β < 1) {ω₁ : ℝ → ℝ}
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hΩ_bound : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S Z₀‖ ≤ (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - Z₀‖ / ω₁ (mathcalR X Z₀ / 2)) 1) :
    CircleIntegrable (fun S ↦ Ω S Z₀ / (S - Z₀)) 0 1 ∧
      HasCauchyPV (fun S ↦ Ω S Z₀) Z₀ (∮ S in C(0, 1), Ω S Z₀ / (S - Z₀)) := by
  let r : ℝ := mathcalR X Z₀ / 2
  have hr_pos : 0 < r := half_pos ((mathcalR_pos_iff hm Z₀).2 hZ₀.2)
  have hfin : (insert Z₀ (cornerSet X)).Finite := by
    rw [cornerSet_def]; exact (Set.finite_range X).insert Z₀
  have hc : 0 ≤ c := nonneg_of_min_bound hm hr_pos hω₁_pos Z₀ fun S hS _ ↦ hΩ_bound S hS
  let c₁ : ℝ := c / (r ^ β * ω₁ r); let c₂ : ℝ := c / r
  have hh : CircleIntegrable (fun S ↦
      c₁ * (ω₁ ‖S - Z₀‖ / ‖S - Z₀‖) + c₂ * ∑ j : Fin m, ‖S - X j‖ ^ (-β)) 0 1 :=
    ((circleIntegrable_modulus_div_norm hω₁_pos hω₁_mono hω₁_int hZ₀.1).const_mul c₁).add
      ((circleIntegrable_sum_rpow_neg hX hβ_nn hβ_lt).1.const_mul c₂)
  have hcirc : CircleIntegrable (fun S ↦ Ω S Z₀ / (S - Z₀)) 0 1 := by
    refine circleIntegrable_of_norm_bound (aestronglyMeasurable_div_sub hΩ_meas) hh ?_
    filter_upwards [ae_circleMap_notMem_finite hfin] with θ hθ
    set S := circleMap 0 1 θ
    have hS_not : S ∉ cornerSet X := fun h ↦ hθ (Or.inr h)
    have hSZ_pos : 0 < ‖S - Z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hθ (Or.inl h))
    have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).2 hS_not
    have hω_r := hω₁_pos r hr_pos; have hω_S := hω₁_pos _ hSZ_pos
    have hbd := hΩ_bound S ⟨circleMap_mem_sphere 0 zero_le_one θ, hS_not⟩
    rw [norm_div]
    by_cases hle : ‖S - Z₀‖ ≤ r
    · have hRS_lb : r ≤ mathcalR X S := by
        have := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X S Z₀)).2; dsimp [r] at *; linarith
      exact ((bdry_modulus_bound hc hβ_nn hr_pos hRS_lb hω_S.le
        hω_r hSZ_pos hbd le_rfl).trans_eq (by dsimp [c₁]; ring)).trans
          (le_add_of_le_of_nonneg le_rfl (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)))
    · have h1 : ‖Ω S Z₀‖ ≤ c * (mathcalR X S) ^ (-β) := by
        simpa [Real.rpow_neg hRS_pos.le, div_eq_mul_inv] using
          hbd.trans (mul_le_of_le_one_right (by positivity) (min_le_right _ _))
      have h2 : ‖Ω S Z₀‖ / ‖S - Z₀‖ ≤ c₂ * (mathcalR X S) ^ (-β) :=
        (div_le_div₀ (by positivity) h1 hr_pos (lt_of_not_ge hle).le).trans_eq
          (by dsimp [c₂]; ring)
      exact (h2.trans (mul_le_mul_of_nonneg_left (mathcalR_rpow_neg_le_sum hm S)
        (by positivity))).trans (le_add_of_nonneg_of_le (by positivity) le_rfl)
  exact ⟨hcirc, hasCauchyPV_of_circleIntegrable hcirc⟩

end Helpers

/-! ### Section 2: Lemma 1 — Boundary Limit of the Singular Integral -/

section Lemma1

private lemma lemma1_pointwise_E1 {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ} {Ω : ℂ → ℂ → ℂ}
    {c β β₀ R₀ ε : ℝ} (hc_nn : 0 ≤ c) (hβ₀ : 0 ≤ β₀) (hR₀_pos : 0 < R₀) (hε_R₀ : ε < R₀ / 16)
    {ω₁ ω₂ : ℝ → ℝ} {Z₀ Z S : ℂ} (hR₀_eq : R₀ = mathcalR X Z₀) (hε_eq : ε = ‖Z - Z₀‖)
    (hS_not : S ∉ cornerSet X) (hS_ne_Z : S ≠ Z) (hS_ne_Z₀ : S ≠ Z₀)
    (hE₁ : S ∈ cornerNbhd (sphere (0 : ℂ) 1) (R₀ / 2) X)
    (h_diff_pt : 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖Ω S Z - Ω S Z₀‖ ≤ (c / ((mathcalR X S) ^ β * (mathcalR X Z₀) ^ β₀)) *
        min (ω₂ ‖S - Z₀‖ / ω₂ (mathcalR X Z₀ / 2)) 1 * (‖Z - Z₀‖ / ‖S - Z₀‖))
    (h_bdry_pt : ‖Ω S Z₀‖ ≤
      (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - Z₀‖ / ω₁ (mathcalR X Z₀ / 2)) 1) :
    ‖Ω S Z / (S - Z) - Ω S Z₀ / (S - Z₀)‖ ≤
      (16 * c / (3 * R₀ ^ (2 + β₀)) + 16 * c / (3 * R₀ ^ 2)) * ε *
        ∑ k : Fin m, ‖S - X k‖ ^ (-β) := by
  subst hR₀_eq; subst hε_eq
  obtain ⟨j, hj⟩ := mem_cornerNbhd_iff.1 hE₁
  have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).2 hS_not
  have hSZ₀_lb : mathcalR X Z₀ / 2 ≤ ‖S - Z₀‖ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub Z₀ S (X j)
    rw [norm_sub_rev Z₀ S] at htri
    linarith [mathcalR_le_norm_sub X Z₀ j, (mem_closedDiskAt_iff.1 hj).2]
  have hSZ_lb : (3 / 8) * mathcalR X Z₀ ≤ ‖S - Z‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub S Z Z₀; linarith
  have hdenom : (3 / 16) * (mathcalR X Z₀) ^ 2 ≤ ‖S - Z‖ * ‖S - Z₀‖ := by
    linarith [mul_le_mul hSZ_lb hSZ₀_lb (half_pos hR₀_pos).le (norm_nonneg _)]
  have hbd := diff_div_sub_of_denom hc_nn hβ₀ hR₀_pos le_rfl hRS_pos
    (by positivity : 0 < (3 / 16) * (mathcalR X Z₀) ^ 2) hdenom hS_ne_Z hS_ne_Z₀
    (h_diff_pt (by linarith)) h_bdry_pt
  refine (hbd.trans (mul_le_mul_of_nonneg_left (mathcalR_rpow_neg_le_sum hm S)
    (by positivity))).trans_eq ?_
  rw [Real.rpow_add hR₀_pos, Real.rpow_two]; ring

private lemma lemma1_pointwise_part1 {m : ℕ} {X : Fin m → ℂ} {Ω : ℂ → ℂ → ℂ}
    {c β β₀ R₀ ε δ : ℝ} (hc_nn : 0 ≤ c) (hβ_nn : 0 ≤ β) (hβ₀ : 0 ≤ β₀)
    (hR₀_pos : 0 < R₀) (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hδ_le_ε : δ ≤ ε)
    {ω₀ ω₁ ω₂ : ℝ → ℝ}
    (hω₀_pos : ∀ η > 0, 0 < ω₀ η) (hω₀_mono : MonotoneOn ω₀ (Ioi 0))
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₂_pos : ∀ η > 0, 0 < ω₂ η) (hω₂_mono : MonotoneOn ω₂ (Ioi 0))
    {Z Z_star S : ℂ} (hS_ne_Z : S ≠ Z) (hS_ne_Z_star : S ≠ Z_star)
    (hδ_eq : δ = ‖Z - Z_star‖) (hδ_le_SZ : δ ≤ ‖S - Z‖)
    (hSZ_star_lb : (1 / 2) * ‖S - Z_star‖ ≤ ‖S - Z‖) (hRZ_lb : (7 / 8) * R₀ ≤ mathcalR X Z)
    (hRZ_star_34 : (3 / 4) * R₀ ≤ mathcalR X Z_star) (hRS_gt : R₀ / 2 < mathcalR X S)
    (h_dom_pt : ‖Ω S Z‖ ≤
      (c / (mathcalR X S) ^ β) * min (ω₀ ‖S - Z‖ / ω₀ (mathcalR X Z / 2)) 1)
    (h_bdry_pt : ‖Ω S Z_star‖ ≤
      (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - Z_star‖ / ω₁ (mathcalR X Z_star / 2)) 1)
    (h_diff_pt : 2 * ‖Z - Z_star‖ ≤ ‖S - Z_star‖ →
      ‖Ω S Z - Ω S Z_star‖ ≤ (c / ((mathcalR X S) ^ β * (mathcalR X Z_star) ^ β₀)) *
        min (ω₂ ‖S - Z_star‖ / ω₂ (mathcalR X Z_star / 2)) 1 *
        (‖Z - Z_star‖ / ‖S - Z_star‖)) :
    ‖(Ω S Z - Ω S Z_star) / (S - Z)‖ ≤
      (((2 * π * c) / ((R₀ / 2) ^ β * ω₀ ((7 / 16) * R₀))) * ω₀ (3 * ε) +
        ((2 * π * c) / ((R₀ / 2) ^ β * ω₁ ((3 / 8) * R₀))) * ω₁ (2 * ε)) *
          (if ‖S - Z_star‖ ≤ 2 * δ then 1 / (2 * π * δ) else 0) +
      (2 * c / ((R₀ / 2) ^ β * ((3 / 4) * R₀) ^ β₀ * ω₂ ((3 / 8) * R₀))) * δ *
        (if 2 * δ < ‖S - Z_star‖ then ω₂ ‖S - Z_star‖ / ‖S - Z_star‖ ^ 2 else 0) := by
  have hRZ_pos : 0 < mathcalR X Z := by linarith
  have hRZ_star_pos : 0 < mathcalR X Z_star := by linarith
  have hhalf_pos : 0 < R₀ / 2 := half_pos hR₀_pos
  have h38_pos : 0 < (3 / 8) * R₀ := by positivity
  by_cases hle : ‖S - Z_star‖ ≤ 2 * δ
  · have hSZ_pos : 0 < ‖S - Z‖ := norm_pos_iff.2 (sub_ne_zero.2 hS_ne_Z)
    have hSZ_star_pos : 0 < ‖S - Z_star‖ := norm_pos_iff.2 (sub_ne_zero.2 hS_ne_Z_star)
    have h3ε_pos : 0 < 3 * ε := by positivity
    have h2ε_pos : 0 < 2 * ε := by positivity
    have h716_pos : 0 < (7 / 16) * R₀ := by positivity
    have hSZ_3ε : ‖S - Z‖ ≤ 3 * ε := by
      have := norm_sub_le_norm_sub_add_norm_sub S Z_star Z
      rw [norm_sub_rev Z_star Z, ← hδ_eq] at this; linarith
    have hj₃₁ : ‖Ω S Z / (S - Z)‖ ≤
        ((2 * π * c) / ((R₀ / 2) ^ β * ω₀ ((7 / 16) * R₀))) * ω₀ (3 * ε) * (1 / (2 * π * δ)) := by
      rw [norm_div]
      refine (div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hδ_le_SZ).trans
        ((bdry_modulus_bound hc_nn hβ_nn hhalf_pos hRS_gt.le (hω₀_pos _ hSZ_pos).le
          (hω₀_pos _ (half_pos hRZ_pos)) hδ_pos h_dom_pt
          (div_le_div₀ (hω₀_pos _ h3ε_pos).le (hω₀_mono hSZ_pos h3ε_pos hSZ_3ε)
            (hω₀_pos _ h716_pos) (hω₀_mono h716_pos (half_pos hRZ_pos) (by linarith)))).trans_eq ?_)
      field_simp [Real.pi_ne_zero, hδ_pos.ne']
    have hj₃₂ : ‖Ω S Z_star / (S - Z)‖ ≤
        ((2 * π * c) / ((R₀ / 2) ^ β * ω₁ ((3 / 8) * R₀))) * ω₁ (2 * ε) * (1 / (2 * π * δ)) := by
      rw [norm_div]
      refine (div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hδ_le_SZ).trans
        ((bdry_modulus_bound hc_nn hβ_nn hhalf_pos hRS_gt.le (hω₁_pos _ hSZ_star_pos).le
          (hω₁_pos _ (half_pos hRZ_star_pos)) hδ_pos h_bdry_pt
          (div_le_div₀ (hω₁_pos _ h2ε_pos).le (hω₁_mono hSZ_star_pos h2ε_pos (by linarith))
            (hω₁_pos _ h38_pos) (hω₁_mono h38_pos (half_pos hRZ_star_pos) (by linarith)))).trans_eq
          ?_)
      field_simp [Real.pi_ne_zero, hδ_pos.ne']
    rw [ite_eq_left hle, ite_eq_right (not_lt.2 hle), mul_zero, add_zero, sub_div]
    linarith [norm_sub_le (Ω S Z / (S - Z)) (Ω S Z_star / (S - Z))]
  · have hgt : 2 * δ < ‖S - Z_star‖ := lt_of_not_ge hle
    have hSZ_star_pos : 0 < ‖S - Z_star‖ := lt_trans (mul_pos two_pos hδ_pos) hgt
    have hω₂_S := hω₂_pos _ hSZ_star_pos
    have hω₂_star := hω₂_pos _ (half_pos hRZ_star_pos)
    have hω₂_38 := hω₂_pos _ h38_pos
    have hd := diff_modulus_bound hc_nn hβ_nn hβ₀ hhalf_pos hRS_gt.le (by positivity) hRZ_star_34
      hω₂_S.le hω₂_star hδ_pos.le hSZ_star_pos (by simpa [hδ_eq] using h_diff_pt (by linarith))
    have hcoef : c / ((R₀ / 2) ^ β * ((3 / 4) * R₀) ^ β₀ * ω₂ (mathcalR X Z_star / 2)) ≤
        c / ((R₀ / 2) ^ β * ((3 / 4) * R₀) ^ β₀ * ω₂ ((3 / 8) * R₀)) :=
      div_le_div_of_nonneg_left hc_nn (by positivity) (mul_le_mul_of_nonneg_left
        (hω₂_mono h38_pos (half_pos hRZ_star_pos) (by linarith)) (by positivity))
    have h1 := hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hδ_pos.le)
      (by positivity))
    rw [ite_eq_right hle, mul_zero, zero_add, ite_eq_left hgt, norm_div]
    exact (div_le_div₀ (by positivity) h1 (by positivity) hSZ_star_lb).trans_eq (by ring)

private lemma lemma1_pointwise_part2 {m : ℕ} {X : Fin m → ℂ} {Ω : ℂ → ℂ → ℂ}
    {c β β₀ R₀ ε : ℝ} (hc_nn : 0 ≤ c) (hβ_nn : 0 ≤ β) (hβ₀ : 0 ≤ β₀) (hR₀_pos : 0 < R₀)
    {ω₁ ω₂ : ℝ → ℝ} (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₂_pos : ∀ η > 0, 0 < ω₂ η) (hω₂_mono : MonotoneOn ω₂ (Ioi 0))
    {Z₀ Z Z_star S : ℂ} (hS_ne_Z : S ≠ Z) (hS_ne_Z₀ : S ≠ Z₀) (hS_ne_Z_star : S ≠ Z_star)
    (hε_eq : ε = ‖Z - Z₀‖) (hZ_star_Z₀ : ‖Z_star - Z₀‖ ≤ 2 * ε)
    (hSZ_star_lb : (1 / 2) * ‖S - Z_star‖ ≤ ‖S - Z‖)
    (hRZ_star_34 : (3 / 4) * R₀ ≤ mathcalR X Z_star) (hRS_gt : R₀ / 2 < mathcalR X S)
    (h_bdry_star : ‖Ω S Z_star‖ ≤
      (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - Z_star‖ / ω₁ (mathcalR X Z_star / 2)) 1)
    (h_bdry_Z₀ : ‖Ω S Z₀‖ ≤
      (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - Z₀‖ / ω₁ (R₀ / 2)) 1)
    (h_diff_pt : 2 * ‖Z_star - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖Ω S Z_star - Ω S Z₀‖ ≤ (c / ((mathcalR X S) ^ β * R₀ ^ β₀)) *
        min (ω₂ ‖S - Z₀‖ / ω₂ (R₀ / 2)) 1 * (‖Z_star - Z₀‖ / ‖S - Z₀‖)) :
    ‖Ω S Z_star / (S - Z) - Ω S Z₀ / (S - Z₀)‖ ≤
      (2 * c / ((R₀ / 2) ^ β * ω₁ ((3 / 8) * R₀))) *
        (if ‖S - Z_star‖ ≤ 6 * ε then ω₁ ‖S - Z_star‖ / ‖S - Z_star‖ else 0) +
      (c / ((R₀ / 2) ^ β * ω₁ (R₀ / 2))) *
        (if ‖S - Z₀‖ ≤ 4 * ε then ω₁ ‖S - Z₀‖ / ‖S - Z₀‖ else 0) +
      (4 * c / ((R₀ / 2) ^ β * R₀ ^ β₀ * ω₂ (R₀ / 2))) * ε *
        (if 4 * ε < ‖S - Z₀‖ then ω₂ ‖S - Z₀‖ / ‖S - Z₀‖ ^ 2 else 0) +
      (2 * c / ((R₀ / 2) ^ β * ω₁ (R₀ / 2))) * ε *
        (if 4 * ε < ‖S - Z₀‖ then ω₁ ‖S - Z₀‖ / ‖S - Z₀‖ ^ 2 else 0) := by
  have hRZ_star_pos : 0 < mathcalR X Z_star := by linarith
  have h38_pos : 0 < (3 / 8) * R₀ := by positivity
  have hhalf_pos : 0 < R₀ / 2 := half_pos hR₀_pos
  have hSZ_star_pos : 0 < ‖S - Z_star‖ := norm_pos_iff.2 (sub_ne_zero.2 hS_ne_Z_star)
  have hSZ₀_pos : 0 < ‖S - Z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hS_ne_Z₀)
  by_cases hle : ‖S - Z₀‖ ≤ 4 * ε
  · have hSZ_star_6ε : ‖S - Z_star‖ ≤ 6 * ε := by
      have := norm_sub_le_norm_sub_add_norm_sub S Z₀ Z_star
      rw [norm_sub_rev Z₀ Z_star] at this; linarith
    have hi₁ : ‖Ω S Z_star / (S - Z)‖ ≤
        (2 * c / ((R₀ / 2) ^ β * ω₁ ((3 / 8) * R₀))) * (ω₁ ‖S - Z_star‖ / ‖S - Z_star‖) := by
      rw [norm_div]
      refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hSZ_star_lb).trans
        ((bdry_modulus_bound hc_nn hβ_nn hhalf_pos hRS_gt.le (hω₁_pos _ hSZ_star_pos).le
          (hω₁_pos _ (half_pos hRZ_star_pos)) (by positivity) h_bdry_star
          (div_le_div_of_nonneg_left (hω₁_pos _ hSZ_star_pos).le (hω₁_pos _ h38_pos)
            (hω₁_mono h38_pos (half_pos hRZ_star_pos) (by linarith)))).trans_eq (by ring))
    have hi₂ : ‖Ω S Z₀ / (S - Z₀)‖ ≤
        (c / ((R₀ / 2) ^ β * ω₁ (R₀ / 2))) * (ω₁ ‖S - Z₀‖ / ‖S - Z₀‖) := by
      rw [norm_div]
      exact (bdry_modulus_bound hc_nn hβ_nn hhalf_pos hRS_gt.le (hω₁_pos _ hSZ₀_pos).le
        (hω₁_pos _ hhalf_pos) hSZ₀_pos h_bdry_Z₀ le_rfl).trans_eq (by ring)
    simp only [ite_eq_left hSZ_star_6ε, ite_eq_left hle, ite_eq_right (not_lt.2 hle), mul_zero,
      add_zero]
    exact (norm_sub_le _ _).trans (add_le_add hi₁ hi₂)
  · have hgt : 4 * ε < ‖S - Z₀‖ := lt_of_not_ge hle
    have hSZ_SZ₀ : (1 / 2) * ‖S - Z₀‖ ≤ ‖S - Z‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub S Z Z₀; rw [← hε_eq] at this; linarith
    have hω₁_38 := hω₁_pos _ h38_pos
    have hgi₁_nn := mul_ite_nonneg (p := ‖S - Z_star‖ ≤ 6 * ε)
      (by positivity : 0 ≤ 2 * c / ((R₀ / 2) ^ β * ω₁ ((3 / 8) * R₀)))
      fun _ ↦ div_nonneg (hω₁_pos _ hSZ_star_pos).le hSZ_star_pos.le
    have hbd := diff_div_sub_outside_disk (a₁ := 2) (a₂ := 1) hc_nn hβ_nn hβ₀ hhalf_pos
      hRS_gt.le hR₀_pos le_rfl hω₁_pos hω₁_mono hω₂_pos hω₂_mono hZ_star_Z₀
      (by rw [← hε_eq, one_mul]) hSZ₀_pos hSZ_SZ₀ hS_ne_Z hS_ne_Z₀
      (h_diff_pt (by linarith)) h_bdry_Z₀
    simp only [ite_eq_right hle, mul_zero, add_zero, ite_eq_left hgt]; linarith [hbd]

/-- **Lemma 1** (`\label{contBikhIntCorPs}`, `\eqref{limChOmeg-CP}`): under local interior,
boundary, and difference bounds on `Ω` with Dini boundary modulus `ω₁` and vanishing moduli
`ω₀, ω₂`, the circle integral `∮ S in C(0, 1), Ω S Z / (S - Z)` converges to the Cauchy principal
value `cauchyPV (fun S ↦ Ω S Z₀) Z₀` as `Z → Z₀` within `Metric.ball 0 1` for every
`Z₀ ∈ sphere 0 1 \ cornerSet X`. -/
theorem tendsto_circleIntegral_boundary_limit {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ}
    (hΩ_meas : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z) volume)
    {c β β₀ : ℝ} (hβ_nn : 0 ≤ β) (hβ_lt : β < 1) (hβ₀ : 0 ≤ β₀)
    {ω₀ ω₁ ω₂ : ℝ → ℝ}
    (hω₀_pos : ∀ η > 0, 0 < ω₀ η) (hω₀_mono : MonotoneOn ω₀ (Ioi 0))
    (hω₀_lim : Tendsto ω₀ (𝓝[>] 0) (𝓝 0))
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₂_pos : ∀ η > 0, 0 < ω₂ η) (hω₂_mono : MonotoneOn ω₂ (Ioi 0))
    (hω₂_bdd : BddAbove (ω₂ '' Ioi 0))
    (hω₂_lim : Tendsto ω₂ (𝓝[>] 0) (𝓝 0))
    (h_dom : ∀ Z ∈ ball (0 : ℂ) 1, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S Z‖ ≤ (c / (mathcalR X S) ^ β) * min (ω₀ ‖S - Z‖ / ω₀ (mathcalR X Z / 2)) 1)
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - T‖ / ω₁ (mathcalR X T / 2)) 1)
    (h_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖Ω S Z - Ω S Z₀‖ ≤ (c / ((mathcalR X S) ^ β * (mathcalR X Z₀) ^ β₀)) *
        min (ω₂ ‖S - Z₀‖ / ω₂ (mathcalR X Z₀ / 2)) 1 * (‖Z - Z₀‖ / ‖S - Z₀‖))
    {Z₀ : ℂ} (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X) :
    CircleIntegrable (fun S ↦ Ω S Z₀ / (S - Z₀)) 0 1 ∧
      HasCauchyPV (fun S ↦ Ω S Z₀) Z₀ (∮ S in C(0, 1), Ω S Z₀ / (S - Z₀)) ∧
      Tendsto (fun Z ↦ ∮ S in C(0, 1), Ω S Z / (S - Z)) (𝓝[ball (0 : ℂ) 1] Z₀)
        (𝓝 (cauchyPV (fun S ↦ Ω S Z₀) Z₀)) := by
  have hc_nn : 0 ≤ c := nonneg_of_bdry_bound hm hω₁_pos h_bdry
  obtain ⟨hc₀, hpv₀⟩ := circleIntegrable_div_sub_of_mem_sphere hm hX hZ₀
    (hΩ_meas Z₀ ⟨sphere_subset_closedBall hZ₀.1, hZ₀.2⟩) hβ_nn hβ_lt hω₁_pos hω₁_mono hω₁_int
    (fun S hS ↦ h_bdry S hS Z₀ hZ₀)
  refine ⟨hc₀, hpv₀, ?_⟩
  rw [hpv₀.cauchyPV_eq]
  obtain ⟨M₁, hM₁⟩ := hω₁_bdd; obtain ⟨M₂, hM₂⟩ := hω₂_bdd
  have hM₁' : ∀ η > 0, ω₁ η ≤ M₁ := fun η hη ↦ hM₁ ⟨η, hη, rfl⟩
  have hM₂' : ∀ η > 0, ω₂ η ≤ M₂ := fun η hη ↦ hM₂ ⟨η, hη, rfl⟩
  let R₀ : ℝ := mathcalR X Z₀
  have hR₀_pos : 0 < R₀ := (mathcalR_pos_iff hm Z₀).2 hZ₀.2
  have hhalf_pos := half_pos hR₀_pos
  have h38_pos : 0 < (3 / 8) * R₀ := by positivity
  have hω₀_716 := hω₀_pos _ (by positivity : 0 < (7 / 16) * R₀); have hω₁_38 := hω₁_pos _ h38_pos
  have hω₂_38 := hω₂_pos _ h38_pos
  have hω₁_h := hω₁_pos _ hhalf_pos; have hω₂_h := hω₂_pos _ hhalf_pos
  let I_sum : ℝ := ∑ j : Fin m, ∫ θ in (0 : ℝ)..(2 * π), ‖circleMap 0 1 θ - X j‖ ^ (-β)
  let C_ω₁ : ℝ := π ^ 2 / 2 + (π - 2) * π ^ 2 * M₁ / (4 * ω₁ 1)
  let C_ω₂ : ℝ := π ^ 2 / 2 + (π - 2) * π ^ 2 * M₂ / (4 * ω₂ 1)
  let K₁₂ : ℝ := (16 * c / (3 * R₀ ^ (2 + β₀)) + 16 * c / (3 * R₀ ^ 2)) * I_sum
  let A₂ : ℝ := (2 * π * c) / ((R₀ / 2) ^ β * ω₀ ((7 / 16) * R₀))
  let A₃ : ℝ := (2 * π * c) / ((R₀ / 2) ^ β * ω₁ ((3 / 8) * R₀))
  let A₄ : ℝ := (2 * c / ((R₀ / 2) ^ β * ((3 / 4) * R₀) ^ β₀ * ω₂ ((3 / 8) * R₀))) * C_ω₂
  let A₅ : ℝ := 8 * c / ((R₀ / 2) ^ β * ω₁ ((3 / 8) * R₀))
  let A₆ : ℝ := 4 * c / ((R₀ / 2) ^ β * ω₁ (R₀ / 2))
  let A₇ : ℝ := (4 * c / ((R₀ / 2) ^ β * R₀ ^ β₀ * ω₂ (R₀ / 2))) * C_ω₂
  let A₈ : ℝ := (2 * c / ((R₀ / 2) ^ β * ω₁ (R₀ / 2))) * C_ω₁
  have hbound : ∀ Z ∈ ball (0 : ℂ) 1, ‖Z - Z₀‖ < min (R₀ / 16) (1 / 12) →
      ‖(∮ S in C(0, 1), Ω S Z / (S - Z)) - (∮ S in C(0, 1), Ω S Z₀ / (S - Z₀))‖ ≤
        K₁₂ * ‖Z - Z₀‖ + A₂ * ω₀ (3 * ‖Z - Z₀‖) + A₃ * ω₁ (2 * ‖Z - Z₀‖) +
        A₄ * ((1 - ‖Z‖) * ∫ η in (2 * (1 - ‖Z‖))..2, ω₂ η / η ^ 2) +
        A₅ * (∫ η in (0 : ℝ)..(6 * ‖Z - Z₀‖), ω₁ η / η) +
        A₆ * (∫ η in (0 : ℝ)..(4 * ‖Z - Z₀‖), ω₁ η / η) +
        A₇ * (‖Z - Z₀‖ * ∫ η in (4 * ‖Z - Z₀‖)..2, ω₂ η / η ^ 2) +
        A₈ * (‖Z - Z₀‖ * ∫ η in (4 * ‖Z - Z₀‖)..2, ω₁ η / η ^ 2) := by
    intro Z hZ hε_lt
    let ε : ℝ := ‖Z - Z₀‖
    have hε_pos : 0 < ε := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ by
      have := mem_ball_zero_iff.1 hZ; have := mem_sphere_zero_iff_norm.1 hZ₀.1; subst h; linarith)
    have hε_R₀ : ε < R₀ / 16 := hε_lt.trans_le (min_le_left _ _)
    have hε_12 : ε < 1 / 12 := hε_lt.trans_le (min_le_right _ _)
    have hZ_cb : Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X := ⟨ball_subset_closedBall hZ, fun hmem ↦ by
      obtain ⟨j, rfl⟩ := (mem_cornerSet_iff X Z).1 hmem
      linarith [mem_sphere_zero_iff_norm.1 (hX j), mem_ball_zero_iff.1 hZ]⟩
    have hRZ_lb : (7 / 8) * R₀ ≤ mathcalR X Z := by
      have := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X Z Z₀)).2
      change R₀ - _ ≤ ε at this; linarith
    have hcZ := circleIntegrable_div_sub_of_mem_ball hm hX hZ (hΩ_meas Z hZ_cb) hβ_nn hβ_lt (c := c)
      fun S hS ↦ (h_dom Z hZ S hS).trans (mul_le_of_le_one_right (div_nonneg hc_nn
        (Real.rpow_pos_of_pos ((mathcalR_pos_iff hm S).2 hS.2) β).le) (min_le_right _ _))
    let Z_star := nearestCirclePt Z
    have hZ_star_sph := nearestCirclePt_mem_sphere Z
    let δ : ℝ := ‖Z - Z_star‖
    have hδ_eq : δ = 1 - ‖Z‖ := norm_sub_nearestCirclePt (ball_subset_closedBall hZ)
    have hδ_pos : 0 < δ := by rw [hδ_eq]; exact sub_pos.2 (mem_ball_zero_iff.1 hZ)
    have hδ_le_ε : δ ≤ ε := by simpa [δ, ε, norm_sub_rev Z Z₀] using
      (norm_sub_nearestCirclePt_le (ball_subset_closedBall hZ) hZ₀.1).1
    have hZ_star_Z₀ : ‖Z_star - Z₀‖ ≤ 2 * ε := by
      have := norm_sub_le_norm_sub_add_norm_sub Z_star Z Z₀
      rw [norm_sub_rev Z_star Z] at this; linarith
    have hRZ_star_34 : (3 / 4) * R₀ ≤ mathcalR X Z_star := by
      have := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X Z_star Z₀)).2
      change R₀ - _ ≤ ‖Z_star - Z₀‖ at this; linarith
    have hZ_star_not : Z_star ∉ cornerSet X := (mathcalR_pos_iff hm Z_star).1 (by linarith)
    have hZ_star_mem : Z_star ∈ sphere (0 : ℂ) 1 \ cornerSet X := ⟨hZ_star_sph, hZ_star_not⟩
    have hZ_star_disk : Z_star ∈ closedDiskAt (closedBall (0 : ℂ) 1) (R₀ / 4) Z₀ \ cornerSet X :=
      ⟨⟨sphere_subset_closedBall hZ_star_sph, by linarith⟩, hZ_star_not⟩
    have hZ_disk : Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (R₀ / 4) Z₀ \ cornerSet X :=
      ⟨⟨ball_subset_closedBall hZ, by linarith⟩, hZ_cb.2⟩
    have hZ_disk_star :
        Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z_star / 4) Z_star \ cornerSet X :=
      ⟨⟨ball_subset_closedBall hZ, by change δ ≤ mathcalR X Z_star / 4; linarith⟩, hZ_cb.2⟩
    have hint_sub : ∀ {a : ℝ}, 0 ≤ a → a ≤ 2 →
        IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 a := fun ha ha2 ↦ hω₁_int.mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]; exact Icc_subset_Icc le_rfl ha2)
    have hω₀_3ε := hω₀_pos _ (by positivity : 0 < 3 * ε)
    have hω₁_2ε := hω₁_pos _ (by positivity : 0 < 2 * ε)
    have hK12_nn : 0 ≤ (16 * c / (3 * R₀ ^ (2 + β₀)) + 16 * c / (3 * R₀ ^ 2)) * ε := by positivity
    have h312_nn : 0 ≤ A₂ * ω₀ (3 * ε) + A₃ * ω₁ (2 * ε) := by dsimp [A₂, A₃]; positivity
    have hsum_ci := circleIntegrable_sum_rpow_neg hX hβ_nn hβ_lt
    have hG := circleInt_pair (circleInt_pair (circleInt_pair (circleInt_pair (circleInt_pair
      (circleInt_pair (mul_circleInt_le hK12_nn ⟨hsum_ci.1, hsum_ci.2.le⟩)
      (circleInt_closedDiskAt_inv_le hZ_star_sph h312_nn hδ_pos))
      (mul_circleInt_le (by positivity : 0 ≤ (2 * c / ((R₀ / 2) ^ β * ((3 / 4) * R₀) ^ β₀ *
        ω₂ ((3 / 8) * R₀))) * δ) (integral_indicator_compl_closedDiskAt_modulus_div_norm_sq_le
        hω₂_pos hω₂_mono hM₂' hZ_star_sph (r := 2 * δ) (by positivity) (by linarith))))
      (mul_circleInt_le (by positivity : 0 ≤ 2 * c / ((R₀ / 2) ^ β * ω₁ ((3 / 8) * R₀)))
        (integral_indicator_closedDiskAt_modulus_div_norm_le_exact hω₁_pos hω₁_mono hZ_star_sph
          (R := 6 * ε) (by positivity) (by linarith) (hint_sub (by positivity) (by linarith)))))
      (mul_circleInt_le (by positivity : 0 ≤ c / ((R₀ / 2) ^ β * ω₁ (R₀ / 2)))
        (integral_indicator_closedDiskAt_modulus_div_norm_le_exact hω₁_pos hω₁_mono hZ₀.1
          (R := 4 * ε) (by positivity) (by linarith) (hint_sub (by positivity) (by linarith)))))
      (mul_circleInt_le (by positivity : 0 ≤ (4 * c / ((R₀ / 2) ^ β * R₀ ^ β₀ * ω₂ (R₀ / 2))) * ε)
        (integral_indicator_compl_closedDiskAt_modulus_div_norm_sq_le hω₂_pos hω₂_mono hM₂' hZ₀.1
          (r := 4 * ε) (by positivity) (by linarith))))
      (mul_circleInt_le (by positivity : 0 ≤ (2 * c / ((R₀ / 2) ^ β * ω₁ (R₀ / 2))) * ε)
        (integral_indicator_compl_closedDiskAt_modulus_div_norm_sq_le hω₁_pos hω₁_mono hM₁' hZ₀.1
          (r := 4 * ε) (by positivity) (by linarith)))
    have hfin_bad : ({Z₀, Z_star} ∪ cornerSet X).Finite := by
      rw [cornerSet_def]; exact (Set.toFinite {Z₀, Z_star}).union (Set.finite_range X)
    rw [← circleIntegral.integral_sub hcZ hc₀]
    refine ((norm_circleIntegral_le_of_ae_bound (hcZ.sub hc₀) hG.1 ?_).trans hG.2).trans_eq ?_
    · filter_upwards [ae_circleMap_notMem_finite hfin_bad] with θ hθ
      set S := circleMap 0 1 θ
      have hS_sph : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
      have hS_not : S ∉ cornerSet X := fun h ↦ hθ (Or.inr h)
      have hS_ne_Z₀ : S ≠ Z₀ := fun h ↦ hθ (Or.inl (by simp [h]))
      have hS_ne_Z_star : S ≠ Z_star := fun h ↦ hθ (Or.inl (by simp [h]))
      have hS_ne_Z : S ≠ Z := fun h ↦ by
        have := mem_sphere_zero_iff_norm.1 hS_sph; have := mem_ball_zero_iff.1 hZ; subst h; linarith
      have hSZ_star_lb : (1 / 2) * ‖S - Z_star‖ ≤ ‖S - Z‖ := by
        linarith [(norm_sub_nearestCirclePt_le (ball_subset_closedBall hZ) hS_sph).2]
      have hδ_le_SZ := (norm_sub_nearestCirclePt_le (ball_subset_closedBall hZ) hS_sph).1
      have hSZ_star_pos : 0 < ‖S - Z_star‖ := norm_pos_iff.2 (sub_ne_zero.2 hS_ne_Z_star)
      have hSZ₀_pos : 0 < ‖S - Z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hS_ne_Z₀)
      have hS_mem : S ∈ sphere (0 : ℂ) 1 \ cornerSet X := ⟨hS_sph, hS_not⟩
      have hg12_nn : 0 ≤ (16 * c / (3 * R₀ ^ (2 + β₀)) + 16 * c / (3 * R₀ ^ 2)) * ε *
          ∑ j : Fin m, ‖S - X j‖ ^ (-β) := mul_nonneg hK12_nn
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      simp only [Pi.sub_apply]
      by_cases hE₁ : S ∈ cornerNbhd (sphere (0 : ℂ) 1) (R₀ / 2) X
      · have hle12 := lemma1_pointwise_E1 hm hc_nn hβ₀ hR₀_pos hε_R₀ rfl rfl hS_not hS_ne_Z
          hS_ne_Z₀ hE₁ (fun h ↦ h_diff Z₀ hZ₀ Z hZ_disk S hS_mem h) (h_bdry S hS_mem Z₀ hZ₀)
        have h1 : 0 ≤ (A₂ * ω₀ (3 * ε) + A₃ * ω₁ (2 * ε)) *
            if ‖S - Z_star‖ ≤ 2 * δ then 1 / (2 * π * δ) else 0 :=
          mul_nonneg h312_nn (by split_ifs <;> positivity)
        have h2 := nonneg_ite_div (2 * δ < ‖S - Z_star‖) (by positivity :
            0 ≤ (2 * c / ((R₀ / 2) ^ β * ((3 / 4) * R₀) ^ β₀ * ω₂ ((3 / 8) * R₀))) * δ)
          (hω₂_pos _ hSZ_star_pos).le (sq_nonneg ‖S - Z_star‖)
        have h3 := nonneg_ite_div (‖S - Z_star‖ ≤ 6 * ε)
          (by positivity : 0 ≤ 2 * c / ((R₀ / 2) ^ β * ω₁ ((3 / 8) * R₀)))
          (hω₁_pos _ hSZ_star_pos).le hSZ_star_pos.le
        have h4 := nonneg_ite_div (‖S - Z₀‖ ≤ 4 * ε)
          (by positivity : 0 ≤ c / ((R₀ / 2) ^ β * ω₁ (R₀ / 2))) (hω₁_pos _ hSZ₀_pos).le hSZ₀_pos.le
        have h5 := nonneg_ite_div (4 * ε < ‖S - Z₀‖)
          (by positivity : 0 ≤ (4 * c / ((R₀ / 2) ^ β * R₀ ^ β₀ * ω₂ (R₀ / 2))) * ε)
          (hω₂_pos _ hSZ₀_pos).le (sq_nonneg ‖S - Z₀‖)
        have h6 := nonneg_ite_div (4 * ε < ‖S - Z₀‖)
          (by positivity : 0 ≤ (2 * c / ((R₀ / 2) ^ β * ω₁ (R₀ / 2))) * ε)
          (hω₁_pos _ hSZ₀_pos).le (sq_nonneg ‖S - Z₀‖)
        linarith
      · have hRS_gt : R₀ / 2 < mathcalR X S := lt_mathcalR_of_mem_sdiff_cornerNbhd hm ⟨hS_sph, hE₁⟩
        have hp1 := lemma1_pointwise_part1 hc_nn hβ_nn hβ₀ hR₀_pos hε_pos hδ_pos hδ_le_ε hω₀_pos
          hω₀_mono hω₁_pos hω₁_mono hω₂_pos hω₂_mono hS_ne_Z hS_ne_Z_star rfl hδ_le_SZ hSZ_star_lb
          hRZ_lb hRZ_star_34 hRS_gt (h_dom Z hZ S hS_mem) (h_bdry S hS_mem Z_star hZ_star_mem)
          (fun h ↦ h_diff Z_star hZ_star_mem Z hZ_disk_star S hS_mem h)
        have hp2 := lemma1_pointwise_part2 hc_nn hβ_nn hβ₀ hR₀_pos hω₁_pos hω₁_mono hω₂_pos
          hω₂_mono hS_ne_Z hS_ne_Z₀ hS_ne_Z_star rfl hZ_star_Z₀ hSZ_star_lb hRZ_star_34
          hRS_gt (h_bdry S hS_mem Z_star hZ_star_mem) (h_bdry S hS_mem Z₀ hZ₀)
          (fun h ↦ h_diff Z₀ hZ₀ Z_star hZ_star_disk S hS_mem h)
        dsimp only [A₂, A₃] at hp1 ⊢
        have htri := norm_add_le ((Ω S Z - Ω S Z_star) / (S - Z))
          (Ω S Z_star / (S - Z) - Ω S Z₀ / (S - Z₀))
        rw [show (Ω S Z - Ω S Z_star) / (S - Z) + (Ω S Z_star / (S - Z) - Ω S Z₀ / (S - Z₀)) =
          Ω S Z / (S - Z) - Ω S Z₀ / (S - Z₀) by ring] at htri
        linarith
    · rw [← hδ_eq]; dsimp [K₁₂, I_sum, A₄, A₅, A₆, A₇, A₈, C_ω₁, C_ω₂]; ring
  have hω₁_lim := tendsto_nhdsWithin_zero_of_intervalIntegrable_div hω₁_pos hω₁_mono hω₁_int
  let l := 𝓝[ball (0 : ℂ) 1] Z₀
  have hε_tend : Tendsto (fun Z ↦ ‖Z - Z₀‖) l (𝓝 0) :=
    ((by simpa using ((continuous_sub_right Z₀).norm.continuousAt (x := Z₀)).tendsto :
      Tendsto (fun Z ↦ ‖Z - Z₀‖) (𝓝 Z₀) (𝓝 0))).mono_left nhdsWithin_le_nhds
  have hε_pos_ev : ∀ᶠ Z in l, 0 < ‖Z - Z₀‖ := Filter.eventually_of_mem self_mem_nhdsWithin
    fun Z (hZ : Z ∈ ball (0 : ℂ) 1) ↦ norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ by
      have := mem_ball_zero_iff.1 hZ; have := mem_sphere_zero_iff_norm.1 hZ₀.1; subst h; linarith)
  have hε_gt : Tendsto (fun Z ↦ ‖Z - Z₀‖) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hε_tend, hε_pos_ev⟩
  have hδ_tend : Tendsto (fun Z : ℂ ↦ 1 - ‖Z‖) (𝓝 Z₀) (𝓝 0) := by
    simpa [mem_sphere_zero_iff_norm.1 hZ₀.1] using (tendsto_const_nhds.sub
      continuous_norm.continuousAt.tendsto : Tendsto (fun Z : ℂ ↦ 1 - ‖Z‖) (𝓝 Z₀) (𝓝 (1 - ‖Z₀‖)))
  have hδ_gt : Tendsto (fun Z : ℂ ↦ 1 - ‖Z‖) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hδ_tend.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ hZ ↦ sub_pos.2 (mem_ball_zero_iff.1 hZ)⟩
  have h_small : ∀ᶠ Z in l, ‖Z - Z₀‖ < min (mathcalR X Z₀ / 16) (1 / 12) :=
    Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds Z₀
      (lt_min (div_pos hR₀_pos (by norm_num)) (by norm_num : (0 : ℝ) < 1 / 12))))
      fun _ h ↦ mem_ball_iff_norm.1 h
  have h_ω : ∀ {ω : ℝ → ℝ} {k : ℝ}, Tendsto ω (𝓝[>] 0) (𝓝 0) → 0 < k →
      Tendsto (fun Z ↦ ω (k * ‖Z - Z₀‖)) l (𝓝 0) := fun hω hk ↦
    hω.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using hε_tend.const_mul _,
      hε_pos_ev.mono fun _ h ↦ mul_pos hk h⟩)
  have h_int (k : ℝ) (hk₀ : 0 ≤ k) (hk12 : k ≤ 12) :
      Tendsto (fun Z ↦ ∫ η in (0 : ℝ)..(k * ‖Z - Z₀‖), ω₁ η / η) l (𝓝 0) :=
    tendsto_integral_zero_of_intervalIntegrable hω₁_int (by simpa using hε_tend.const_mul k)
      ((hε_pos_ev.and h_small).mono fun _ ⟨hpos, hZs⟩ ↦
        ⟨mul_nonneg hk₀ hpos.le, by nlinarith [hZs.trans_le (min_le_right _ _)]⟩)
  have h_sq (ω : ℝ → ℝ) (M a : ℝ) (hω_pos : ∀ η > 0, 0 < ω η)
      (hM : M ∈ upperBounds (ω '' Ioi 0)) (hω_lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (ha : 0 < a) :=
    tendsto_mul_integral_div_sq_scaled hω_pos ⟨M, hM⟩ hω_lim (a := a) ha
  have hrhs_tend := (((((((hε_tend.const_mul K₁₂).add
    ((h_ω hω₀_lim (by norm_num : (0 : ℝ) < 3)).const_mul A₂)).add
    ((h_ω hω₁_lim two_pos).const_mul A₃)).add
    (((h_sq ω₂ M₂ 2 hω₂_pos hM₂ hω₂_lim zero_lt_two).comp hδ_gt).const_mul A₄)).add
    ((h_int 6 (by positivity) (by norm_num)).const_mul A₅)).add
    ((h_int 4 (by positivity) (by norm_num)).const_mul A₆)).add
    (((h_sq ω₂ M₂ 4 hω₂_pos hM₂ hω₂_lim (by norm_num)).comp hε_gt).const_mul A₇)).add
    (((h_sq ω₁ M₁ 4 hω₁_pos hM₁ hω₁_lim (by norm_num)).comp hε_gt).const_mul A₈)
  simp only [mul_zero, add_zero] at hrhs_tend
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin h_small)
      fun Z ⟨hZ, hZs⟩ ↦ hbound Z hZ hZs) hrhs_tend)

end Lemma1

/-! ### Section 3: Lemma 2 — Quantitative Boundary Oscillation and Continuity -/

section Lemma2

private lemma lemma2_pointwise_bound {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ} {Ω : ℂ → ℂ → ℂ}
    {c β β₀ r ε : ℝ} (hc_nn : 0 ≤ c) (hβ_nn : 0 ≤ β) (hβ₀ : 0 ≤ β₀)
    {ω₁ ω₂ : ℝ → ℝ} (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₂_pos : ∀ η > 0, 0 < ω₂ η) (hω₂_mono : MonotoneOn ω₂ (Ioi 0))
    {T T₀ S : ℂ} (hr_pos : 0 < r) (hr_lt : r < mathcalR0 X / 4) (hε_pos : 0 < ε)
    (hε_eq : ε = ‖T - T₀‖) (hε_le : ε ≤ r / 8) (hRT : r < mathcalR X T) (hRT₀ : r < mathcalR X T₀)
    (hS_mem : S ∈ sphere (0 : ℂ) 1 \ cornerSet X) (hS_ne_T : S ≠ T) (hS_ne_T₀ : S ≠ T₀)
    (h_bdry_T : ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - T‖ / ω₁ (mathcalR X T / 2)) 1)
    (h_bdry_T₀ :
      ‖Ω S T₀‖ ≤ (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - T₀‖ / ω₁ (mathcalR X T₀ / 2)) 1)
    (h_diff_pt : 2 * ‖T - T₀‖ ≤ ‖S - T₀‖ →
      ‖Ω S T - Ω S T₀‖ ≤ (c / ((mathcalR X S) ^ β * (mathcalR X T₀) ^ β₀)) *
        min (ω₂ ‖S - T₀‖ / ω₂ (mathcalR X T₀ / 2)) 1 * (‖T - T₀‖ / ‖S - T₀‖)) :
    ‖Ω S T / (S - T) - Ω S T₀ / (S - T₀)‖ ≤
      (8 * c / r ^ (2 + β₀) + 8 * c / r ^ 2) * ε *
        (∑ j : Fin m, if ‖S - X j‖ ≤ r / 2 then ‖S - X j‖ ^ (-β) else 0) +
      (c * 2 ^ β / (r ^ β * ω₁ (r / 2))) *
        ((if ‖S - T‖ ≤ 3 * ε then ω₁ ‖S - T‖ / ‖S - T‖ else 0) +
          (if ‖S - T₀‖ ≤ 3 * ε then ω₁ ‖S - T₀‖ / ‖S - T₀‖ else 0)) +
      (2 * c * 2 ^ β / (r ^ β * r ^ β₀ * ω₂ (r / 2))) * ε *
        (if 2 * ε < ‖S - T₀‖ then ω₂ ‖S - T₀‖ / ‖S - T₀‖ ^ 2 else 0) +
      (2 * c * 2 ^ β / (r ^ β * ω₁ (r / 2))) * ε *
        (if 2 * ε < ‖S - T₀‖ then ω₁ ‖S - T₀‖ / ‖S - T₀‖ ^ 2 else 0) := by
  have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).2 hS_mem.2
  have hSZ_T_pos : 0 < ‖S - T‖ := norm_pos_iff.2 (sub_ne_zero.2 hS_ne_T)
  have hSZ_T₀_pos : 0 < ‖S - T₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hS_ne_T₀)
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hω₁_r2 := hω₁_pos _ hr2_pos; have hω₂_r2 := hω₂_pos _ hr2_pos
  have hsum_nn : 0 ≤ ∑ j : Fin m, if ‖S - X j‖ ≤ r / 2 then ‖S - X j‖ ^ (-β) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact Real.rpow_nonneg (norm_nonneg _) _; exact le_rfl]
  have hT2_nn : 0 ≤ (c * 2 ^ β / (r ^ β * ω₁ (r / 2))) *
      ((if ‖S - T‖ ≤ 3 * ε then ω₁ ‖S - T‖ / ‖S - T‖ else 0) +
        (if ‖S - T₀‖ ≤ 3 * ε then ω₁ ‖S - T₀‖ / ‖S - T₀‖ else 0)) :=
    mul_nonneg (by positivity) (add_nonneg
      (by split_ifs <;> [exact div_nonneg (hω₁_pos _ hSZ_T_pos).le hSZ_T_pos.le; exact le_rfl])
      (by split_ifs <;> [exact div_nonneg (hω₁_pos _ hSZ_T₀_pos).le hSZ_T₀_pos.le; exact le_rfl]))
  have hT3_nn := nonneg_ite_div (2 * ε < ‖S - T₀‖)
    (by positivity : 0 ≤ (2 * c * 2 ^ β / (r ^ β * r ^ β₀ * ω₂ (r / 2))) * ε)
    (hω₂_pos _ hSZ_T₀_pos).le (sq_nonneg ‖S - T₀‖)
  have hT4_nn := nonneg_ite_div (2 * ε < ‖S - T₀‖)
    (by positivity : 0 ≤ (2 * c * 2 ^ β / (r ^ β * ω₁ (r / 2))) * ε)
    (hω₁_pos _ hSZ_T₀_pos).le (sq_nonneg ‖S - T₀‖)
  by_cases hE₁ : S ∈ cornerNbhd (sphere (0 : ℂ) 1) (r / 2) X
  · obtain ⟨j, hj⟩ := mem_cornerNbhd_iff.1 hE₁
    have hj_le : ‖S - X j‖ ≤ r / 2 := (mem_closedDiskAt_iff.1 hj).2
    have hST₀_lb : r / 2 ≤ ‖S - T₀‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub T₀ S (X j)
      rw [norm_sub_rev T₀ S] at htri; linarith [mathcalR_le_norm_sub X T₀ j]
    have hST_lb : r / 4 ≤ ‖S - T‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub S T T₀; linarith
    have hbd := diff_div_sub_of_denom hc_nn hβ₀ hr_pos hRT₀.le hRS_pos
      (by positivity : 0 < r ^ 2 / 8) (by
        linarith [mul_le_mul hST_lb hST₀_lb hr2_pos.le (norm_nonneg _)])
      hS_ne_T hS_ne_T₀ (h_diff_pt (by linarith)) h_bdry_T₀
    have hrpow : (mathcalR X S) ^ (-β) ≤
        ∑ k : Fin m, if ‖S - X k‖ ≤ r / 2 then ‖S - X k‖ ^ (-β) else 0 := by
      rw [(mathcalR_eq_norm_sub_of_lt (hj_le.trans_lt (by linarith))).1]
      exact (le_of_eq (ite_eq_left hj_le).symm).trans (Finset.single_le_sum
        (f := fun k ↦ if ‖S - X k‖ ≤ r / 2 then ‖S - X k‖ ^ (-β) else 0)
        (fun _ _ ↦ by split_ifs <;> [exact Real.rpow_nonneg (norm_nonneg _) _; exact le_rfl])
        (Finset.mem_univ j))
    have h1 : ‖Ω S T / (S - T) - Ω S T₀ / (S - T₀)‖ ≤
        (8 * c / r ^ (2 + β₀) + 8 * c / r ^ 2) * ε *
          (∑ k : Fin m, if ‖S - X k‖ ≤ r / 2 then ‖S - X k‖ ^ (-β) else 0) :=
      (hbd.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))).trans_eq (by
        rw [← hε_eq, Real.rpow_add hr_pos, Real.rpow_two]; ring)
    linarith
  · have hRS_gt : r / 2 < mathcalR X S := lt_mathcalR_of_mem_sdiff_cornerNbhd hm ⟨hS_mem.1, hE₁⟩
    have hr2_rpow : (r / 2) ^ β = r ^ β / 2 ^ β := Real.div_rpow hr_pos.le two_pos.le β
    have h1_nn : 0 ≤ (8 * c / r ^ (2 + β₀) + 8 * c / r ^ 2) * ε *
        (∑ j : Fin m, if ‖S - X j‖ ≤ r / 2 then ‖S - X j‖ ^ (-β) else 0) :=
      mul_nonneg (by positivity) hsum_nn
    by_cases hE₂ : ‖S - T₀‖ ≤ 2 * ε
    · have hbdry_term : ∀ {Z : ℂ}, r < mathcalR X Z → 0 < ‖S - Z‖ →
          ‖Ω S Z‖ ≤ (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - Z‖ / ω₁ (mathcalR X Z / 2)) 1 →
          ‖Ω S Z / (S - Z)‖ ≤ (c * 2 ^ β / (r ^ β * ω₁ (r / 2))) * (ω₁ ‖S - Z‖ / ‖S - Z‖) := by
        intro Z hRZ hSZ hbdZ
        rw [norm_div]
        refine (bdry_modulus_bound hc_nn hβ_nn hr2_pos hRS_gt.le (hω₁_pos _ hSZ).le
          (hω₁_pos _ (half_pos (hr_pos.trans hRZ))) hSZ hbdZ
          (div_le_div_of_nonneg_left (hω₁_pos _ hSZ).le hω₁_r2
            (hω₁_mono hr2_pos (half_pos (hr_pos.trans hRZ)) (by linarith)))).trans_eq ?_
        rw [hr2_rpow]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      have hST_3ε : ‖S - T‖ ≤ 3 * ε := by
        have := norm_sub_le_norm_sub_add_norm_sub S T₀ T
        rw [norm_sub_rev T₀ T, ← hε_eq] at this; linarith
      simp only [ite_eq_left hST_3ε, ite_eq_left (hE₂.trans (by linarith : 2 * ε ≤ 3 * ε)),
        ite_eq_right (not_lt.2 hE₂), mul_zero, add_zero]
      linarith [norm_sub_le (Ω S T / (S - T)) (Ω S T₀ / (S - T₀)),
        hbdry_term hRT hSZ_T_pos h_bdry_T, hbdry_term hRT₀ hSZ_T₀_pos h_bdry_T₀]
    · have hgt : 2 * ε < ‖S - T₀‖ := lt_of_not_ge hE₂
      have hST_lb : (1 / 2) * ‖S - T₀‖ ≤ ‖S - T‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub S T T₀; rw [← hε_eq] at this; linarith
      have hbd : ‖Ω S T / (S - T) - Ω S T₀ / (S - T₀)‖ ≤
          (2 * c * 2 ^ β / (r ^ β * r ^ β₀ * ω₂ (r / 2))) * ε * (ω₂ ‖S - T₀‖ / ‖S - T₀‖ ^ 2) +
          (2 * c * 2 ^ β / (r ^ β * ω₁ (r / 2))) * ε * (ω₁ ‖S - T₀‖ / ‖S - T₀‖ ^ 2) :=
        (diff_div_sub_outside_disk (a₁ := 1) (a₂ := 1) hc_nn hβ_nn hβ₀ hr2_pos hRS_gt.le
          hr_pos hRT₀.le hω₁_pos hω₁_mono hω₂_pos hω₂_mono (by rw [← hε_eq, one_mul])
          (by rw [← hε_eq, one_mul]) hSZ_T₀_pos hST_lb hS_ne_T hS_ne_T₀
          (h_diff_pt (by linarith)) h_bdry_T₀).trans_eq (by
            rw [hr2_rpow]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring)
      simp only [ite_eq_left hgt]; linarith [hbd]

/-- **Lemma 2 (quantitative estimate)** (`\label{BoDiffBikhIntCorPs}`, `\eqref{DiffBoudIntCo}`):
uniform quantitative modulus of continuity on `sphere 0 1 \ cornerNbhd (sphere 0 1) r X` for
`∮ S in C(0, 1), Ω S T / (S - T)`. -/
theorem exists_bound_diff_circleIntegral_sdiff_cornerNbhd {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {Ω : ℂ → ℂ → ℂ}
    (hΩ_meas : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) T) volume)
    {c β β₀ : ℝ} (hβ_nn : 0 ≤ β) (hβ_lt : β < 1) (hβ₀ : 0 ≤ β₀)
    {ω₁ ω₂ : ℝ → ℝ}
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₂_pos : ∀ η > 0, 0 < ω₂ η) (hω₂_mono : MonotoneOn ω₂ (Ioi 0))
    (hω₂_bdd : BddAbove (ω₂ '' Ioi 0))
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - T‖ / ω₁ (mathcalR X T / 2)) 1)
    (h_diff : ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X T₀ / 4) T₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖T - T₀‖ ≤ ‖S - T₀‖ →
      ‖Ω S T - Ω S T₀‖ ≤ (c / ((mathcalR X S) ^ β * (mathcalR X T₀) ^ β₀)) *
        min (ω₂ ‖S - T₀‖ / ω₂ (mathcalR X T₀ / 2)) 1 * (‖T - T₀‖ / ‖S - T₀‖)) :
    ∃ C ≥ 0, ∀ r : ℝ, 0 < r → r < mathcalR0 X / 4 →
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
      ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
      ‖T - T₀‖ ≤ r / 8 →
      ‖(∮ S in C(0, 1), Ω S T / (S - T)) - (∮ S in C(0, 1), Ω S T₀ / (S - T₀))‖ ≤
        (C / r ^ β) *
          (‖T - T₀‖ / r ^ (1 + β₀) +
            (‖T - T₀‖ / (r ^ β₀ * ω₂ (r / 2))) * (∫ η in ‖T - T₀‖..2, ω₂ η / η ^ 2) +
            (1 / ω₁ (r / 2)) *
              ((∫ η in (0 : ℝ)..‖T - T₀‖, ω₁ η / η) +
                ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, ω₁ η / η ^ 2))) := by
  have hc_nn : 0 ≤ c := nonneg_of_bdry_bound hm hω₁_pos h_bdry
  obtain ⟨M₁, hM₁⟩ := hω₁_bdd; obtain ⟨M₂, hM₂⟩ := hω₂_bdd
  have hM₁' : ∀ η > 0, ω₁ η ≤ M₁ := fun η hη ↦ hM₁ ⟨η, hη, rfl⟩
  have hM₂' : ∀ η > 0, ω₂ η ≤ M₂ := fun η hη ↦ hM₂ ⟨η, hη, rfl⟩
  have hω₁_1 := hω₁_pos 1 zero_lt_one; have hω₂_1 := hω₂_pos 1 zero_lt_one
  have hM₁_nn : 0 ≤ M₁ := hω₁_1.le.trans (hM₁' 1 zero_lt_one)
  have hM₂_nn : 0 ≤ M₂ := hω₂_1.le.trans (hM₂' 1 zero_lt_one)
  let C_ω₁ : ℝ := π ^ 2 / 2 + (π - 2) * π ^ 2 * M₁ / (4 * ω₁ 1)
  let C_ω₂ : ℝ := π ^ 2 / 2 + (π - 2) * π ^ 2 * M₂ / (4 * ω₂ 1)
  have hC₁_nn : 0 ≤ C_ω₁ := by have := Real.two_le_pi; positivity
  have hC₂_nn : 0 ≤ C_ω₂ := by have := Real.two_le_pi; positivity
  let K_E1 : ℝ := 16 * c * m * π / (1 - β)
  let K_E2 : ℝ := 24 * c * 2 ^ β + 2 * c * 2 ^ β * C_ω₁
  let K_w2 : ℝ := 2 * c * 2 ^ β * C_ω₂
  let C : ℝ := max K_E1 (max K_w2 K_E2)
  have hK_E1_nn : 0 ≤ K_E1 := div_nonneg (by positivity) (sub_pos.2 hβ_lt).le
  refine ⟨C, hK_E1_nn.trans (le_max_left _ _), fun r hr_pos hr_lt T hT T₀ hT₀ hε_le ↦ ?_⟩
  have hR0_pos := mathcalR0_pos hX_inj
  by_cases hTT₀ : T = T₀
  · subst hTT₀; simp [intervalIntegral.integral_same]
  have hε_pos : 0 < ‖T - T₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hTT₀)
  let ε : ℝ := ‖T - T₀‖
  have hr_le_half : r < 1 / 2 := hr_lt.trans_le (by linarith [mathcalR0_le_two hX])
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hω₁_r2 := hω₁_pos _ hr2_pos; have hω₂_r2 := hω₂_pos _ hr2_pos
  have hRT := lt_mathcalR_of_mem_sdiff_cornerNbhd hm hT
  have hRT₀ := lt_mathcalR_of_mem_sdiff_cornerNbhd hm hT₀
  have hT_mem : T ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
    ⟨hT.1, (mathcalR_pos_iff hm T).1 (hr_pos.trans hRT)⟩
  have hT₀_mem : T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
    ⟨hT₀.1, (mathcalR_pos_iff hm T₀).1 (hr_pos.trans hRT₀)⟩
  have hT_disk : T ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X T₀ / 4) T₀ \ cornerSet X :=
    ⟨⟨hT.1, by linarith⟩, hT_mem.2⟩
  have hcT := (circleIntegrable_div_sub_of_mem_sphere hm hX hT_mem (hΩ_meas T hT_mem)
    hβ_nn hβ_lt hω₁_pos hω₁_mono hω₁_int (fun S hS ↦ h_bdry S hS T hT_mem)).1
  have hcT₀ := (circleIntegrable_div_sub_of_mem_sphere hm hX hT₀_mem (hΩ_meas T₀ hT₀_mem)
    hβ_nn hβ_lt hω₁_pos hω₁_mono hω₁_int (fun S hS ↦ h_bdry S hS T₀ hT₀_mem)).1
  have h3ε_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 (3 * ε) :=
    hω₁_int.mono_set (by rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 3 * ε),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]; exact Icc_subset_Icc le_rfl (by linarith))
  have hb1 := mul_circleInt_le (by positivity : 0 ≤ (8 * c / r ^ (2 + β₀) + 8 * c / r ^ 2) * ε)
    (circleIntegrable_sum_ind_rpow_neg_le hX hβ_nn hβ_lt hr_pos)
  have hb2 := mul_circleInt_le (by positivity : 0 ≤ c * 2 ^ β / (r ^ β * ω₁ (r / 2)))
    (circleInt_pair (integral_indicator_closedDiskAt_modulus_div_norm_le_exact hω₁_pos hω₁_mono
      hT.1 (R := 3 * ε) (by positivity) (by linarith) h3ε_int)
      (integral_indicator_closedDiskAt_modulus_div_norm_le_exact hω₁_pos hω₁_mono hT₀.1
        (R := 3 * ε) (by positivity) (by linarith) h3ε_int))
  have hb3 := mul_circleInt_le
    (by positivity : 0 ≤ (2 * c * 2 ^ β / (r ^ β * r ^ β₀ * ω₂ (r / 2))) * ε)
    (integral_indicator_compl_closedDiskAt_modulus_div_norm_sq_le hω₂_pos hω₂_mono hM₂' hT₀.1
      (r := 2 * ε) (by positivity) (by linarith))
  have hb4 := mul_circleInt_le (by positivity : 0 ≤ (2 * c * 2 ^ β / (r ^ β * ω₁ (r / 2))) * ε)
    (integral_indicator_compl_closedDiskAt_modulus_div_norm_sq_le hω₁_pos hω₁_mono hM₁' hT₀.1
      (r := 2 * ε) (by positivity) (by linarith))
  have hG := circleInt_pair (circleInt_pair (circleInt_pair hb1 hb2) hb3) hb4
  have hfin_bad : ({T, T₀} ∪ cornerSet X).Finite := by
    rw [cornerSet_def]; exact (Set.toFinite {T, T₀}).union (Set.finite_range X)
  have hint_diff := (norm_circleIntegral_le_of_ae_bound (hcT.sub hcT₀) hG.1 (by
    filter_upwards [ae_circleMap_notMem_finite hfin_bad] with θ hθ
    simp only [Pi.sub_apply]
    let S := circleMap 0 1 θ
    have hS_mem : S ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
      ⟨circleMap_mem_sphere 0 zero_le_one θ, fun h ↦ hθ (Or.inr h)⟩
    exact lemma2_pointwise_bound hm hc_nn hβ_nn hβ₀ hω₁_pos hω₁_mono hω₂_pos hω₂_mono
      hr_pos hr_lt hε_pos rfl hε_le hRT hRT₀ hS_mem (fun h ↦ hθ (Or.inl (by simp [h])))
      (fun h ↦ hθ (Or.inl (by simp [h]))) (h_bdry S hS_mem T hT_mem)
      (h_bdry S hS_mem T₀ hT₀_mem) (fun h ↦ h_diff T₀ hT₀_mem T hT_disk S hS_mem h))).trans hG.2
  simp only [Pi.sub_apply] at hint_diff
  rw [circleIntegral.integral_sub hcT hcT₀] at hint_diff
  have hr_sq : r ^ (2 + β₀) ≤ r ^ 2 := by
    rw [Real.rpow_add hr_pos, Real.rpow_two]
    exact mul_le_of_le_one_right (sq_nonneg r) (Real.rpow_le_one hr_pos.le (by linarith) hβ₀)
  have hK_le : (8 * c / r ^ (2 + β₀) + 8 * c / r ^ 2) * ε ≤ (16 * c / r ^ (2 + β₀)) * ε := by
    rw [add_mul]; exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (by positivity : 0 ≤ 8 * c) (Real.rpow_pos_of_pos hr_pos (2 + β₀)) hr_sq) hε_pos.le)).trans_eq
      (by ring)
  have hpow : r ^ (1 - β) / r ^ (2 + β₀) = 1 / (r ^ β * r ^ (1 + β₀)) := by
    rw [Real.rpow_sub hr_pos, Real.rpow_one, Real.rpow_add hr_pos, Real.rpow_add hr_pos,
      Real.rpow_two, Real.rpow_one]
    field_simp [hr_pos.ne', (Real.rpow_pos_of_pos hr_pos β).ne',
      (Real.rpow_pos_of_pos hr_pos β₀).ne']
  have hE1_bd : (8 * c / r ^ (2 + β₀) + 8 * c / r ^ 2) * ε * ((m * π / (1 - β)) * r ^ (1 - β)) ≤
      (K_E1 / r ^ β) * (ε / r ^ (1 + β₀)) :=
    (mul_le_mul_of_nonneg_right hK_le (mul_nonneg (div_nonneg (by positivity) (sub_pos.2 hβ_lt).le)
      (Real.rpow_nonneg hr_pos.le _))).trans_eq (by
        calc _ = K_E1 * ε * (r ^ (1 - β) / r ^ (2 + β₀)) := by dsimp [K_E1]; ring
          _ = _ := by rw [hpow]; ring)
  have hsplit := integral_modulus_div_split hω₁_pos hω₁_mono hM₁' hω₁_int hε_pos (by linarith)
  have hmono1 := integral_modulus_div_sq_mono_left hω₁_pos hω₁_mono hM₁' hε_pos
    (by linarith : ε ≤ 2 * ε) (by linarith : 2 * ε ≤ 2)
  have hmono2 := integral_modulus_div_sq_mono_left hω₂_pos hω₂_mono hM₂' hε_pos
    (by linarith : ε ≤ 2 * ε) (by linarith : 2 * ε ≤ 2)
  have hnn0 : 0 ≤ ∫ η in (0 : ℝ)..ε, ω₁ η / η := intervalIntegral.integral_nonneg hε_pos.le
    fun η hη ↦ if h0 : η = 0 then by simp [h0]
      else div_nonneg (hω₁_pos η (lt_of_le_of_ne hη.1 (Ne.symm h0))).le hη.1
  have hprod : ε * ∫ η in (2 * ε)..2, ω₁ η / η ^ 2 ≤
      (∫ η in (0 : ℝ)..ε, ω₁ η / η) + ε * ∫ η in ε..2, ω₁ η / η ^ 2 :=
    (mul_le_mul_of_nonneg_left (hmono1.trans (le_add_of_nonneg_of_le (div_nonneg hnn0 hε_pos.le)
      le_rfl)) hε_pos.le).trans_eq (by rw [mul_add, mul_div_cancel₀ _ hε_pos.ne'])
  have hE2_bd : (c * 2 ^ β / (r ^ β * ω₁ (r / 2))) *
      ((4 * ∫ η in (0 : ℝ)..(3 * ε), ω₁ η / η) + 4 * ∫ η in (0 : ℝ)..(3 * ε), ω₁ η / η) ≤
      (24 * c * 2 ^ β / r ^ β) * ((1 / ω₁ (r / 2)) *
        ((∫ η in (0 : ℝ)..ε, ω₁ η / η) + ε * ∫ η in ε..2, ω₁ η / η ^ 2)) :=
    (mul_le_mul_of_nonneg_left (by linarith : (4 * ∫ η in (0 : ℝ)..(3 * ε), ω₁ η / η) +
      4 * ∫ η in (0 : ℝ)..(3 * ε), ω₁ η / η ≤ 24 * ((∫ η in (0 : ℝ)..ε, ω₁ η / η) +
      ε * ∫ η in ε..2, ω₁ η / η ^ 2)) (by positivity)).trans_eq (by ring)
  have hE3_bd : (2 * c * 2 ^ β / (r ^ β * r ^ β₀ * ω₂ (r / 2))) * ε *
      (C_ω₂ * ∫ η in (2 * ε)..2, ω₂ η / η ^ 2) ≤
      (K_w2 / r ^ β) * ((ε / (r ^ β₀ * ω₂ (r / 2))) * ∫ η in ε..2, ω₂ η / η ^ 2) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono2 hC₂_nn)
      (by positivity)).trans_eq (by dsimp [K_w2, C_ω₂]; ring)
  have hE4_bd : (2 * c * 2 ^ β / (r ^ β * ω₁ (r / 2))) * ε *
      (C_ω₁ * ∫ η in (2 * ε)..2, ω₁ η / η ^ 2) ≤
      (2 * c * 2 ^ β * C_ω₁ / r ^ β) * ((1 / ω₁ (r / 2)) *
        ((∫ η in (0 : ℝ)..ε, ω₁ η / η) + ε * ∫ η in ε..2, ω₁ η / η ^ 2)) :=
    calc _ = (2 * c * 2 ^ β * C_ω₁ / (r ^ β * ω₁ (r / 2))) *
            (ε * ∫ η in (2 * ε)..2, ω₁ η / η ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)
  have ht2_nn : 0 ≤ (ε / (r ^ β₀ * ω₂ (r / 2))) * ∫ η in ε..2, ω₂ η / η ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun η hη ↦
      div_nonneg (hω₂_pos η (hε_pos.trans_le hη.1)).le (sq_nonneg η))
  have ht3_nn : 0 ≤ (1 / ω₁ (r / 2)) *
      ((∫ η in (0 : ℝ)..ε, ω₁ η / η) + ε * ∫ η in ε..2, ω₁ η / η ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg hnn0 (mul_nonneg hε_pos.le
      (intervalIntegral.integral_nonneg (by linarith) fun η hη ↦
        div_nonneg (hω₁_pos η (hε_pos.trans_le hη.1)).le (sq_nonneg η))))
  have hb_sub : ∀ {K : ℝ} {t : ℝ}, K ≤ C → 0 ≤ t → (K / r ^ β) * t ≤ (C / r ^ β) * t :=
    fun hK ht ↦ mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK
      (Real.rpow_nonneg hr_pos.le β)) ht
  have hb1' := hb_sub (le_max_left K_E1 _) (by positivity : 0 ≤ ε / r ^ (1 + β₀))
  have hb2' := hb_sub ((le_max_left K_w2 K_E2).trans (le_max_right K_E1 _)) ht2_nn
  have hb3' := hb_sub ((le_max_right K_w2 K_E2).trans (le_max_right K_E1 _)) ht3_nn
  calc ‖(∮ S in C(0, 1), Ω S T / (S - T)) - (∮ S in C(0, 1), Ω S T₀ / (S - T₀))‖
      ≤ (K_E1 / r ^ β) * (ε / r ^ (1 + β₀)) +
          (K_w2 / r ^ β) * ((ε / (r ^ β₀ * ω₂ (r / 2))) * ∫ η in ε..2, ω₂ η / η ^ 2) +
          (K_E2 / r ^ β) * ((1 / ω₁ (r / 2)) *
            ((∫ η in (0 : ℝ)..ε, ω₁ η / η) + ε * ∫ η in ε..2, ω₁ η / η ^ 2)) := by
        rw [show (π ^ 2 / 2 + (π - 2) * π ^ 2 * M₂ / (4 * ω₂ 1)) = C_ω₂ from rfl,
          show (π ^ 2 / 2 + (π - 2) * π ^ 2 * M₁ / (4 * ω₁ 1)) = C_ω₁ from rfl] at hint_diff
        dsimp [K_E2]; rw [add_div, add_mul]; linarith [hint_diff, hE1_bd, hE2_bd, hE3_bd, hE4_bd]
    _ ≤ _ := (add_le_add (add_le_add hb1' hb2') hb3').trans_eq (by ring)

/-- **Lemma 2 (continuity)**: the boundary principal-value integral
`T ↦ ∮ S in C(0, 1), Ω S T / (S - T)` is continuous on `sphere 0 1 \ cornerSet X`. -/
theorem continuousOn_circleIntegral_sdiff_cornerSet {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {Ω : ℂ → ℂ → ℂ}
    (hΩ_meas : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) T) volume)
    {c β β₀ : ℝ} (hβ_nn : 0 ≤ β) (hβ_lt : β < 1) (hβ₀ : 0 ≤ β₀)
    {ω₁ ω₂ : ℝ → ℝ}
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₂_pos : ∀ η > 0, 0 < ω₂ η) (hω₂_mono : MonotoneOn ω₂ (Ioi 0))
    (hω₂_bdd : BddAbove (ω₂ '' Ioi 0))
    (hω₂_lim : Tendsto ω₂ (𝓝[>] 0) (𝓝 0))
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β) * min (ω₁ ‖S - T‖ / ω₁ (mathcalR X T / 2)) 1)
    (h_diff : ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X T₀ / 4) T₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖T - T₀‖ ≤ ‖S - T₀‖ →
      ‖Ω S T - Ω S T₀‖ ≤ (c / ((mathcalR X S) ^ β * (mathcalR X T₀) ^ β₀)) *
        min (ω₂ ‖S - T₀‖ / ω₂ (mathcalR X T₀ / 2)) 1 * (‖T - T₀‖ / ‖S - T₀‖)) :
    ContinuousOn (fun T ↦ ∮ S in C(0, 1), Ω S T / (S - T))
      (sphere (0 : ℂ) 1 \ cornerSet X) := by
  obtain ⟨C, _, hbound⟩ := exists_bound_diff_circleIntegral_sdiff_cornerNbhd hm hX hX_inj
    hΩ_meas hβ_nn hβ_lt hβ₀ hω₁_pos hω₁_mono hω₁_bdd hω₁_int hω₂_pos hω₂_mono hω₂_bdd
    h_bdry h_diff
  have hω₁_lim : Tendsto ω₁ (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_zero_of_intervalIntegrable_div hω₁_pos hω₁_mono hω₁_int
  intro T₀ hT₀
  let r : ℝ := min (mathcalR0 X / 8) (mathcalR X T₀ / 2)
  have hR0_pos := mathcalR0_pos hX_inj
  have hRT₀_pos : 0 < mathcalR X T₀ := (mathcalR_pos_iff hm T₀).2 hT₀.2
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt : r < mathcalR0 X / 4 := (min_le_left _ _).trans_lt (by linarith)
  have hT₀_out : T₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X := ⟨hT₀.1, fun hmem ↦ by
    obtain ⟨j, hj⟩ := mem_cornerNbhd_iff.1 hmem
    have : r < mathcalR X T₀ := (min_le_right _ _).trans_lt (by linarith)
    linarith [mathcalR_le_norm_sub X T₀ j, (mem_closedDiskAt_iff.1 hj).2]⟩
  let φ : ℝ → ℝ := fun ε ↦ (C / r ^ β) * (ε / r ^ (1 + β₀) +
    (ε / (r ^ β₀ * ω₂ (r / 2))) * (∫ η in ε..2, ω₂ η / η ^ 2) + (1 / ω₁ (r / 2)) *
      ((∫ η in (0 : ℝ)..ε, ω₁ η / η) + ε * (∫ η in ε..2, ω₁ η / η ^ 2)))
  have ht1 : Tendsto (fun ε : ℝ ↦ ε / r ^ (1 + β₀)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto.div_const _
  have ht2 : Tendsto (fun ε : ℝ ↦ (ε / (r ^ β₀ * ω₂ (r / 2))) *
      ∫ η in ε..2, ω₂ η / η ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_assoc, div_eq_mul_inv, mul_comm, mul_left_comm] using
      (tendsto_mul_integral_div_sq_scaled hω₂_pos hω₂_bdd hω₂_lim
        (a := 1) one_pos).const_mul (1 / (r ^ β₀ * ω₂ (r / 2)))
  have ht3 := tendsto_integral_zero_of_intervalIntegrable hω₁_int continuousWithinAt_id.tendsto
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_two) fun _ h ↦ Ioo_subset_Icc_self h)
  have ht4 : Tendsto (fun ε : ℝ ↦ ε * ∫ η in ε..2, ω₁ η / η ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_mul_integral_div_sq_scaled hω₁_pos hω₁_bdd hω₁_lim (a := 1) one_pos
  have hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    simpa [φ] using (((ht1.add ht2).add ((ht3.add ht4).const_mul (1 / ω₁ (r / 2))))).const_mul
      (C / r ^ β)
  rw [Metric.continuousWithinAt_iff]
  intro η hη_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (Metric.tendsto_nhdsWithin_nhds.1 hφ_tend) η hη_pos
  refine ⟨min (r / 8) δ₁, lt_min (by positivity) hδ₁_pos, fun {T} hT_mem hdist ↦ ?_⟩
  by_cases hTT₀ : T = T₀
  · subst hTT₀; simpa using hη_pos
  have hε_pos : 0 < ‖T - T₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hTT₀)
  have hdist_r8 : ‖T - T₀‖ ≤ r / 8 := by
    simpa [dist_eq_norm] using (hdist.trans_le (min_le_left _ _)).le
  have hT_out : T ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X := ⟨hT_mem.1, fun hmem ↦ by
    obtain ⟨j, hj⟩ := mem_cornerNbhd_iff.1 hmem
    have h1 := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X T₀ T)).1; rw [norm_sub_rev T₀ T] at h1
    have h2 : r ≤ mathcalR X T₀ / 2 := min_le_right _ _
    linarith [mathcalR_le_norm_sub X T j, (mem_closedDiskAt_iff.1 hj).2]⟩
  have hbd := hbound r hr_pos hr_lt T hT_out T₀ hT₀_out hdist_r8
  have hε_δ₁ : ‖T - T₀‖ < δ₁ := by simpa [dist_eq_norm] using hdist.trans_le (min_le_right _ _)
  have h1 := hδ₁ hε_pos (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_δ₁)
  rw [Real.dist_eq, sub_zero] at h1; rw [dist_eq_norm]; exact hbd.trans_lt (abs_lt.1 h1).2

end Lemma2

end Papers.arxiv_2504_17351
