module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatistic
public import Papers.arxiv_2504_03427.BiasBound

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# U-Statistic Kernel Structure and Heat-Kernel Smoothness Estimates

This module formalizes the difference determinant `detDiff`, the symmetrized U-statistic kernel
`hodgeUStatKernel`, coordinate splicing `spliceFin`, and the pointwise and integral heat-kernel
smoothness estimates from Section `\label{section:variance}` of `arXiv:2504.03427v2`.

## Main declarations

* `detDiff`, `detDiff_comp_perm`, `detDiff_sq_comp_perm`, `detDiff_sq_le`.
* `hodgeUStatKernel`, `anchoredTerm`, `hodgeUStatKernel_eq_avg_anchoredTerm`,
  `anchoredTerm_comp_swap`, `isSymmetricKernel_hodgeUStatKernel`, `spliceFin`.
* `hodgeUStatKernel_nonneg`, `continuous_hodgeUStatKernel`, `measurable_hodgeUStatKernel`,
  `exists_bound_hodgeUStatKernel`, `integral_hodgeUStatKernel_eq`.
* `sub_sq_le_of_isHeatTaylorBounded`, `kernel_diff_sq_le`, `integral_kernel_diff_sq_le`.

## Source correspondence

Corresponds to `arXiv:2504.03427v2`, Section `\label{section:variance}`:
* `\eqref{eq:U:statistics}`, `\label{Prop:conc:U:statistic}` setup: `detDiff`, `hodgeUStatKernel`,
  `isSymmetricKernel_hodgeUStatKernel`, `integral_hodgeUStatKernel_eq`.
* `\eqref{eq:proof:bounds:apply:U:concentation:1}`: `detDiff_sq_le`.
* `\label{lemma:bound:kernel:smoothness}`: `kernel_diff_sq_le`, `integral_kernel_diff_sq_le`.
-/

public section

noncomputable section

open Bundle Matrix MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace Papers.arxiv_2504_03427

/-! ### Private arithmetic, permutation, and measure helpers -/

private lemma perm_sign_sq_real {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : (Equiv.Perm.sign σ : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma prod_erase_perm {α : Type*} [CommMonoid α] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Fin n) (g : Fin n → α) :
    ∏ b ∈ Finset.univ.erase a, g (σ b) = ∏ b ∈ Finset.univ.erase (σ a), g b :=
  Finset.prod_bij (fun b _ ↦ σ b)
    (fun _ hb ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (σ.injective h),
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun b' hb' ↦ ⟨σ.symm b', Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb').1
      (by have := congrArg σ h; simpa using this), Finset.mem_univ _⟩, by simp⟩)
    (fun _ _ ↦ rfl)

private lemma prod_erase_zero_eq_univ {α : Type*} [CommMonoid α] {ℓ : ℕ} (g : Fin (ℓ + 1) → α) :
    ∏ b ∈ Finset.univ.erase (0 : Fin (ℓ + 1)), g b = ∏ b : Fin ℓ, g b.succ := by
  refine Finset.prod_bij (fun b hb ↦ Fin.pred b (Finset.mem_erase.mp hb).1)
    (fun _ _ ↦ Finset.mem_univ _) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)
    (fun b _ ↦ ⟨b.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b, Finset.mem_univ _⟩, by simp⟩)
    (fun b hb ↦ by
      obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hb).1; simp)
  obtain ⟨b1, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hb₁).1
  obtain ⟨b2, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hb₂).1
  simp only [Fin.pred_succ] at h; subst h; rfl

private lemma integral_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f ν₁ ν₂) {g : Ω₂ → ℝ} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ :=
  (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm.trans (hf.map_eq ▸ rfl)

private lemma rpow_half_le_of_le_sq {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ≤ B ^ 2) :
    a ^ (1 / 2 : ℝ) ≤ B := by
  have hr := Real.rpow_le_rpow ha h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hB] at hr; norm_num only at hr
  rwa [Real.rpow_one] at hr

private lemma sq_le_const_mul_card_sum_sq {ι : Type*} [Fintype ι] {a c : ℝ} {g : ι → ℝ}
    (ha : 0 ≤ a) (hle : a ≤ c * ∑ i : ι, g i) :
    a ^ 2 ≤ c ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2 := by
  have h1 := pow_le_pow_left₀ ha hle 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := g)
  rw [Finset.card_univ] at hcs
  calc a ^ 2 ≤ (c * ∑ i : ι, g i) ^ 2 := h1
    _ = c ^ 2 * (∑ i : ι, g i) ^ 2 := mul_pow _ _ _
    _ ≤ c ^ 2 * ((Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = c ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2 := by ring

private lemma isProbabilityMeasure_riemannianVolume
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hvol : riemannianTotalVolume I M = 1) : IsProbabilityMeasure (riemannianVolume I M) :=
  ⟨by rw [← ofReal_riemannianTotalVolume, hvol, ENNReal.ofReal_one]⟩

private lemma integrable_of_continuous_compact {N : Type*} [TopologicalSpace N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] (μ : Measure N) [IsFiniteMeasure μ]
    {g : N → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_piFinSuccAbove_symm {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] {ℓ : ℕ} :
    Continuous (fun p : M × (Fin ℓ → M) ↦
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ M) 0).symm p) := by
  rw [show (fun p : M × (Fin ℓ → M) ↦
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ M) 0).symm p) =
      fun p ↦ @Fin.cons ℓ (fun _ ↦ M) p.1 p.2 from
    funext fun p ↦ MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2]
  refine continuous_pi fun i ↦ ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨b, rfl⟩
  · simpa using continuous_fst
  · exact (continuous_apply b).comp continuous_snd


/-! ### Section 1: Difference determinant and U-statistic kernel -/

section KernelDefs

/-- The `ℓ × ℓ` difference determinant
`D(f_0, …, f_{ℓ-1}, x_0, …, x_ℓ) = det(f_a(x_{b+1}) - f_a(x_0))_{a, b}`. -/
def detDiff {M : Type*} {ℓ : ℕ} (f : Fin ℓ → M → ℝ) (x : Fin (ℓ + 1) → M) : ℝ :=
  (Matrix.of fun a b : Fin ℓ ↦ f a (x b.succ) - f a (x 0)).det

/-- Unfolding lemma for `detDiff`. -/
theorem detDiff_def {M : Type*} {ℓ : ℕ} (f : Fin ℓ → M → ℝ) (x : Fin (ℓ + 1) → M) :
    detDiff f x = (Matrix.of fun a b : Fin ℓ ↦ f a (x b.succ) - f a (x 0)).det := (rfl)

private lemma detDiff_eq_bordered_det {M : Type*} {ℓ : ℕ} (f : Fin ℓ → M → ℝ)
    (x : Fin (ℓ + 1) → M) :
    detDiff f x = (Matrix.of fun (i j : Fin (ℓ + 1)) ↦
        Fin.cases (motive := fun _ ↦ ℝ) (1 : ℝ) (fun a ↦ f a (x j)) i).det := by
  let B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ :=
    Matrix.of fun i j ↦ Fin.cases (motive := fun _ ↦ ℝ) (1 : ℝ) (fun a ↦ f a (x j)) i
  let U : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then -1 else 0
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij ↦ by
      have hne : i ≠ j := ne_of_gt (show j < i from hij)
      have h0 : i ≠ 0 := fun h ↦ by subst h; exact Fin.not_lt_zero j hij
      simp [U, hne, h0]]; simp [U]
  have hmul (i j : Fin (ℓ + 1)) : (B * U) i j = B i j - if j = 0 then 0 else B i 0 := by
    have hU (k : Fin (ℓ + 1)) : U k j = (if k = j then (1 : ℝ) else 0) -
        (if k = 0 ∧ j ≠ 0 then 1 else 0) := by
      dsimp only [U]; simp only [Matrix.of_apply]; split_ifs <;> simp_all
    simp only [Matrix.mul_apply, hU, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hj0 : j = 0 <;> simp [hj0, Finset.sum_ite_eq']
  have hrow0 (j : Fin (ℓ + 1)) : (B * U) 0 j = if j = 0 then 1 else 0 := by
    rw [hmul]; by_cases hj0 : j = 0 <;> simp [B, hj0]
  change detDiff f x = B.det
  rw [← (by rw [Matrix.det_mul, hUdet, mul_one] : (B * U).det = B.det), Matrix.det_succ_row_zero,
    Finset.sum_eq_single (0 : Fin (ℓ + 1)) (fun j _ hj ↦ by simp [hrow0 j, hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Fin.val_zero, pow_zero, one_mul, hrow0, ↓reduceIte, detDiff_def]
  congr 1; ext a b; simp only [Matrix.submatrix_apply, Fin.zero_succAbove, hmul, Fin.succ_ne_zero,
    ↓reduceIte, B, Matrix.of_apply, Fin.cases_succ]

/-- Alternating symmetry of `detDiff`: permuting the `ℓ + 1` points by `σ` multiplies `detDiff`
by `Equiv.Perm.sign σ`. -/
theorem detDiff_comp_perm {M : Type*} {ℓ : ℕ} (f : Fin ℓ → M → ℝ)
    (σ : Equiv.Perm (Fin (ℓ + 1))) (x : Fin (ℓ + 1) → M) :
    detDiff f (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * detDiff f x := by
  rw [detDiff_eq_bordered_det f (x ∘ σ), detDiff_eq_bordered_det f x]
  have hsub : (Matrix.of fun i j : Fin (ℓ + 1) ↦
          Fin.cases (motive := fun _ ↦ ℝ) (1 : ℝ) (fun a ↦ f a ((x ∘ σ) j)) i) =
        (Matrix.of fun i j : Fin (ℓ + 1) ↦
          Fin.cases (motive := fun _ ↦ ℝ) (1 : ℝ) (fun a ↦ f a (x j)) i).submatrix id σ := by
    ext i j; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;> simp
  rw [hsub, Matrix.det_permute']

/-- Invariance of `(detDiff f x) ^ 2` under coordinate permutations. -/
theorem detDiff_sq_comp_perm {M : Type*} {ℓ : ℕ} (f : Fin ℓ → M → ℝ)
    (σ : Equiv.Perm (Fin (ℓ + 1))) (x : Fin (ℓ + 1) → M) :
    (detDiff f (x ∘ σ)) ^ 2 = (detDiff f x) ^ 2 := by
  rw [detDiff_comp_perm, mul_pow, perm_sign_sq_real, one_mul]

/-- Cauchy--Schwarz / Leibniz bound on `(detDiff f x) ^ 2`:
`(detDiff f x) ^ 2 ≤ ℓ! * ∑ σ : Equiv.Perm (Fin ℓ), ∏ b, (f (σ b) (x b.succ) - f (σ b) (x 0)) ^ 2`.
-/
theorem detDiff_sq_le {M : Type*} {ℓ : ℕ} (f : Fin ℓ → M → ℝ) (x : Fin (ℓ + 1) → M) :
    (detDiff f x) ^ 2 ≤
      (ℓ.factorial : ℝ) *
        ∑ σ : Equiv.Perm (Fin ℓ), ∏ b : Fin ℓ, (f (σ b) (x b.succ) - f (σ b) (x 0)) ^ 2 := by
  rw [detDiff_def, Matrix.det_apply]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin ℓ))))
    (f := fun σ : Equiv.Perm (Fin ℓ) ↦
      Equiv.Perm.sign σ • ∏ b : Fin ℓ, (f (σ b) (x b.succ) - f (σ b) (x 0)))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcs
  refine hcs.trans_eq ?_; congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, mul_pow, perm_sign_sq_real, one_mul, Finset.prod_pow]

/-- The symmetrized order-`(ℓ + 1)` U-statistic kernel
`h_t(x_0, …, x_ℓ) = ((ℓ + 1)⁻¹ ∑_a ∏_{b ≠ a} t⁻¹ k_t(x_a, x_b)) * D(f_0, …, f_{ℓ-1}, x_0, …, x_ℓ)²`.
-/
def hodgeUStatKernel {M : Type*} {ℓ : ℕ} (k : ℝ → M → M → ℝ) (t : ℝ)
    (f : Fin ℓ → M → ℝ) (x : Fin (ℓ + 1) → M) : ℝ :=
  (((ℓ + 1 : ℝ)⁻¹) * ∑ a : Fin (ℓ + 1), ∏ b ∈ Finset.univ.erase a, (t⁻¹ * k t (x a) (x b))) *
    (detDiff f x) ^ 2

/-- Unfolding lemma for `hodgeUStatKernel`. -/
theorem hodgeUStatKernel_def {M : Type*} {ℓ : ℕ} (k : ℝ → M → M → ℝ) (t : ℝ)
    (f : Fin ℓ → M → ℝ) (x : Fin (ℓ + 1) → M) :
    hodgeUStatKernel k t f x =
      (((ℓ + 1 : ℝ)⁻¹) *
        ∑ a : Fin (ℓ + 1), ∏ b ∈ Finset.univ.erase a, (t⁻¹ * k t (x a) (x b))) *
        (detDiff f x) ^ 2 := (rfl)

/-- The `a`-anchored term `t^(-ℓ) * (∏_{b ≠ a} k_t(x_a, x_b)) * D(f, x)²` in the symmetrized
kernel `hodgeUStatKernel`. -/
def anchoredTerm {M : Type*} {ℓ : ℕ} (k : ℝ → M → M → ℝ) (t : ℝ)
    (f : Fin ℓ → M → ℝ) (a : Fin (ℓ + 1)) (x : Fin (ℓ + 1) → M) : ℝ :=
  t ^ (-(ℓ : ℝ)) * (∏ b ∈ Finset.univ.erase a, k t (x a) (x b)) * (detDiff f x) ^ 2

/-- Unfolding lemma for `anchoredTerm`. -/
theorem anchoredTerm_def {M : Type*} {ℓ : ℕ} (k : ℝ → M → M → ℝ) (t : ℝ)
    (f : Fin ℓ → M → ℝ) (a : Fin (ℓ + 1)) (x : Fin (ℓ + 1) → M) :
    anchoredTerm k t f a x =
      t ^ (-(ℓ : ℝ)) * (∏ b ∈ Finset.univ.erase a, k t (x a) (x b)) * (detDiff f x) ^ 2 := (rfl)

/-- For `t > 0`, `hodgeUStatKernel` is the arithmetic average of `anchoredTerm` over the `ℓ + 1`
anchor indices. -/
theorem hodgeUStatKernel_eq_avg_anchoredTerm {M : Type*} {ℓ : ℕ} (k : ℝ → M → M → ℝ) {t : ℝ}
    (ht : 0 < t) (f : Fin ℓ → M → ℝ) (x : Fin (ℓ + 1) → M) :
    hodgeUStatKernel k t f x = ((ℓ + 1 : ℝ)⁻¹) * ∑ a : Fin (ℓ + 1), anchoredTerm k t f a x := by
  rw [hodgeUStatKernel_def, mul_assoc, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [anchoredTerm_def, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow, mul_assoc]

/-- Relabeling by `Equiv.swap 0 a` reduces the `a`-anchored term to the `0`-anchored term. -/
theorem anchoredTerm_comp_swap {M : Type*} {ℓ : ℕ} (k : ℝ → M → M → ℝ) (t : ℝ)
    (f : Fin ℓ → M → ℝ) (a : Fin (ℓ + 1)) (x : Fin (ℓ + 1) → M) :
    anchoredTerm k t f 0 (x ∘ Equiv.swap 0 a) = anchoredTerm k t f a x := by
  simp only [anchoredTerm_def, Function.comp_apply, Equiv.swap_apply_left, detDiff_sq_comp_perm]
  congr 2
  simpa only [Equiv.swap_apply_left] using
    prod_erase_perm (Equiv.swap (0 : Fin (ℓ + 1)) a) 0 (fun b ↦ k t (x a) (x b))

/-- Symmetry of the U-statistic kernel `hodgeUStatKernel` under all coordinate permutations. -/
theorem isSymmetricKernel_hodgeUStatKernel {M : Type*} {ℓ : ℕ} (k : ℝ → M → M → ℝ)
    (t : ℝ) (f : Fin ℓ → M → ℝ) :
    ProbabilityTheory.IsSymmetricKernel (hodgeUStatKernel k t f) := by
  intro σ x
  rw [hodgeUStatKernel_def, hodgeUStatKernel_def, detDiff_sq_comp_perm]; congr 2
  exact Fintype.sum_equiv σ _ _ fun a ↦ prod_erase_perm σ a (fun b ↦ t⁻¹ * k t (x (σ a)) (x b))


/-- Combine coordinates indexed by `J` and `Jᶜ` into a tuple in `Fin n → M`. -/
def spliceFin {M : Type*} {n : ℕ} (J : Finset (Fin n))
    (xJ : J → M) (yJc : ↥(Jᶜ) → M) (i : Fin n) : M :=
  if hi : i ∈ J then xJ ⟨i, hi⟩ else yJc ⟨i, Finset.mem_compl.mpr hi⟩

/-- Unfolding lemma for `spliceFin`. -/
theorem spliceFin_def {M : Type*} {n : ℕ} (J : Finset (Fin n))
    (xJ : J → M) (yJc : ↥(Jᶜ) → M) (i : Fin n) :
    spliceFin J xJ yJc i =
      if hi : i ∈ J then xJ ⟨i, hi⟩ else yJc ⟨i, Finset.mem_compl.mpr hi⟩ := (rfl)

end KernelDefs

section KernelRegularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]


private lemma anchoredTerm_nonneg {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    (hk : IsHeatKernel I k) (ht : 0 < t) (f : Fin ℓ → M → ℝ) (a : Fin (ℓ + 1))
    (x : Fin (ℓ + 1) → M) : 0 ≤ anchoredTerm k t f a x := by
  obtain ⟨_, _, hk_pos, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t ht
  rw [anchoredTerm_def]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
    (Finset.prod_nonneg fun b _ ↦ (hk_pos (x a) (x b)).le)) (sq_nonneg _)

private lemma continuous_anchoredTerm {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a)) (a : Fin (ℓ + 1)) :
    Continuous (anchoredTerm k t f a) := by
  obtain ⟨hk_cont, _, _, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t ht
  have hdet : Continuous (detDiff f) := by
    rw [show detDiff f = fun x : Fin (ℓ + 1) → M ↦ ∑ σ : Equiv.Perm (Fin ℓ),
        Equiv.Perm.sign σ • ∏ b : Fin ℓ, (f (σ b) (x b.succ) - f (σ b) (x 0)) from
      funext fun x ↦ by rw [detDiff_def, Matrix.det_apply]; rfl]
    refine continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul (continuous_finsetProd _ fun b _ ↦
      (((hf (σ b)).continuous.comp (continuous_apply b.succ)).sub
        ((hf (σ b)).continuous.comp (continuous_apply 0)))) _
  exact (continuous_const.mul (continuous_finsetProd _ fun b _ ↦
    hk_cont.comp (Continuous.prodMk (continuous_apply a) (continuous_apply b)))).mul (hdet.pow 2)

/-- Nonnegativity of `hodgeUStatKernel` for `t > 0` and a heat kernel `k`. -/
theorem hodgeUStatKernel_nonneg {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    (hk : IsHeatKernel I k) (ht : 0 < t) (f : Fin ℓ → M → ℝ) (x : Fin (ℓ + 1) → M) :
    0 ≤ hodgeUStatKernel k t f x := by
  rw [hodgeUStatKernel_eq_avg_anchoredTerm k ht]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun a _ ↦ anchoredTerm_nonneg hk ht f a x)

/-- Continuity of `hodgeUStatKernel` on `Fin (ℓ + 1) → M`. -/
theorem continuous_hodgeUStatKernel {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a)) : Continuous (hodgeUStatKernel k t f) := by
  rw [show hodgeUStatKernel k t f = fun x ↦
      ((ℓ + 1 : ℝ)⁻¹) * ∑ a : Fin (ℓ + 1), anchoredTerm k t f a x from
    funext (hodgeUStatKernel_eq_avg_anchoredTerm k ht f)]
  exact continuous_const.mul (continuous_finsetSum _ fun a _ ↦ continuous_anchoredTerm hk ht hf a)

/-- Measurability of `hodgeUStatKernel` on `Fin (ℓ + 1) → M` for `t > 0`, a heat kernel `k`, and
smooth `f`. -/
theorem measurable_hodgeUStatKernel {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a)) : Measurable (hodgeUStatKernel k t f) := by
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  exact (continuous_hodgeUStatKernel hk ht hf).measurable

/-- Uniform boundedness of `hodgeUStatKernel` on compact `M` for `t > 0`, a heat kernel `k`, and
smooth `f`. -/
theorem exists_bound_hodgeUStatKernel {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a)) :
    ∃ B > 0, ∀ x : Fin (ℓ + 1) → M, |hodgeUStatKernel k t f x| ≤ B := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn
      ⟨fun _ ↦ Classical.arbitrary M, Set.mem_univ _⟩
      (continuous_hodgeUStatKernel hk ht hf).abs.continuousOn
    exact ⟨|hodgeUStatKernel k t f x₀| + 1, by positivity, fun x ↦
      (hx₀ (Set.mem_univ x)).trans (le_add_of_nonneg_right zero_le_one)⟩
  · exact ⟨1, zero_lt_one, fun x ↦ False.elim (hM ⟨x 0⟩)⟩

/-- Expectation identity for `hodgeUStatKernel` under the product Riemannian volume measure:
`∫ h_t(x) dVol^{⊗(ℓ+1)} = t^{-ℓ} ∫ x₀, (∫ y, D(f, x₀ :: y)² ∏_b k_t(x₀, y_b) dVol^{⊗ℓ}) dVol`. -/
theorem integral_hodgeUStatKernel_eq {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a))
    (ht : 0 < t) :
    ∫ x : Fin (ℓ + 1) → M, hodgeUStatKernel k t f x
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) =
      t ^ (-(ℓ : ℝ)) * ∫ x₀ : M, (∫ y : Fin ℓ → M,
        (detDiff f (Fin.cons x₀ y)) ^ 2 * (∏ b : Fin ℓ, k t x₀ (y b))
        ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ∂riemannianVolume I M := by
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ν : Measure M := riemannianVolume I M
  let μPi : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ ν
  have hint_a (a : Fin (ℓ + 1)) : Integrable (anchoredTerm k t f a) μPi :=
    integrable_of_continuous_compact μPi (continuous_anchoredTerm hk ht hf a)
  have heq_a (a : Fin (ℓ + 1)) :
      ∫ x, anchoredTerm k t f a x ∂μPi = ∫ x, anchoredTerm k t f 0 x ∂μPi := by
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (ℓ + 1) ↦ ν)
      (Equiv.swap (0 : Fin (ℓ + 1)) a)
    have hfun (x : Fin (ℓ + 1) → M) : anchoredTerm k t f 0 (x ∘ Equiv.swap 0 a) =
        anchoredTerm k t f 0 (MeasurableEquiv.piCongrLeft (fun _ ↦ M) (Equiv.swap 0 a) x) :=
      congrArg (anchoredTerm k t f 0) (funext fun i ↦ by
        change x ((Equiv.swap (0 : Fin (ℓ + 1)) a) i) = _
        conv_rhs => rw [← (Equiv.swap (0 : Fin (ℓ + 1)) a).apply_symm_apply i]
        rw [MeasurableEquiv.piCongrLeft_apply_apply, Equiv.symm_swap])
    calc ∫ x, anchoredTerm k t f a x ∂μPi
        = ∫ x, anchoredTerm k t f 0 (x ∘ Equiv.swap 0 a) ∂μPi := by simp_rw [anchoredTerm_comp_swap]
      _ = _ := by simp_rw [hfun]; exact hmp.integral_comp' _
  have havg : ∫ x, hodgeUStatKernel k t f x ∂μPi = ∫ x, anchoredTerm k t f 0 x ∂μPi := by
    simp_rw [hodgeUStatKernel_eq_avg_anchoredTerm k ht f]
    rw [integral_const_mul, integral_finsetSum _ fun a _ ↦ hint_a a]
    simp_rw [heq_a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Nat.cast_add_one ℓ, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hmp0 := (measurePreserving_piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ ν) 0).symm
  have hprod_int : Integrable (fun p : M × (Fin ℓ → M) ↦ anchoredTerm k t f 0
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ M) 0).symm p))
      (ν.prod (Measure.pi fun _ : Fin ℓ ↦ ν)) := hmp0.integrable_comp_of_integrable (hint_a 0)
  rw [havg, ← hmp0.integral_comp' (g := anchoredTerm k t f 0), integral_prod _ hprod_int,
    ← integral_const_mul]
  simp_rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only; rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [anchoredTerm_def, Fin.cons_zero,
    prod_erase_zero_eq_univ (fun b ↦ k t x₀ ((Fin.cons x₀ y : Fin (ℓ + 1) → M) b))]
  simp only [Fin.cons_succ]; ring


end KernelRegularity

/-! ### Section 2: Intrinsic Lipschitz and kernel smoothness bounds -/

section SmoothnessBounds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Intrinsic Lipschitz bound on `(f b x - f b y) ^ 2` from the heat-Taylor gradient bound
`IsHeatTaylorBounded I k f C₂` on a compact connected Riemannian manifold. -/
theorem sub_sq_le_of_isHeatTaylorBounded [ConnectedSpace M] {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {C₂ : ℝ} (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a))
    (hS : IsHeatTaylorBounded I k f C₂) (b : Fin ℓ) (x y : M) :
    (f b x - f b y) ^ 2 ≤ (C₂ ^ 2 + C₂ / 2) * ((Manifold.riemannianEDist I x y).toReal) ^ 2 := by
  have hf2 : ∀ a, ContMDiff I 𝓘(ℝ) 2 (f a) := fun a ↦ (hf a).of_le (by simp)
  have hC₂_pos : 0 < C₂ := ((isHeatTaylorBounded_iff I k f C₂).mp hS).1
  let C : ℝ≥0 := ⟨Real.sqrt (C₂ ^ 2 + C₂ / 2), Real.sqrt_nonneg _⟩
  have hC0 : C ≠ 0 := NNReal.coe_ne_zero.mp (Real.sqrt_pos.mpr (by positivity)).ne'
  have hderiv : ∀ z (v : TangentSpace I z), ‖mvfderiv I (f b) z v‖ₑ ≤ C * ‖v‖ₑ := fun z v ↦ by
    have hgrad_sq : ‖TauCeti.Manifold.mgradient I (f b) z‖ ^ 2 ≤ C₂ ^ 2 + C₂ / 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact (le_abs_self _).trans (abs_inner_mgradient_le hf2 hS b b z)
    have hmvf : ‖mvfderiv I (f b) z v‖ ≤ (C : ℝ) * ‖v‖ := by
      rw [← TauCeti.Manifold.inner_mgradient, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hgrad_sq) (norm_nonneg _))
    calc ‖mvfderiv I (f b) z v‖ₑ = ENNReal.ofReal ‖mvfderiv I (f b) z v‖ := by rw [ofReal_norm]
      _ ≤ ENNReal.ofReal ((C : ℝ) * ‖v‖) := ENNReal.ofReal_le_ofReal hmvf
      _ = (C : ℝ≥0∞) * ‖v‖ₑ := by
          rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm]
  have hdist : |f b x - f b y| ≤ (C : ℝ) * (Manifold.riemannianEDist I x y).toReal := by
    rw [← Real.dist_eq,
      ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg ENNReal.toReal_nonneg),
      ← edist_dist, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal (TauCeti.Manifold.riemannianEDist_ne_top I x y)]
    exact TauCeti.Manifold.edist_le_mul_riemannianEDist ((hf b).of_le (by simp)) hC0 hderiv x y
  have hsq : (f b x - f b y) ^ 2 ≤ ((C : ℝ) * (Manifold.riemannianEDist I x y).toReal) ^ 2 := by
    rw [← sq_abs (f b x - f b y)]; exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
  refine hsq.trans_eq ?_; rw [mul_pow]; congr 1; exact Real.sq_sqrt (by positivity)

/-- Pointwise smoothness-times-kernel bound:
`(1 / t) * k_t(x, y) * (f_b(x) - f_b(y))² ≤ (C₁ (C₂² + C₂ / 2) / (e c₁)) / t^{d/2}`. -/
theorem kernel_diff_sq_le [ConnectedSpace M] {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hG : IsGaussianHeatKernelBounded I k c₁ C₁)
    (hS : IsHeatTaylorBounded I k f C₂) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : M) (b : Fin ℓ) :
    (1 / t) * k t x y * (f b x - f b y) ^ 2 ≤
      (C₁ * (C₂ ^ 2 + C₂ / 2) / (Real.exp 1 * c₁)) /
        t ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  have htpos : 0 < t := ht.1
  obtain ⟨hc₁, hC₁, hgauss_all⟩ := (isGaussianHeatKernelBounded_iff I k c₁ C₁).mp hG
  have hC₂ : 0 < C₂ := ((isHeatTaylorBounded_iff I k f C₂).mp hS).1
  set d := (Manifold.riemannianEDist I x y).toReal
  set u := c₁ * d ^ 2 / t
  have hexp_bound : u * Real.exp (-u) ≤ (Real.exp 1)⁻¹ := by
    calc u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (u - 1)])
            (Real.exp_pos (-u)).le
      _ = (Real.exp 1)⁻¹ := by rw [← Real.exp_add, ← Real.exp_neg 1]; ring_nf
  have hstep1 : (1 / t) * k t x y * (f b x - f b y) ^ 2 ≤
      (1 / t) * (C₁ / t ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-c₁ * d ^ 2 / t)) * ((C₂ ^ 2 + C₂ / 2) * d ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hgauss_all t ht x y) (by positivity))
      (sub_sq_le_of_isHeatTaylorBounded hf hS b x y) (sq_nonneg _)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.exp_pos _).le))
  calc (1 / t) * k t x y * (f b x - f b y) ^ 2
      ≤ (C₁ * (C₂ ^ 2 + C₂ / 2) / c₁) * (u * Real.exp (-u)) /
          t ^ ((Module.finrank ℝ E : ℝ) / 2) := hstep1.trans_eq (by
        rw [show Real.exp (-c₁ * d ^ 2 / t) = Real.exp (-u) by congr 1; dsimp only [u]; ring]
        dsimp only [u]; field_simp [hc₁.ne', htpos.ne', (Real.rpow_pos_of_pos htpos _).ne'])
    _ ≤ (C₁ * (C₂ ^ 2 + C₂ / 2) / c₁) * (Real.exp 1)⁻¹ /
          t ^ ((Module.finrank ℝ E : ℝ) / 2) := by
        have : 0 ≤ C₁ * (C₂ ^ 2 + C₂ / 2) / c₁ := by positivity
        have : 0 ≤ t ^ ((Module.finrank ℝ E : ℝ) / 2) := (Real.rpow_pos_of_pos htpos _).le
        gcongr
    _ = (C₁ * (C₂ ^ 2 + C₂ / 2) / (Real.exp 1 * c₁)) /
          t ^ ((Module.finrank ℝ E : ℝ) / 2) := by field_simp [(Real.exp_pos 1).ne', hc₁.ne']

/-- Uniform integral bound:
`∫ y, (1 / t) * k_t(x, y) * (f_b(x) - f_b(y))² dVol(y) ≤ 4 C₂² + 2 C₂`. -/
theorem integral_kernel_diff_sq_le {ℓ : ℕ} {k : ℝ → M → M → ℝ} {f : Fin ℓ → M → ℝ}
    {C₂ t : ℝ} (hk : IsHeatKernel I k) (hS : IsHeatTaylorBounded I k f C₂)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x : M) (b : Fin ℓ) :
    ∫ y, (1 / t) * k t x y * (f b x - f b y) ^ 2 ∂riemannianVolume I M ≤
      4 * C₂ ^ 2 + 2 * C₂ := by
  have hf2 : ∀ a, ContMDiff I 𝓘(ℝ) 2 (f a) := fun a ↦ (hf a).of_le (by simp)
  have hC₂ : 0 ≤ C₂ := ((isHeatTaylorBounded_iff I k f C₂).mp hS).1.le
  have hhalf :
      (1 / (2 * t)) * ∫ y, k t x y * (f b x - f b y) * (f b x - f b y) ∂riemannianVolume I M =
        (1 / 2 : ℝ) * ∫ y, (1 / t) * k t x y * (f b x - f b y) ^ 2 ∂riemannianVolume I M := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  set G := inner ℝ (TauCeti.Manifold.mgradient I (f b) x) (TauCeti.Manifold.mgradient I (f b) x)
  set H := (1 / (2 * t)) * ∫ y, k t x y * (f b x - f b y) * (f b x - f b y) ∂riemannianVolume I M
  have hcomb : |(1 / 2 : ℝ) * ∫ y, (1 / t) * k t x y * (f b x - f b y) ^ 2
      ∂riemannianVolume I M| ≤ (C₂ ^ 2 + C₂ / 2) + (C₂ ^ 2 + C₂ / 2) * t := by
    rw [← hhalf]
    calc |H| = |G - (G - H)| := by ring_nf
      _ ≤ |G| + |G - H| := abs_sub _ _
      _ ≤ (C₂ ^ 2 + C₂ / 2) + (C₂ ^ 2 + C₂ / 2) * t := add_le_add
          (abs_inner_mgradient_le hf2 hS b b x)
          (abs_inner_mgradient_sub_heatIntegral_le hf2 hk hS ht b b x)
  have hmul : (C₂ ^ 2 + C₂ / 2) * t ≤ C₂ ^ 2 + C₂ / 2 := mul_le_of_le_one_right (by positivity) ht.2
  linarith [le_abs_self
    ((1 / 2 : ℝ) * ∫ y, (1 / t) * k t x y * (f b x - f b y) ^ 2 ∂riemannianVolume I M)]

end SmoothnessBounds

end Papers.arxiv_2504_03427
