module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, Shun Sato, Takayasu
   Matsuo, "Essential Convergence Rates of Continuous-Time Models for Optimization Methods",
   arXiv:2512.23317, https://arxiv.org/abs/2512.23317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23317.Defs
public import PaperLib.Analysis.SpecificLimits.StolzCesaro

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Nth

/-!
# Discretization Rate Bounds, Silverman–Toeplitz Lemma, and Illustrative Examples

Formalization of the lower-triangular Silverman–Toeplitz lemma, the main
discretization-rate theorem, the remark deriving `(iii)` from `1`-essential
dynamics (`\eqref{asm5-1}`–`\eqref{asm5-2}`), and the 1D quadratic and explicit-Euler examples
of Section 3 and Appendix A from `arXiv:2512.23317`, using only
standard Lean axioms.

## Source correspondence

* Section 3 (`\label{sec:essential}`, L287–336) and Appendix A (`\label{app:rates_ie}`,
  L1100–1113): `isOdeSolution_gradFlow_oneD`, `gradFlow_oneD_quadratic_rate`,
  `steepestDescent_oneD_eq`, `steepestDescent_oneD_quadratic_rate`,
  `explicitEuler_stabilityRegion_real_iff`, `isBounded_explicitEuler_stabilityRegion`,
  `stabilityRadius_explicitEuler`, `linearRescaled_euler_bound`, `polyRescaled_euler_bound`.
* Theorem `\label{thm}` (L533–568, L664–775): `tSeq`, `tSeq_def`, `tSeq_apply`, `tSeq_zero`,
  `tSeq_succ`, `tSeq_mono`, `tSeq_nonneg`, `discretization_rate_bound`,
  `discretization_rate_bound_subseq`.
* Remark `\eqref{asm5-1}`–`\eqref{asm5-2}` (L631–652):
  `continuous_spectralRadius_ge_of_isEssential`, `discretization_rate_bound_of_essential`.
* Lemma `\label{lem}` (L655–662): `silverman_toeplitz_lower_triangular`.

## Formalization Notes

In `arxiv.tex` L770–772, divergence of a positive series is used to infer $\Omega(1/j^2)$ term
decay, which does not hold in general. Here `discretization_rate_bound` is proved directly via
blockwise estimation of $d_i = E_i - 1$ and $\sum_j (j + 1) / c^j < \infty$.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2512_23317

/-! ### 1. Silverman–Toeplitz lemma -/

section SilvermanToeplitz

/-- **Silverman–Toeplitz theorem**: a lower-triangular real matrix
`μ : ℕ → ℕ → ℝ` defining `s ↦ (fun n ↦ ∑ k ∈ Finset.range (n + 1), μ n k * s k)` preserves
limits of all convergent real sequences iff its row `ℓ¹`-norms are uniformly bounded, its row
sums tend to `1`, and each column tends to `0`. -/
theorem silverman_toeplitz_lower_triangular (μ : ℕ → ℕ → ℝ) :
    (∀ (s : ℕ → ℝ) (l : ℝ), Tendsto s atTop (𝓝 l) →
      Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), μ n k * s k) atTop (𝓝 l)) ↔
      (∃ M > 0, ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), |μ n k| ≤ M) ∧
        Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), μ n k) atTop (𝓝 1) ∧
        ∀ k : ℕ, Tendsto (fun n ↦ μ n k) atTop (𝓝 0) := by
  let W : ℕ → ℕ → ℝ := fun n k ↦ match n with | 0 => 0 | n + 1 => μ n k
  have hT_iff : ∀ (s : ℕ → ℝ) (l : ℝ),
      Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), μ n k * s k) atTop (𝓝 l) ↔
        Tendsto (Filter.toeplitzTransform W s) atTop (𝓝 l) := fun s l ↦ by
    rw [← tendsto_add_atTop_iff_nat (f := Filter.toeplitzTransform W s) 1]
    simp_rw [Filter.toeplitzTransform_def, smul_eq_mul]; rfl
  have hrow_iff : (∃ M > 0, ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), |μ n k| ≤ M) ↔
      ∃ M : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, |W n k| ≤ M :=
    ⟨fun ⟨M, hMpos, hM⟩ ↦ ⟨M, fun n ↦ by
      cases n with | zero => simpa using hMpos.le | succ m => exact hM m⟩,
     fun ⟨M, hM⟩ ↦ ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1),
       fun n ↦ (hM (n + 1)).trans (le_max_left M 1)⟩⟩
  have hsum_iff : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), μ n k) atTop (𝓝 1) ↔
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, W n k) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat (f := fun n ↦ ∑ k ∈ Finset.range n, W n k) 1]
  have hcol_iff : (∀ k : ℕ, Tendsto (fun n ↦ μ n k) atTop (𝓝 0)) ↔
      ∀ k : ℕ, Tendsto (fun n ↦ W n k) atTop (𝓝 0) :=
    forall_congr' fun k ↦ by rw [← tendsto_add_atTop_iff_nat (f := fun n ↦ W n k) 1]
  calc (∀ (s : ℕ → ℝ) (l : ℝ), Tendsto s atTop (𝓝 l) →
        Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), μ n k * s k) atTop (𝓝 l)) ↔
      (∀ (s : ℕ → ℝ) (l : ℝ), Tendsto s atTop (𝓝 l) →
        Tendsto (Filter.toeplitzTransform W s) atTop (𝓝 l)) := by simp only [hT_iff]
    _ ↔ Filter.IsRegularMatrix W := Filter.isRegularMatrix_iff_forall_tendsto.symm
    _ ↔ (∃ M : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, |W n k| ≤ M) ∧
          (∀ k : ℕ, Tendsto (fun n ↦ W n k) atTop (𝓝 0)) ∧
          Tendsto (fun n ↦ ∑ k ∈ Finset.range n, W n k) atTop (𝓝 1) := Filter.isRegularMatrix_iff
    _ ↔ _ := by rw [hrow_iff, hsum_iff, hcol_iff]; tauto

end SilvermanToeplitz

/-! ### 2. Accumulated discrete time `tSeq` and Theorem `\label{thm}` -/

section MainTheorem

/-- Accumulated discrete time `t_k = ∑ i < k, h i` (`t_0 = 0`) for step sizes `h : ℕ → ℝ`. -/
noncomputable def tSeq (h : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, h i

/-- Definitional unfolding of `tSeq`. -/
theorem tSeq_def (h : ℕ → ℝ) : tSeq h = fun k ↦ ∑ i ∈ Finset.range k, h i := by rfl

/-- Pointwise evaluation of `tSeq`. -/
@[simp, grind =]
theorem tSeq_apply (h : ℕ → ℝ) (k : ℕ) : tSeq h k = ∑ i ∈ Finset.range k, h i := by rfl

/-- At `k = 0`, `tSeq h 0 = 0`. -/
theorem tSeq_zero (h : ℕ → ℝ) : tSeq h 0 = 0 := by simp

/-- Step recurrence `tSeq h (k + 1) = tSeq h k + h k`. -/
theorem tSeq_succ (h : ℕ → ℝ) (k : ℕ) : tSeq h (k + 1) = tSeq h k + h k := by
  simp [Finset.sum_range_succ]

/-- For nonnegative step sizes `h`, `tSeq h` is monotone. -/
theorem tSeq_mono {h : ℕ → ℝ} (hh : ∀ k : ℕ, 0 ≤ h k) : Monotone (tSeq h) := fun _ _ hmn ↦ by
  rw [tSeq_apply, tSeq_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun i _ _ ↦ hh i

/-- For nonnegative step sizes `h`, `0 ≤ tSeq h k` for all `k`. -/
theorem tSeq_nonneg {h : ℕ → ℝ} (hh : ∀ k : ℕ, 0 ≤ h k) (k : ℕ) : 0 ≤ tSeq h k := by
  simpa [tSeq_zero] using tSeq_mono hh (Nat.zero_le k)

private lemma mem_complexifiedSpectrum_smul_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {c : ℝ} (hc : c ≠ 0) (L : V →ₗ[ℝ] V) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum (c • L) ↔
      (z / (c : ℂ)) ∈ Dynamics.complexifiedSpectrum L := by
  have hsmul : (c • L).baseChange ℂ = (c : ℂ) • L.baseChange ℂ :=
    LinearMap.ext fun t ↦ TensorProduct.inductionOn t (fun a v ↦ by
      simp only [LinearMap.baseChange_tmul, LinearMap.smul_apply, TensorProduct.smul_tmul',
        smul_eq_mul]; rw [← TensorProduct.smul_tmul, ← Complex.real_smul])
      fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]
  rw [Dynamics.mem_complexifiedSpectrum_iff, Dynamics.mem_complexifiedSpectrum_iff, hsmul,
    spectrum.mem_iff, spectrum.mem_iff]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  let A := Module.End ℂ (TensorProduct ℝ ℂ V)
  let u : Aˣ := Units.map (algebraMap ℂ A).toMonoidHom (Units.mk0 (c : ℂ) hcC)
  have hfac : algebraMap ℂ A z - (c : ℂ) • L.baseChange ℂ =
      (u : A) * (algebraMap ℂ A (z / (c : ℂ)) - L.baseChange ℂ) := by
    change _ = algebraMap ℂ A (c : ℂ) * _
    rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hcC, Algebra.smul_def]
  rw [hfac]
  exact not_congr ⟨fun h ↦ by simpa using u⁻¹.isUnit.mul h, fun h ↦ u.isUnit.mul h⟩

private lemma exists_mem_complexifiedSpectrum_norm_gt {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V →ₗ[ℝ] V} {a : ℝ} (ha : 0 ≤ a) (hlt : a < linearSpectralRadius L) :
    ∃ w ∈ Dynamics.complexifiedSpectrum L, a < ‖w‖ := by
  rw [linearSpectralRadius_def] at hlt
  set S' : Set ℝ := (fun z : ℂ ↦ ‖z‖) '' Dynamics.complexifiedSpectrum L
  have hne : S'.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sSup_empty] at hlt; linarith
  have hbdd : BddAbove S' := by
    by_contra h; rw [Real.sSup_of_not_bddAbove h] at hlt; linarith
  obtain ⟨_, ⟨w, hw, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt; exact ⟨w, hw, hr⟩

private lemma step_mul_deriv_le {E E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ gHat : (E → ℝ) → E' → ℝ → E'} {yNum : (E → ℝ) → E' → ℕ → E'}
    {α : ℝ → ℝ} {h : ℕ → ℝ} {S : Set ℂ}
    (hα : IsTimeRescaling α)
    (hgHat : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', gHat f y t = deriv α t • g₁ f y (α t))
    (hS : Bornology.IsBounded S) (hh_nonneg : ∀ k : ℕ, 0 ≤ h k)
    (ht_top : Tendsto (tSeq h) atTop atTop)
    (h_stab : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, ∀ k : ℕ, ∀ z ∈
      Dynamics.complexifiedSpectrum (vecFieldJacobian (gHat f) (yNum f y₀ k) (tSeq h k)),
      (h k : ℂ) * z ∈ S)
    (h_spec : ∀ ε₀ > 0, ∃ f ∈ ℱ, ∃ y₀ ∈ 𝒱, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      1 - ε₀ ≤ vecFieldSpectralRadius (g₁ f) (yNum f y₀ k) (α (tSeq h k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₁ : ℕ, 0 < tSeq h k₁ ∧ ∀ k ≥ k₁, h k * deriv α (tSeq h k) ≤ stabilityRadius S + ε / 3 := by
  set r : ℝ := stabilityRadius S
  have hr_nonneg : 0 ≤ r := stabilityRadius_nonneg S
  let ε₀ : ℝ := if r = 0 then (1 / 2 : ℝ) else (ε / 6) / (r + ε / 3)
  have hε₀ : 0 < ε₀ := by
    by_cases hr : r = 0
    · simp [ε₀, hr]
    · have : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr); simp only [ε₀, hr, ↓reduceIte]
      positivity
  obtain ⟨f, hf, y₀, hy₀, k₀, hk₀⟩ := h_spec ε₀ hε₀
  obtain ⟨k_pos, hk_pos⟩ := (ht_top.eventually (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
  refine ⟨max k₀ k_pos, hk_pos (max k₀ k_pos) (le_max_right _ _), fun k hk ↦ ?_⟩
  have htk_pos : 0 < tSeq h k := hk_pos k ((le_max_right k₀ k_pos).trans hk)
  have hda_pos : 0 < deriv α (tSeq h k) := hα.deriv_pos htk_pos
  have hspec_k := hk₀ k ((le_max_left k₀ k_pos).trans hk)
  have hjac_eq : vecFieldJacobian (gHat f) (yNum f y₀ k) (tSeq h k) =
      deriv α (tSeq h k) • vecFieldJacobian (g₁ f) (yNum f y₀ k) (α (tSeq h k)) := by
    have h1 : vecFieldJacobian (gHat f) (yNum f y₀ k) (tSeq h k) =
        vecFieldJacobian (fun z s ↦ deriv α (tSeq h k) • g₁ f z (α s))
          (yNum f y₀ k) (tSeq h k) := by
      simp only [vecFieldJacobian_def, show (fun z ↦ gHat f z (tSeq h k)) =
        fun z ↦ deriv α (tSeq h k) • g₁ f z (α (tSeq h k)) from
        funext fun z ↦ hgHat f hf (tSeq h k) htk_pos z]
    rw [h1, vecFieldJacobian_smul hda_pos.ne']; simp only [vecFieldJacobian_def]
  have hnorm_bound : ∀ w ∈ Dynamics.complexifiedSpectrum
      (vecFieldJacobian (g₁ f) (yNum f y₀ k) (α (tSeq h k))),
      h k * deriv α (tSeq h k) * ‖w‖ ≤ r := fun w hw ↦ by
    have hw_hat : (((deriv α (tSeq h k) : ℝ) : ℂ) * w) ∈
        Dynamics.complexifiedSpectrum (vecFieldJacobian (gHat f) (yNum f y₀ k) (tSeq h k)) := by
      rwa [hjac_eq, mem_complexifiedSpectrum_smul_iff hda_pos.ne',
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hda_pos.ne')]
    have hle := norm_le_stabilityRadius_of_mem hS
      (h_stab f hf y₀ hy₀ k (((deriv α (tSeq h k) : ℝ) : ℂ) * w) hw_hat)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (hh_nonneg k), abs_of_pos hda_pos, ← mul_assoc] at hle
    exact hle
  have hprod_nn : 0 ≤ h k * deriv α (tSeq h k) := mul_nonneg (hh_nonneg k) hda_pos.le
  by_cases hr : r = 0
  · obtain ⟨w, hw, hw_norm⟩ := exists_mem_complexifiedSpectrum_norm_gt (by norm_num) (by
      simp only [ε₀, hr, ↓reduceIte] at hspec_k; rw [← vecFieldSpectralRadius_def]; linarith :
      (1 / 4 : ℝ) < linearSpectralRadius (vecFieldJacobian (g₁ f) (yNum f y₀ k) (α (tSeq h k))))
    have hmul0 : h k * deriv α (tSeq h k) * ‖w‖ ≤ 0 := hr ▸ hnorm_bound w hw
    have h0 : h k * deriv α (tSeq h k) = 0 := by nlinarith
    rw [h0, hr, zero_add]; positivity
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr)
    have h_a : r / (r + ε / 3) = 1 - 2 * ε₀ := by
      simp only [ε₀, hr, ↓reduceIte]; field_simp [show r + ε / 3 ≠ 0 by positivity]; ring
    obtain ⟨w, hw, hw_norm⟩ := exists_mem_complexifiedSpectrum_norm_gt
      (div_nonneg hr_nonneg (by positivity)) (by
      rw [← vecFieldSpectralRadius_def, h_a]; linarith : r / (r + ε / 3) <
        linearSpectralRadius (vecFieldJacobian (g₁ f) (yNum f y₀ k) (α (tSeq h k))))
    have hmul' : h k * deriv α (tSeq h k) * (r / (r + ε / 3)) ≤ r :=
      (mul_le_mul_of_nonneg_left hw_norm.le hprod_nn).trans (hnorm_bound w hw)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at hmul'; nlinarith

private lemma alpha_step_mvt {α : ℝ → ℝ} {h : ℕ → ℝ} (hα : IsTimeRescaling α)
    (hh_nonneg : ∀ k : ℕ, 0 ≤ h k) {k : ℕ} (ht_pos : 0 < tSeq h k) :
    ∃ c ∈ Set.Icc (tSeq h k) (tSeq h (k + 1)),
      α (tSeq h (k + 1)) - α (tSeq h k) = h k * deriv α c := by
  rcases (hh_nonneg k).eq_or_lt with hk0 | hk_pos
  · exact ⟨tSeq h k, ⟨le_rfl, by rw [tSeq_succ, ← hk0, add_zero]⟩,
      by rw [tSeq_succ, ← hk0, add_zero, sub_self, zero_mul]⟩
  · have hlt : tSeq h k < tSeq h (k + 1) := by rw [tSeq_succ]; linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope α hlt
      (hα.continuousOn.mono fun _ hx ↦ Set.mem_Ici.2 (ht_pos.le.trans hx.1))
      fun x hx ↦ (hα.differentiableAt_pos (ht_pos.trans hx.1)).differentiableWithinAt
    rw [show tSeq h (k + 1) - tSeq h k = h k by rw [tSeq_succ]; ring] at hc_eq
    exact ⟨c, Set.Ioo_subset_Icc_self hc_mem, by rw [hc_eq, mul_div_cancel₀ _ hk_pos.ne']⟩

private lemma sum_Ico_tel (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a s)]
    linarith [ih (Nat.le_add_right a s)]

private lemma real_prod_le_prod_of_subset_one_le {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (h : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  have hone : ∀ u : Finset ι, (∀ i ∈ u, 1 ≤ f i) → 1 ≤ ∏ i ∈ u, f i := fun u hu ↦ by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hu a (Finset.mem_insert_self a u))
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
  rw [← Finset.prod_sdiff h]
  simpa using mul_le_mul_of_nonneg_right (hone (t \ s) fun i hi ↦ hf i (Finset.mem_sdiff.1 hi).1)
    (Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (hf i (h hi)))

private lemma summable_coe_add_one_mul_inv_pow {c : ℝ} (hc : 1 < c) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) * c⁻¹ ^ j) := by
  have hnorm : ‖c⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (zero_lt_one.trans hc))]
    exact inv_lt_one_of_one_lt₀ hc
  have h1 : Summable (fun j : ℕ ↦ (j : ℝ) * c⁻¹ ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  exact (h1.add (summable_geometric_of_lt_one (inv_nonneg.2 (zero_le_one.trans hc.le))
    (inv_lt_one_of_one_lt₀ hc))).congr fun j ↦ by ring

private lemma monotone_deriv_case_bound {E E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ gHat : (E → ℝ) → E' → ℝ → E'} {yNum : (E → ℝ) → E' → ℕ → E'}
    {α : ℝ → ℝ} {h : ℕ → ℝ} {S : Set ℂ}
    (hα : IsTimeRescaling α) (hα_mono : MonotoneOn (deriv α) (Set.Ioi 0))
    (hgHat : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', gHat f y t = deriv α t • g₁ f y (α t))
    (hS : Bornology.IsBounded S) (hh_nonneg : ∀ k : ℕ, 0 ≤ h k)
    (ht_top : Tendsto (tSeq h) atTop atTop)
    (h_stab : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, ∀ k : ℕ, ∀ z ∈
      Dynamics.complexifiedSpectrum (vecFieldJacobian (gHat f) (yNum f y₀ k) (tSeq h k)),
      (h k : ℂ) * z ∈ S)
    (h_spec : ∀ ε₀ > 0, ∃ f ∈ ℱ, ∃ y₀ ∈ 𝒱, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      1 - ε₀ ≤ vecFieldSpectralRadius (g₁ f) (yNum f y₀ k) (α (tSeq h k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ l in Filter.atTop, α (tSeq h l) ≤ (stabilityRadius S + ε) * (l : ℝ) := by
  set r : ℝ := stabilityRadius S
  set M : ℝ := r + ε / 3
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (stabilityRadius_nonneg S) (by positivity)
  obtain ⟨k₁, htk₁_pos, hk₁_step⟩ :=
    step_mul_deriv_le hα hgHat hS hh_nonneg ht_top h_stab h_spec hε
  have htk_pos : ∀ k ≥ k₁, 0 < tSeq h k := fun k hk ↦ htk₁_pos.trans_le (tSeq_mono hh_nonneg hk)
  have hda_pos : ∀ k ≥ k₁, 0 < deriv α (tSeq h k) := fun k hk ↦ hα.deriv_pos (htk_pos k hk)
  let Eseq : ℕ → ℝ := fun i ↦ deriv α (tSeq h (i + 1)) / deriv α (tSeq h i)
  let dseq : ℕ → ℝ := fun i ↦ Eseq i - 1
  let Pseq : ℕ → ℝ := fun m ↦ deriv α (tSeq h m) / deriv α (tSeq h k₁)
  have hE_ge_one : ∀ i ≥ k₁, 1 ≤ Eseq i := fun i hi ↦ (one_le_div (hda_pos i hi)).2
    (hα_mono (htk_pos i hi) (htk_pos (i + 1) (hi.trans (Nat.le_succ i)))
      (tSeq_mono hh_nonneg (Nat.le_succ i)))
  have hd_nonneg : ∀ i ≥ k₁, 0 ≤ dseq i := fun i hi ↦ sub_nonneg.2 (hE_ge_one i hi)
  have hP_pos : ∀ m ≥ k₁, 0 < Pseq m := fun m hm ↦ div_pos (hda_pos m hm) (hda_pos k₁ le_rfl)
  have hP_eq_prod : ∀ m ≥ k₁, Pseq m = ∏ i ∈ Finset.Ico k₁ m, Eseq i := by
    intro m hm; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction s with
    | zero =>
      dsimp only [Pseq]
      rw [Nat.add_zero, Finset.Ico_self, Finset.prod_empty, div_self (hda_pos k₁ le_rfl).ne']
    | succ s ih =>
      rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right k₁ s),
        ← ih (Nat.le_add_right k₁ s)]
      dsimp only [Pseq, Eseq]
      rw [mul_comm (deriv α (tSeq h (k₁ + s)) / _),
        div_mul_div_cancel₀ (hda_pos (k₁ + s) (Nat.le_add_right k₁ s)).ne']
  have hh_le_invP : ∀ i ≥ k₁, h i ≤ (M / deriv α (tSeq h k₁)) * (Pseq i)⁻¹ := fun i hi ↦ by
    have hstep := hk₁_step i hi; have hda₁ := hda_pos k₁ le_rfl
    have hP : deriv α (tSeq h i) = deriv α (tSeq h k₁) * Pseq i := by
      dsimp only [Pseq]; rw [mul_div_cancel₀ _ hda₁.ne']
    rw [hP, mul_comm (deriv α (tSeq h k₁)) (Pseq i), ← mul_assoc] at hstep
    exact ((le_div_iff₀ (hP_pos i hi)).2 ((le_div_iff₀ hda₁).2 hstep)).trans_eq (div_eq_mul_inv _ _)
  have hα_step : ∀ i ≥ k₁, α (tSeq h (i + 1)) - α (tSeq h i) ≤ M * Eseq i := fun i hi ↦ by
    obtain ⟨c, hc_mem, hc_eq⟩ := alpha_step_mvt hα hh_nonneg (htk_pos i hi)
    have h1 := hc_eq.le.trans (mul_le_mul_of_nonneg_left (hα_mono ((htk_pos i hi).trans_le hc_mem.1)
      (htk_pos (i + 1) (hi.trans (Nat.le_succ i))) hc_mem.2) (hh_nonneg i))
    rw [show h i * deriv α (tSeq h (i + 1)) = (h i * deriv α (tSeq h i)) * Eseq i by
      dsimp only [Eseq]; rw [mul_assoc, mul_div_cancel₀ _ (hda_pos i hi).ne']] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hk₁_step i hi) (zero_le_one.trans (hE_ge_one i hi)))
  have hα_tel : ∀ n ≥ k₁, α (tSeq h n) - α (tSeq h k₁) ≤
      M * (n : ℝ) + M * ∑ i ∈ Finset.Ico k₁ n, dseq i := fun n hn ↦ by
    have htel := sum_Ico_tel (fun i ↦ α (tSeq h i)) hn
    have hsum1 := Finset.sum_le_sum (s := Finset.Ico k₁ n) fun i hi ↦
      hα_step i (Finset.mem_Ico.1 hi).1
    have hsum2 : ∑ i ∈ Finset.Ico k₁ n, M * Eseq i =
        M * ((n - k₁ : ℕ) : ℝ) + M * ∑ i ∈ Finset.Ico k₁ n, dseq i := by
      rw [show (∑ i ∈ Finset.Ico k₁ n, M * Eseq i) = ∑ i ∈ Finset.Ico k₁ n, (M + M * dseq i) from
        Finset.sum_congr rfl fun _ _ ↦ by dsimp only [dseq]; ring,
        Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Finset.mul_sum,
        mul_comm M]
    have hnk : ((n - k₁ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k₁
    nlinarith
  by_contra hnot; rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨N₀, hN₀⟩ := hnot
  let δ : ℝ := (ε / 3) / M
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (α (tSeq h k₁) / (ε / 3))
  let N₁ : ℕ := max (max N₀ (k₁ + 1)) N₂
  have hS_lb : ∀ n ≥ N₁, δ * (n : ℝ) ≤ ∑ i ∈ Finset.Ico k₁ n, dseq i := fun n hn ↦ by
    have hgt : (r + ε) * (n : ℝ) < α (tSeq h n) :=
      lt_of_not_ge (hN₀ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn))
    have htel := hα_tel n ((Nat.le_succ k₁).trans
      (((le_max_right _ _).trans (le_max_left _ _)).trans hn))
    have hM_eq : M = r + ε / 3 := rfl
    have hαk : α (tSeq h k₁) ≤ (n : ℝ) * (ε / 3) :=
      (div_le_iff₀ (by positivity)).1 (hN₂.trans (Nat.cast_le.2 ((le_max_right _ N₂).trans hn)))
    have hM_mul : M * (δ * (n : ℝ)) = (ε / 3) * (n : ℝ) := by
      dsimp only [δ]; field_simp [hM_pos.ne']
    by_contra hlt; push Not at hlt; nlinarith [mul_lt_mul_of_pos_left hlt hM_pos]
  let c : ℝ := 1 + δ / 2
  have hc_gt : 1 < c := by dsimp only [c]; linarith
  let A : Set ℕ := {i | k₁ ≤ i ∧ c < Eseq i}
  have hA_sum : ∀ n ≥ N₁, (δ / 2) * (n : ℝ) ≤
      ∑ i ∈ (Finset.Ico k₁ n).filter (· ∈ A), dseq i := fun n hn ↦ by
    classical
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ico k₁ n) (· ∈ A) dseq).symm
    have hcard : (((Finset.Ico k₁ n).filter (· ∉ A)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans ((Nat.card_Ico k₁ n).symm ▸ Nat.sub_le n k₁)
    have hle : ∑ i ∈ (Finset.Ico k₁ n).filter (· ∉ A), dseq i ≤
        ∑ _ ∈ (Finset.Ico k₁ n).filter (· ∉ A), (δ / 2) := Finset.sum_le_sum fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      have hnotA : ¬ c < Eseq i := fun hcE ↦ hi.2 ⟨hi.1.1, hcE⟩
      dsimp only [dseq, c] at hnotA ⊢; linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    nlinarith [hS_lb n hn, mul_le_mul_of_nonneg_right hcard (half_pos hδ_pos).le]
  have hA_inf : A.Infinite := by
    classical
    intro hfin
    let B : ℝ := ∑ i ∈ hfin.toFinset, max (dseq i) 0
    obtain ⟨nB, hnB⟩ := exists_nat_ge (B / (δ / 2) + 1)
    let n : ℕ := max N₁ nB
    have h1 := hA_sum n (le_max_left _ _)
    have h2 : ∑ i ∈ (Finset.Ico k₁ n).filter (· ∈ A), dseq i ≤ B :=
      (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hi ↦ hfin.mem_toFinset.2 (Finset.mem_filter.1 hi).2) fun _ _ _ ↦ le_max_right _ _)
    have h4 := mul_le_mul_of_nonneg_left
      (hnB.trans (Nat.cast_le.2 (le_max_right N₁ nB))) (half_pos hδ_pos).le
    field_simp [(half_pos hδ_pos).ne'] at h4; linarith
  let ℓ : ℕ → ℕ := Nat.nth (· ∈ A)
  have hℓ_mono : StrictMono ℓ := Nat.nth_strictMono hA_inf
  have hℓ_mem : ∀ j : ℕ, ℓ j ∈ A := Nat.nth_mem_of_infinite hA_inf
  have hℓ_ge : ∀ j : ℕ, k₁ ≤ ℓ j := fun j ↦ (hℓ_mem j).1
  have hℓ_gt : ∀ j : ℕ, c < Eseq (ℓ j) := fun j ↦ (hℓ_mem j).2
  have hblock_invP : ∀ j ≥ N₁, ∑ i ∈ Finset.Ioc (ℓ j) (ℓ (j + 1)), (Pseq i)⁻¹ ≤
      (2 / δ) * ((j : ℝ) + 1) * c⁻¹ ^ j := fun j hj ↦ by
    classical
    have hsub_A : (Finset.Ico k₁ (ℓ (j + 1))).filter (· ∈ A) ⊆ (Finset.range (j + 1)).image ℓ := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 (hℓ_mono.lt_iff_lt.1 (by
        dsimp only [ℓ]; rw [Nat.nth_count hi.2]; exact hi.1.2)), Nat.nth_count hi.2⟩
    have hsum_dr : (δ / 2) * (ℓ (j + 1) : ℝ) ≤ ∑ r ∈ Finset.range (j + 1), dseq (ℓ r) := by
      have h1 := hA_sum (ℓ (j + 1)) (hj.trans ((Nat.le_succ j).trans (hℓ_mono.id_le (j + 1))))
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub_A fun i hi _ ↦ by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hi; exact hd_nonneg (ℓ r) (hℓ_ge r)
      linarith [Finset.sum_image (f := dseq) (s := Finset.range (j + 1))
        fun _ _ _ _ hab ↦ hℓ_mono.injective hab]
    have h_exists_r0 : ∃ r₀ ∈ Finset.range (j + 1),
        (δ / 2) * (ℓ (j + 1) : ℝ) / ((j : ℝ) + 1) ≤ dseq (ℓ r₀) := by
      by_contra hnot_r; push Not at hnot_r
      have hlt_sum := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (Nat.succ_pos j)⟩ hnot_r
      have hconst : ∑ _ ∈ Finset.range (j + 1), (δ / 2) * (ℓ (j + 1) : ℝ) / ((j : ℝ) + 1) =
          (δ / 2) * (ℓ (j + 1) : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
        field_simp [show (j : ℝ) + 1 ≠ 0 by positivity]
      linarith
    obtain ⟨r₀, hr₀_mem, hr₀_lb⟩ := h_exists_r0
    have hℓj1_pos : 0 < (ℓ (j + 1) : ℝ) := by
      exact_mod_cast (Nat.succ_pos j).trans_le (hℓ_mono.id_le (j + 1))
    have hP_lb : ∀ i ∈ Finset.Ioc (ℓ j) (ℓ (j + 1)),
        ((δ / 2) * (ℓ (j + 1) : ℝ) / ((j : ℝ) + 1)) * c ^ j ≤ Pseq i := fun i hi ↦ by
      have hi_gt : ℓ j < i := (Finset.mem_Ioc.1 hi).1
      rw [hP_eq_prod i ((hℓ_ge j).trans hi_gt.le)]
      have hsub_img : (Finset.range (j + 1)).image ℓ ⊆ Finset.Ico k₁ i := fun m hm ↦ by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hm
        exact Finset.mem_Ico.2 ⟨hℓ_ge r,
          (hℓ_mono.monotone (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))).trans_lt hi_gt⟩
      have hprod1 : ∏ r ∈ Finset.range (j + 1), Eseq (ℓ r) ≤ ∏ m ∈ Finset.Ico k₁ i, Eseq m := by
        rw [← Finset.prod_image (f := Eseq) (fun _ _ _ _ hab ↦ hℓ_mono.injective hab)]
        exact real_prod_le_prod_of_subset_one_le hsub_img fun m hm ↦
          hE_ge_one m (Finset.mem_Ico.1 hm).1
      rw [← Finset.mul_prod_erase (Finset.range (j + 1)) (fun r ↦ Eseq (ℓ r)) hr₀_mem] at hprod1
      have hprod_erase : c ^ j ≤ ∏ r ∈ (Finset.range (j + 1)).erase r₀, Eseq (ℓ r) := by
        calc c ^ j = ∏ _ ∈ (Finset.range (j + 1)).erase r₀, c := by
              rw [Finset.prod_const, Finset.card_erase_of_mem hr₀_mem, Finset.card_range,
                Nat.add_sub_cancel]
          _ ≤ ∏ r ∈ (Finset.range (j + 1)).erase r₀, Eseq (ℓ r) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ (zero_lt_one.trans hc_gt).le)
                fun r _ ↦ (hℓ_gt r).le
      exact (mul_le_mul (by dsimp only [dseq] at hr₀_lb; linarith) hprod_erase (by positivity)
        (zero_le_one.trans (hE_ge_one (ℓ r₀) (hℓ_ge r₀)))).trans hprod1
    have hinv_sum : ∑ i ∈ Finset.Ioc (ℓ j) (ℓ (j + 1)), (Pseq i)⁻¹ ≤
        ∑ _ ∈ Finset.Ioc (ℓ j) (ℓ (j + 1)),
          ((2 / δ) * ((j : ℝ) + 1) / (ℓ (j + 1) : ℝ)) * c⁻¹ ^ j :=
      Finset.sum_le_sum fun i hi ↦ (inv_anti₀ (by positivity) (hP_lb i hi)).trans_eq (by
        rw [inv_pow]; field_simp [hδ_pos.ne', hℓj1_pos.ne', (zero_lt_one.trans hc_gt).ne'])
    rw [Finset.sum_const, nsmul_eq_mul] at hinv_sum
    have hcard_le : ((Finset.Ioc (ℓ j) (ℓ (j + 1))).card : ℝ) ≤ (ℓ (j + 1) : ℝ) := by
      exact_mod_cast (Nat.card_Ioc (ℓ j) (ℓ (j + 1))).symm ▸ Nat.sub_le _ _
    exact hinv_sum.trans ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq
      (by field_simp [hℓj1_pos.ne']))
  let C₀ : ℝ := ∑ i ∈ Finset.Ico k₁ (ℓ N₁ + 1), (Pseq i)⁻¹
  let S_inf : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) * c⁻¹ ^ j
  have hS_sum := summable_coe_add_one_mul_inv_pow hc_gt
  have hP_block_tel : ∀ s : ℕ, ∑ i ∈ Finset.Ico k₁ (ℓ (N₁ + s) + 1), (Pseq i)⁻¹ ≤
      C₀ + ∑ j ∈ Finset.Ico N₁ (N₁ + s), (2 / δ) * ((j : ℝ) + 1) * c⁻¹ ^ j := fun s ↦ by
    induction s with
    | zero => simp [C₀]
    | succ s ih =>
      have hsplit := Finset.sum_Ico_consecutive (fun i ↦ (Pseq i)⁻¹)
        ((hℓ_ge (N₁ + s)).trans (Nat.le_succ (ℓ (N₁ + s))))
        (Nat.succ_le_succ (hℓ_mono.monotone (Nat.le_succ (N₁ + s))))
      have hIoc : Finset.Ico (ℓ (N₁ + s) + 1) (ℓ (N₁ + s + 1) + 1) =
          Finset.Ioc (ℓ (N₁ + s)) (ℓ (N₁ + s + 1)) := by ext x; simp
      rw [← Nat.add_assoc, ← hsplit, hIoc, Finset.sum_Ico_succ_top (Nat.le_add_right N₁ s)]
      linarith [ih, hblock_invP (N₁ + s) (Nat.le_add_right N₁ s)]
  have hP_sum_bdd : ∀ n : ℕ, ∑ i ∈ Finset.Ico k₁ n, (Pseq i)⁻¹ ≤ C₀ + (2 / δ) * S_inf := fun n ↦ by
    have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right
      ((Nat.le_add_left n N₁).trans ((hℓ_mono.id_le (N₁ + n)).trans (Nat.le_succ _))))
      fun i hi _ ↦ inv_nonneg.2 (hP_pos i (Finset.mem_Ico.1 hi).1).le
    have htail : ∑ j ∈ Finset.Ico N₁ (N₁ + n), (2 / δ) * ((j : ℝ) + 1) * c⁻¹ ^ j ≤
        (2 / δ) * S_inf := by
      rw [show (∑ j ∈ Finset.Ico N₁ (N₁ + n), (2 / δ) * ((j : ℝ) + 1) * c⁻¹ ^ j) =
          (2 / δ) * ∑ j ∈ Finset.Ico N₁ (N₁ + n), ((j : ℝ) + 1) * c⁻¹ ^ j by
        rw [Finset.mul_sum]; simp_rw [mul_assoc]]
      exact mul_le_mul_of_nonneg_left
        (hS_sum.sum_le_tsum (Finset.Ico N₁ (N₁ + n)) fun _ _ ↦ by positivity) (by positivity)
    linarith [hsub_le, hP_block_tel n]
  let B := tSeq h k₁ + (M / deriv α (tSeq h k₁)) * (C₀ + (2 / δ) * S_inf)
  obtain ⟨N_top, hN_top⟩ := (ht_top.eventually (eventually_gt_atTop B)).exists_forall_of_atTop
  let n := max k₁ N_top
  have htel : tSeq h n - tSeq h k₁ = ∑ i ∈ Finset.Ico k₁ n, h i := by
    rw [← sum_Ico_tel (tSeq h) (le_max_left _ _)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [tSeq_succ]; ring
  have hsum_h := (Finset.sum_le_sum (s := Finset.Ico k₁ n) fun i hi ↦
    hh_le_invP i (Finset.mem_Ico.1 hi).1).trans_eq (Finset.mul_sum _ _ _).symm
  linarith [hN_top n (le_max_right _ _), htel, hsum_h,
    mul_le_mul_of_nonneg_left (hP_sum_bdd n) (div_nonneg hM_pos.le (hda_pos k₁ le_rfl).le)]

/-- **Main Theorem**: under bounded static stability domain `S`, monotone
$\dot{\alpha}$ on $(0, \infty)$, step-size stability condition `(ii)`, and spectral-radius
assumption `(iii)`, for every $\varepsilon > 0$ there are infinitely many indices $l$ with
$\alpha(t_l) \le (\mathrm{stabilityRadius}(S) + \varepsilon) l$. -/
theorem discretization_rate_bound {E E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ gHat : (E → ℝ) → E' → ℝ → E'} {yNum : (E → ℝ) → E' → ℕ → E'}
    {α : ℝ → ℝ} {h : ℕ → ℝ} {S : Set ℂ}
    (hα : IsTimeRescaling α)
    (hα_mono : MonotoneOn (deriv α) (Set.Ioi 0) ∨ AntitoneOn (deriv α) (Set.Ioi 0))
    (hgHat : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', gHat f y t = deriv α t • g₁ f y (α t))
    (hS : Bornology.IsBounded S) (hh_nonneg : ∀ k : ℕ, 0 ≤ h k)
    (ht_top : Tendsto (tSeq h) atTop atTop)
    (h_stab : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, ∀ k : ℕ, ∀ z ∈
      Dynamics.complexifiedSpectrum (vecFieldJacobian (gHat f) (yNum f y₀ k) (tSeq h k)),
      (h k : ℂ) * z ∈ S)
    (h_spec : ∀ ε₀ > 0, ∃ f ∈ ℱ, ∃ y₀ ∈ 𝒱, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      1 - ε₀ ≤ vecFieldSpectralRadius (g₁ f) (yNum f y₀ k) (α (tSeq h k))) :
    ∀ ε > 0, ∃ᶠ l in Filter.atTop, α (tSeq h l) ≤ (stabilityRadius S + ε) * (l : ℝ) := by
  intro ε hε
  rcases hα_mono with hmono | hanti
  · exact monotone_deriv_case_bound hα hmono hgHat hS hh_nonneg ht_top h_stab h_spec hε
  · obtain ⟨k₁, htk₁_pos, hk₁_step⟩ :=
      step_mul_deriv_le hα hgHat hS hh_nonneg ht_top h_stab h_spec hε
    have hα_tel : ∀ l ≥ k₁, α (tSeq h l) ≤ α (tSeq h k₁) +
        (stabilityRadius S + ε / 3) * (l : ℝ) := fun l hl ↦ by
      have h1 := (sum_Ico_tel (fun i ↦ α (tSeq h i)) hl).symm
      have h2 : ∑ i ∈ Finset.Ico k₁ l, (α (tSeq h (i + 1)) - α (tSeq h i)) ≤
          (stabilityRadius S + ε / 3) * ((l - k₁ : ℕ) : ℝ) :=
        (Finset.sum_le_sum fun i hi ↦ by
          have hti : 0 < tSeq h i := htk₁_pos.trans_le (tSeq_mono hh_nonneg (Finset.mem_Ico.1 hi).1)
          obtain ⟨c, hc_mem, hc_eq⟩ := alpha_step_mvt hα hh_nonneg hti
          exact (hc_eq.le.trans (mul_le_mul_of_nonneg_left
            (hanti hti (hti.trans_le hc_mem.1) hc_mem.1) (hh_nonneg i))).trans
            (hk₁_step i (Finset.mem_Ico.1 hi).1)).trans_eq
          (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm])
      have hnn := add_nonneg (stabilityRadius_nonneg S) (show 0 ≤ ε / 3 by positivity)
      have hsub : ((l - k₁ : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l k₁
      nlinarith
    obtain ⟨N, hN⟩ := exists_nat_ge (α (tSeq h k₁) / (2 * ε / 3))
    refine (Filter.eventually_atTop.2 ⟨max k₁ N, fun l hl ↦ ?_⟩).frequently
    have hcast : α (tSeq h k₁) ≤ (l : ℝ) * (2 * ε / 3) :=
      (div_le_iff₀ (by positivity)).1 (hN.trans (Nat.cast_le.2 ((le_max_right k₁ N).trans hl)))
    linarith [hα_tel l ((le_max_left k₁ N).trans hl)]

/-- Subsequential form of `discretization_rate_bound` extracting a strictly increasing sequence
`ℓ : ℕ → ℕ` with `α (tSeq h (ℓ j)) ≤ (stabilityRadius S + ε) * (ℓ j : ℝ)` for all `j`. -/
theorem discretization_rate_bound_subseq {E E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ gHat : (E → ℝ) → E' → ℝ → E'} {yNum : (E → ℝ) → E' → ℕ → E'}
    {α : ℝ → ℝ} {h : ℕ → ℝ} {S : Set ℂ}
    (hα : IsTimeRescaling α)
    (hα_mono : MonotoneOn (deriv α) (Set.Ioi 0) ∨ AntitoneOn (deriv α) (Set.Ioi 0))
    (hgHat : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', gHat f y t = deriv α t • g₁ f y (α t))
    (hS : Bornology.IsBounded S) (hh_nonneg : ∀ k : ℕ, 0 ≤ h k)
    (ht_top : Tendsto (tSeq h) atTop atTop)
    (h_stab : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, ∀ k : ℕ, ∀ z ∈
      Dynamics.complexifiedSpectrum (vecFieldJacobian (gHat f) (yNum f y₀ k) (tSeq h k)),
      (h k : ℂ) * z ∈ S)
    (h_spec : ∀ ε₀ > 0, ∃ f ∈ ℱ, ∃ y₀ ∈ 𝒱, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      1 - ε₀ ≤ vecFieldSpectralRadius (g₁ f) (yNum f y₀ k) (α (tSeq h k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : ℕ → ℕ, StrictMono ℓ ∧
      ∀ j : ℕ, α (tSeq h (ℓ j)) ≤ (stabilityRadius S + ε) * (ℓ j : ℝ) := by
  classical
  have hfreq := Filter.frequently_atTop.1
    (discretization_rate_bound hα hα_mono hgHat hS hh_nonneg ht_top h_stab h_spec ε hε)
  let step : ℕ → {l : ℕ // α (tSeq h l) ≤ (stabilityRadius S + ε) * (l : ℝ)} :=
    Nat.rec ⟨Classical.choose (hfreq 0), (Classical.choose_spec (hfreq 0)).2⟩
      fun _ prev ↦ ⟨Classical.choose (hfreq (prev.1 + 1)),
        (Classical.choose_spec (hfreq (prev.1 + 1))).2⟩
  exact ⟨fun j ↦ (step j).1, strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hfreq ((step j).1 + 1))).1, fun j ↦ (step j).2⟩

end MainTheorem

/-! ### 3. Remark `\eqref{asm5-1}`–`\eqref{asm5-2}`: deriving `(iii)` from `1`-essentiality -/

section RemarkEssential

/-- Remark `\eqref{asm5-1}`: if `g₁` is `1`-essential on `ℱ × 𝒱`, `g₁` and `gHat` are
well-posed, `gHat` is the `α`-rescaling of `g₁`, and `tSeq h → ∞`, then for every `ε₀ > 0` there
exist `f ∈ ℱ`, `y₀ ∈ 𝒱`, and `k₀` such that the continuous solution along `tSeq h k` satisfies
`1 - ε₀ ≤ vecFieldSpectralRadius (g₁ f) (solHat f y₀ (tSeq h k)) (α (tSeq h k))` for all
`k ≥ k₀`. -/
theorem continuous_spectralRadius_ge_of_isEssential
    {E E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ gHat sol₁ solHat : (E → ℝ) → E' → ℝ → E'}
    {α : ℝ → ℝ} {h : ℕ → ℝ}
    (hEss : IsEssentialDynamics ℱ 𝒱 g₁ sol₁ 1)
    (hw₁ : IsWellPosedOn ℱ 𝒱 g₁ sol₁) (hwHat : IsWellPosedOn ℱ 𝒱 gHat solHat)
    (hα : IsTimeRescaling α)
    (hgHat : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', gHat f y t = deriv α t • g₁ f y (α t))
    (ht_top : Tendsto (tSeq h) atTop atTop) :
    ∀ ε₀ > 0, ∃ f ∈ ℱ, ∃ y₀ ∈ 𝒱, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      1 - ε₀ ≤ vecFieldSpectralRadius (g₁ f) (solHat f y₀ (tSeq h k)) (α (tSeq h k)) := by
  intro ε₀ hε₀; rw [isEssentialDynamics_def] at hEss
  let ε' : ℝ := min (ε₀ / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε₀) (by norm_num)
  have hε'_lt : ε' < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hsup : ENNReal.ofReal (1 - ε') < ⨆ p ∈ convergingDomain ℱ 𝒱 g₁ sol₁,
      Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g₁ p.1) (sol₁ p.1 p.2 t) t))
        Filter.atTop := by
    rw [hEss.2.2.2, ENNReal.ofReal_one, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith)
  obtain ⟨p, hp_lt⟩ := lt_iSup_iff.1 hsup
  obtain ⟨hp_mem, hp_limsup⟩ := lt_iSup_iff.1 hp_lt
  obtain ⟨hf, hy₀, l, hl⟩ := mem_convergingDomain_iff.1 hp_mem
  have hl_enn : Tendsto
      (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g₁ p.1) (sol₁ p.1 p.2 t) t))
      Filter.atTop (𝓝 (ENNReal.ofReal l)) := (ENNReal.continuous_ofReal.tendsto l).comp hl
  rw [hl_enn.limsup_eq] at hp_limsup
  have hl_gt : 1 - ε' < l := by
    by_contra hle; push Not at hle
    exact (hp_limsup.trans_le (ENNReal.ofReal_le_ofReal hle)).false
  obtain ⟨T, hT⟩ := (hl.eventually_const_lt (by linarith : 1 - ε₀ < l)).exists_forall_of_atTop
  obtain ⟨k_T, hk_T⟩ :=
    ((hα.tendsto_atTop.comp ht_top).eventually (eventually_ge_atTop T)).exists_forall_of_atTop
  obtain ⟨k_nn, hk_nn⟩ := (ht_top.eventually (eventually_ge_atTop (0 : ℝ))).exists_forall_of_atTop
  refine ⟨p.1, hf, p.2, hy₀, max k_T k_nn, fun k hk ↦ ?_⟩
  rw [sol_eq_comp_timeRescaling hwHat hw₁ hα hgHat hf hy₀
    (hk_nn k ((le_max_right k_T k_nn).trans hk))]
  exact (hT (α (tSeq h k)) (hk_T k ((le_max_left k_T k_nn).trans hk))).le

/-- Combined Remark `\eqref{asm5-1}`–`\eqref{asm5-2}` and Theorem `\label{thm}`: when `g₁` is
`1`-essential and the discrete-continuous spectral-radius discrepancy `\eqref{asm5-2}` holds,
condition `(iii)` follows and the discretization rate bound holds. -/
theorem discretization_rate_bound_of_essential
    {E E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ gHat sol₁ solHat : (E → ℝ) → E' → ℝ → E'} {yNum : (E → ℝ) → E' → ℕ → E'}
    {α : ℝ → ℝ} {h : ℕ → ℝ} {S : Set ℂ}
    (hEss : IsEssentialDynamics ℱ 𝒱 g₁ sol₁ 1)
    (hw₁ : IsWellPosedOn ℱ 𝒱 g₁ sol₁) (hwHat : IsWellPosedOn ℱ 𝒱 gHat solHat)
    (hα : IsTimeRescaling α)
    (hα_mono : MonotoneOn (deriv α) (Set.Ioi 0) ∨ AntitoneOn (deriv α) (Set.Ioi 0))
    (hgHat : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', gHat f y t = deriv α t • g₁ f y (α t))
    (hS : Bornology.IsBounded S) (hh_nonneg : ∀ k : ℕ, 0 ≤ h k)
    (ht_top : Tendsto (tSeq h) atTop atTop)
    (h_stab : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, ∀ k : ℕ, ∀ z ∈
      Dynamics.complexifiedSpectrum (vecFieldJacobian (gHat f) (yNum f y₀ k) (tSeq h k)),
      (h k : ℂ) * z ∈ S)
    (h_discr_gap : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, ∀ ε₁ > 0, ∃ k₁ : ℕ, ∀ k ≥ k₁,
      vecFieldSpectralRadius (g₁ f) (solHat f y₀ (tSeq h k)) (α (tSeq h k)) -
        vecFieldSpectralRadius (g₁ f) (yNum f y₀ k) (α (tSeq h k)) ≤ ε₁) :
    ∀ ε > 0, ∃ᶠ l in Filter.atTop, α (tSeq h l) ≤ (stabilityRadius S + ε) * (l : ℝ) := by
  have h_spec : ∀ ε₀ > 0, ∃ f ∈ ℱ, ∃ y₀ ∈ 𝒱, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      1 - ε₀ ≤ vecFieldSpectralRadius (g₁ f) (yNum f y₀ k) (α (tSeq h k)) := fun ε₀ hε₀ ↦ by
    obtain ⟨f, hf, y₀, hy₀, k₀, hk₀⟩ := continuous_spectralRadius_ge_of_isEssential
      hEss hw₁ hwHat hα hgHat ht_top (ε₀ / 2) (half_pos hε₀)
    obtain ⟨k₁, hk₁⟩ := h_discr_gap f hf y₀ hy₀ (ε₀ / 2) (half_pos hε₀)
    exact ⟨f, hf, y₀, hy₀, max k₀ k₁, fun k hk ↦ by
      linarith [hk₀ k ((le_max_left k₀ k₁).trans hk), hk₁ k ((le_max_right k₀ k₁).trans hk)]⟩
  exact discretization_rate_bound hα hα_mono hgHat hS hh_nonneg ht_top h_stab h_spec

end RemarkEssential

/-! ### 4. Section 3 toy examples and Appendix A -/

section ExamplesAndAppendix

/-- The explicit curve `t ↦ x₀ * Real.exp (-lam * t)` solves the 1D quadratic gradient flow
$\dot{x} = -\lambda x$ with $x(0) = x_0$. -/
theorem isOdeSolution_gradFlow_oneD (lam x₀ : ℝ) :
    IsOdeSolution (fun z _ ↦ -lam * z) x₀ (fun t ↦ x₀ * Real.exp (-lam * t)) := by
  rw [isOdeSolution_iff]
  refine ⟨by simp, (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).continuousWithinAt, fun t _ ↦ ?_⟩
  have h2 := ((by simpa using (hasDerivAt_id t).const_mul (-lam) :
    HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t).exp).const_mul x₀
  rw [show x₀ * (Real.exp (-lam * t) * (-lam)) = -lam * (x₀ * Real.exp (-lam * t)) by ring] at h2
  exact h2.hasDerivWithinAt

/-- Appendix `\label{app:rates_ie}` (gradient flow): every ODE solution `y` of
$\dot{x} = -\lambda x$, $x(0) = x_0$ equals `x₀ * Real.exp (-lam * t)` for `t ≥ 0`, and for
`0 ≤ μ ≤ lam` satisfies `(lam / 2) * (y t)^2 ≤ Real.exp (-2 * μ * t) * (lam / 2 * x₀^2)`. -/
theorem gradFlow_oneD_quadratic_rate {μ lam x₀ : ℝ} {y : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hlam : μ ≤ lam)
    (hy : IsOdeSolution (fun z _ ↦ -lam * z) x₀ y) {t : ℝ} (ht : 0 ≤ t) :
    y t = x₀ * Real.exp (-lam * t) ∧
      lam / 2 * (y t) ^ 2 ≤ Real.exp (-2 * μ * t) * (lam / 2 * x₀ ^ 2) := by
  obtain ⟨hy0, hy_cont, hy_int⟩ := isOdeSolution_iff.1 hy
  let w : ℝ → ℝ := fun s ↦ y s * Real.exp (lam * s)
  have hy_eq : y t = x₀ * Real.exp (-lam * t) := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [hy0]
    · have hy_cont' : ContinuousOn y (Set.Icc 0 t) := fun s hs ↦ by
        rcases (hs.1 : 0 ≤ s).eq_or_lt with rfl | hs_pos
        · exact hy_cont.mono Set.Icc_subset_Ici_self
        · exact ((hy_int s hs_pos).hasDerivAt (Ioi_mem_nhds hs_pos)).continuousAt.continuousWithinAt
      have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
        hy_cont'.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hw_diff : DifferentiableOn ℝ w (Set.Ioo 0 t) := fun s hs ↦
        (((hy_int s hs.1).hasDerivAt (Ioi_mem_nhds hs.1)).differentiableAt.mul
          (Real.differentiableAt_exp.comp s
            (differentiableAt_id.const_mul lam))).differentiableWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope w ht_pos hw_cont hw_diff
      have hde : HasDerivAt (fun u : ℝ ↦ Real.exp (lam * u)) (Real.exp (lam * c) * lam) c := by
        simpa using ((hasDerivAt_id c).const_mul lam).exp
      have hdw : HasDerivAt w 0 c := by
        have hm := ((hy_int c hc_mem.1).hasDerivAt (Ioi_mem_nhds hc_mem.1)).mul hde
        rw [show (-lam * y c) * Real.exp (lam * c) + y c * (Real.exp (lam * c) * lam) = 0
          by ring] at hm
        exact hm
      rw [hdw.deriv, sub_zero] at hc_eq
      have hmul : y t * Real.exp (lam * t) = x₀ :=
        (sub_eq_zero.1 ((div_eq_zero_iff.1 hc_eq.symm).resolve_right ht_pos.ne')).trans
          (by simp [w, hy0])
      rw [← hmul, mul_assoc, ← Real.exp_add, show lam * t + -lam * t = 0 by ring,
        Real.exp_zero, mul_one]
  refine ⟨hy_eq, ?_⟩
  have hsq : (Real.exp (-lam * t)) ^ 2 = Real.exp (-2 * lam * t) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [hy_eq, show lam / 2 * (x₀ * Real.exp (-lam * t)) ^ 2 =
    Real.exp (-2 * lam * t) * (lam / 2 * x₀ ^ 2) by rw [mul_pow, hsq]; ring]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith))
    (mul_nonneg (by linarith) (sq_nonneg x₀))

/-- Closed-form iterate formula `x k = (1 - h * lam) ^ k * x₀` for 1D steepest descent. -/
theorem steepestDescent_oneD_eq {h lam x₀ : ℝ} {x : ℕ → ℝ}
    (hx₀ : x 0 = x₀) (hx : ∀ k : ℕ, x (k + 1) = x k - h * lam * x k) (k : ℕ) :
    x k = (1 - h * lam) ^ k * x₀ := by
  induction k with | zero => simp [hx₀] | succ k ih => rw [hx k, ih, pow_succ']; ring

/-- Appendix `\label{app:rates_ie}` (steepest descent): with step size `h = 2 / (L + μ)` for
`0 < μ ≤ L` and `lam ∈ [μ, L]`, `x_k = (1 - h * lam)^k * x₀` achieves contraction factor
`(L - μ) / (L + μ) = 1 - 2 * μ / (L + μ)` and energy decay bounded by
`(1 - 2 * μ / (L + μ)) ^ (2 * k) * (lam / 2 * x₀ ^ 2)` and
`Real.exp (-4 * μ * k / (L + μ)) * (lam / 2 * x₀ ^ 2)`. -/
theorem steepestDescent_oneD_quadratic_rate {μ L lam x₀ : ℝ} {x : ℕ → ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hlam : lam ∈ Set.Icc μ L)
    (hx₀ : x 0 = x₀) (hx : ∀ k : ℕ, x (k + 1) = x k - (2 / (L + μ)) * lam * x k) (k : ℕ) :
    x k = (1 - 2 / (L + μ) * lam) ^ k * x₀ ∧
      (L - μ) / (L + μ) = 1 - 2 * μ / (L + μ) ∧
      lam / 2 * (x k) ^ 2 ≤ (1 - 2 * μ / (L + μ)) ^ (2 * k) * (lam / 2 * x₀ ^ 2) ∧
      (1 - 2 * μ / (L + μ)) ^ (2 * k) * (lam / 2 * x₀ ^ 2) ≤
        Real.exp (-4 * μ * (k : ℝ) / (L + μ)) * (lam / 2 * x₀ ^ 2) := by
  have hLμ : 0 < L + μ := by linarith
  have hxeq := steepestDescent_oneD_eq hx₀ hx k
  have hratio : (L - μ) / (L + μ) = 1 - 2 * μ / (L + μ) := by field_simp [hLμ.ne']; ring
  have habs : |1 - 2 / (L + μ) * lam| ≤ 1 - 2 * μ / (L + μ) := by
    rw [abs_le, show -(1 - 2 * μ / (L + μ)) = 1 - 2 / (L + μ) * L by
      field_simp [hLμ.ne']; ring]
    have hmul : 2 * μ / (L + μ) ≤ 2 / (L + μ) * lam := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlam.1 (by norm_num)) hLμ.le
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hlam.2 (by positivity : 0 ≤ 2 / (L + μ))],
      by linarith⟩
  have hcoef_nn : 0 ≤ lam / 2 * x₀ ^ 2 := mul_nonneg (by linarith [hlam.1]) (sq_nonneg x₀)
  have hpow_le : (1 - 2 / (L + μ) * lam) ^ (2 * k) ≤ (1 - 2 * μ / (L + μ)) ^ (2 * k) := by
    rw [pow_mul, pow_mul, ← sq_abs]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) habs 2) k
  have hrate1 : lam / 2 * (x k) ^ 2 ≤ (1 - 2 * μ / (L + μ)) ^ (2 * k) * (lam / 2 * x₀ ^ 2) := by
    rw [hxeq, show lam / 2 * ((1 - 2 / (L + μ) * lam) ^ k * x₀) ^ 2 =
      (1 - 2 / (L + μ) * lam) ^ (2 * k) * (lam / 2 * x₀ ^ 2) by
      rw [mul_pow, ← pow_mul, mul_comm k 2]; ring]
    exact mul_le_mul_of_nonneg_right hpow_le hcoef_nn
  have hexp_step : 1 - 2 * μ / (L + μ) ≤ Real.exp (-2 * μ / (L + μ)) := by
    rw [show -2 * μ / (L + μ) = -(2 * μ / (L + μ)) by ring]
    linarith [Real.add_one_le_exp (-(2 * μ / (L + μ)))]
  have hexp_pow : (1 - 2 * μ / (L + μ)) ^ (2 * k) ≤ Real.exp (-4 * μ * (k : ℝ) / (L + μ)) := by
    refine (pow_le_pow_left₀ (hratio ▸ div_nonneg (sub_nonneg.2 hμL) hLμ.le)
      hexp_step (2 * k)).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  exact ⟨hxeq, hratio, hrate1, mul_le_mul_of_nonneg_right hexp_pow hcoef_nn⟩

/-- Real intersection of the explicit Euler stability region with `ℝ` is `[-2, 0]`. -/
theorem explicitEuler_stabilityRegion_real_iff (x : ℝ) :
    (x : ℂ) ∈ Dahlquist.stabilityRegion (fun z ↦ 1 + z) ↔ x ∈ Set.Icc (-2 : ℝ) 0 := by
  rw [Dahlquist.mem_stabilityRegion_iff, show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_le, Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma norm_le_two_of_mem_euler {u : ℂ}
    (hu : u ∈ Dahlquist.stabilityRegion (fun z ↦ 1 + z)) : ‖u‖ ≤ 2 := by
  rw [Dahlquist.mem_stabilityRegion_iff] at hu
  calc ‖u‖ = ‖(1 + u) - 1‖ := by ring_nf
    _ ≤ ‖1 + u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by simpa using add_le_add_left hu 1
    _ = 2 := by norm_num

/-- The stability region `Dahlquist.stabilityRegion (fun z ↦ 1 + z)` of explicit Euler is
bounded. -/
theorem isBounded_explicitEuler_stabilityRegion :
    Bornology.IsBounded (Dahlquist.stabilityRegion (fun z ↦ 1 + z)) :=
  Metric.isBounded_iff.2 ⟨4, fun z hz w hw ↦ by
    linarith [dist_le_norm_add_norm z w, norm_le_two_of_mem_euler hz, norm_le_two_of_mem_euler hw]⟩

/-- The stability radius of explicit Euler is `2`. -/
theorem stabilityRadius_explicitEuler :
    stabilityRadius (Dahlquist.stabilityRegion (fun z ↦ 1 + z)) = 2 := by
  refine le_antisymm (stabilityRadius_le_of_forall_mem (by norm_num) fun _ ↦
    norm_le_two_of_mem_euler) ?_
  have hmem : ((-2 : ℝ) : ℂ) ∈ Dahlquist.stabilityRegion (fun z ↦ 1 + z) :=
    (explicitEuler_stabilityRegion_real_iff (-2)).2 ⟨le_rfl, by norm_num⟩
  simpa [Complex.norm_real] using
    norm_le_stabilityRadius_of_mem isBounded_explicitEuler_stabilityRegion hmem

/-- Section 3 linear time-rescaling `t = r * τ` (`r > 0`) under explicit Euler: stability across
`λ ∈ [μ, L]` enforces `0 ≤ h k ≤ 2 / (r * L)`, `tSeq h k ≤ 2 * k / (r * L)`,
`r * tSeq h k ≤ 2 * k / L`, and `Real.exp (-4 * μ * k / L) ≤ Real.exp (-2 * r * μ * tSeq h k)`. -/
theorem linearRescaled_euler_bound {μ L r : ℝ} {h : ℕ → ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hr : 0 < r)
    (hstab : ∀ lam ∈ Set.Icc μ L, ∀ k : ℕ,
      (h k : ℂ) * ((-r * lam : ℝ) : ℂ) ∈ Dahlquist.stabilityRegion (fun z ↦ 1 + z))
    (k : ℕ) :
    0 ≤ h k ∧ h k ≤ 2 / (r * L) ∧ tSeq h k ≤ 2 * (k : ℝ) / (r * L) ∧
      r * tSeq h k ≤ 2 * (k : ℝ) / L ∧
      Real.exp (-4 * μ * (k : ℝ) / L) ≤ Real.exp (-2 * r * μ * tSeq h k) := by
  have hL_pos : 0 < L := hμ.trans_le hμL
  have hmem_L : ∀ i : ℕ, h i * (-r * L) ∈ Set.Icc (-2 : ℝ) 0 := fun i ↦ by
    have hs := hstab L ⟨hμL, le_rfl⟩ i
    rw [← Complex.ofReal_mul] at hs; exact (explicitEuler_stabilityRegion_real_iff _).1 hs
  have hh_nonneg : ∀ i : ℕ, 0 ≤ h i := fun i ↦ by nlinarith [(hmem_L i).2, mul_pos hr hL_pos]
  have hh_le : ∀ i : ℕ, h i ≤ 2 / (r * L) := fun i ↦
    (le_div_iff₀ (mul_pos hr hL_pos)).2 (by linarith [(hmem_L i).1])
  have ht_le : tSeq h k ≤ 2 * (k : ℝ) / (r * L) := by
    rw [tSeq_apply]
    exact (Finset.sum_le_sum fun i _ ↦ hh_le i).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  have hrt_le : r * tSeq h k ≤ 2 * (k : ℝ) / L :=
    (mul_le_mul_of_nonneg_left ht_le hr.le).trans_eq (by field_simp [hr.ne', hL_pos.ne'])
  have hexp : Real.exp (-4 * μ * (k : ℝ) / L) ≤ Real.exp (-2 * r * μ * tSeq h k) :=
    Real.exp_le_exp.2 (by
      have hmul := neg_le_neg (mul_le_mul_of_nonneg_left hrt_le (show 0 ≤ 2 * μ by positivity))
      linarith [show -(2 * μ * (r * tSeq h k)) = -2 * r * μ * tSeq h k by ring,
        show -(2 * μ * (2 * (k : ℝ) / L)) = -4 * μ * (k : ℝ) / L by ring])
  exact ⟨hh_nonneg k, hh_le k, ht_le, hrt_le, hexp⟩

/-- Section 3 polynomial time-rescaling `t = τ ^ p` (`p > 1`) under explicit Euler: stability at
`λ ∈ [μ, L]` gives `p * (tSeq h k) ^ (p - 1) * L * h k ≤ 2` for all `k`, and for every `ε > 0`,
eventually `(tSeq h k) ^ p ≤ (2 / L + ε) * k` and
`Real.exp (-(4 * μ / L + 2 * μ * ε) * k) ≤ Real.exp (-2 * μ * (tSeq h k) ^ p)`. -/
theorem polyRescaled_euler_bound {μ L p : ℝ} {h : ℕ → ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hp : 1 < p) (hh_nonneg : ∀ k : ℕ, 0 ≤ h k)
    (hstab : ∀ lam ∈ Set.Icc μ L, ∀ k : ℕ,
      (h k : ℂ) * ((-p * (tSeq h k) ^ (p - 1) * lam : ℝ) : ℂ) ∈
        Dahlquist.stabilityRegion (fun z ↦ 1 + z)) :
    (∀ k : ℕ, p * (tSeq h k) ^ (p - 1) * L * h k ≤ 2) ∧
      ∀ ε > 0, ∀ᶠ k in Filter.atTop,
        (tSeq h k) ^ p ≤ (2 / L + ε) * (k : ℝ) ∧
          Real.exp (-(4 * μ / L + 2 * μ * ε) * (k : ℝ)) ≤
            Real.exp (-2 * μ * (tSeq h k) ^ p) := by
  have hL_pos : 0 < L := hμ.trans_le hμL
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hstep : ∀ k : ℕ, p * (tSeq h k) ^ (p - 1) * L * h k ≤ 2 := fun k ↦ by
    have hs := hstab L ⟨hμL, le_rfl⟩ k
    rw [← Complex.ofReal_mul] at hs; linarith [((explicitEuler_stabilityRegion_real_iff _).1 hs).1]
  refine ⟨hstep, fun ε hε ↦ ?_⟩
  have hpos_den : 0 < 2 / L + ε := add_pos (div_pos zero_lt_two hL_pos) hε
  have hmain : ∀ᶠ k in Filter.atTop, (tSeq h k) ^ p ≤ (2 / L + ε) * (k : ℝ) := by
    by_cases hbdd : BddAbove (Set.range (tSeq h))
    · obtain ⟨B, hB⟩ := hbdd; obtain ⟨N, hN⟩ := exists_nat_ge (B ^ p / (2 / L + ε))
      refine Filter.eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
      have htk_le := Real.rpow_le_rpow (tSeq_nonneg hh_nonneg k) (hB ⟨k, rfl⟩) hp_pos.le
      have hBk : B ^ p ≤ (k : ℝ) * (2 / L + ε) :=
        (div_le_iff₀ hpos_den).1 (hN.trans (Nat.cast_le.2 hk))
      linarith [mul_comm (k : ℝ) (2 / L + ε)]
    · have ht_top : Tendsto (tSeq h) atTop atTop :=
        Filter.tendsto_atTop_atTop.2 fun b ↦ by
          by_contra hnot; exact hbdd ⟨b, fun y ⟨k, hy⟩ ↦ hy ▸ by
            by_contra hgt; push Not at hgt
            exact hnot ⟨k, fun m hm ↦ hgt.le.trans (tSeq_mono hh_nonneg hm)⟩⟩
      have hpow_one :
          Tendsto (fun k ↦ (1 + 2 / (p * L * (tSeq h k) ^ p)) ^ (p - 1)) atTop (𝓝 1) := by
        have hmul_top : Tendsto (fun k ↦ p * L * (tSeq h k) ^ p) atTop atTop :=
          ((tendsto_rpow_atTop hp_pos).comp ht_top).const_mul_atTop (mul_pos hp_pos hL_pos)
            |>.congr fun _ ↦ rfl
        simpa using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hmul_top
          (a := (2 : ℝ)))).rpow tendsto_const_nhds (Or.inl (show (1 : ℝ) + 0 ≠ 0 by norm_num))
      have htarget : 1 < 1 + L * (ε / 2) / 2 := by linarith [mul_pos hL_pos (half_pos hε)]
      obtain ⟨k₁, hk₁⟩ := (hpow_one.eventually_lt_const htarget).exists_forall_of_atTop
      obtain ⟨k₂, hk₂⟩ := (ht_top.eventually (eventually_ge_atTop (1 : ℝ))).exists_forall_of_atTop
      let k₀ : ℕ := max k₁ k₂
      have hstep_pow : ∀ k ≥ k₀, (tSeq h (k + 1)) ^ p - (tSeq h k) ^ p ≤ 2 / L + ε / 2 := by
        intro k hk
        have htk_pos : 0 < tSeq h k := zero_lt_one.trans_le (hk₂ k ((le_max_right k₁ k₂).trans hk))
        rcases (hh_nonneg k).eq_or_lt with hk0 | hk_pos
        · rw [tSeq_succ, ← hk0, add_zero, sub_self]; positivity
        · have hlt : tSeq h k < tSeq h (k + 1) := by rw [tSeq_succ]; linarith
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun τ : ℝ ↦ τ ^ p) hlt
            (Real.continuous_rpow_const hp_pos.le).continuousOn fun x hx ↦
              (Real.differentiableAt_rpow_const_of_ne p
                (htk_pos.trans hx.1).ne').differentiableWithinAt
          have hc_pos : 0 < c := htk_pos.trans hc_mem.1
          rw [show tSeq h (k + 1) - tSeq h k = h k by rw [tSeq_succ]; ring,
            (Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne')).deriv] at hc_eq
          have h1 : (tSeq h (k + 1)) ^ p - (tSeq h k) ^ p ≤
              h k * (p * (tSeq h (k + 1)) ^ (p - 1)) := by
            rw [show (tSeq h (k + 1)) ^ p - (tSeq h k) ^ p = h k * (p * c ^ (p - 1)) by
              rw [hc_eq, mul_div_cancel₀ _ hk_pos.ne']]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hc_pos.le hc_mem.2.le (sub_nonneg.2 hp.le)) hp_pos.le)
              (hh_nonneg k)
          have hfac : (tSeq h (k + 1)) ^ (p - 1) =
              (tSeq h k) ^ (p - 1) * (1 + h k / tSeq h k) ^ (p - 1) := by
            rw [show tSeq h (k + 1) = tSeq h k * (1 + h k / tSeq h k) by
              rw [tSeq_succ]; field_simp [htk_pos.ne'], Real.mul_rpow htk_pos.le (by positivity)]
          have hratio_h : h k / tSeq h k ≤ 2 / (p * L * (tSeq h k) ^ p) := by
            have htp : (tSeq h k) ^ (p - 1) * tSeq h k = (tSeq h k) ^ p := by
              rw [Real.rpow_sub_one htk_pos.ne', div_mul_cancel₀ _ htk_pos.ne']
            rw [div_le_div_iff₀ htk_pos (by positivity)]
            calc h k * (p * L * (tSeq h k) ^ p)
                = (p * (tSeq h k) ^ (p - 1) * L * h k) * tSeq h k := by rw [← htp]; ring
              _ ≤ 2 * tSeq h k := mul_le_mul_of_nonneg_right (hstep k) htk_pos.le
          have hpow_fac := (Real.rpow_le_rpow (by positivity) (add_le_add_right hratio_h 1)
            (sub_nonneg.2 hp.le)).trans (hk₁ k ((le_max_left k₁ k₂).trans hk)).le
          rw [show h k * (p * (tSeq h (k + 1)) ^ (p - 1)) =
            (p * (tSeq h k) ^ (p - 1) * L * h k) / L * (1 + h k / tSeq h k) ^ (p - 1) by
            rw [hfac]; field_simp [hL_pos.ne']] at h1
          exact h1.trans ((mul_le_mul ((div_le_div_iff_of_pos_right hL_pos).2 (hstep k)) hpow_fac
            (by positivity) (by positivity)).trans_eq (by field_simp [hL_pos.ne']))
      obtain ⟨N, hN⟩ := exists_nat_ge ((tSeq h k₀) ^ p / (ε / 2))
      refine Filter.eventually_atTop.2 ⟨max k₀ N, fun k hk ↦ ?_⟩
      have htel : (tSeq h k) ^ p - (tSeq h k₀) ^ p ≤ (2 / L + ε / 2) * ((k - k₀ : ℕ) : ℝ) := by
        rw [← sum_Ico_tel (fun i ↦ (tSeq h i) ^ p) ((le_max_left k₀ N).trans hk)]
        exact (Finset.sum_le_sum fun i hi ↦ hstep_pow i (Finset.mem_Ico.1 hi).1).trans_eq
          (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm])
      have hsub : ((k - k₀ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k k₀
      have hpos2 : 0 ≤ 2 / L + ε / 2 := by positivity
      have hNk : (tSeq h k₀) ^ p ≤ (k : ℝ) * (ε / 2) :=
        (div_le_iff₀ (half_pos hε)).1 (hN.trans (Nat.cast_le.2 ((le_max_right k₀ N).trans hk)))
      nlinarith
  exact hmain.mono fun k hk ↦ ⟨hk, Real.exp_le_exp.2 (by
    have hmul := neg_le_neg (mul_le_mul_of_nonneg_left hk (show 0 ≤ 2 * μ by positivity))
    linarith [show -(2 * μ * ((2 / L + ε) * (k : ℝ))) = -(4 * μ / L + 2 * μ * ε) * (k : ℝ)
      by ring, show -(2 * μ * (tSeq h k) ^ p) = -2 * μ * (tSeq h k) ^ p by ring])⟩

end ExamplesAndAppendix

end Papers.arxiv_2512_23317
