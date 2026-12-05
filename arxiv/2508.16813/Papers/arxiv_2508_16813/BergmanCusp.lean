module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingrong Huang, Stephen Lester, Igor
   Wigman, Nadav Yesha, "On the supremum of random cusp forms", arXiv:2508.16813v1,
   https://arxiv.org/abs/2508.16813v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.BergmanReproducing
public import Papers.arxiv_2508_16813.Setup
public import Papers.arxiv_2508_16813.IncompleteGammaSum

import PaperLib.NumberTheory.Automorphic.HyperbolicLattice.ModularGroupCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Near-Cusp Analysis of the Bergman Kernel, Steiner's Global Bound, and Variance Estimates

This module analyzes the Petersson-normalized weight-$k$ Bergman kernel $R_k(z, z)$ and the
diagonal covariance kernel $r_k(z, z)$ of random level-one cusp forms near the cusp at infinity:
parabolic Fourier approximation for $\mathrm{Im}\, z \ge 2$, exponential decay and fluctuation
bounds on $\mathcal{D}$, Steiner's global $O(k^{3/4} \|f\|_2)$ supremum bound, and uniform
variance estimates for $\mathbb{E}[|h_k(z)|^2] = r_k(z, z)$.

## Main declarations

* `normBergmanKernel_diag_parabolic_approx`, `normBergmanKernel_diag_parabolic_approx_gamma`
* `thm_nearthecusp_i`, `thm_nearthecusp_ii`, `thm_nearthecusp_iii_low`, `thm_nearthecusp_iii_high`
* `normBergmanKernel_diag_le_mul_sqrt`, `norm_weighted_le_mul_rpow_peterssonNorm`
* `supNormOn_univ_normalizedCuspForm_le_mul_rpow`, `supNormOn_fd_normalizedCuspForm_le_mul_rpow`
* `prop_nearthecusp_i`, `prop_nearthecusp_ii`, `prop_nearthecusp_iii_low`,
  `prop_nearthecusp_iii_high`, `exists_fd_covarKernel_ge_mul_sqrt`

## Source correspondence

Formalizes `\label{lem:transform}`, and `\label{eq:var >> k^1/2}` from
`random_mod_forms_sup24b.tex` (`arXiv:2508.16813v1`).

## Formalization Notes

In `\label{lem:transform}` (`\label{eq:cleanR}` and `\label{eq:cleanRerror}`), the non-parabolic
remainder $O((1 + 9 y^2 / 64)^{-k/2 + 2} y)$ for $y \ge 2$ is simplified to
$O((1 + y / 3)^{-k + 5})$. At $y = 2$, $1 + 9 \cdot 2^2 / 64 = 25 / 16 < 25 / 9 = (1 + 2 / 3)^2$,
so $(1 + y / 3)^{-k + 5}$ decays strictly faster as $k \to \infty$ than the non-parabolic terms at
$z = 2i$. Replacing $y / 3$ by $y / 8$ gives $(1 + y / 8)^2 = 1 + y / 4 + y^2 / 64 \le
1 + 9 y^2 / 64$ for all $y \ge 2$, yielding the sharp remainder $O((1 + y / 8)^{-k + 5})$ while
preserving $O(e^{-k / 37})$ in `\label{thm:nearthecusp}` since $(1 + 2 / 8)^{-1} = 4 / 5 <
e^{-1 / 37}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16813

open Complex MeasureTheory Metric Real Set
open UpperHalfPlane hiding I
open PaperLib
open scoped MatrixGroups ModularForm Topology

/-! ### 1. Parabolic Approximation of `R_k(z, z)` (`lem:transform`) -/

section ParabolicApprox

private lemma sl2z_parabolic_entries {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) :
    (γ 0 0 = 1 ∧ γ 1 1 = 1) ∨ (γ 0 0 = -1 ∧ γ 1 1 = -1) := by
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
  exact Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet

private lemma sl2z_eq_T_zpow_of_entries {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) (ha : γ 0 0 = 1)
    (hd : γ 1 1 = 1) : γ = ModularGroup.T ^ (γ 0 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hc, ha, hd]

private lemma sl2z_eq_neg_T_zpow_of_entries {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) (ha : γ 0 0 = -1)
    (hd : γ 1 1 = -1) : γ = -(ModularGroup.T ^ (-γ 0 1)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hc, ha, hd]

private def parabolicEquiv : ℤ ⊕ ℤ ≃ {γ : SL(2, ℤ) // γ 1 0 = 0} where
  toFun := Sum.elim
    (fun n ↦ ⟨ModularGroup.T ^ n, by simp [ModularGroup.coe_T_zpow]⟩)
    (fun n ↦ ⟨-(ModularGroup.T ^ n), by simp [ModularGroup.coe_T_zpow]⟩)
  invFun γ := if γ.1 0 0 = 1 then Sum.inl (γ.1 0 1) else Sum.inr (-γ.1 0 1)
  left_inv x := by
    rcases x with n | n
    · simp [ModularGroup.coe_T_zpow]
    · have h00 : (-(ModularGroup.T ^ n) : SL(2, ℤ)) 0 0 = -1 := by simp [ModularGroup.coe_T_zpow]
      have h01 : (-(ModularGroup.T ^ n) : SL(2, ℤ)) 0 1 = -n := by simp [ModularGroup.coe_T_zpow]
      have hne : (-1 : ℤ) ≠ 1 := by omega
      simp [h00, h01, hne]
  right_inv γ := by
    ext1
    rcases sl2z_parabolic_entries γ.2 with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · simp only [ha, ↓reduceIte, Sum.elim_inl]
      exact (sl2z_eq_T_zpow_of_entries γ.2 ha hd).symm
    · have hne : (-1 : ℤ) ≠ 1 := by omega
      simp only [ha, hne, ↓reduceIte, Sum.elim_inr]
      exact (sl2z_eq_neg_T_zpow_of_entries γ.2 ha hd).symm

private lemma norm_normBergmanFactor_pow_diag (k : ℕ) (γ : SL(2, ℤ)) (z : ℍ) :
    ‖CuspForm.normBergmanFactor γ z z ^ k‖ =
      (1 + UpperHalfPlane.hypInvariant z (γ • z)) ^ (-(k : ℝ) / 2) := by
  have hpos : 0 ≤ 1 + UpperHalfPlane.hypInvariant z (γ • z) := by
    linarith [UpperHalfPlane.hypInvariant_nonneg z (γ • z)]
  rw [norm_pow, CuspForm.norm_normBergmanFactor, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
  congr 1; ring

private lemma tsum_parabolic_normBergmanFactor_eq {k : ℕ} (hk_even : Even k) (hk : 4 ≤ k)
    (z : ℍ) :
    (∑' γ : SL(2, ℤ), if γ 1 0 = 0 then CuspForm.normBergmanFactor γ z z ^ k else 0) =
      (((2 * (4 * Real.pi * z.im) ^ k / (Nat.factorial (k - 1) : ℝ)) *
        ∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im) : ℝ) : ℂ) := by
  have hk3 : 3 ≤ k := by omega
  let f_par : SL(2, ℤ) → ℂ := fun γ ↦
    if γ 1 0 = 0 then CuspForm.normBergmanFactor γ z z ^ k else 0
  have hsub_eq : (∑' γ : {γ : SL(2, ℤ) // γ 1 0 = 0}, f_par γ.1) = ∑' γ : SL(2, ℤ), f_par γ :=
    Subtype.coe_injective.tsum_eq fun γ hγ ↦
      ⟨⟨γ, by by_contra hc; exact hγ (by dsimp only [f_par]; simp [hc])⟩, rfl⟩
  have hpar_eq : ∑' γ : SL(2, ℤ), f_par γ =
      ∑' s : ℤ ⊕ ℤ, CuspForm.normBergmanFactor (parabolicEquiv s).1 z z ^ k := by
    rw [← hsub_eq, ← parabolicEquiv.tsum_eq]
    exact tsum_congr fun s ↦ by dsimp only [f_par]; simp [(parabolicEquiv s).2]
  obtain ⟨hsumm_z, _, hpoisson⟩ := poisson_gamma_tsum_identity hk3 z.im_pos
  have hT_term : ∀ n : ℤ, CuspForm.normBergmanFactor (ModularGroup.T ^ n) z z ^ k =
      (1 + Complex.I * ((-n : ℤ) : ℂ) / (2 * (z.im : ℂ))) ^ (-(k : ℤ)) := fun n ↦ by
    rw [CuspForm.normBergmanFactor_parabolic, Int.cast_neg, mul_neg, neg_div, ← sub_eq_add_neg,
      zpow_neg, zpow_natCast, inv_pow]
  have hsum_inl : Summable (fun n : ℤ ↦ CuspForm.normBergmanFactor (ModularGroup.T ^ n) z z ^ k) :=
    ((Equiv.neg ℤ).summable_iff.mpr hsumm_z).congr fun n ↦ (hT_term n).symm
  have hinr_term : ∀ n : ℤ, CuspForm.normBergmanFactor (-(ModularGroup.T ^ n)) z z ^ k =
      CuspForm.normBergmanFactor (ModularGroup.T ^ n) z z ^ k := fun n ↦ by
    rw [CuspForm.normBergmanFactor_neg, hk_even.neg_pow]
  have hsum_inr :
      Summable (fun n : ℤ ↦ CuspForm.normBergmanFactor (-(ModularGroup.T ^ n)) z z ^ k) :=
    hsum_inl.congr fun n ↦ (hinr_term n).symm
  let g_elim : ℤ ⊕ ℤ → ℂ := Sum.elim
    (fun n : ℤ ↦ CuspForm.normBergmanFactor (ModularGroup.T ^ n) z z ^ k)
    (fun n : ℤ ↦ CuspForm.normBergmanFactor (-(ModularGroup.T ^ n)) z z ^ k)
  have hsplit : (∑' s : ℤ ⊕ ℤ, g_elim s) =
      (∑' n : ℤ, g_elim (Sum.inl n)) + ∑' n : ℤ, g_elim (Sum.inr n) :=
    Summable.tsum_sum (f := g_elim) hsum_inl hsum_inr
  have hT_eq : (∑' n : ℤ, CuspForm.normBergmanFactor (ModularGroup.T ^ n) z z ^ k) =
      ∑' n : ℤ, (1 + Complex.I * (n : ℂ) / (2 * (z.im : ℂ))) ^ (-(k : ℤ)) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun n ↦ by simpa only [Equiv.neg_apply, neg_neg] using hT_term (-n)
  have htsum_nat_c : (∑' m : ℕ, ((m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im) : ℂ)) =
      ((∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun m ↦ by push_cast; rfl
  have hfac_ne : (Nat.factorial (k - 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_ne : (4 * (Real.pi : ℂ) * (z.im : ℂ)) ^ k ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (show 0 < 4 * Real.pi * z.im by positivity).ne')
  set S₁ : ℂ := ∑' n : ℤ, (1 + Complex.I * (n : ℂ) / (2 * (z.im : ℂ))) ^ (-(k : ℤ))
  set S₂ : ℝ := ∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im)
  have hp' : ((Nat.factorial (k - 1) : ℂ) / (4 * (Real.pi : ℂ) * (z.im : ℂ)) ^ k) * S₁ =
      (S₂ : ℂ) := hpoisson.trans htsum_nat_c
  have hsolve : S₁ =
      ((4 * (Real.pi : ℂ) * (z.im : ℂ)) ^ k / (Nat.factorial (k - 1) : ℂ)) * (S₂ : ℂ) := by
    rw [← hp', ← mul_assoc, div_mul_div_cancel₀ hfac_ne, div_self hpow_ne, one_mul]
  change ∑' γ : SL(2, ℤ), f_par γ = (((2 * (4 * Real.pi * z.im) ^ k /
    (Nat.factorial (k - 1) : ℝ)) * S₂ : ℝ) : ℂ)
  have hsum_elim : (fun s : ℤ ⊕ ℤ ↦ CuspForm.normBergmanFactor (parabolicEquiv s).1 z z ^ k) =
      g_elim := by ext s; rcases s with n | n <;> rfl
  rw [hpar_eq, hsum_elim, hsplit]
  dsimp only [g_elim, Sum.elim_inl, Sum.elim_inr]
  rw [tsum_congr hinr_term, ← two_mul, hT_eq, hsolve]
  push_cast; ring

private lemma normBergmanKernel_diag_parabolic_approx_explicit {k : ℕ} (hk_even : Even k)
    (hk : 4 ≤ k) {z : ℍ} (hz : 2 ≤ z.im) :
    |(CuspForm.normBergmanKernel k z z).re -
      (2 * (4 * Real.pi * z.im) ^ k / (Nat.factorial (k - 1) : ℝ)) *
        ∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im)| ≤
      12800 * (1 + z.im / 8) ^ (-(k : ℝ) + 5) := by
  have hk3 : 3 ≤ k := by omega
  let f : SL(2, ℤ) → ℂ := fun γ ↦ CuspForm.normBergmanFactor γ z z ^ k
  have hsum_all : Summable f := CuspForm.summable_normBergmanFactor_pow hk3 z z
  let f_par : SL(2, ℤ) → ℂ := fun γ ↦ if γ 1 0 = 0 then f γ else 0
  let f_nonpar : SL(2, ℤ) → ℂ := fun γ ↦ if γ 1 0 = 0 then 0 else f γ
  have hsum_par : Summable f_par := hsum_all.norm.of_norm_bounded fun γ ↦ by
    dsimp only [f_par]; split_ifs <;> [exact le_rfl; simp]
  have hsum_nonpar : Summable f_nonpar := hsum_all.norm.of_norm_bounded fun γ ↦ by
    dsimp only [f_nonpar]; split_ifs <;> [simp; exact le_rfl]
  have hdecomp : CuspForm.normBergmanKernel k z z - ∑' γ, f_par γ = ∑' γ, f_nonpar γ := by
    rw [CuspForm.normBergmanKernel_eq_tsum_normBergmanFactor hk3]
    have hf_add : ∀ γ, f γ = f_par γ + f_nonpar γ := fun γ ↦ by
      dsimp only [f_par, f_nonpar]; split_ifs <;> simp
    change (∑' γ, f γ) - ∑' γ, f_par γ = ∑' γ, f_nonpar γ
    simp_rw [hf_add]; rw [hsum_par.tsum_add hsum_nonpar, add_sub_cancel_left]
  set M : ℝ := (2 * (4 * Real.pi * z.im) ^ k / (Nat.factorial (k - 1) : ℝ)) *
    ∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im)
  have hre_le : |(CuspForm.normBergmanKernel k z z).re - M| ≤ ‖∑' γ, f_nonpar γ‖ := by
    calc |(CuspForm.normBergmanKernel k z z).re - M|
        = |(CuspForm.normBergmanKernel k z z - (M : ℂ)).re| := by simp
      _ ≤ ‖CuspForm.normBergmanKernel k z z - (M : ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖∑' γ, f_nonpar γ‖ := by
          rw [← tsum_parabolic_normBergmanFactor_eq hk_even hk z, hdecomp]
  have hbase_pos : 0 < 1 + z.im / 8 := by linarith
  have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp_np : -(k : ℝ) / 2 + 2 ≤ 0 := by linarith
  have hterm_le : ∀ γ : SL(2, ℤ), ‖f_nonpar γ‖ ≤
      (1 + z.im / 8) ^ (-(k : ℝ) + 4) * (1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 :=
    fun γ ↦ by
      dsimp only [f_nonpar, f]; split_ifs with hc
      · rw [norm_zero]; positivity
      · rw [norm_normBergmanFactor_pow_diag]
        have hu_lo := (ModularGroup.hypInvariant_non_parabolic_lower hz hc).2
        have h1u_pos : 0 < 1 + UpperHalfPlane.hypInvariant z (γ • z) := by
          linarith [UpperHalfPlane.hypInvariant_nonneg z (γ • z)]
        have hsplit_exp : (1 + UpperHalfPlane.hypInvariant z (γ • z)) ^ (-(k : ℝ) / 2) =
            (1 + UpperHalfPlane.hypInvariant z (γ • z)) ^ (-(k : ℝ) / 2 + 2) *
              (1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 := by
          conv_lhs => rw [show -(k : ℝ) / 2 = (-(k : ℝ) / 2 + 2) + (-(2 : ℝ)) by ring]
          rw [Real.rpow_add h1u_pos, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg h1u_pos.le, Real.rpow_natCast, inv_pow]
        have hrpow_le : (1 + UpperHalfPlane.hypInvariant z (γ • z)) ^ (-(k : ℝ) / 2 + 2) ≤
            (1 + z.im / 8) ^ (-(k : ℝ) + 4) := by
          calc (1 + UpperHalfPlane.hypInvariant z (γ • z)) ^ (-(k : ℝ) / 2 + 2)
              ≤ ((1 + z.im / 8) ^ 2) ^ (-(k : ℝ) / 2 + 2) :=
                Real.rpow_le_rpow_of_nonpos (pow_pos hbase_pos 2) (by nlinarith) hexp_np
            _ = (1 + z.im / 8) ^ (-(k : ℝ) + 4) := by
                rw [← Real.rpow_natCast (1 + z.im / 8) 2, ← Real.rpow_mul hbase_pos.le]
                congr 1; push_cast; ring
        rw [hsplit_exp]; exact mul_le_mul_of_nonneg_right hrpow_le (by positivity)
  have hsum_2 : Summable fun γ : SL(2, ℤ) ↦
      (1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 := by
    refine (ModularGroup.summable_one_add_hypInvariant_rpow z z
      (by norm_num : (1 : ℝ) < 2)).congr fun γ ↦ ?_
    have hpos : 0 < 1 + UpperHalfPlane.hypInvariant z (γ • z) := by
      linarith [UpperHalfPlane.hypInvariant_nonneg z (γ • z)]
    rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast, inv_pow]
  have hz_sqrt3 : Real.sqrt 3 / 2 ≤ z.im := by
    linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num : (3 : ℝ) < 2 ^ 2)]
  calc |(CuspForm.normBergmanKernel k z z).re - M|
      ≤ ∑' γ, ‖f_nonpar γ‖ := hre_le.trans (norm_tsum_le_tsum_norm hsum_nonpar.norm)
    _ ≤ ∑' γ, (1 + z.im / 8) ^ (-(k : ℝ) + 4) *
          (1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 :=
        hsum_nonpar.norm.tsum_le_tsum hterm_le (hsum_2.mul_left _)
    _ = (1 + z.im / 8) ^ (-(k : ℝ) + 4) *
          ∑' γ, (1 + UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 := tsum_mul_left
    _ ≤ (1 + z.im / 8) ^ (-(k : ℝ) + 4) * (1600 * (8 * (1 + z.im / 8))) :=
        mul_le_mul_of_nonneg_left
          ((ModularGroup.tsum_one_add_hypInvariant_sq_inv_le hz_sqrt3).trans (by linarith))
          (by positivity)
    _ = 12800 * ((1 + z.im / 8) ^ (-(k : ℝ) + 4) * (1 + z.im / 8) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = 12800 * (1 + z.im / 8) ^ (-(k : ℝ) + 5) := by
        rw [← Real.rpow_add hbase_pos]; congr 2; ring

/-- Parabolic Fourier-series approximation of the diagonal normalized Bergman kernel $R_k(z, z)$
for even weight $k \ge 4$ and $\mathrm{Im}\, z \ge 2$, with the sharp repaired remainder
$O((1 + \mathrm{Im}\, z / 8)^{-k + 5})$. -/
theorem normBergmanKernel_diag_parabolic_approx :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 4 ≤ k → ∀ {z : ℍ}, 2 ≤ z.im →
      |(CuspForm.normBergmanKernel k z z).re -
        (2 * (4 * Real.pi * z.im) ^ k / (Nat.factorial (k - 1) : ℝ)) *
          ∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im)| ≤
        C * (1 + z.im / 8) ^ (-(k : ℝ) + 5) :=
  ⟨12800, by norm_num, fun hk_even hk _ hz ↦
    normBergmanKernel_diag_parabolic_approx_explicit hk_even hk hz⟩

/-- Gamma-function formulation of `normBergmanKernel_diag_parabolic_approx` using
$\Gamma(k) = (k - 1)!$ for even $k \ge 4$ and $\mathrm{Im}\, z \ge 2$. -/
theorem normBergmanKernel_diag_parabolic_approx_gamma :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 4 ≤ k → ∀ {z : ℍ}, 2 ≤ z.im →
      |(CuspForm.normBergmanKernel k z z).re -
        (2 * (4 * Real.pi * z.im) ^ k / Real.Gamma k) *
          ∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im)| ≤
        C * (1 + z.im / 8) ^ (-(k : ℝ) + 5) := by
  refine ⟨12800, by norm_num, fun {k} hk_even hk {z} hz ↦ ?_⟩
  rw [show Real.Gamma (k : ℝ) = (Nat.factorial (k - 1) : ℝ) by
    rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring, Real.Gamma_nat_eq_factorial]]
  exact normBergmanKernel_diag_parabolic_approx_explicit hk_even hk hz

end ParabolicApprox

/-! ### 2. Near-Cusp Asymptotics of `R_k(z, z)` (`thm:nearthecusp`) -/

section NearTheCusp

private lemma factorial_bounds_stirling {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n ≤ (Nat.factorial n : ℝ) ∧
      (Nat.factorial n : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  refine ⟨Stirling.le_factorial_stirling n, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_pos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  have hlog_le : Real.log (Stirling.stirlingSeq (m + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.log_stirlingSeq_formula (m + 1), Stirling.stirlingSeq_one,
    Real.log_div (Real.exp_pos 1).ne' (Real.sqrt_pos.mpr zero_lt_two).ne', Real.log_exp,
    Real.log_sqrt zero_le_two, Real.log_mul two_ne_zero hn_pos.ne'] at hlog_le
  have hlog_fac : Real.log (Nat.factorial (m + 1) : ℝ) ≤
      Real.log (Real.exp 1 * Real.sqrt (m + 1 : ℕ) *
        (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := by
    rw [Real.log_mul (mul_pos (Real.exp_pos 1) (Real.sqrt_pos.mpr hn_pos)).ne' hpow_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' (Real.sqrt_pos.mpr hn_pos).ne', Real.log_exp,
      Real.log_sqrt hn_pos.le, Real.log_pow]
    linarith
  exact (Real.log_le_log_iff hfac_pos (by positivity)).mp hlog_fac

private lemma normBergmanKernel_eq_zero_of_dimCuspForm_eq_zero {k : ℕ} (hk : 4 ≤ k)
    (hdim : dimCuspForm k = 0) (z w : ℍ) :
    CuspForm.normBergmanKernel k z w = 0 := by
  have hcard : Fintype.card (Fin (dimCuspForm k)) = Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ)) :=
    (Fintype.card_fin _).trans (dimCuspForm_def k)
  rw [CuspForm.normBergmanKernel_eq_sum hk (peterssonBasis k) (peterssonBasis_isPeterssonONB k)
    hcard z w]
  have : IsEmpty (Fin (dimCuspForm k)) := by rw [hdim]; infer_instance
  simp [Finset.univ_eq_empty]

private def nearCuspPhase (κ Y t : ℝ) : ℝ :=
  κ * Real.log t - Y * t - (κ * Real.log (κ / Y) - κ)

private lemma rpow_mul_exp_neg_eq_nearCuspPhase {κ Y t : ℝ} (hκ : 0 < κ) (hY : 0 < Y)
    (ht : 0 < t) :
    t ^ κ * Real.exp (-Y * t) =
      (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (nearCuspPhase κ Y t) := by
  dsimp only [nearCuspPhase]
  rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos (div_pos hκ (mul_pos (Real.exp_pos 1) hY)),
    ← Real.exp_add, ← Real.exp_add, Real.log_div hκ.ne' (mul_pos (Real.exp_pos 1) hY).ne',
    Real.log_mul (Real.exp_pos 1).ne' hY.ne', Real.log_exp, Real.log_div hκ.ne' hY.ne']
  congr 1; ring

private lemma monotoneOn_Icc_of_deriv {a b : ℝ} {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x, a < x → x < b → HasDerivAt f (f' x) x) (hnn : ∀ x, a < x → x < b → 0 ≤ f' x) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hf
    (fun x hx ↦ (hd x (by rw [interior_Icc] at hx; exact hx.1)
      (by rw [interior_Icc] at hx; exact hx.2)).hasDerivWithinAt)
    (fun x hx ↦ hnn x (by rw [interior_Icc] at hx; exact hx.1)
      (by rw [interior_Icc] at hx; exact hx.2))

private lemma antitoneOn_Icc_of_deriv {a b : ℝ} {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x, a < x → x < b → HasDerivAt f (f' x) x) (hnp : ∀ x, a < x → x < b → f' x ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf
    (fun x hx ↦ (hd x (by rw [interior_Icc] at hx; exact hx.1)
      (by rw [interior_Icc] at hx; exact hx.2)).hasDerivWithinAt)
    (fun x hx ↦ hnp x (by rw [interior_Icc] at hx; exact hx.1)
      (by rw [interior_Icc] at hx; exact hx.2))

private lemma nearCuspPhase_quadratic_bounds {κ Y t : ℝ} (hκ : 0 < κ) (hY : 0 < Y)
    (ht_abs : |t - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y)) :
    -(9 * Y ^ 2 / (8 * κ)) * (t - κ / Y) ^ 2 ≤ nearCuspPhase κ Y t ∧
      nearCuspPhase κ Y t ≤ -(9 * Y ^ 2 / (32 * κ)) * (t - κ / Y) ^ 2 := by
  set μ : ℝ := κ / Y
  have hμ_pos : 0 < μ := div_pos hκ hY
  have hYμ : Y * μ = κ := mul_div_cancel₀ κ hY.ne'
  obtain ⟨ht_lo', ht_hi'⟩ := abs_le.mp ht_abs
  have ht_lo : (2 / 3 : ℝ) * μ ≤ t := by linarith
  have ht_hi : t ≤ (4 / 3 : ℝ) * μ := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  let q (c x : ℝ) : ℝ := nearCuspPhase κ Y x + c * (x - μ) ^ 2
  have hq_μ (c : ℝ) : q c μ = 0 := by dsimp only [q, nearCuspPhase]; rw [hYμ]; ring
  have hq_deriv (c : ℝ) {x : ℝ} (hx : 0 < x) :
      HasDerivAt (q c) ((x - μ) * (2 * c - Y / x)) x := by
    have hd1 : HasDerivAt (nearCuspPhase κ Y) (κ * x⁻¹ - Y) x :=
      (((hasDerivAt_log hx.ne').const_mul κ).sub
        (by simpa using (hasDerivAt_id x).const_mul Y)).sub_const _
    have hd2 : HasDerivAt (fun y : ℝ ↦ c * (y - μ) ^ 2) ((2 * c) * (x - μ)) x :=
      ((((hasDerivAt_id x).sub_const μ).pow 2).const_mul c).congr_deriv
        (by simp only [id_eq]; ring)
    refine (hd1.add hd2).congr_deriv ?_
    rw [← hYμ]; field_simp [hx.ne', hY.ne', hμ_pos.ne']; ring
  have hcont_q (c : ℝ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (q c) (Icc a b) :=
    (((continuousOn_const.mul (continuousOn_log.mono fun x hx ↦
      (ha.trans_le (mem_Icc.mp hx).1).ne')).sub
      (continuousOn_const.mul continuousOn_id)).sub continuousOn_const).add
      (Continuous.continuousOn (by fun_prop))
  let c₁ : ℝ := 9 * Y ^ 2 / (32 * κ)
  let c₂ : ℝ := 9 * Y ^ 2 / (8 * κ)
  have hc₁_np {x : ℝ} (hx : 0 < x) (hx_hi : x ≤ (4 / 3 : ℝ) * μ) : 2 * c₁ - Y / x ≤ 0 := by
    dsimp only [c₁]; rw [sub_nonpos, show 2 * (9 * Y ^ 2 / (32 * κ)) = 9 * Y ^ 2 / (16 * κ) by ring,
      div_le_div_iff₀ (by positivity) hx]
    have : 9 * Y ^ 2 * x ≤ 9 * Y ^ 2 * ((4 / 3 : ℝ) * μ) := by nlinarith
    nlinarith [hYμ]
  have hc₂_nn {x : ℝ} (hx_lo : (2 / 3 : ℝ) * μ ≤ x) : 0 ≤ 2 * c₂ - Y / x := by
    have hx : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
    dsimp only [c₂]; rw [sub_nonneg, show 2 * (9 * Y ^ 2 / (8 * κ)) = 9 * Y ^ 2 / (4 * κ) by ring,
      div_le_div_iff₀ hx (by positivity)]
    have : 9 * Y ^ 2 * ((2 / 3 : ℝ) * μ) ≤ 9 * Y ^ 2 * x := by nlinarith
    nlinarith [hYμ]
  have hq₁ : q c₁ t ≤ 0 := by
    rcases le_total t μ with htμ | hμt
    · exact (monotoneOn_Icc_of_deriv (hcont_q c₁ ht_pos)
        (fun x hx1 _ ↦ hq_deriv c₁ (ht_pos.trans hx1))
        (fun x hx1 hx2 ↦ mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (hc₁_np (ht_pos.trans hx1) (hx2.le.trans (by linarith))))
        (left_mem_Icc.mpr htμ) (right_mem_Icc.mpr htμ) htμ).trans_eq (hq_μ c₁)
    · exact (antitoneOn_Icc_of_deriv (hcont_q c₁ hμ_pos)
        (fun x hx1 _ ↦ hq_deriv c₁ (hμ_pos.trans hx1))
        (fun x hx1 hx2 ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (hc₁_np (hμ_pos.trans hx1) (hx2.le.trans ht_hi)))
        (left_mem_Icc.mpr hμt) (right_mem_Icc.mpr hμt) hμt).trans_eq (hq_μ c₁)
  have hq₂ : 0 ≤ q c₂ t := by
    rcases le_total t μ with htμ | hμt
    · exact (hq_μ c₂).symm.trans_le (antitoneOn_Icc_of_deriv (hcont_q c₂ ht_pos)
        (fun x hx1 _ ↦ hq_deriv c₂ (ht_pos.trans hx1))
        (fun x hx1 hx2 ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (hc₂_nn (ht_lo.trans hx1.le)))
        (left_mem_Icc.mpr htμ) (right_mem_Icc.mpr htμ) htμ)
    · exact (hq_μ c₂).symm.trans_le (monotoneOn_Icc_of_deriv (hcont_q c₂ hμ_pos)
        (fun x hx1 _ ↦ hq_deriv c₂ (hμ_pos.trans hx1))
        (fun x hx1 _ ↦ mul_nonneg (by linarith)
          (hc₂_nn ((by linarith : (2 / 3 : ℝ) * μ ≤ μ).trans hx1.le)))
        (left_mem_Icc.mpr hμt) (right_mem_Icc.mpr hμt) hμt)
  dsimp only [q, c₁, c₂] at hq₁ hq₂
  exact ⟨by linarith, by linarith⟩

private lemma five_quarters_rpow_le_exp {k : ℕ} (hk : 6 ≤ k) {y : ℝ} (hy : 2 ≤ y) :
    (1 + y / 8) ^ (-(k : ℝ) + 5) ≤ (5 / 4 : ℝ) ^ 5 * Real.exp (-(k : ℝ) / 37) := by
  have hk6_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (1 + y / 8) ^ (-(k : ℝ) + 5) ≤ (5 / 4 : ℝ) ^ (-(k : ℝ) + 5) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
  have h2 : (5 / 4 : ℝ) ^ (-(k : ℝ) + 5) = (5 / 4 : ℝ) ^ 5 * ((5 / 4 : ℝ)⁻¹) ^ k := by
    rw [show -(k : ℝ) + 5 = (5 : ℝ) + -(k : ℝ) by ring, Real.rpow_add (by norm_num),
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have hexp5 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hp5 : (Real.exp (1 / 5 : ℝ)) ^ 5 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    exact ((pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num)
      (by norm_num : 5 ≠ 0)).mp (by rw [hp5]; linarith : _ < (5 / 4 : ℝ) ^ 5)).le
  have hinv_le : (5 / 4 : ℝ)⁻¹ ≤ Real.exp (-1 / 37 : ℝ) :=
    (inv_anti₀ (Real.exp_pos _) hexp5).trans
      ((by rw [← Real.exp_neg]; norm_num : (Real.exp (1 / 5 : ℝ))⁻¹ = Real.exp (-1 / 5)).trans_le
        (Real.exp_le_exp.mpr (by norm_num)))
  have hpow_le : ((5 / 4 : ℝ)⁻¹) ^ k ≤ Real.exp (-(k : ℝ) / 37) :=
    (pow_le_pow_left₀ (by norm_num) hinv_le k).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (by norm_num))

private lemma summable_nearCusp_window (κ Y : ℝ) :
    Summable (fun m : ℕ ↦
      if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
        Real.exp (nearCuspPhase κ Y m) else 0) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌊(4 / 3 : ℝ) * (κ / Y)⌋₊ + 1))
    fun m hm ↦ ?_
  have hge : ((⌊(4 / 3 : ℝ) * (κ / Y)⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast not_lt.mp (mt Finset.mem_range.mpr hm)
  push_cast at hge
  have hgt : (4 / 3 : ℝ) * (κ / Y) < (m : ℝ) := (Nat.lt_floor_add_one _).trans_le hge
  rw [ite_eq_right_iff]; intro hle; linarith [(abs_le.mp hle).2]

private lemma nearCusp_window_eq_zero_of_lt {κ Y : ℝ} (hκ : 0 < κ) (hY : 0 < Y)
    (hlt : (4 / 3 : ℝ) * (κ / Y) < 1) (m : ℕ) :
    (if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
      Real.exp (nearCuspPhase κ Y m) else 0) = 0 := by
  rw [ite_eq_right_iff]; intro hle
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.cast_zero] at hle; linarith [(abs_le.mp hle).1, div_pos hκ hY]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    linarith [(abs_le.mp hle).2]

private lemma pow_mul_rpow_div_exp_mul {Y : ℝ} (hY : 0 < Y) {k : ℕ} (hk : 1 ≤ k) :
    let κ : ℝ := (k : ℝ) - 1
    Y ^ k * (κ / (Real.exp 1 * Y)) ^ κ = Y * (κ / Real.exp 1) ^ (k - 1) := by
  intro κ
  have hκ : ((k - 1 : ℕ) : ℝ) = κ := by
    dsimp only [κ]; rw [Nat.cast_sub hk, Nat.cast_one]
  conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ', ← hκ, Real.rpow_natCast, hκ]
  rw [show κ / (Real.exp 1 * Y) = (κ / Real.exp 1) * Y⁻¹ by ring, mul_pow, inv_pow]
  have hYne : Y ^ (k - 1) ≠ 0 := pow_ne_zero _ hY.ne'
  field_simp [hYne]

/-- Cleaned-up near-cusp formula (`eq:Rcleanedup`) for $R_k(z, z)$ on $\mathrm{Im}\, z \ge 2$. -/
private lemma normBergmanKernel_diag_cleaned_approx :
    ∃ C₀ > 0, ∀ {k : ℕ}, Even k → 4 ≤ k → ∀ {z : ℍ}, 2 ≤ z.im →
      let κ : ℝ := (k : ℝ) - 1
      let Y : ℝ := 4 * Real.pi * z.im
      |(CuspForm.normBergmanKernel k z z).re -
        (2 * Y / (Nat.factorial (k - 1) : ℝ)) * (κ / Real.exp 1) ^ (k - 1) *
          ∑' m : ℕ, (if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
            Real.exp (nearCuspPhase κ Y m) else 0)| ≤
        C₀ * Real.exp (-(k : ℝ) / 37) := by
  let C₀ : ℝ := 12800 * (5 / 4 : ℝ) ^ 5 + 64 * 1332 * Real.exp (1 / 36 : ℝ)
  refine ⟨C₀, by positivity, fun {k} hk_even hk {z} hz ↦ ?_⟩
  intro κ Y
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity
  have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hκ_ge3 : (3 : ℝ) ≤ κ := by dsimp only [κ]; linarith
  have hκ_pos : 0 < κ := by linarith
  rcases eq_or_ne k 4 with rfl | hk_ne4
  · have hdim4 : dimCuspForm 4 = 0 := by rw [dimCuspForm_eq ⟨2, rfl⟩]; norm_num
    have hR0 : (CuspForm.normBergmanKernel 4 z z).re = 0 := by
      rw [normBergmanKernel_eq_zero_of_dimCuspForm_eq_zero (le_refl 4) hdim4, Complex.zero_re]
    have hlt1 : (4 / 3 : ℝ) * (κ / Y) < 1 := by
      have hY24 : 24 < Y := by dsimp only [Y]; nlinarith
      have hκ3 : κ = 3 := by dsimp only [κ]; norm_num
      rw [hκ3, show (4 / 3 : ℝ) * (3 / Y) = 4 / Y by ring, div_lt_one hY_pos]; linarith
    simp_rw [hR0, nearCusp_window_eq_zero_of_lt hκ_pos hY_pos hlt1, tsum_zero, mul_zero,
      sub_zero, abs_zero]
    positivity
  · have hk6 : 6 ≤ k := by obtain ⟨r, rfl⟩ := hk_even; omega
    have hκ_nat : ((k - 1 : ℕ) : ℝ) = κ := by
      dsimp only [κ]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hpar := normBergmanKernel_diag_parabolic_approx_explicit hk_even hk hz
    have herr1 : 12800 * (1 + z.im / 8) ^ (-(k : ℝ) + 5) ≤
        12800 * (5 / 4 : ℝ) ^ 5 * Real.exp (-(k : ℝ) / 37) := by
      linarith [five_quarters_rpow_le_exp hk6 hz]
    have hinc := incompleteGammaSum_le (Δ := 1 / 3) (Y := Y) (κ := κ)
      (by norm_num) (by norm_num) hY_pos (by linarith)
    let u : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (k - 1) * Real.exp (-Y * m)
    let u_near : ℕ → ℝ := fun m ↦ if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then u m else 0
    let u_tail : ℕ → ℝ := fun m ↦ if |(m : ℝ) - κ / Y| > (1 / 3 : ℝ) * (κ / Y) then u m else 0
    have hu_eq_rpow : ∀ m : ℕ, u m = (m : ℝ) ^ κ * Real.exp (-Y * m) := fun m ↦ by
      dsimp only [u]; rw [← hκ_nat, Real.rpow_natCast]
    have hsum_tail : Summable u_tail := hinc.1.congr fun m ↦ by
      dsimp only [u_tail]; split_ifs <;> [exact (hu_eq_rpow m).symm; rfl]
    have hunear_eq : ∀ m : ℕ, u_near m =
        (κ / (Real.exp 1 * Y)) ^ κ *
          (if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
            Real.exp (nearCuspPhase κ Y m) else 0) := fun m ↦ by
      dsimp only [u_near]; split_ifs with hle
      · have hm_pos : 0 < (m : ℝ) := by linarith [(abs_le.mp hle).1, div_pos hκ_pos hY_pos]
        rw [hu_eq_rpow m, rpow_mul_exp_neg_eq_nearCuspPhase hκ_pos hY_pos hm_pos]
      · ring
    have hsum_near : Summable u_near :=
      ((summable_nearCusp_window κ Y).mul_left _).congr fun m ↦ (hunear_eq m).symm
    have htsum_split : (∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im)) =
        (∑' m : ℕ, u_near m) + ∑' m : ℕ, u_tail m := by
      simp_rw [show ∀ m : ℕ, -4 * Real.pi * (m : ℝ) * z.im = -Y * m from fun m ↦ by
        dsimp only [Y]; ring]
      change (∑' m : ℕ, u m) = _
      simp_rw [show ∀ m, u m = u_near m + u_tail m from fun m ↦ by
        dsimp only [u_near, u_tail]; split_ifs <;> linarith]
      exact hsum_near.tsum_add hsum_tail
    have hscale_pow : Y ^ k * (κ / (Real.exp 1 * Y)) ^ κ =
        Y * (κ / Real.exp 1) ^ (k - 1) := pow_mul_rpow_div_exp_mul hY_pos (by omega)
    have hmain_near : (2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) * (∑' m : ℕ, u_near m) =
        (2 * Y / (Nat.factorial (k - 1) : ℝ)) * (κ / Real.exp 1) ^ (k - 1) *
          ∑' m : ℕ, (if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
            Real.exp (nearCuspPhase κ Y m) else 0) := by
      simp_rw [hunear_eq]; rw [tsum_mul_left, ← mul_assoc]; congr 1
      calc (2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) * (κ / (Real.exp 1 * Y)) ^ κ
          = (2 / (Nat.factorial (k - 1) : ℝ)) * (Y ^ k * (κ / (Real.exp 1 * Y)) ^ κ) := by ring
        _ = (2 * Y / (Nat.factorial (k - 1) : ℝ)) * (κ / Real.exp 1) ^ (k - 1) := by
            rw [hscale_pow]; ring
    have htail_val : (∑' m : ℕ, u_tail m) ≤
        32 * (3 + κ) / Y * (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (-κ / 36) := by
      rw [show (∑' m : ℕ, u_tail m) = ∑' m : ℕ,
          (if |(m : ℝ) - κ / Y| > (1 / 3 : ℝ) * (κ / Y) then
            (m : ℝ) ^ κ * Real.exp (-Y * m) else 0) from
        tsum_congr fun m ↦ by dsimp only [u_tail]; split_ifs <;> [exact hu_eq_rpow m; rfl]]
      exact hinc.2.trans_eq (by congr 2 <;> [norm_num; ring])
    have hstirl_lo := (factorial_bounds_stirling (by omega : 1 ≤ k - 1)).1
    rw [hκ_nat] at hstirl_lo
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hdiv_le1 : (κ / Real.exp 1) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) ≤ 1 :=
      (div_le_one hfac_pos).mpr
        ((le_mul_of_one_le_left (by positivity) (Real.le_sqrt_of_sq_le (by nlinarith))).trans
          hstirl_lo)
    have hk_exp : (3 + κ) * Real.exp (-κ / 36) ≤
        1332 * Real.exp (1 / 36 : ℝ) * Real.exp (-(k : ℝ) / 37) := by
      have h3k : 3 + κ ≤ 1332 * Real.exp ((k : ℝ) / 1332) := by
        dsimp only [κ]; linarith [Real.add_one_le_exp ((k : ℝ) / 1332)]
      calc (3 + κ) * Real.exp (-κ / 36)
          ≤ (1332 * Real.exp ((k : ℝ) / 1332)) *
              (Real.exp (1 / 36 : ℝ) * Real.exp (-(k : ℝ) / 36)) := by
            rw [show Real.exp (-κ / 36) = Real.exp (1 / 36 : ℝ) * Real.exp (-(k : ℝ) / 36) by
              dsimp only [κ]; rw [← Real.exp_add]; congr 1; ring]
            exact mul_le_mul h3k le_rfl (by positivity) (by positivity)
        _ = 1332 * Real.exp (1 / 36 : ℝ) * Real.exp (-(k : ℝ) / 37) := by
            rw [show (1332 * Real.exp ((k : ℝ) / 1332)) *
                (Real.exp (1 / 36 : ℝ) * Real.exp (-(k : ℝ) / 36)) =
              1332 * Real.exp (1 / 36 : ℝ) *
                (Real.exp ((k : ℝ) / 1332) * Real.exp (-(k : ℝ) / 36)) by ring,
              ← Real.exp_add]
            congr 2; ring
    have herr2 : |(2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) * (∑' m : ℕ, u_tail m)| ≤
        64 * 1332 * Real.exp (1 / 36 : ℝ) * Real.exp (-(k : ℝ) / 37) := by
      have htail_nn : 0 ≤ ∑' m : ℕ, u_tail m :=
        tsum_nonneg fun m ↦ by dsimp only [u_tail, u]; split_ifs <;> positivity
      rw [abs_of_nonneg (by positivity)]
      calc (2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) * (∑' m : ℕ, u_tail m)
          ≤ (2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) *
              (32 * (3 + κ) / Y * (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (-κ / 36)) :=
            mul_le_mul_of_nonneg_left htail_val (by positivity)
        _ = 64 * ((κ / Real.exp 1) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) *
              ((3 + κ) * Real.exp (-κ / 36)) := by
            rw [show (2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) *
                (32 * (3 + κ) / Y * (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (-κ / 36)) =
                (64 * (Y ^ k * (κ / (Real.exp 1 * Y)) ^ κ) /
                  (Y * (Nat.factorial (k - 1) : ℝ))) * ((3 + κ) * Real.exp (-κ / 36)) by ring,
              hscale_pow]
            field_simp [hY_pos.ne', hfac_pos.ne']
        _ ≤ 64 * 1332 * Real.exp (1 / 36 : ℝ) * Real.exp (-(k : ℝ) / 37) := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le1 (by norm_num : (0 : ℝ) ≤ 64))
              hk_exp (by positivity) (by positivity)
            linarith
    change |(CuspForm.normBergmanKernel k z z).re -
      (2 * Y / (Nat.factorial (k - 1) : ℝ)) * (κ / Real.exp 1) ^ (k - 1) * _| ≤ _
    rw [← hmain_near]
    have hpar' : |(CuspForm.normBergmanKernel k z z).re -
        (2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) *
          ((∑' m : ℕ, u_near m) + ∑' m : ℕ, u_tail m)| ≤
        12800 * (1 + z.im / 8) ^ (-(k : ℝ) + 5) := by simpa only [Y, htsum_split] using hpar
    have htri := abs_add_le
      ((CuspForm.normBergmanKernel k z z).re -
        (2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) * ((∑' m : ℕ, u_near m) + ∑' m : ℕ, u_tail m))
      ((2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) * ∑' m : ℕ, u_tail m)
    rw [show ((CuspForm.normBergmanKernel k z z).re -
        (2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) * ((∑' m : ℕ, u_near m) + ∑' m : ℕ, u_tail m)) +
        ((2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) * ∑' m : ℕ, u_tail m) =
        (CuspForm.normBergmanKernel k z z).re -
          (2 * Y ^ k / (Nat.factorial (k - 1) : ℝ)) * ∑' m : ℕ, u_near m by ring] at htri
    dsimp only [C₀]; linarith

/-- Exponential decay of the diagonal normalized Bergman kernel high in the cusp: for even
$k \ge 4$, $z \in \mathcal{D}$, and $\mathrm{Im}\, z \ge k / (2\pi)$, one has
$R_k(z, z) \ll e^{-k / 37}$. -/
theorem thm_nearthecusp_ii :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 4 ≤ k → ∀ {z : ℍ}, z ∈ ModularGroup.fd →
      (k : ℝ) / (2 * Real.pi) ≤ z.im →
      (CuspForm.normBergmanKernel k z z).re ≤ C * Real.exp (-(k : ℝ) / 37) := by
  obtain ⟨C₀, hC₀_pos, hclean⟩ := normBergmanKernel_diag_cleaned_approx
  let C : ℝ := max C₀ (3200 * Real.exp (16 / 37 : ℝ))
  refine ⟨C, lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun {k} hk_even hk {z} hz hy_hi ↦ ?_⟩
  rcases le_or_gt 2 z.im with hz2 | hz2
  · have h := hclean hk_even hk hz2
    set κ : ℝ := (k : ℝ) - 1
    set Y : ℝ := 4 * Real.pi * z.im
    have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hY_ge : 2 * (k : ℝ) ≤ Y := by
      dsimp only [Y]; linarith [(div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hy_hi]
    have hY_pos : 0 < Y := by linarith
    have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
    have hlt1 : (4 / 3 : ℝ) * (κ / Y) < 1 := by
      have hμ_lt : κ / Y < 1 / 2 := by rw [div_lt_iff₀ hY_pos]; dsimp only [κ]; linarith
      linarith
    simp_rw [nearCusp_window_eq_zero_of_lt hκ_pos hY_pos hlt1, tsum_zero, mul_zero, sub_zero] at h
    exact (le_abs_self _).trans
      (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  · have hk_lt16 : (k : ℝ) ≤ 16 := by
      have h1 := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hy_hi
      nlinarith [Real.pi_lt_four, Real.pi_pos, z.im_pos]
    have hR_le : (CuspForm.normBergmanKernel k z z).re ≤ 3200 :=
      ((Complex.re_le_norm _).trans
        (CuspForm.norm_normBergmanKernel_diag_le_of_mem_fd hk hz)).trans (by linarith)
    have hexp_ge : 1 ≤ Real.exp (16 / 37 : ℝ) * Real.exp (-(k : ℝ) / 37) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc (CuspForm.normBergmanKernel k z z).re
        ≤ (3200 * Real.exp (16 / 37 : ℝ)) * Real.exp (-(k : ℝ) / 37) := by nlinarith
      _ ≤ C * Real.exp (-(k : ℝ) / 37) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma prefactor_stirling_bounds {k : ℕ} (hk : 4 ≤ k) {Y : ℝ} (hY : 0 ≤ Y) :
    let κ : ℝ := (k : ℝ) - 1
    (2 / Real.exp 1) * (Y / Real.sqrt κ) ≤
      (2 * Y / (Nat.factorial (k - 1) : ℝ)) * (κ / Real.exp 1) ^ (k - 1) ∧
      (2 * Y / (Nat.factorial (k - 1) : ℝ)) * (κ / Real.exp 1) ^ (k - 1) ≤
        2 * Y / Real.sqrt κ := by
  intro κ
  have hκ_nat : ((k - 1 : ℕ) : ℝ) = κ := by
    dsimp only [κ]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  obtain ⟨hlo, hhi⟩ := factorial_bounds_stirling (by omega : 1 ≤ k - 1)
  rw [hκ_nat] at hlo hhi
  have hpow_pos : 0 < (κ / Real.exp 1) ^ (k - 1) := by positivity
  have hfac_pos : 0 < (Nat.factorial (k - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div (2 * Y), le_div_iff₀ hfac_pos]
    calc (2 / Real.exp 1) * (Y / Real.sqrt κ) * (Nat.factorial (k - 1) : ℝ)
        ≤ (2 / Real.exp 1) * (Y / Real.sqrt κ) *
            (Real.exp 1 * Real.sqrt κ * (κ / Real.exp 1) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = 2 * Y * (κ / Real.exp 1) ^ (k - 1) := by
          field_simp [(Real.exp_pos 1).ne', hsqrt_pos.ne']
  · have hpi1 : Real.sqrt κ ≤ Real.sqrt (2 * Real.pi * κ) :=
      Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
    have hlo' : Real.sqrt κ * (κ / Real.exp 1) ^ (k - 1) ≤ (Nat.factorial (k - 1) : ℝ) :=
      (mul_le_mul_of_nonneg_right hpi1 hpow_pos.le).trans hlo
    rw [div_mul_eq_mul_div (2 * Y), div_le_div_iff₀ hfac_pos hsqrt_pos]
    calc 2 * Y * (κ / Real.exp 1) ^ (k - 1) * Real.sqrt κ
        = 2 * Y * (Real.sqrt κ * (κ / Real.exp 1) ^ (k - 1)) := by ring
      _ ≤ 2 * Y * (Nat.factorial (k - 1) : ℝ) := mul_le_mul_of_nonneg_left hlo' (by positivity)

private lemma tsum_nat_le_tsum_int {f : ℤ → ℝ} (hf : Summable f) (hnn : ∀ n, 0 ≤ f n) :
    (∑' m : ℕ, f m) ≤ ∑' n : ℤ, f n := by
  have hpos : Summable fun m : ℕ ↦ f m := hf.comp_injective Nat.cast_injective
  have hneg_inj : Function.Injective (fun m : ℕ ↦ -((m : ℤ) + 1)) := fun _ _ h ↦
    Nat.cast_inj.mp (add_right_cancel (neg_inj.mp h))
  have hneg : Summable fun m : ℕ ↦ f (-((m : ℤ) + 1)) := hf.comp_injective hneg_inj
  rw [tsum_of_nat_of_neg_add_one hpos hneg]
  exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ hnn _)

private lemma tsum_nearCusp_window_le_tsum_gauss {κ Y : ℝ} (hκ : 0 < κ) (hY : 0 < Y)
    (hsumm : Summable fun n : ℤ ↦ Real.exp (-(9 * Y ^ 2 / (32 * κ)) * ((n : ℝ) - κ / Y) ^ 2)) :
    (∑' m : ℕ, if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
        Real.exp (nearCuspPhase κ Y m) else 0) ≤
      ∑' n : ℤ, Real.exp (-(9 * Y ^ 2 / (32 * κ)) * ((n : ℝ) - κ / Y) ^ 2) := by
  let g : ℤ → ℝ := fun n ↦ Real.exp (-(9 * Y ^ 2 / (32 * κ)) * ((n : ℝ) - κ / Y) ^ 2)
  have hterm : ∀ m : ℕ,
      (if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
        Real.exp (nearCuspPhase κ Y m) else 0) ≤ g (m : ℤ) := fun m ↦ by
    dsimp only [g]; rw [Int.cast_natCast]; split_ifs with hle
    · exact Real.exp_le_exp.mpr (nearCuspPhase_quadratic_bounds hκ hY hle).2
    · positivity
  exact ((summable_nearCusp_window κ Y).tsum_le_tsum hterm
    (hsumm.comp_injective Nat.cast_injective)).trans
    (tsum_nat_le_tsum_int hsumm fun _ ↦ by dsimp only [g]; positivity)

private lemma sqrt_pi_div_nearCuspCoeff_le {κ Y : ℝ} (hκ : 0 < κ) (hY : 0 < Y) :
    Real.sqrt (Real.pi / (9 * Y ^ 2 / (32 * κ))) ≤ 4 * Real.sqrt κ / Y := by
  have hle : Real.pi / (9 * Y ^ 2 / (32 * κ)) ≤ (4 * Real.sqrt κ / Y) ^ 2 := by
    rw [div_pow, mul_pow 4 (Real.sqrt κ) 2, Real.sq_sqrt hκ.le,
      show Real.pi / (9 * Y ^ 2 / (32 * κ)) = (32 * Real.pi / 9) * (κ / Y ^ 2) by
        field_simp [hκ.ne', hY.ne'],
      show 4 ^ 2 * κ / Y ^ 2 = 16 * (κ / Y ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))

private lemma half_mul_sqrt_le_sqrt_sub_one {k : ℕ} (hk : 4 ≤ k) :
    (1 / 2 : ℝ) * Real.sqrt k ≤ Real.sqrt ((k : ℝ) - 1) := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)

private lemma normBergmanKernel_diag_le_one_add_im_div_sqrt :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 4 ≤ k → ∀ {z : ℍ}, z ∈ ModularGroup.fd →
      (CuspForm.normBergmanKernel k z z).re ≤ C * (1 + z.im / Real.sqrt k) := by
  obtain ⟨C₀, hC₀_pos, hclean⟩ := normBergmanKernel_diag_cleaned_approx
  let C : ℝ := max 3200 (200 + C₀)
  refine ⟨C, by positivity, fun {k} hk_even hk {z} hz ↦ ?_⟩
  have h1_nn : 0 ≤ z.im / Real.sqrt k := by positivity [z.im_pos]
  rcases lt_or_ge z.im 2 with hz2 | hz2
  · have hR : (CuspForm.normBergmanKernel k z z).re ≤ 3200 :=
      ((Complex.re_le_norm _).trans
        (CuspForm.norm_normBergmanKernel_diag_le_of_mem_fd hk hz)).trans (by linarith)
    have hC3200 : (3200 : ℝ) ≤ C := le_max_left _ _
    nlinarith
  · have hc := hclean hk_even hk hz2
    set κ : ℝ := (k : ℝ) - 1
    set Y : ℝ := 4 * Real.pi * z.im
    have hY_pos : 0 < Y := by dsimp only [Y]; positivity [z.im_pos]
    have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
    set a : ℝ := 9 * Y ^ 2 / (32 * κ)
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have hgauss := tsum_exp_neg_sq_le ha_pos (κ / Y)
    have hwin_le := (tsum_nearCusp_window_le_tsum_gauss hκ_pos hY_pos hgauss.1).trans hgauss.2
    have hpref := (prefactor_stirling_bounds hk hY_pos.le).2
    have hsqrt_a : Real.sqrt (Real.pi / a) ≤ 4 * Real.sqrt κ / Y :=
      sqrt_pi_div_nearCuspCoeff_le hκ_pos hY_pos
    have hY_div_κ : Y / Real.sqrt κ ≤ 32 * (z.im / Real.sqrt k) := by
      have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hκ_pos)]
      have h1 : Y ≤ 16 * z.im := by dsimp only [Y]; nlinarith [Real.pi_lt_four, z.im_pos]
      have h2 : 16 * z.im = 32 * (z.im / Real.sqrt k) * ((1 / 2 : ℝ) * Real.sqrt k) := by
        field_simp [hsk_pos.ne']; ring
      exact (h1.trans_eq h2).trans
        (mul_le_mul_of_nonneg_left (half_mul_sqrt_le_sqrt_sub_one hk) (by positivity [z.im_pos]))
    have hmain_le : (2 * Y / (Nat.factorial (k - 1) : ℝ)) * (κ / Real.exp 1) ^ (k - 1) *
          (∑' m : ℕ, if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
            Real.exp (nearCuspPhase κ Y m) else 0) ≤
        200 * (1 + z.im / Real.sqrt k) := by
      have hwin_nn : 0 ≤ ∑' m : ℕ, if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
          Real.exp (nearCuspPhase κ Y m) else 0 :=
        tsum_nonneg fun m ↦ by split_ifs <;> positivity
      calc _ ≤ (2 * Y / Real.sqrt κ) * (2 + Real.sqrt (Real.pi / a)) :=
            mul_le_mul hpref hwin_le hwin_nn (by positivity)
        _ ≤ (2 * Y / Real.sqrt κ) * (2 + 4 * Real.sqrt κ / Y) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 4 * (Y / Real.sqrt κ) + 8 := by
            field_simp [(Real.sqrt_pos.mpr hκ_pos).ne', hY_pos.ne']; ring
        _ ≤ 200 * (1 + z.im / Real.sqrt k) := by linarith
    have herr_le : C₀ * Real.exp (-(k : ℝ) / 37) ≤ C₀ * (1 + z.im / Real.sqrt k) :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hC₀_pos.le).trans
        (by nlinarith)
    dsimp only at hc
    have hsum_le : (CuspForm.normBergmanKernel k z z).re ≤
        (200 + C₀) * (1 + z.im / Real.sqrt k) := by linarith [(abs_le.mp hc).2]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

private lemma exp_neg_div_37_le_rpow {A : ℝ} (hA : 1 ≤ A) :
    ∃ M > 0, ∀ {k : ℕ}, 4 ≤ k → Real.exp (-(k : ℝ) / 37) ≤ M * (k : ℝ) ^ (-A) := by
  let m : ℕ := ⌈A⌉₊
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
  have hAm : A ≤ (m : ℝ) := Nat.le_ceil A
  let M : ℝ := (37 * (m : ℝ)) ^ m
  refine ⟨M, by positivity, fun {k} hk ↦ ?_⟩
  have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hstep : (k : ℝ) / (37 * (m : ℝ)) ≤ Real.exp ((k : ℝ) / (37 * (m : ℝ))) :=
    (by linarith : (k : ℝ) / (37 * (m : ℝ)) ≤ (k : ℝ) / (37 * (m : ℝ)) + 1).trans
      (Real.add_one_le_exp _)
  have hpow : ((k : ℝ) / (37 * (m : ℝ))) ^ m ≤ Real.exp ((k : ℝ) / 37) :=
    (pow_le_pow_left₀ (by positivity) hstep m).trans_eq (by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [(by positivity : (m : ℝ) ≠ 0)])
  have h1 : Real.exp (-(k : ℝ) / 37) ≤ M * (k : ℝ) ^ (-(m : ℝ)) := by
    rw [div_pow] at hpow
    have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < M)).mp hpow)
      (Real.exp_pos (-(k : ℝ) / 37)).le
    have hexp1 : Real.exp ((k : ℝ) / 37) * Real.exp (-(k : ℝ) / 37) = 1 := by
      rw [← Real.exp_add, show (k : ℝ) / 37 + -(k : ℝ) / 37 = 0 by ring, Real.exp_zero]
    have hmul : (k : ℝ) ^ m * Real.exp (-(k : ℝ) / 37) ≤ M :=
      h2.trans_eq (by
        calc Real.exp ((k : ℝ) / 37) * M * Real.exp (-(k : ℝ) / 37)
            = M * (Real.exp ((k : ℝ) / 37) * Real.exp (-(k : ℝ) / 37)) := by ring
          _ = M := by rw [hexp1, mul_one])
    rw [Real.rpow_neg hk_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hk_pos m)]
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)) (by positivity))

/-- Uniform upper bound for the diagonal normalized Bergman kernel $R_k(z, z)$ on the fundamental
domain $\mathcal{D}$ for any $A \ge 1$ and even $k \ge 4$. -/
theorem thm_nearthecusp_i {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 4 ≤ k → ∀ {z : ℍ}, z ∈ ModularGroup.fd →
      ((∃ n : ℤ, |(n : ℝ) - ((k : ℝ) - 1) / (4 * Real.pi * z.im)| ≤
          Real.sqrt k * Real.log k / z.im) →
        (CuspForm.normBergmanKernel k z z).re ≤ C * (1 + z.im / Real.sqrt k)) ∧
      ((∀ n : ℤ, Real.sqrt k * Real.log k / z.im <
          |(n : ℝ) - ((k : ℝ) - 1) / (4 * Real.pi * z.im)|) →
        (CuspForm.normBergmanKernel k z z).re ≤ C * (k : ℝ) ^ (-A)) := by
  obtain ⟨C₁, hC₁_pos, hbd1⟩ := normBergmanKernel_diag_le_one_add_im_div_sqrt
  obtain ⟨C₂, hC₂_pos, hbd2⟩ := thm_nearthecusp_ii
  obtain ⟨C₀, hC₀_pos, hclean⟩ := normBergmanKernel_diag_cleaned_approx
  obtain ⟨M_A, hMA_pos, hexpA⟩ := exp_neg_div_37_le_rpow hA
  let C_far : ℝ := max (C₂ * M_A) (16 * Real.exp ((A + 1) ^ 2 / 160) + C₀ * M_A)
  let C : ℝ := max C₁ C_far
  refine ⟨C, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun {k} hk_even hk {z} hz ↦ ⟨?_, ?_⟩⟩
  · intro _
    exact (hbd1 hk_even hk hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity [z.im_pos]))
  · intro hfar
    have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlog_ge1 : 1 ≤ Real.log (k : ℝ) := by
      have he4 : Real.exp 1 ≤ (k : ℝ) :=
        (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4)).le.trans hk_ge4
      simpa using Real.log_le_log (Real.exp_pos 1) he4
    rcases lt_or_ge z.im 2 with hz2 | hz2
    · exfalso
      set μ : ℝ := ((k : ℝ) - 1) / (4 * Real.pi * z.im)
      let n₀ : ℤ := ⌊μ + 1 / 2⌋
      have hn₀_dist : |(n₀ : ℝ) - μ| ≤ 1 / 2 := abs_le.mpr
        ⟨by linarith [Int.sub_one_lt_floor (μ + 1 / 2)], by linarith [Int.floor_le (μ + 1 / 2)]⟩
      have hsqrt_ge2 : 2 ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by linarith)
      have hquot_gt1 : 1 < Real.sqrt k * Real.log k / z.im :=
        (one_lt_div z.im_pos).mpr (by nlinarith)
      linarith [hfar n₀]
    · rcases le_or_gt ((k : ℝ) / (2 * Real.pi)) z.im with hy_hi | hy_lo
      · calc (CuspForm.normBergmanKernel k z z).re
            ≤ C₂ * (M_A * (k : ℝ) ^ (-A)) :=
              (hbd2 hk_even hk hz hy_hi).trans (mul_le_mul_of_nonneg_left (hexpA hk) hC₂_pos.le)
          _ = (C₂ * M_A) * (k : ℝ) ^ (-A) := by ring
          _ ≤ C * (k : ℝ) ^ (-A) :=
              mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
                (by positivity)
      · have hc := hclean hk_even hk hz2
        set κ : ℝ := (k : ℝ) - 1
        set Y : ℝ := 4 * Real.pi * z.im
        have hY_pos : 0 < Y := by dsimp only [Y]; positivity [z.im_pos]
        have hκ_ge3 : (3 : ℝ) ≤ κ := by dsimp only [κ]; linarith
        have hκ_pos : 0 < κ := by linarith
        have hY_lt : Y < 2 * (k : ℝ) := by
          dsimp only [Y]; linarith [(lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hy_lo]
        set a : ℝ := 9 * Y ^ 2 / (32 * κ)
        have ha_pos : 0 < a := by dsimp only [a]; positivity
        set T : ℝ := Real.sqrt k * Real.log k / z.im
        have hgauss := tsum_exp_neg_sq_le_of_forall_gt ha_pos (κ / Y)
          (by dsimp only [T]; positivity [z.im_pos]) hfar
        have hwin_le := (tsum_nearCusp_window_le_tsum_gauss hκ_pos hY_pos hgauss.1).trans hgauss.2
        have hpref := (prefactor_stirling_bounds hk hY_pos.le).2
        have hsqrt_a : Real.sqrt (Real.pi / a) ≤ 4 * Real.sqrt κ / Y :=
          sqrt_pi_div_nearCuspCoeff_le hκ_pos hY_pos
        have hsqrt_κ1 : 1 ≤ Real.sqrt κ := Real.le_sqrt_of_sq_le (by linarith)
        have hamp_le : (2 * Y / Real.sqrt κ) * (2 + Real.sqrt (Real.pi / a)) ≤ 16 * (k : ℝ) := by
          calc (2 * Y / Real.sqrt κ) * (2 + Real.sqrt (Real.pi / a))
              ≤ (2 * Y / Real.sqrt κ) * (2 + 4 * Real.sqrt κ / Y) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 4 * (Y / Real.sqrt κ) + 8 := by
                field_simp [(Real.sqrt_pos.mpr hκ_pos).ne', hY_pos.ne']; ring
            _ ≤ 16 * (k : ℝ) := by linarith [div_le_self hY_pos.le hsqrt_κ1]
        have haT_ge : 40 * (Real.log k) ^ 2 ≤ a * T ^ 2 := by
          have hsimp : a * T ^ 2 = (9 * Real.pi ^ 2 / 2) * ((k : ℝ) / κ) * (Real.log k) ^ 2 := by
            dsimp only [a, T, Y]
            rw [div_pow (Real.sqrt k * Real.log k) z.im 2, mul_pow (Real.sqrt k) (Real.log k) 2,
              Real.sq_sqrt hk_pos.le]
            field_simp [hκ_pos.ne', z.im_ne_zero]; ring
          rw [hsimp]
          have hpi_sq : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          have hkκ : (1 : ℝ) ≤ (k : ℝ) / κ :=
            (one_le_div hκ_pos).mpr (by dsimp only [κ]; linarith)
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        have hk_exp_le : (k : ℝ) * Real.exp (-a * T ^ 2) ≤
            Real.exp ((A + 1) ^ 2 / 160) * (k : ℝ) ^ (-A) := by
          set L : ℝ := Real.log k
          have hk_eq : (k : ℝ) = Real.exp L := (Real.exp_log hk_pos).symm
          have hrpow_eq : (k : ℝ) ^ (-A) = Real.exp (-A * L) := by
            rw [Real.rpow_def_of_pos hk_pos, mul_comm]
          calc (k : ℝ) * Real.exp (-a * T ^ 2)
              ≤ Real.exp L * Real.exp (-40 * L ^ 2) := by
                rw [← hk_eq]
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk_pos.le
            _ = Real.exp (L - 40 * L ^ 2) := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp ((A + 1) ^ 2 / 160 + (-A * L)) :=
                Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (20 * L - (A + 1) / 4)])
            _ = Real.exp ((A + 1) ^ 2 / 160) * (k : ℝ) ^ (-A) := by rw [Real.exp_add, hrpow_eq]
        have hwin_nn : 0 ≤ ∑' m : ℕ, if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
            Real.exp (nearCuspPhase κ Y m) else 0 :=
          tsum_nonneg fun m ↦ by split_ifs <;> positivity
        have hmain_far : (2 * Y / (Nat.factorial (k - 1) : ℝ)) * (κ / Real.exp 1) ^ (k - 1) *
              (∑' m : ℕ, if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
                Real.exp (nearCuspPhase κ Y m) else 0) ≤
            16 * Real.exp ((A + 1) ^ 2 / 160) * (k : ℝ) ^ (-A) := by
          calc _ ≤ ((2 * Y / Real.sqrt κ) * (2 + Real.sqrt (Real.pi / a))) *
                Real.exp (-a * T ^ 2) := by
                simpa only [mul_assoc] using mul_le_mul hpref hwin_le hwin_nn (by positivity)
            _ ≤ 16 * ((k : ℝ) * Real.exp (-a * T ^ 2)) := by
                simpa only [mul_assoc] using
                  mul_le_mul_of_nonneg_right hamp_le (Real.exp_pos _).le
            _ ≤ 16 * Real.exp ((A + 1) ^ 2 / 160) * (k : ℝ) ^ (-A) := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hk_exp_le (by norm_num)
        have herr_far : C₀ * Real.exp (-(k : ℝ) / 37) ≤ C₀ * M_A * (k : ℝ) ^ (-A) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hexpA hk) hC₀_pos.le
        have hC_ge : 16 * Real.exp ((A + 1) ^ 2 / 160) + C₀ * M_A ≤ C :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hrpow_nn : 0 ≤ (k : ℝ) ^ (-A) := by positivity
        nlinarith [(abs_le.mp hc).2]

private lemma one_div_nine_le_exp_neg_nine_eighths :
    (1 / 9 : ℝ) ≤ Real.exp (-9 / 8 : ℝ) := by
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he2 : Real.exp (9 / 8 : ℝ) ≤ 9 :=
    (Real.exp_le_exp.mpr (by norm_num : (9 / 8 : ℝ) ≤ 1 + 1)).trans
      (by rw [Real.exp_add]; nlinarith [Real.exp_pos 1])
  calc (1 / 9 : ℝ) = (9 : ℝ)⁻¹ := by norm_num
    _ ≤ (Real.exp (9 / 8 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) he2
    _ = Real.exp (-9 / 8 : ℝ) := by rw [← Real.exp_neg]; norm_num

private lemma mul_exp_neg_div_37_le_of_ceil_le {C₀ M : ℝ} (hC₀ : 0 < C₀) (hM : 0 < M) {k : ℕ}
    (hk : ⌈37 * Real.log (M * C₀ + 1)⌉₊ ≤ k) :
    C₀ * Real.exp (-(k : ℝ) / 37) ≤ 1 / M := by
  have hk_r : 37 * Real.log (M * C₀ + 1) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hexp_ge : M * C₀ + 1 ≤ Real.exp ((k : ℝ) / 37) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
  have hexp_inv : Real.exp (-(k : ℝ) / 37) ≤ (M * C₀ + 1)⁻¹ := by
    rw [neg_div, Real.exp_neg]; exact inv_anti₀ (by positivity) hexp_ge
  calc C₀ * Real.exp (-(k : ℝ) / 37) ≤ C₀ * (M * C₀ + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_inv hC₀.le
    _ ≤ 1 / M := by rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hM]; linarith

private lemma sqrt_div_three_le_third_div {κ Y : ℝ} (hκ : 1 ≤ κ) (hY : 0 < Y) :
    Real.sqrt κ / (3 * Y) ≤ (1 / 3 : ℝ) * (κ / Y) := by
  have hsκ : Real.sqrt κ ≤ κ :=
    (Real.sqrt_le_sqrt (by nlinarith : κ ≤ κ ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
  rw [show (1 / 3 : ℝ) * (κ / Y) = κ / (3 * Y) by ring]
  exact div_le_div_of_nonneg_right hsκ (by positivity)

private lemma neg_one_eighth_le_nearCuspPhase {κ Y t : ℝ} (hκ : 1 ≤ κ) (hY : 0 < Y)
    (ht : |t - κ / Y| ≤ Real.sqrt κ / (3 * Y)) :
    (-1 / 8 : ℝ) ≤ nearCuspPhase κ Y t := by
  have hκ_pos : 0 < κ := by linarith
  have hquad := (nearCuspPhase_quadratic_bounds hκ_pos hY
    (ht.trans (sqrt_div_three_le_third_div hκ hY))).1
  have hsq : (t - κ / Y) ^ 2 ≤ (Real.sqrt κ / (3 * Y)) ^ 2 :=
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ht 2)
  have h1 : (9 * Y ^ 2 / (8 * κ)) * (t - κ / Y) ^ 2 ≤
      (9 * Y ^ 2 / (8 * κ)) * (Real.sqrt κ / (3 * Y)) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h2 : (9 * Y ^ 2 / (8 * κ)) * (Real.sqrt κ / (3 * Y)) ^ 2 = 1 / 8 := by
    rw [div_pow, Real.sq_sqrt hκ_pos.le]; field_simp [hκ_pos.ne', hY.ne']; ring
  linarith

/-- Lower bound $R_k(z, z) \gg 1$ for even $k$ sufficiently large and $z \in \mathcal{D}$ with
$2 \le \mathrm{Im}\, z \le \sqrt{k} / (12\pi)$. -/
theorem thm_nearthecusp_iii_low :
    ∃ k₀ ≥ 4, ∃ c > 0, ∀ {k : ℕ}, Even k → k₀ ≤ k → ∀ {z : ℍ}, z ∈ ModularGroup.fd →
      2 ≤ z.im → z.im ≤ Real.sqrt k / (12 * Real.pi) →
      c ≤ (CuspForm.normBergmanKernel k z z).re := by
  obtain ⟨C₀, hC₀_pos, hclean⟩ := normBergmanKernel_diag_cleaned_approx
  let k₀ : ℕ := max 4 ⌈37 * Real.log (32 * C₀ + 1)⌉₊
  refine ⟨k₀, le_max_left _ _, 1 / 32, by norm_num, fun {k} hk_even hk_ge {z} _ hz2 hz_hi ↦ ?_⟩
  have hk : 4 ≤ k := (le_max_left 4 _).trans hk_ge
  have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc := hclean hk_even hk hz2
  set κ : ℝ := (k : ℝ) - 1
  set Y : ℝ := 4 * Real.pi * z.im
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity [z.im_pos]
  have hκ_ge1 : (1 : ℝ) ≤ κ := by dsimp only [κ]; linarith
  have hκ_pos : 0 < κ := by linarith
  set S : ℝ := Real.sqrt κ / (3 * Y)
  have hS_ge_half : 1 / 2 ≤ S := by
    have h3Y_le : 3 * Y ≤ Real.sqrt k := by
      dsimp only [Y]; linarith [(le_div_iff₀ (by positivity : 0 < 12 * Real.pi)).mp hz_hi]
    rw [le_div_iff₀ (by positivity : 0 < 3 * Y)]
    linarith [half_mul_sqrt_le_sqrt_sub_one hk]
  have hS_le_third : S ≤ (1 / 3 : ℝ) * (κ / Y) := sqrt_div_three_le_third_div hκ_ge1 hY_pos
  have hterm_ge : ∀ m : ℕ,
      (if |(m : ℝ) - κ / Y| ≤ S then Real.exp (-1 / 8 : ℝ) else 0) ≤
      (if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
        Real.exp (nearCuspPhase κ Y m) else 0) := fun m ↦ by
    split_ifs with hS h3
    · exact Real.exp_le_exp.mpr (neg_one_eighth_le_nearCuspPhase hκ_ge1 hY_pos hS)
    · exact absurd (hS.trans hS_le_third) h3
    · positivity
    · exact le_rfl
  let f_S_nat : ℕ → ℝ := fun m ↦ if |(m : ℝ) - κ / Y| ≤ S then (1 : ℝ) else 0
  let f_S_int : ℤ → ℝ := fun n ↦ if |(n : ℝ) - κ / Y| ≤ S then (1 : ℝ) else 0
  have hsum_fS_int : Summable f_S_int := by
    refine summable_of_ne_finset_zero (s := Finset.Icc ⌈κ / Y - S⌉ ⌊κ / Y + S⌋) fun n hn ↦ ?_
    have hnot : ¬(|(n : ℝ) - κ / Y| ≤ S) := by
      rw [← Set.mem_ofPred_eq (p := fun j : ℤ ↦ |(j : ℝ) - κ / Y| ≤ S),
        setOf_abs_sub_le_eq_Icc, Finset.mem_coe]
      exact hn
    dsimp only [f_S_int]; exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  have hsum_fS_nat : Summable f_S_nat :=
    (hsum_fS_int.comp_injective Nat.cast_injective).congr fun m ↦ by simp [f_S_int, f_S_nat]
  have hnat_eq_int : (∑' m : ℕ, f_S_nat m) = ∑' n : ℤ, f_S_int n := by
    simp_rw [show ∀ m : ℕ, f_S_nat m = f_S_int (m : ℤ) from fun m ↦ by simp [f_S_nat, f_S_int]]
    refine Nat.cast_injective.tsum_eq fun n hn ↦ ?_
    have hmem : |(n : ℝ) - κ / Y| ≤ S := by
      by_contra hnot
      exact hn (by dsimp only [f_S_int]; exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
    have hn_pos : 0 ≤ n := by
      have h2 : (0 : ℝ) < (n : ℝ) := by
        linarith [(abs_le.mp (hmem.trans hS_le_third)).1, div_pos hκ_pos hY_pos]
      exact_mod_cast h2.le
    exact ⟨n.toNat, Int.toNat_of_nonneg hn_pos⟩
  have hwin_ge : Real.exp (-1 / 8 : ℝ) * S ≤
      ∑' m : ℕ, (if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
        Real.exp (nearCuspPhase κ Y m) else 0) := by
    have h1 := Summable.tsum_le_tsum hterm_ge
      ((hsum_fS_nat.mul_left (Real.exp (-1 / 8 : ℝ))).congr fun m ↦ by
        dsimp only [f_S_nat]; split_ifs <;> ring)
      (summable_nearCusp_window κ Y)
    have h2 : (∑' m : ℕ, if |(m : ℝ) - κ / Y| ≤ S then Real.exp (-1 / 8 : ℝ) else 0) =
        Real.exp (-1 / 8 : ℝ) * ∑' m : ℕ, f_S_nat m :=
      (tsum_congr fun m ↦ by dsimp only [f_S_nat]; split_ifs <;> ring).trans tsum_mul_left
    rw [h2, hnat_eq_int, show (∑' n : ℤ, f_S_int n) =
        ({n : ℤ | |(n : ℝ) - κ / Y| ≤ S}.ncard : ℝ) from
          tsum_indicator_int_sub_le_eq_ncard (κ / Y) S] at h1
    exact (mul_le_mul_of_nonneg_left (card_int_sub_le_ge_lower (κ / Y) hS_ge_half)
      (Real.exp_pos _).le).trans h1
  have hpref_lo := (prefactor_stirling_bounds hk hY_pos.le).1
  have hprod_ge : (1 / 16 : ℝ) ≤
      (2 * Y / (Nat.factorial (k - 1) : ℝ)) * (κ / Real.exp 1) ^ (k - 1) *
        ∑' m : ℕ, (if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
          Real.exp (nearCuspPhase κ Y m) else 0) := by
    calc (1 / 16 : ℝ) ≤ (2 / 3 : ℝ) * Real.exp (-9 / 8 : ℝ) := by
          linarith [one_div_nine_le_exp_neg_nine_eighths]
      _ = ((2 / Real.exp 1) * (Y / Real.sqrt κ)) * (Real.exp (-1 / 8 : ℝ) * S) := by
          dsimp only [S]
          rw [show (-9 / 8 : ℝ) = -1 + (-1 / 8 : ℝ) by norm_num, Real.exp_add, Real.exp_neg]
          field_simp [(Real.exp_pos 1).ne', (Real.sqrt_pos.mpr hκ_pos).ne', hY_pos.ne']
      _ ≤ _ := mul_le_mul hpref_lo hwin_ge (by positivity) (by positivity)
  have herr_small : C₀ * Real.exp (-(k : ℝ) / 37) ≤ 1 / 32 :=
    mul_exp_neg_div_37_le_of_ceil_le hC₀_pos (by norm_num) ((le_max_right 4 _).trans hk_ge)
  linarith [(abs_le.mp hc).1]

/-- Fluctuation lower bound $R_k(z, z) \gg \mathrm{Im}\, z / \sqrt{k}$ for even $k$ sufficiently
large and $z \in \mathcal{D}$ with $\sqrt{k} / (12\pi) < \mathrm{Im}\, z < k / (2\pi)$ when
$|(k - 1) / (4\pi\,\mathrm{Im}\, z) - n| \le \sqrt{k - 1} / (12\pi\,\mathrm{Im}\, z)$ for some
$n \in \mathbb{N}$. -/
theorem thm_nearthecusp_iii_high :
    ∃ k₀ ≥ 4, ∃ c > 0, ∀ {k : ℕ}, Even k → k₀ ≤ k → ∀ {z : ℍ}, z ∈ ModularGroup.fd →
      Real.sqrt k / (12 * Real.pi) < z.im → z.im < (k : ℝ) / (2 * Real.pi) →
      (∃ n : ℕ, |((k : ℝ) - 1) / (4 * Real.pi * z.im) - (n : ℝ)| ≤
        Real.sqrt ((k : ℝ) - 1) / (12 * Real.pi * z.im)) →
      c * (z.im / Real.sqrt k) ≤ (CuspForm.normBergmanKernel k z z).re := by
  obtain ⟨C₀, hC₀_pos, hclean⟩ := normBergmanKernel_diag_cleaned_approx
  let k₀ : ℕ := max 9216 ⌈37 * Real.log (48 * C₀ + 1)⌉₊
  refine ⟨k₀, (by norm_num : 4 ≤ 9216).trans (le_max_left _ _), 1, zero_lt_one,
    fun {k} hk_even hk_ge {z} _ hz_lo _ ⟨n, hn⟩ ↦ ?_⟩
  have hk9216 : 9216 ≤ k := (le_max_left _ _).trans hk_ge
  have hk : 4 ≤ k := by omega
  have hz2 : 2 ≤ z.im := by
    have hk_r : (9216 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9216
    have hs96 : (96 : ℝ) ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by linarith)
    exact (((lt_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_lt_four]) :
      (2 : ℝ) < Real.sqrt k / (12 * Real.pi)).trans hz_lo).le
  have hc := hclean hk_even hk hz2
  set κ : ℝ := (k : ℝ) - 1
  set Y : ℝ := 4 * Real.pi * z.im
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity [z.im_pos]
  have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hκ_ge1 : (1 : ℝ) ≤ κ := by dsimp only [κ]; linarith
  have hκ_pos : 0 < κ := by linarith
  have hn_dist : |(n : ℝ) - κ / Y| ≤ Real.sqrt κ / (3 * Y) := by
    rw [abs_sub_comm]
    simpa [κ, Y, show 12 * Real.pi * z.im = 3 * (4 * Real.pi * z.im) by ring] using hn
  have hn_in_win : |(n : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) :=
    hn_dist.trans (sqrt_div_three_le_third_div hκ_ge1 hY_pos)
  have hwin_ge : Real.exp (-1 / 8 : ℝ) ≤
      ∑' m : ℕ, (if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
        Real.exp (nearCuspPhase κ Y m) else 0) := by
    have hsingle := (summable_nearCusp_window κ Y).le_tsum n fun m _ ↦ by split_ifs <;> positivity
    simp only [hn_in_win, ↓reduceIte] at hsingle
    exact (Real.exp_le_exp.mpr (neg_one_eighth_le_nearCuspPhase hκ_ge1 hY_pos hn_dist)).trans
      hsingle
  have hpref_lo := (prefactor_stirling_bounds hk hY_pos.le).1
  have hmain_ge : 2 * (z.im / Real.sqrt k) ≤
      (2 * Y / (Nat.factorial (k - 1) : ℝ)) * (κ / Real.exp 1) ^ (k - 1) *
        ∑' m : ℕ, (if |(m : ℝ) - κ / Y| ≤ (1 / 3 : ℝ) * (κ / Y) then
          Real.exp (nearCuspPhase κ Y m) else 0) := by
    have hdiv_ge : z.im / Real.sqrt k ≤ z.im / Real.sqrt κ :=
      div_le_div_of_nonneg_left z.im_pos.le (Real.sqrt_pos.mpr hκ_pos)
        (Real.sqrt_le_sqrt (by dsimp only [κ]; linarith))
    have hconst_ge : 2 ≤ 8 * Real.pi * Real.exp (-9 / 8 : ℝ) := by
      nlinarith [Real.pi_gt_three, one_div_nine_le_exp_neg_nine_eighths,
        Real.exp_pos (-9 / 8 : ℝ)]
    calc 2 * (z.im / Real.sqrt k)
        ≤ (8 * Real.pi * Real.exp (-9 / 8 : ℝ)) * (z.im / Real.sqrt κ) :=
          mul_le_mul hconst_ge hdiv_ge (by positivity [z.im_pos]) (by positivity)
      _ = ((2 / Real.exp 1) * (Y / Real.sqrt κ)) * Real.exp (-1 / 8 : ℝ) := by
          dsimp only [Y]
          rw [show (-9 / 8 : ℝ) = -1 + (-1 / 8 : ℝ) by norm_num, Real.exp_add, Real.exp_neg]
          field_simp [(Real.exp_pos 1).ne', (Real.sqrt_pos.mpr hκ_pos).ne']; ring
      _ ≤ _ := mul_le_mul hpref_lo hwin_ge (by positivity) (by positivity)
  have herr_le : C₀ * Real.exp (-(k : ℝ) / 37) ≤ z.im / Real.sqrt k := by
    have h1_48 : C₀ * Real.exp (-(k : ℝ) / 37) ≤ 1 / 48 :=
      mul_exp_neg_div_37_le_of_ceil_le hC₀_pos (by norm_num) ((le_max_right 9216 _).trans hk_ge)
    have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by positivity)
    have h1 : (1 / 48 : ℝ) ≤ 1 / (12 * Real.pi) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_lt_four])
    have h2 : 1 / (12 * Real.pi) ≤ z.im / Real.sqrt k := by
      rw [div_le_div_iff₀ (by positivity) hsk_pos]
      linarith [(div_lt_iff₀ (by positivity : 0 < 12 * Real.pi)).mp hz_lo]
    exact h1_48.trans (h1.trans h2)
  linarith [(abs_le.mp hc).1]

end NearTheCusp

/-! ### 3. Steiner's Global Bound (`eq:SteinerBoundIntro`) -/

section SteinerGlobalBound

private lemma normBergmanKernel_diag_re_eq_sum {k : ℕ} (hk : 4 ≤ k)
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B) (z : ℍ) :
    (CuspForm.normBergmanKernel k z z).re =
      (8 * Real.pi / ((k : ℝ) - 1)) * ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2 := by
  have hcard : Fintype.card (Fin (dimCuspForm k)) = Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ)) :=
    (Fintype.card_fin _).trans (dimCuspForm_def k)
  rw [CuspForm.normBergmanKernel_eq_sum hk B hB hcard z z]
  have hsum : ∑ j, ((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * B j z *
        star (((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * B j z) =
      ((∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [normalizedCuspForm_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma normBergmanKernel_diag_re_sl_smul {k : ℕ} (hk : 4 ≤ k) (γ : SL(2, ℤ)) (z : ℍ) :
    (CuspForm.normBergmanKernel k (γ • z) (γ • z)).re =
      (CuspForm.normBergmanKernel k z z).re := by
  rw [normBergmanKernel_diag_re_eq_sum hk (peterssonBasis_isPeterssonONB k) (γ • z),
    normBergmanKernel_diag_re_eq_sum hk (peterssonBasis_isPeterssonONB k) z]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_normalizedCuspForm_sl_smul]

/-- Global uniform bound $R_k(z, z) \ll \sqrt{k}$ for all $k \ge 4$ and all $z \in \mathbb{H}$. -/
theorem normBergmanKernel_diag_le_mul_sqrt :
    ∃ C > 0, ∀ {k : ℕ}, 4 ≤ k → ∀ z : ℍ,
      (CuspForm.normBergmanKernel k z z).re ≤ C * Real.sqrt k := by
  obtain ⟨C₁, hC₁_pos, hbd1⟩ := normBergmanKernel_diag_le_one_add_im_div_sqrt
  obtain ⟨C₂, hC₂_pos, hbd2⟩ := thm_nearthecusp_ii
  let C : ℝ := max (2 * C₁) C₂
  refine ⟨C, by positivity, fun {k} hk z ↦ ?_⟩
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z
    rw [← normBergmanKernel_diag_re_sl_smul hk γ z]
    set w : ℍ := γ • z
    have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsk_ge2 : 2 ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by linarith)
    rcases le_or_gt w.im ((k : ℝ) / (2 * Real.pi)) with hw_lo | hw_hi
    · have hsk_pos : 0 < Real.sqrt k := by linarith
      have hw_div : w.im / Real.sqrt k ≤ Real.sqrt k := by
        calc w.im / Real.sqrt k
            ≤ ((k : ℝ) / (2 * Real.pi)) / Real.sqrt k :=
              div_le_div_of_nonneg_right hw_lo hsk_pos.le
          _ ≤ (k : ℝ) / Real.sqrt k :=
              div_le_div_of_nonneg_right
                (div_le_self (by positivity) (by linarith [Real.pi_gt_three])) hsk_pos.le
          _ = Real.sqrt k := by rw [div_eq_iff hsk_pos.ne', Real.mul_self_sqrt (by positivity)]
      calc (CuspForm.normBergmanKernel k w w).re
          ≤ C₁ * (2 * Real.sqrt k) :=
            (hbd1 hk_even hk hγ).trans (mul_le_mul_of_nonneg_left (by linarith) hC₁_pos.le)
        _ = (2 * C₁) * Real.sqrt k := by ring
        _ ≤ C * Real.sqrt k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · calc (CuspForm.normBergmanKernel k w w).re
          ≤ C₂ * Real.exp (-(k : ℝ) / 37) := hbd2 hk_even hk hγ hw_hi.le
        _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hC₂_pos.le
        _ ≤ C * Real.sqrt k := by have : C₂ ≤ C := le_max_right _ _; nlinarith
  · rw [CuspForm.normBergmanKernel_eq_zero_of_odd hk_odd, Complex.zero_re]; positivity

/-- Pointwise Steiner bound $(\mathrm{Im}\, z)^{k / 2} |f(z)| \ll k^{3 / 4} \|f\|_2$ uniformly for
all $k \ge 4$, all level-one weight-$k$ cusp forms $f$, and all $z \in \mathbb{H}$. -/
theorem norm_weighted_le_mul_rpow_peterssonNorm :
    ∃ C > 0, ∀ {k : ℕ}, 4 ≤ k → ∀ (f : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ),
      z.im ^ ((k : ℝ) / 2) * ‖f z‖ ≤ C * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f := by
  obtain ⟨C₀, hC₀_pos, hR⟩ := normBergmanKernel_diag_le_mul_sqrt
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀_pos, fun {k} hk f z ↦ ?_⟩
  have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hcs := CuspForm.norm_weighted_le_sqrt_normBergmanKernel_mul_peterssonNorm hk f z
  rw [show Real.sqrt (CuspForm.peterssonInnerFd f f).re = peterssonNorm f by
    rw [peterssonNorm_def, peterssonNormSq_def]] at hcs
  have hk1_le : ((k : ℝ) - 1) / (8 * Real.pi) ≤ (k : ℝ) :=
    (div_le_self (by linarith) (by linarith [Real.pi_gt_three])).trans (by linarith)
  have hprod_le : ((k : ℝ) - 1) / (8 * Real.pi) * (CuspForm.normBergmanKernel k z z).re ≤
      C₀ * (k : ℝ) ^ (3 / 2 : ℝ) := by
    calc ((k : ℝ) - 1) / (8 * Real.pi) * (CuspForm.normBergmanKernel k z z).re
        ≤ (k : ℝ) * (C₀ * Real.sqrt k) :=
          mul_le_mul hk1_le (hR hk z) (CuspForm.normBergmanKernel_diag_nonneg hk z) hk_pos.le
      _ = C₀ * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]; ring
      _ = C₀ * (k : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hk_pos]; congr 2; norm_num
  have hsqrt_le : Real.sqrt (((k : ℝ) - 1) / (8 * Real.pi) *
        (CuspForm.normBergmanKernel k z z).re) ≤
      Real.sqrt C₀ * (k : ℝ) ^ (3 / 4 : ℝ) := by
    calc Real.sqrt (((k : ℝ) - 1) / (8 * Real.pi) * (CuspForm.normBergmanKernel k z z).re)
        ≤ Real.sqrt (C₀ * (k : ℝ) ^ (3 / 2 : ℝ)) := Real.sqrt_le_sqrt hprod_le
      _ = Real.sqrt C₀ * Real.sqrt ((k : ℝ) ^ (3 / 2 : ℝ)) := Real.sqrt_mul hC₀_pos.le _
      _ = Real.sqrt C₀ * (k : ℝ) ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow ((k : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul hk_pos.le]
          congr 2; norm_num
  exact hcs.trans (mul_le_mul_of_nonneg_right hsqrt_le (peterssonNorm_nonneg f))

/-- Steiner's global supremum bound on $\mathbb{H}$ (`eq:SteinerBoundIntro`):
$\sup_{z \in \mathbb{H}} (\mathrm{Im}\, z)^{k / 2} |f(z)| \ll k^{3 / 4} \|f\|_2$ for $k \ge 4$. -/
theorem supNormOn_univ_normalizedCuspForm_le_mul_rpow :
    ∃ C > 0, ∀ {k : ℕ}, 4 ≤ k → ∀ f : CuspForm 𝒮ℒ (k : ℤ),
      supNormOn Set.univ (normalizedCuspForm k f) ≤
        C * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f := by
  obtain ⟨C, hC_pos, hpw⟩ := norm_weighted_le_mul_rpow_peterssonNorm
  refine ⟨C, hC_pos, fun {k} hk f ↦ supNormOn_normalizedCuspForm_le
    (mul_nonneg (by positivity) (peterssonNorm_nonneg f)) fun z _ ↦ ?_⟩
  rw [norm_normalizedCuspForm]; exact hpw hk f z

/-- Steiner's global supremum bound on the fundamental domain $\mathcal{D}$:
$\sup_{z \in \mathcal{D}} (\mathrm{Im}\, z)^{k / 2} |f(z)| \ll k^{3 / 4} \|f\|_2$ for $k \ge 4$. -/
theorem supNormOn_fd_normalizedCuspForm_le_mul_rpow :
    ∃ C > 0, ∀ {k : ℕ}, 4 ≤ k → ∀ f : CuspForm 𝒮ℒ (k : ℤ),
      supNormOn ModularGroup.fd (normalizedCuspForm k f) ≤
        C * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f := by
  obtain ⟨C, hC_pos, huniv⟩ := supNormOn_univ_normalizedCuspForm_le_mul_rpow
  exact ⟨C, hC_pos, fun {k} hk f ↦ (supNormOn_fd_eq_univ k f).trans_le (huniv hk f)⟩

end SteinerGlobalBound

/-! ### 4. Uniform Variance Estimates Near the Cusp (`prop:nearthecusp`, `eq:var >> k^1/2`) -/

section VarianceNearTheCusp

private lemma integral_norm_sq_eq_covarKernel_diag_re (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    (∫ u, ‖normalizedRandomCuspForm k B u z‖ ^ 2 ∂sphereProb (dimCuspForm k)) =
      (covarKernel k B z z).re := by
  have hmul (u : SphereSample (dimCuspForm k)) :
      normalizedRandomCuspForm k B u z * star (normalizedRandomCuspForm k B u z) =
        ((‖normalizedRandomCuspForm k B u z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [covarKernel_def]; simp_rw [hmul]; rw [integral_complex_ofReal, Complex.ofReal_re]

private lemma covarKernel_diag_re_eq_mul_normBergmanKernel {k : ℕ} (hk : 4 ≤ k)
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B) (z : ℍ) :
    (covarKernel k B z z).re =
      ((k : ℝ) - 1) / (8 * Real.pi * (dimCuspForm k : ℝ)) *
        (CuspForm.normBergmanKernel k z z).re := by
  have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have h8pi_ne : 8 * Real.pi ≠ 0 := by positivity
  rw [covarKernel_diag_re, normBergmanKernel_diag_re_eq_sum hk hB z, one_div,
    div_eq_mul_inv ((k : ℝ) - 1), mul_inv, div_eq_mul_inv (8 * Real.pi)]
  calc (dimCuspForm k : ℝ)⁻¹ * ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2
      = (((k : ℝ) - 1) * ((k : ℝ) - 1)⁻¹) * ((8 * Real.pi)⁻¹ * (8 * Real.pi)) *
          (dimCuspForm k : ℝ)⁻¹ * ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2 := by
        rw [mul_inv_cancel₀ hk1_ne, inv_mul_cancel₀ h8pi_ne, one_mul, one_mul]
    _ = (((k : ℝ) - 1) * ((8 * Real.pi)⁻¹ * (dimCuspForm k : ℝ)⁻¹)) *
          (8 * Real.pi * ((k : ℝ) - 1)⁻¹ * ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2) := by ring

private lemma covarKernel_ratio_bounds {k : ℕ} (hk_even : Even k) (hk12 : 12 ≤ k) (hk14 : k ≠ 14) :
    1 / 4 ≤ ((k : ℝ) - 1) / (8 * Real.pi * (dimCuspForm k : ℝ)) ∧
      ((k : ℝ) - 1) / (8 * Real.pi * (dimCuspForm k : ℝ)) ≤ 2 := by
  have hk_r : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk12
  have hN_pos : 0 < (dimCuspForm k : ℝ) :=
    Nat.cast_pos.mpr ((dimCuspForm_pos_iff hk_even).mpr ⟨hk12, hk14⟩)
  have hden_pos : 0 < 8 * Real.pi * (dimCuspForm k : ℝ) := by positivity
  have hN_lo : (k : ℝ) / 26 ≤ (dimCuspForm k : ℝ) := div_26_le_dimCuspForm hk_even hk12 hk14
  have hN_hi : (dimCuspForm k : ℝ) ≤ (k : ℝ) / 12 := dimCuspForm_le_div_twelve hk_even
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have h8pi : 8 * Real.pi ≤ 32 := by linarith [Real.pi_lt_four]
    have hmul : (8 * Real.pi) * (dimCuspForm k : ℝ) ≤ 32 * ((k : ℝ) / 12) :=
      mul_le_mul h8pi hN_hi hN_pos.le (by norm_num)
    linarith
  · rw [div_le_iff₀ hden_pos]
    linarith [mul_le_mul (by linarith [Real.pi_gt_three] : (24 : ℝ) ≤ 8 * Real.pi) hN_lo
      (by positivity) (by positivity)]

/-- Uniform upper bounds for the variance $\mathbb{E}[|h_k(z)|^2] = r_k(z, z)$ on $\mathcal{D}$
for any $A \ge 1$ and even $k \ge 12$, $k \ne 14$ (`prop:nearthecusp`(i)). -/
theorem prop_nearthecusp_i {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {z : ℍ}, z ∈ ModularGroup.fd →
        (∫ u, ‖normalizedRandomCuspForm k B u z‖ ^ 2 ∂sphereProb (dimCuspForm k)) =
          (covarKernel k B z z).re ∧
        ((∃ n : ℤ, |(n : ℝ) - ((k : ℝ) - 1) / (4 * Real.pi * z.im)| ≤
            Real.sqrt k * Real.log k / z.im) →
          (covarKernel k B z z).re ≤ C * (1 + z.im / Real.sqrt k)) ∧
        ((∀ n : ℤ, Real.sqrt k * Real.log k / z.im <
            |(n : ℝ) - ((k : ℝ) - 1) / (4 * Real.pi * z.im)|) →
          (covarKernel k B z z).re ≤ C * (k : ℝ) ^ (-A)) := by
  obtain ⟨C₀, hC₀_pos, hthm⟩ := thm_nearthecusp_i hA
  refine ⟨2 * C₀, by positivity, fun {k} hk_even hk12 hk14 {B} hB {z} hz ↦ ?_⟩
  have hk4 : 4 ≤ k := by omega
  have hrat := (covarKernel_ratio_bounds hk_even hk12 hk14).2
  have hR_nn := CuspForm.normBergmanKernel_diag_nonneg hk4 z
  obtain ⟨hnear, hfar⟩ := hthm hk_even hk4 hz
  refine ⟨integral_norm_sq_eq_covarKernel_diag_re k B z, fun hn ↦ ?_, fun hf ↦ ?_⟩
  · rw [covarKernel_diag_re_eq_mul_normBergmanKernel hk4 hB z]
    simpa only [mul_assoc] using mul_le_mul hrat (hnear hn) hR_nn zero_le_two
  · rw [covarKernel_diag_re_eq_mul_normBergmanKernel hk4 hB z]
    simpa only [mul_assoc] using mul_le_mul hrat (hfar hf) hR_nn zero_le_two

/-- Exponential decay of the variance $\mathbb{E}[|h_k(z)|^2] = r_k(z, z) \ll e^{-k / 37}$ high in
the cusp ($\mathrm{Im}\, z \ge k / (2\pi)$) for even $k \ge 12$, $k \ne 14$
(`prop:nearthecusp`(ii)). -/
theorem prop_nearthecusp_ii :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {z : ℍ}, z ∈ ModularGroup.fd → (k : ℝ) / (2 * Real.pi) ≤ z.im →
        (∫ u, ‖normalizedRandomCuspForm k B u z‖ ^ 2 ∂sphereProb (dimCuspForm k)) =
          (covarKernel k B z z).re ∧
        (covarKernel k B z z).re ≤ C * Real.exp (-(k : ℝ) / 37) := by
  obtain ⟨C₀, hC₀_pos, hthm⟩ := thm_nearthecusp_ii
  refine ⟨2 * C₀, by positivity, fun {k} hk_even hk12 hk14 {B} hB {z} hz hy_hi ↦ ?_⟩
  have hk4 : 4 ≤ k := by omega
  refine ⟨integral_norm_sq_eq_covarKernel_diag_re k B z, ?_⟩
  rw [covarKernel_diag_re_eq_mul_normBergmanKernel hk4 hB z]
  simpa only [mul_assoc] using mul_le_mul (covarKernel_ratio_bounds hk_even hk12 hk14).2
    (hthm hk_even hk4 hz hy_hi) (CuspForm.normBergmanKernel_diag_nonneg hk4 z) zero_le_two

/-- Variance lower bound $\mathbb{E}[|h_k(z)|^2] = r_k(z, z) \gg 1$ for even $k$ sufficiently
large and $z \in \mathcal{D}$ with $2 \le \mathrm{Im}\, z \le \sqrt{k} / (12\pi)$
(`prop:nearthecusp`(iii), lower cusp regime). -/
theorem prop_nearthecusp_iii_low :
    ∃ k₀ ≥ 12, ∃ c > 0, ∀ {k : ℕ}, Even k → k₀ ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {z : ℍ}, z ∈ ModularGroup.fd → 2 ≤ z.im → z.im ≤ Real.sqrt k / (12 * Real.pi) →
        (∫ u, ‖normalizedRandomCuspForm k B u z‖ ^ 2 ∂sphereProb (dimCuspForm k)) =
          (covarKernel k B z z).re ∧
        c ≤ (covarKernel k B z z).re := by
  obtain ⟨k₁, _, c₁, hc₁_pos, hthm⟩ := thm_nearthecusp_iii_low
  refine ⟨max 12 k₁, le_max_left _ _, c₁ / 4, by positivity,
    fun {k} hk_even hk_ge hk14 {B} hB {z} hz hz2 hz_hi ↦ ?_⟩
  have hk12 : 12 ≤ k := (le_max_left 12 k₁).trans hk_ge
  have hk4 : 4 ≤ k := by omega
  have hrat := (covarKernel_ratio_bounds hk_even hk12 hk14).1
  refine ⟨integral_norm_sq_eq_covarKernel_diag_re k B z, ?_⟩
  rw [covarKernel_diag_re_eq_mul_normBergmanKernel hk4 hB z]
  calc c₁ / 4 = (1 / 4) * c₁ := by ring
    _ ≤ ((k : ℝ) - 1) / (8 * Real.pi * (dimCuspForm k : ℝ)) *
          (CuspForm.normBergmanKernel k z z).re :=
        mul_le_mul hrat (hthm hk_even ((le_max_right 12 k₁).trans hk_ge) hz hz2 hz_hi)
          hc₁_pos.le (by linarith)

/-- Fluctuation variance lower bound $\mathbb{E}[|h_k(z)|^2] = r_k(z, z) \gg \mathrm{Im}\, z /
\sqrt{k}$ for even $k$ sufficiently large and $z \in \mathcal{D}$ with
$\sqrt{k} / (12\pi) < \mathrm{Im}\, z < k / (2\pi)$ near a harmonic level (`prop:nearthecusp`(iii),
high cusp regime). -/
theorem prop_nearthecusp_iii_high :
    ∃ k₀ ≥ 12, ∃ c > 0, ∀ {k : ℕ}, Even k → k₀ ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {z : ℍ}, z ∈ ModularGroup.fd →
        Real.sqrt k / (12 * Real.pi) < z.im → z.im < (k : ℝ) / (2 * Real.pi) →
        (∃ n : ℕ, |((k : ℝ) - 1) / (4 * Real.pi * z.im) - (n : ℝ)| ≤
          Real.sqrt ((k : ℝ) - 1) / (12 * Real.pi * z.im)) →
        (∫ u, ‖normalizedRandomCuspForm k B u z‖ ^ 2 ∂sphereProb (dimCuspForm k)) =
          (covarKernel k B z z).re ∧
        c * (z.im / Real.sqrt k) ≤ (covarKernel k B z z).re := by
  obtain ⟨k₁, _, c₁, hc₁_pos, hthm⟩ := thm_nearthecusp_iii_high
  refine ⟨max 12 k₁, le_max_left _ _, c₁ / 4, by positivity,
    fun {k} hk_even hk_ge hk14 {B} hB {z} hz hz_lo hz_hi hn ↦ ?_⟩
  have hk12 : 12 ≤ k := (le_max_left 12 k₁).trans hk_ge
  have hk4 : 4 ≤ k := by omega
  have hrat := (covarKernel_ratio_bounds hk_even hk12 hk14).1
  refine ⟨integral_norm_sq_eq_covarKernel_diag_re k B z, ?_⟩
  rw [covarKernel_diag_re_eq_mul_normBergmanKernel hk4 hB z]
  calc (c₁ / 4) * (z.im / Real.sqrt k) = (1 / 4) * (c₁ * (z.im / Real.sqrt k)) := by ring
    _ ≤ ((k : ℝ) - 1) / (8 * Real.pi * (dimCuspForm k : ℝ)) *
          (CuspForm.normBergmanKernel k z z).re :=
        mul_le_mul hrat (hthm hk_even ((le_max_right 12 k₁).trans hk_ge) hz hz_lo hz_hi hn)
          (by positivity [z.im_pos]) (by linarith)

/-- Existence of a deterministic point $z_k \in \mathcal{D}$ with variance
$r_k(z_k, z_k) \gg \sqrt{k}$ for all sufficiently large even weights $k$ (`eq:var >> k^1/2`). -/
theorem exists_fd_covarKernel_ge_mul_sqrt :
    ∃ k₀ ≥ 12, ∃ c > 0, ∀ {k : ℕ}, Even k → k₀ ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∃ z_k ∈ ModularGroup.fd, c * Real.sqrt k ≤ (covarKernel k B z_k z_k).re := by
  obtain ⟨k₁, hk₁, c₁, hc₁_pos, hprop⟩ := prop_nearthecusp_iii_high
  refine ⟨max k₁ 64, hk₁.trans (le_max_left _ _), c₁ / 32, by positivity,
    fun {k} hk_even hk_ge hk14 {B} hB ↦ ?_⟩
  have hk64 : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right k₁ 64).trans hk_ge
  set y_k : ℝ := ((k : ℝ) - 1) / (4 * Real.pi)
  have hy_gt1 : 1 < y_k := by
    dsimp only [y_k]; rw [one_lt_div (by positivity)]; linarith [Real.pi_lt_four]
  have hy_pos : 0 < y_k := by linarith
  let z_k : ℍ := ⟨⟨0, y_k⟩, hy_pos⟩
  have hzk_re : z_k.re = 0 := rfl
  have hzk_im : z_k.im = y_k := rfl
  have hzk_fd : z_k ∈ ModularGroup.fd := by
    simp only [ModularGroup.fd, Set.mem_ofPred_eq, Complex.normSq_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, hzk_re, hzk_im, abs_zero]
    exact ⟨by nlinarith, by norm_num⟩
  have hz_lo : Real.sqrt k / (12 * Real.pi) < z_k.im := by
    rw [hzk_im, show y_k = 3 * ((k : ℝ) - 1) / (12 * Real.pi) by dsimp only [y_k]; ring]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have hsk_le : Real.sqrt k ≤ (k : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith : (k : ℝ) ≤ (k : ℝ) ^ 2)).trans_eq
        (Real.sqrt_sq (by linarith))
    linarith
  have hz_hi : z_k.im < (k : ℝ) / (2 * Real.pi) := by
    rw [hzk_im, show (k : ℝ) / (2 * Real.pi) = 2 * (k : ℝ) / (4 * Real.pi) by ring]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hn_ex : ∃ n : ℕ, |((k : ℝ) - 1) / (4 * Real.pi * z_k.im) - (n : ℝ)| ≤
      Real.sqrt ((k : ℝ) - 1) / (12 * Real.pi * z_k.im) := by
    refine ⟨1, ?_⟩
    have hprod : 4 * Real.pi * z_k.im = (k : ℝ) - 1 := by
      rw [hzk_im]; dsimp only [y_k]; exact mul_div_cancel₀ _ (by positivity)
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [hprod, div_self hk1_ne, Nat.cast_one, sub_self, abs_zero]; positivity [z_k.im_pos]
  have hvar := (hprop hk_even ((le_max_left k₁ 64).trans hk_ge) hk14 hB hzk_fd hz_lo hz_hi hn_ex).2
  have hy_div_ge : (1 / 32 : ℝ) * Real.sqrt k ≤ z_k.im / Real.sqrt k := by
    have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
    rw [le_div_iff₀ hsk_pos, mul_assoc, Real.mul_self_sqrt (by linarith), hzk_im]
    dsimp only [y_k]; rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  refine ⟨z_k, hzk_fd, ?_⟩
  calc (c₁ / 32) * Real.sqrt k = c₁ * ((1 / 32 : ℝ) * Real.sqrt k) := by ring
    _ ≤ c₁ * (z_k.im / Real.sqrt k) := mul_le_mul_of_nonneg_left hy_div_ge hc₁_pos.le
    _ ≤ (covarKernel k B z_k z_k).re := hvar

end VarianceNearTheCusp

end Papers.arxiv_2508_16813
