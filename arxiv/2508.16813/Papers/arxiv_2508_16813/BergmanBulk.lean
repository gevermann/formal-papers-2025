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

import PaperLib.NumberTheory.Automorphic.HyperbolicLattice.ModularGroupCounting
import PaperLib.NumberTheory.Modular.TruncatedDomain
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho

/-!
# Bergman Kernel Asymptotics and Variance in the Bulk

Asymptotic analysis of the Petersson-normalized weight-$k$ Bergman kernel $R_k(z, w)$ and the
covariance kernel $r_k(z, w)$ of spherical random cusp forms on the excised bulk subdomain
$\mathcal{F}_\delta \subseteq \mathcal{D}$ away from the three elliptic points:

1. **Covariance–Bergman kernel identities**: exact expressing of orthonormal basis sums and
   `covarKernel` via `CuspForm.normBergmanKernel`, together with the diagonal second-moment
   formula `∫ u, ‖normalizedRandomCuspForm k B u z‖ ^ 2 ∂sphereProb (dimCuspForm k) = r_k(z, z)`.
2. **Off-diagonal bulk Bergman asymptotic (`thm_bergman`)**: uniform leading-term asymptotic
   $R_k(z, w) = 2 \left(\frac{2i \sqrt{y v}}{z - \overline{w}}\right)^k +
   O(e^{-c_0 \delta^2 k} + y e^{-k / (17 y^2)})$ for even $k \ge 4$, $0 < \delta < 1$,
   $z \in \mathcal{F}_\delta$, and $|z - w| \le c_0 \delta$.
3. **Bulk variance asymptotics (`prop_bulk_variance_sum`, `prop_bulk_variance`)**: diagonal
   specialization yielding uniform asymptotics for $\sum_j y^k |f_j(z)|^2$ and
   $\mathbb{E}[|h_k(z)|^2]$ on $\mathcal{F}_\delta$.
4. **Positive-area bulk excision (`exists_pos_volume_inter_bulkDomain`)**: for every subset
   $K \subseteq \mathcal{D}$ of positive hyperbolic volume, $K \cap \mathcal{F}_\delta$ retains
   positive hyperbolic volume for some $\delta \in (0, 1)$.

## Main declarations

* `Papers.arxiv_2508_16813.sum_normalizedCuspForm_mul_star_eq_normBergmanKernel`
* `Papers.arxiv_2508_16813.sum_norm_sq_normalizedCuspForm_eq_normBergmanKernel`
* `Papers.arxiv_2508_16813.covarKernel_eq_normBergmanKernel`
* `Papers.arxiv_2508_16813.covarKernel_diag_re_eq_normBergmanKernel`
* `Papers.arxiv_2508_16813.integral_norm_sq_normalizedRandomCuspForm_eq_covarKernel`
* `Papers.arxiv_2508_16813.thm_bergman`
* `Papers.arxiv_2508_16813.prop_bulk_variance_sum`
* `Papers.arxiv_2508_16813.prop_bulk_variance`
* `Papers.arxiv_2508_16813.exists_pos_volume_inter_bulkDomain`

## Source correspondence

Formalizes the bulk covariance and Bergman kernel results of `random_mod_forms_sup24b.tex`
(`arXiv:2508.16813v1`):
`\label{eq:reproducing}`, and the positive-area bulk excision step in
`\label{sec:proofs mean}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16813

open Complex Filter MeasureTheory Metric ProbabilityTheory Real Set
open UpperHalfPlane hiding I
open PaperLib
open scoped ComplexConjugate ENNReal MatrixGroups ModularForm Topology

/-! ### 1. Covariance–Bergman Kernel Identities (`eq:reproducing`, `eq:relationrr`) -/

section CovarianceBergman

/-- Orthonormal basis sum of Petersson-normalized weight-`k` cusp forms in terms of the
normalized Bergman kernel `CuspForm.normBergmanKernel` for `k ≥ 4`. -/
theorem sum_normalizedCuspForm_mul_star_eq_normBergmanKernel {k : ℕ} (hk : 4 ≤ k)
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B) (z w : ℍ) :
    ∑ j, normalizedCuspForm k (B j) z * star (normalizedCuspForm k (B j) w) =
      (((k : ℝ) - 1) / (8 * Real.pi) : ℂ) * CuspForm.normBergmanKernel k z w := by
  have hcard : Fintype.card (Fin (dimCuspForm k)) = Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ)) :=
    (Fintype.card_fin _).trans (dimCuspForm_def k)
  have hsum := CuspForm.normBergmanKernel_eq_sum hk B (isPeterssonONB_iff B |>.mp hB) hcard z w
  simp_rw [← normalizedCuspForm_apply] at hsum
  have hk1 : (k : ℂ) - 1 ≠ 0 := by
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_r : ((k : ℝ) - 1 : ℝ) ≠ 0 := by linarith
    exact_mod_cast hk1_r
  have h8pi : (8 * Real.pi : ℂ) ≠ 0 := by
    have hpi : (8 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast hpi
  rw [hsum]
  push_cast
  field_simp [hk1, h8pi]

/-- Diagonal orthonormal basis sum of squared norms of Petersson-normalized weight-`k` cusp
forms in terms of `(CuspForm.normBergmanKernel k z z).re` for `k ≥ 4`. -/
theorem sum_norm_sq_normalizedCuspForm_eq_normBergmanKernel {k : ℕ} (hk : 4 ≤ k)
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B) (z : ℍ) :
    ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2 =
      ((k : ℝ) - 1) / (8 * Real.pi) * (CuspForm.normBergmanKernel k z z).re := by
  have hid := congrArg Complex.re (sum_normalizedCuspForm_mul_star_eq_normBergmanKernel hk hB z z)
  have hlhs : (∑ j, normalizedCuspForm k (B j) z * star (normalizedCuspForm k (B j) z)).re =
      ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hrhs : ((((k : ℝ) - 1) / (8 * Real.pi) : ℂ) * CuspForm.normBergmanKernel k z z).re =
      ((k : ℝ) - 1) / (8 * Real.pi) * (CuspForm.normBergmanKernel k z z).re := by
    have hc : (((k : ℝ) - 1) / (8 * Real.pi) : ℂ) =
        ((((k : ℝ) - 1) / (8 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.re_ofReal_mul]
  rwa [hlhs, hrhs] at hid

/-- Exact relation between the covariance kernel `covarKernel k B z w` and the normalized
Bergman kernel `CuspForm.normBergmanKernel k z w` when `4 ≤ k` and `1 ≤ dimCuspForm k`. -/
theorem covarKernel_eq_normBergmanKernel {k : ℕ} (hk : 4 ≤ k) (hN : 1 ≤ dimCuspForm k)
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B) (z w : ℍ) :
    covarKernel k B z w =
      ((((k : ℝ) - 1) / (8 * Real.pi * dimCuspForm k) : ℝ) : ℂ) *
        CuspForm.normBergmanKernel k z w := by
  have hN0 : (dimCuspForm k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [covarKernel_eq_sum, sum_normalizedCuspForm_mul_star_eq_normBergmanKernel hk hB z w,
    ← mul_assoc]
  congr 1
  have hreal : (1 / (dimCuspForm k : ℝ)) * (((k : ℝ) - 1) / (8 * Real.pi)) =
      ((k : ℝ) - 1) / (8 * Real.pi * dimCuspForm k) := by
    field_simp [hN0, Real.pi_pos.ne']
  rw [← hreal]
  push_cast
  rfl

/-- Diagonal real-part formula expressing `(covarKernel k B z z).re` via
`(CuspForm.normBergmanKernel k z z).re` when `4 ≤ k` and `1 ≤ dimCuspForm k`. -/
theorem covarKernel_diag_re_eq_normBergmanKernel {k : ℕ} (hk : 4 ≤ k) (hN : 1 ≤ dimCuspForm k)
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B) (z : ℍ) :
    (covarKernel k B z z).re =
      ((k : ℝ) - 1) / (8 * Real.pi * dimCuspForm k) * (CuspForm.normBergmanKernel k z z).re := by
  rw [covarKernel_eq_normBergmanKernel hk hN hB z z, Complex.re_ofReal_mul]

/-- The spherical second moment of `normalizedRandomCuspForm k B · z` equals the diagonal
covariance `(covarKernel k B z z).re`. -/
theorem integral_norm_sq_normalizedRandomCuspForm_eq_covarKernel (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    ∫ u, ‖normalizedRandomCuspForm k B u z‖ ^ 2 ∂sphereProb (dimCuspForm k) =
      (covarKernel k B z z).re := by
  have hpt : (fun u ↦
      normalizedRandomCuspForm k B u z * star (normalizedRandomCuspForm k B u z)) =
      fun u ↦ ((‖normalizedRandomCuspForm k B u z‖ ^ 2 : ℝ) : ℂ) := by
    ext u
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [covarKernel_def, hpt, integral_complex_ofReal, Complex.ofReal_re]

end CovarianceBergman

/-! ### 2. Off-Diagonal Bergman Kernel Asymptotic in the Bulk (`thm:bergman`) -/

section BulkBergman

private lemma sl2z_one_ne_neg_one : (1 : SL(2, ℤ)) ≠ (-1 : SL(2, ℤ)) := by
  intro h
  have h00 := congrArg (fun γ : SL(2, ℤ) ↦ γ 0 0) h
  norm_num at h00

private lemma norm_normBergmanFactor_pow_eq (k : ℕ) (γ : SL(2, ℤ)) (z w : ℍ) :
    ‖CuspForm.normBergmanFactor γ z w ^ k‖ =
      (1 + UpperHalfPlane.hypInvariant w (γ • z)) ^ (-(k : ℝ) / 2) := by
  have hpos : 0 ≤ 1 + UpperHalfPlane.hypInvariant w (γ • z) := by
    linarith [UpperHalfPlane.hypInvariant_nonneg w (γ • z)]
  rw [norm_pow, CuspForm.norm_normBergmanFactor, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
  congr 1
  ring

private lemma norm_normBergmanKernel_sub_main_le {k : ℕ} (hk_even : Even k) (hk : 4 ≤ k)
    (z w : ℍ) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ γ : SL(2, ℤ), γ ≠ 1 → γ ≠ -1 → M ≤ UpperHalfPlane.hypInvariant w (γ • z)) :
    ‖CuspForm.normBergmanKernel k z w -
        2 * (2 * Complex.I * Real.sqrt (z.im * w.im) / ((z : ℂ) - star (w : ℂ))) ^ k‖ ≤
      (1 + M) ^ (-(k : ℝ) / 2 + 2) *
        ∑' γ : SL(2, ℤ), (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2 := by
  have hk3 : 3 ≤ k := by omega
  let f : SL(2, ℤ) → ℂ := fun γ ↦ CuspForm.normBergmanFactor γ z w ^ k
  have hf : Summable f := CuspForm.summable_normBergmanFactor_pow hk3 z w
  let f₁ : SL(2, ℤ) → ℂ := fun γ ↦ if γ = 1 then 0 else f γ
  have hf₁_norm : ∀ γ, ‖f₁ γ‖ ≤ ‖f γ‖ := fun γ ↦ by
    dsimp only [f₁]
    split_ifs
    · simp
    · exact le_rfl
  have hf₁ : Summable f₁ := hf.norm.of_norm_bounded (fun γ ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hf₁_norm γ) |>
    fun h ↦ Summable.of_norm h
  let f₂ : SL(2, ℤ) → ℂ := fun γ ↦ if γ = -1 then 0 else f₁ γ
  have hf₂ : Summable f₂ := hf₁.norm.of_norm_bounded (fun γ ↦ by
    dsimp only [f₂]
    split_ifs
    · simp
    · rw [Real.norm_of_nonneg (norm_nonneg _)]) |>
    fun h ↦ Summable.of_norm h
  have h1 : ∑' γ, f γ = f 1 + ∑' γ, f₁ γ := hf.tsum_eq_add_tsum_ite 1
  have h2 : ∑' γ, f₁ γ = f₁ (-1) + ∑' γ, f₂ γ := hf₁.tsum_eq_add_tsum_ite (-1)
  have hf₁_neg1 : f₁ (-1) = f (-1) := by
    dsimp only [f₁]
    split_ifs with h
    · exact absurd h.symm sl2z_one_ne_neg_one
    · rfl
  have hf_pair : f 1 + f (-1) =
      2 * (2 * Complex.I * Real.sqrt (z.im * w.im) / ((z : ℂ) - star (w : ℂ))) ^ k := by
    dsimp only [f]
    rw [CuspForm.normBergmanFactor_neg_one, hk_even.neg_pow, CuspForm.normBergmanFactor_one]
    ring
  have hdiff : CuspForm.normBergmanKernel k z w -
      2 * (2 * Complex.I * Real.sqrt (z.im * w.im) / ((z : ℂ) - star (w : ℂ))) ^ k =
      ∑' γ, f₂ γ := by
    rw [CuspForm.normBergmanKernel_eq_tsum_normBergmanFactor hk3]
    change (∑' γ, f γ) - _ = _
    rw [h1, h2, hf₁_neg1, ← add_assoc, hf_pair, add_sub_cancel_left]
  have hsum2 : Summable fun γ : SL(2, ℤ) ↦
      (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2 := by
    refine (ModularGroup.summable_one_add_hypInvariant_rpow z w
      (by norm_num : (1 : ℝ) < 2)).congr fun γ ↦ ?_
    have hpos : 0 < 1 + UpperHalfPlane.hypInvariant w (γ • z) := by
      linarith [UpperHalfPlane.hypInvariant_nonneg w (γ • z)]
    rw [show -(2 : ℝ) = (-((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast, inv_pow]
  have hexp_np : -(k : ℝ) / 2 + 2 ≤ 0 := by
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpw : ∀ γ : SL(2, ℤ), ‖f₂ γ‖ ≤
      (1 + M) ^ (-(k : ℝ) / 2 + 2) * (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2 :=
    fun γ ↦ by
      dsimp only [f₂, f₁]
      split_ifs with hneg1 h1'
      · rw [norm_zero]
        positivity
      · rw [norm_zero]
        positivity
      · dsimp only [f]
        rw [norm_normBergmanFactor_pow_eq]
        have hu_ge : 1 + M ≤ 1 + UpperHalfPlane.hypInvariant w (γ • z) :=
          add_le_add_right (hM γ h1' hneg1) 1
        have hpos_u : 0 < 1 + UpperHalfPlane.hypInvariant w (γ • z) := by linarith
        have hsplit : (1 + UpperHalfPlane.hypInvariant w (γ • z)) ^ (-(k : ℝ) / 2) =
            (1 + UpperHalfPlane.hypInvariant w (γ • z)) ^ (-(k : ℝ) / 2 + 2) *
              (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2 := by
          have hinv2 : (1 + UpperHalfPlane.hypInvariant w (γ • z)) ^ (-(2 : ℝ)) =
              (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2 := by
            rw [show -(2 : ℝ) = (-((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg hpos_u.le,
              Real.rpow_natCast, inv_pow]
          rw [← hinv2, ← Real.rpow_add hpos_u]
          congr 1
          ring
        rw [hsplit]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hu_ge hexp_np
  rw [hdiff]
  exact (norm_tsum_le_tsum_norm hf₂.norm).trans
    ((hf₂.norm.tsum_le_tsum hpw (hsum2.mul_left _)).trans_eq tsum_mul_left)

private lemma five_div_six_le_im_of_mem_fd {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    (5 / 6 : ℝ) ≤ z.im := by
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  exact le_of_sq_le_sq (by nlinarith) z.im_pos.le

private lemma tsum_one_add_hypInvariant_sq_inv_le_of_close {z w : ℍ} (hz : z ∈ ModularGroup.fd)
    (hdist : dist (z : ℂ) (w : ℂ) ≤ 1 / 1000) :
    ∑' γ : SL(2, ℤ), (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2 ≤ 230400 * z.im := by
  have hz_im : Real.sqrt 3 / 2 ≤ z.im := ModularGroup.sqrt_three_div_two_le_im_of_mem_fd hz
  have hz56 : (5 / 6 : ℝ) ≤ z.im := five_div_six_le_im_of_mem_fd hz
  have him_diff : |z.im - w.im| ≤ 1 / 1000 := by
    have h1 : |((z : ℂ) - (w : ℂ)).im| ≤ ‖(z : ℂ) - (w : ℂ)‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im, ← dist_eq_norm] at h1
    exact h1.trans hdist
  have hw_im : (4 / 5 : ℝ) ≤ w.im := by linarith [(abs_le.mp him_diff).2]
  have hu_le : UpperHalfPlane.hypInvariant w z ≤ 1 := by
    rw [UpperHalfPlane.hypInvariant_def, ← dist_eq_norm, dist_comm]
    have hnum : dist (z : ℂ) (w : ℂ) ^ 2 ≤ 1 := by
      have hd_nn : 0 ≤ dist (z : ℂ) (w : ℂ) := dist_nonneg
      nlinarith
    have hden : (1 : ℝ) ≤ 4 * w.im * z.im := by nlinarith
    exact div_le_one_of_le₀ (hnum.trans hden) (by positivity)
  have hcosh : Real.cosh (dist w z) ≤ 3 := by
    rw [← UpperHalfPlane.two_mul_hypInvariant_add_one_eq_cosh_dist]
    linarith
  have hcosh_sq : Real.cosh (dist w z) ^ 2 ≤ 9 := by
    nlinarith [Real.cosh_pos (dist w z)]
  calc
    ∑' γ : SL(2, ℤ), (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2
        ≤ 25600 * Real.cosh (dist w z) ^ 2 * z.im :=
          ModularGroup.tsum_one_add_hypInvariant_sq_inv_le_of_dist w z hz_im
    _ ≤ 25600 * 9 * z.im := by nlinarith [z.im_pos]
    _ = 230400 * z.im := by ring

private lemma parabolic_im_and_re_diff {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) (hne1 : γ ≠ 1)
    (hnen1 : γ ≠ -1) (z : ℍ) :
    (γ • z).im = z.im ∧ 1 ≤ |(γ • z).re - z.re| := by
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
  have hunit : (γ 0 0 = 1 ∧ γ 1 1 = 1) ∨ (γ 0 0 = -1 ∧ γ 1 1 = -1) := by
    have hu : IsUnit (γ 0 0) := .of_mul_eq_one (γ 1 1) hdet
    rcases Int.isUnit_iff.mp hu with h1 | hm1
    · rw [h1, one_mul] at hdet
      exact Or.inl ⟨h1, hdet⟩
    · rw [hm1, neg_one_mul] at hdet
      exact Or.inr ⟨hm1, by omega⟩
  have hb_ne : γ 0 1 ≠ 0 := by
    intro hb
    rcases hunit with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · apply hne1
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
    · apply hnen1
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  have hb1 : (1 : ℝ) ≤ |(γ 0 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hb_ne
  have hcoe : ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  rcases hunit with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · have hval : ((γ • z : ℍ) : ℂ) = (z : ℂ) + (γ 0 1 : ℂ) := by
      rw [hcoe, hc, ha, hd]; simp
    have him : (γ • z).im = z.im := by
      simpa using congrArg Complex.im hval
    have hre : (γ • z).re - z.re = (γ 0 1 : ℝ) := by
      have hr := congrArg Complex.re hval
      simp only [UpperHalfPlane.coe_re, Complex.add_re, Complex.intCast_re] at hr
      linarith
    exact ⟨him, by rwa [hre]⟩
  · have hval : ((γ • z : ℍ) : ℂ) = (z : ℂ) - (γ 0 1 : ℂ) := by
      rw [hcoe, hc, ha, hd]
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, zero_add]
      ring
    have him : (γ • z).im = z.im := by
      simpa using congrArg Complex.im hval
    have hre : (γ • z).re - z.re = -(γ 0 1 : ℝ) := by
      have hr := congrArg Complex.re hval
      simp only [UpperHalfPlane.coe_re, Complex.sub_re, Complex.intCast_re] at hr
      linarith
    exact ⟨him, by rwa [hre, abs_neg]⟩

private lemma hypInvariant_ge_of_im_ge_two {z w : ℍ} (hz2 : 2 ≤ z.im)
    (hdist : dist (z : ℂ) (w : ℂ) ≤ 1 / 1000) {γ : SL(2, ℤ)} (hne1 : γ ≠ 1) (hnen1 : γ ≠ -1) :
    1 / (8 * z.im ^ 2) ≤ UpperHalfPlane.hypInvariant w (γ • z) := by
  have hre_zw : |z.re - w.re| ≤ 1 / 1000 := by
    have h1 : |((z : ℂ) - (w : ℂ)).re| ≤ ‖(z : ℂ) - (w : ℂ)‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_re, ← dist_eq_norm] at h1
    exact h1.trans hdist
  have him_zw : |z.im - w.im| ≤ 1 / 1000 := by
    have h1 : |((z : ℂ) - (w : ℂ)).im| ≤ ‖(z : ℂ) - (w : ℂ)‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im, ← dist_eq_norm] at h1
    exact h1.trans hdist
  have hw_upper : w.im ≤ (9 / 8 : ℝ) * z.im := by linarith [(abs_le.mp him_zw).1]
  have hw_lower : (7 / 8 : ℝ) * z.im ≤ w.im := by linarith [(abs_le.mp him_zw).2]
  rcases eq_or_ne (γ 1 0) 0 with hc0 | hc0
  · obtain ⟨him_eq, hre_ge⟩ := parabolic_im_and_re_diff hc0 hne1 hnen1 z
    have hre_w : (3 / 4 : ℝ) ≤ |w.re - (γ • z).re| := by
      have htri := abs_sub_abs_le_abs_sub ((γ • z).re - z.re) (w.re - z.re)
      have h1 : |(γ • z).re - z.re - (w.re - z.re)| = |w.re - (γ • z).re| := by
        rw [← abs_neg]; congr 1; ring
      have h2 : |w.re - z.re| = |z.re - w.re| := abs_sub_comm _ _
      linarith
    have hnum : (9 / 16 : ℝ) ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ ^ 2 := by
      have h1 : |w.re - (γ • z).re| ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ := by
        simpa using Complex.abs_re_le_norm ((w : ℂ) - (γ • z : ℍ))
      have h2 : (3 / 4 : ℝ) ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ := hre_w.trans h1
      nlinarith
    have hden : 4 * w.im * (γ • z).im ≤ (9 / 2 : ℝ) * z.im ^ 2 := by
      rw [him_eq]; nlinarith [z.im_pos]
    rw [UpperHalfPlane.hypInvariant_def]
    calc
      1 / (8 * z.im ^ 2) = (9 / 16 : ℝ) / ((9 / 2 : ℝ) * z.im ^ 2) := by
          field_simp [z.im_ne_zero]; ring
      _ ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ ^ 2 / ((9 / 2 : ℝ) * z.im ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ ^ 2 / (4 * w.im * (γ • z).im) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [w.im_pos, (γ • z).im_pos]) hden
  · have him_le : (γ • z).im ≤ 1 / z.im := ModularGroup.im_smul_le_inv_im_of_c_ne_zero hc0 z
    have hinv_le : 1 / z.im ≤ (1 / 4 : ℝ) * z.im := by
      have h12 : 1 / z.im ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two hz2
      linarith
    have him_diff : (5 / 4 : ℝ) ≤ w.im - (γ • z).im := by linarith
    have hnum : (25 / 16 : ℝ) ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ ^ 2 := by
      have h1 : w.im - (γ • z).im ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ :=
        (le_abs_self _).trans (by simpa using Complex.abs_im_le_norm ((w : ℂ) - (γ • z : ℍ)))
      have h2 : (5 / 4 : ℝ) ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ := him_diff.trans h1
      nlinarith
    have hden : 4 * w.im * (γ • z).im ≤ 9 / 2 := by
      have h1 := mul_le_mul hw_upper him_le (γ • z).im_pos.le (by positivity)
      have h2 : (9 / 8 : ℝ) * z.im * (1 / z.im) = 9 / 8 := by field_simp [z.im_ne_zero]
      linarith
    have h32 : 1 / (8 * z.im ^ 2) ≤ (25 / 16 : ℝ) / (9 / 2 : ℝ) := by
      have hsq4 : (4 : ℝ) ≤ z.im ^ 2 := by nlinarith
      have h1 : 1 / (8 * z.im ^ 2) ≤ (1 / 32 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    rw [UpperHalfPlane.hypInvariant_def]
    exact h32.trans ((div_le_div_of_nonneg_right hnum (by norm_num)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [w.im_pos, (γ • z).im_pos]) hden))

private lemma rpow_one_add_inv_eight_im_sq_le {k : ℕ} {y : ℝ} (hy2 : 2 ≤ y) :
    (1 + 1 / (8 * y ^ 2)) ^ (-(k : ℝ) / 2 + 2) ≤ 4 * Real.exp (-(k : ℝ) / (17 * y ^ 2)) := by
  set t : ℝ := 1 / (8 * y ^ 2)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 32 := by
    dsimp only [t]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set s : ℝ := (16 / 17 : ℝ) * t
  have hprod : 1 ≤ (1 - s) * (1 + t) := by
    dsimp only [s]
    nlinarith
  have hinv_le : (1 + t)⁻¹ ≤ Real.exp (-s) := by
    have h1t_pos : 0 < 1 + t := by linarith
    have h1 : (1 + t)⁻¹ ≤ 1 - s := by
      calc
        (1 + t)⁻¹ = (1 + t)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (1 + t)⁻¹ * ((1 - s) * (1 + t)) :=
            mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr h1t_pos.le)
        _ = 1 - s := by field_simp [h1t_pos.ne']
    exact h1.trans (by linarith [Real.add_one_le_exp (-s)])
  have hrpow : (1 + t) ^ (-(k : ℝ) / 2) ≤ Real.exp (-(k : ℝ) / (17 * y ^ 2)) := by
    have h1 : (1 + t) ^ (-(k : ℝ) / 2) = ((1 + t)⁻¹) ^ ((k : ℝ) / 2) := by
      rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith), neg_div]
    have h2 : (Real.exp (-s)) ^ ((k : ℝ) / 2) = Real.exp (-(k : ℝ) / (17 * y ^ 2)) := by
      rw [← Real.exp_mul]
      congr 1
      dsimp only [s, t]
      ring
    rw [h1, ← h2]
    exact Real.rpow_le_rpow (by positivity) hinv_le (by positivity)
  have hsq : (1 + t) ^ (2 : ℝ) ≤ 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  rw [add_comm (-(k : ℝ) / 2) 2, Real.rpow_add (by linarith)]
  exact mul_le_mul hsq hrpow (by positivity) (by norm_num)

private lemma hypInvariant_c_eq_one_quadratic {γ : SL(2, ℤ)} (hc : γ 1 0 = 1) (z : ℍ) :
    UpperHalfPlane.hypInvariant z (γ • z) =
      ‖(z : ℂ) ^ 2 + ((γ 1 1 - γ 0 0 : ℤ) : ℂ) * (z : ℂ) +
        ((1 - γ 0 0 * γ 1 1 : ℤ) : ℂ)‖ ^ 2 / (4 * z.im ^ 2) := by
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hc, mul_one] at hdet
  have hb : (γ 0 1 : ℂ) = -((1 - γ 0 0 * γ 1 1 : ℤ) : ℂ) := by
    have hb_z : γ 0 1 = -(1 - γ 0 0 * γ 1 1) := by omega
    exact_mod_cast hb_z
  have hden_eq : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z = (z : ℂ) + γ 1 1 := by
    simpa [hc] using ModularGroup.denom_apply γ z
  have hden0 : (z : ℂ) + γ 1 1 ≠ 0 := by
    rw [← hden_eq]; exact UpperHalfPlane.denom_ne_zero _ z
  have hnorm_pos : 0 < ‖(z : ℂ) + γ 1 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden0)
  have him : (γ • z).im = z.im / ‖(z : ℂ) + γ 1 1‖ ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, hc]
    simp [Complex.normSq_eq_norm_sq]
  have hcoe : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + γ 0 1) / ((z : ℂ) + γ 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [hc]
  have hdiff : (z : ℂ) - ((γ • z : ℍ) : ℂ) =
      ((z : ℂ) ^ 2 + ((γ 1 1 - γ 0 0 : ℤ) : ℂ) * (z : ℂ) +
        ((1 - γ 0 0 * γ 1 1 : ℤ) : ℂ)) / ((z : ℂ) + γ 1 1) := by
    rw [hcoe, hb, sub_div' hden0]
    congr 1
    push_cast
    ring
  rw [UpperHalfPlane.hypInvariant_def, him, hdiff, norm_div, div_pow]
  field_simp [z.im_ne_zero, hnorm_pos.ne']

private lemma ellipticPoint_zero_re_im :
    (ellipticPoint 0).re = 1 / 2 ∧ (ellipticPoint 0).im = Real.sqrt 3 / 2 := by
  have heq : ellipticPoint 0 = (1 : ℝ) +ᵥ UpperHalfPlane.ρ := congrFun ellipticPoint_def 0
  have hcoe := congrArg UpperHalfPlane.coe heq
  rw [UpperHalfPlane.coe_vadd_one_ρ] at hcoe
  constructor
  · have hre := congrArg Complex.re hcoe
    simp only [UpperHalfPlane.coe_re, Complex.add_re, Complex.one_re, UpperHalfPlane.re_ρ] at hre
    linarith
  · have him : (ellipticPoint 0).im = UpperHalfPlane.ρ.im := by
      simpa using congrArg Complex.im hcoe
    exact him

private lemma ellipticPoint_two_re_im :
    (ellipticPoint 2).re = -(1 / 2) ∧ (ellipticPoint 2).im = Real.sqrt 3 / 2 := by
  have heq : ellipticPoint 2 = UpperHalfPlane.ρ := congrFun ellipticPoint_def 2
  rw [heq]
  exact ⟨UpperHalfPlane.re_ρ, rfl⟩

private lemma quadratic_factor_ellipticPoint_zero (z : ℍ) :
    (z : ℂ) ^ 2 - (z : ℂ) + 1 =
      ((z : ℂ) - ellipticPoint 0) * ((z : ℂ) - star (ellipticPoint 0 : ℂ)) := by
  obtain ⟨he_re, he_im⟩ := ellipticPoint_zero_re_im
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.one_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, he_re, he_im]
    linear_combination -(1 / 4) * hsq3
  · simp only [sq, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.one_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, he_re, he_im]
    ring

private lemma quadratic_factor_ellipticPoint_two (z : ℍ) :
    (z : ℂ) ^ 2 + (z : ℂ) + 1 =
      ((z : ℂ) - ellipticPoint 2) * ((z : ℂ) - star (ellipticPoint 2 : ℂ)) := by
  obtain ⟨he_re, he_im⟩ := ellipticPoint_two_re_im
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.one_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, he_re, he_im]
    linear_combination -(1 / 4) * hsq3
  · simp only [sq, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.one_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, he_re, he_im]
    ring

private lemma c_eq_one_of_hypInvariant_lt {z : ℍ} (hz_fd : z ∈ ModularGroup.fd) {γ : SL(2, ℤ)}
    (hc_pos : 0 < γ 1 0) (hu_lt : UpperHalfPlane.hypInvariant z (γ • z) < 1 / 64) :
    γ 1 0 = 1 := by
  have hy_sq : (3 / 4 : ℝ) ≤ z.im ^ 2 := by
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz_fd
    linarith
  by_contra hc_ne1
  have hc2 : 2 ≤ γ 1 0 := by omega
  have hc2_r : (2 : ℝ) ≤ (γ 1 0 : ℝ) := by exact_mod_cast hc2
  set N : ℝ := Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z)
  have hN_ge3 : 3 ≤ N := by
    have hden : N = ((γ 1 0 : ℝ) * z.re + γ 1 1) ^ 2 + ((γ 1 0 : ℝ) * z.im) ^ 2 := by
      dsimp only [N]
      rw [ModularGroup.denom_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im]
      ring
    have hc_sq : (4 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by nlinarith
    have hcy : (4 : ℝ) * z.im ^ 2 ≤ ((γ 1 0 : ℝ) * z.im) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _)
    nlinarith [sq_nonneg ((γ 1 0 : ℝ) * z.re + γ 1 1)]
  have him : (γ • z).im = z.im / N := ModularGroup.im_smul_eq_div_normSq γ z
  have hN_pos : 0 < N := by linarith
  have hN1_nn : 0 ≤ N - 1 := by linarith
  have him_diff : z.im - (γ • z).im = z.im * (N - 1) / N := by
    rw [him]; field_simp [hN_pos.ne']
  have hnum_ge : (z.im * (N - 1) / N) ^ 2 ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ ^ 2 := by
    have h1 : z.im - (γ • z).im ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ :=
      (le_abs_self _).trans (by simpa using Complex.abs_im_le_norm ((z : ℂ) - (γ • z : ℍ)))
    rw [him_diff] at h1
    exact pow_le_pow_left₀ (div_nonneg (mul_nonneg z.im_pos.le hN1_nn) hN_pos.le) h1 2
  have hu_ge : (N - 1) ^ 2 / (4 * N) ≤ UpperHalfPlane.hypInvariant z (γ • z) := by
    rw [UpperHalfPlane.hypInvariant_def, him]
    calc
      (N - 1) ^ 2 / (4 * N) = (z.im * (N - 1) / N) ^ 2 / (4 * z.im * (z.im / N)) := by
          field_simp [z.im_ne_zero, hN_pos.ne']
      _ ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ ^ 2 / (4 * z.im * (z.im / N)) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity [z.im_pos])
  have h13 : (1 / 3 : ℝ) ≤ (N - 1) ^ 2 / (4 * N) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma hypInvariant_self_ge_of_bulkDomain_of_pos_c {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : ℍ} (hz : z ∈ bulkDomain δ) (hy2 : z.im < 2) {γ : SL(2, ℤ)} (hc_pos : 0 < γ 1 0) :
    (1 / 64 : ℝ) * δ ^ 2 ≤ UpperHalfPlane.hypInvariant z (γ • z) := by
  obtain ⟨hz_fd, hz_dist⟩ := (mem_bulkDomain_iff δ z).mp hz
  have hy_ge : Real.sqrt 3 / 2 ≤ z.im := ModularGroup.sqrt_three_div_two_le_im_of_mem_fd hz_fd
  have hy_sq : (3 / 4 : ℝ) ≤ z.im ^ 2 := by
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz_fd
    linarith
  have hx_abs : |z.re| ≤ 1 / 2 := hz_fd.2
  have hx_sq : z.re ^ 2 ≤ 1 / 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg z.re) hx_abs 2
    rw [sq_abs] at h1
    linarith
  by_contra! hlt
  have hu_lt : UpperHalfPlane.hypInvariant z (γ • z) < 1 / 64 := by
    have hδ_sq : δ ^ 2 < 1 := by nlinarith
    nlinarith
  have hc1 : γ 1 0 = 1 := c_eq_one_of_hypInvariant_lt hz_fd hc_pos hu_lt
  set m : ℤ := γ 1 1 - γ 0 0
  set n : ℤ := 1 - γ 0 0 * γ 1 1
  set P : ℂ := (z : ℂ) ^ 2 + (m : ℂ) * (z : ℂ) + (n : ℂ)
  have hquad : UpperHalfPlane.hypInvariant z (γ • z) = ‖P‖ ^ 2 / (4 * z.im ^ 2) :=
    hypInvariant_c_eq_one_quadratic hc1 z
  have hy4_lt : 4 * z.im ^ 2 < 16 := by nlinarith [z.im_pos]
  have hP_sq_δ : ‖P‖ ^ 2 < (1 / 4 : ℝ) * δ ^ 2 := by
    have h1 : ‖P‖ ^ 2 = 4 * z.im ^ 2 * UpperHalfPlane.hypInvariant z (γ • z) := by
      rw [hquad]; field_simp [z.im_ne_zero]
    nlinarith [UpperHalfPlane.hypInvariant_nonneg z (γ • z)]
  have hP_lt_half_δ : ‖P‖ < δ / 2 := by
    have hsq : ‖P‖ ^ 2 < (δ / 2) ^ 2 := by linarith
    nlinarith [norm_nonneg P]
  have hP_sq_lt : ‖P‖ ^ 2 < 1 / 4 := by
    have hδ_sq : δ ^ 2 < 1 := by nlinarith
    nlinarith
  have hP_im : P.im = z.im * (2 * z.re + (m : ℝ)) := by
    dsimp only [P]
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    ring
  have hP_re : P.re = z.re ^ 2 - z.im ^ 2 + (m : ℝ) * z.re + (n : ℝ) := by
    dsimp only [P]
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 := by
    have him_sq : P.im ^ 2 ≤ ‖P‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg P.im) (Complex.abs_im_le_norm P) 2
    rw [hP_im, mul_pow] at him_sq
    have h2xm_sq : (2 * z.re + (m : ℝ)) ^ 2 < 1 := by nlinarith
    have h2xm_abs : |2 * z.re + (m : ℝ)| < 1 := by
      rw [← sq_abs] at h2xm_sq
      nlinarith [abs_nonneg (2 * z.re + (m : ℝ))]
    obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx_abs
    obtain ⟨h2xm_lo, h2xm_hi⟩ := abs_lt.mp h2xm_abs
    have hm_gt : (-2 : ℝ) < (m : ℝ) := by linarith
    have hm_lt : (m : ℝ) < 2 := by linarith
    have hm_gt_z : -2 < m := by exact_mod_cast hm_gt
    have hm_lt_z : m < 2 := by exact_mod_cast hm_lt
    omega
  have hP_re_sq : P.re ^ 2 ≤ ‖P‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg P.re) (Complex.abs_re_le_norm P) 2
  have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  rcases hm_cases with hm | hm | hm
  · have hd : γ 1 1 = γ 0 0 - 1 := by omega
    by_cases ha01 : γ 0 0 = 0 ∨ γ 0 0 = 1
    · have hn1 : n = 1 := by rcases ha01 with ha | ha <;> simp [n, hd, ha]
      have hfac : P = ((z : ℂ) - ellipticPoint 0) * ((z : ℂ) - star (ellipticPoint 0 : ℂ)) := by
        dsimp only [P]
        rw [hm, hn1, ← quadratic_factor_ellipticPoint_zero z]
        push_cast; ring
      have hstar_ge : 1 ≤ ‖(z : ℂ) - star (ellipticPoint 0 : ℂ)‖ := by
        have him_s : ((z : ℂ) - star (ellipticPoint 0 : ℂ)).im = z.im + Real.sqrt 3 / 2 := by
          simp [ellipticPoint_zero_re_im.2]
        have h1 : z.im + Real.sqrt 3 / 2 ≤ ‖(z : ℂ) - star (ellipticPoint 0 : ℂ)‖ :=
          (le_abs_self _).trans (him_s ▸ Complex.abs_im_le_norm _)
        linarith
      have hdist_le : dist (z : ℂ) (ellipticPoint 0 : ℂ) ≤ ‖P‖ := by
        rw [dist_eq_norm, hfac, norm_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) hstar_ge
      linarith [hz_dist 0]
    · push Not at ha01
      have ha_prod : 2 ≤ γ 0 0 * (γ 0 0 - 1) := by
        rcases lt_or_gt_of_ne ha01.1 with hlt0 | hgt0
        · have hle : γ 0 0 ≤ -1 := by omega
          nlinarith
        · have hge : 2 ≤ γ 0 0 := by omega
          nlinarith
      have hn_le : (n : ℝ) ≤ -1 := by
        have hn_z : 1 - γ 0 0 * γ 1 1 ≤ -1 := by rw [hd]; linarith
        exact_mod_cast hn_z
      have hre_le : P.re ≤ -1 := by
        rw [hP_re, hm]; push_cast; linarith [(abs_le.mp hx_abs).1]
      nlinarith
  · have hd : γ 1 1 = γ 0 0 := by omega
    by_cases ha0 : γ 0 0 = 0
    · have hn1 : n = 1 := by simp [n, ha0]
      have hfac : P = ((z : ℂ) - ellipticPoint 1) * ((z : ℂ) + ellipticPoint 1) := by
        dsimp only [P]
        rw [hm, hn1, ellipticPoint_one_coe]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      have hplus_ge : 1 ≤ ‖(z : ℂ) + ellipticPoint 1‖ := by
        rw [ellipticPoint_one_coe]
        have him_s : ((z : ℂ) + Complex.I).im = z.im + 1 := by simp
        have h1 : z.im + 1 ≤ ‖(z : ℂ) + Complex.I‖ :=
          (le_abs_self _).trans (him_s ▸ Complex.abs_im_le_norm _)
        linarith [z.im_pos]
      have hdist_le : dist (z : ℂ) (ellipticPoint 1 : ℂ) ≤ ‖P‖ := by
        rw [dist_eq_norm, hfac, norm_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) hplus_ge
      linarith [hz_dist 1]
    · have ha_sq : 1 ≤ γ 0 0 * γ 0 0 := by
        have h1 := Int.one_le_abs ha0
        nlinarith [sq_abs (γ 0 0)]
      have hn_le : (n : ℝ) ≤ 0 := by
        have hn_z : 1 - γ 0 0 * γ 1 1 ≤ 0 := by rw [hd]; linarith
        exact_mod_cast hn_z
      have hre_le : P.re ≤ -(1 / 2 : ℝ) := by
        rw [hP_re, hm]; push_cast; linarith
      nlinarith
  · have hd : γ 1 1 = γ 0 0 + 1 := by omega
    by_cases ha01 : γ 0 0 = 0 ∨ γ 0 0 = -1
    · have hn1 : n = 1 := by rcases ha01 with ha | ha <;> simp [n, hd, ha]
      have hfac : P = ((z : ℂ) - ellipticPoint 2) * ((z : ℂ) - star (ellipticPoint 2 : ℂ)) := by
        dsimp only [P]
        rw [hm, hn1, ← quadratic_factor_ellipticPoint_two z]
        push_cast; ring
      have hstar_ge : 1 ≤ ‖(z : ℂ) - star (ellipticPoint 2 : ℂ)‖ := by
        have him_s : ((z : ℂ) - star (ellipticPoint 2 : ℂ)).im = z.im + Real.sqrt 3 / 2 := by
          simp [ellipticPoint_two_re_im.2]
        have h1 : z.im + Real.sqrt 3 / 2 ≤ ‖(z : ℂ) - star (ellipticPoint 2 : ℂ)‖ :=
          (le_abs_self _).trans (him_s ▸ Complex.abs_im_le_norm _)
        linarith
      have hdist_le : dist (z : ℂ) (ellipticPoint 2 : ℂ) ≤ ‖P‖ := by
        rw [dist_eq_norm, hfac, norm_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) hstar_ge
      linarith [hz_dist 2]
    · push Not at ha01
      have ha_prod : 2 ≤ γ 0 0 * (γ 0 0 + 1) := by
        rcases lt_or_gt_of_ne ha01.2 with hltm1 | hgtm1
        · have hle : γ 0 0 ≤ -2 := by omega
          nlinarith
        · have hge : 1 ≤ γ 0 0 := by omega
          nlinarith
      have hn_le : (n : ℝ) ≤ -1 := by
        have hn_z : 1 - γ 0 0 * γ 1 1 ≤ -1 := by rw [hd]; linarith
        exact_mod_cast hn_z
      have hre_le : P.re ≤ -1 := by
        rw [hP_re, hm]; push_cast; linarith [(abs_le.mp hx_abs).2]
      nlinarith

private lemma hypInvariant_self_ge_of_bulkDomain {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : ℍ}
    (hz : z ∈ bulkDomain δ) (hy2 : z.im < 2) {γ : SL(2, ℤ)} (hne1 : γ ≠ 1) (hnen1 : γ ≠ -1) :
    (1 / 64 : ℝ) * δ ^ 2 ≤ UpperHalfPlane.hypInvariant z (γ • z) := by
  rcases lt_trichotomy (γ 1 0) 0 with hc_neg | hc0 | hc_pos
  · have hpos' : 0 < (-γ : SL(2, ℤ)) 1 0 := by simp; omega
    have h := hypInvariant_self_ge_of_bulkDomain_of_pos_c hδ0 hδ1 hz hy2 hpos'
    rwa [ModularGroup.SL_neg_smul] at h
  · obtain ⟨him_eq, hre_ge⟩ := parabolic_im_and_re_diff hc0 hne1 hnen1 z
    have hnum : (1 : ℝ) ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ ^ 2 := by
      have h1 : |(γ • z).re - z.re| ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ := by
        rw [abs_sub_comm]
        simpa using Complex.abs_re_le_norm ((z : ℂ) - (γ • z : ℍ))
      simpa using pow_le_pow_left₀ zero_le_one (hre_ge.trans h1) 2
    have hden : 4 * z.im * (γ • z).im ≤ 16 := by
      rw [him_eq]; nlinarith [z.im_pos]
    have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
    rw [UpperHalfPlane.hypInvariant_def]
    calc
      (1 / 64 : ℝ) * δ ^ 2 ≤ 1 / 16 := by linarith
      _ ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ ^ 2 / 16 := div_le_div_of_nonneg_right hnum (by norm_num)
      _ ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ ^ 2 / (4 * z.im * (γ • z).im) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [z.im_pos, (γ • z).im_pos]) hden
  · exact hypInvariant_self_ge_of_bulkDomain_of_pos_c hδ0 hδ1 hz hy2 hc_pos

private lemma hypInvariant_ge_of_im_lt_two {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {z w : ℍ}
    (hz : z ∈ bulkDomain δ) (hy2 : z.im < 2) (hdist : dist (z : ℂ) (w : ℂ) ≤ (1 / 25000 : ℝ) * δ)
    {γ : SL(2, ℤ)} (hne1 : γ ≠ 1) (hnen1 : γ ≠ -1) :
    (1 / 6144 : ℝ) * δ ^ 2 ≤ UpperHalfPlane.hypInvariant w (γ • z) := by
  have hz_fd : z ∈ ModularGroup.fd := bulkDomain_subset_fd δ hz
  have hz56 : (5 / 6 : ℝ) ≤ z.im := five_div_six_le_im_of_mem_fd hz_fd
  have hdist_1000 : dist (z : ℂ) (w : ℂ) ≤ 1 / 1000 := by nlinarith
  have him_zw : |z.im - w.im| ≤ 1 / 1000 := by
    have h1 : |((z : ℂ) - (w : ℂ)).im| ≤ ‖(z : ℂ) - (w : ℂ)‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im, ← dist_eq_norm] at h1
    exact h1.trans hdist_1000
  have hw_lower : (3 / 4 : ℝ) * z.im ≤ w.im := by linarith [(abs_le.mp him_zw).2]
  have hw_upper : w.im ≤ (5 / 4 : ℝ) * z.im := by linarith [(abs_le.mp him_zw).1]
  have hw_lt3 : w.im < 3 := by linarith
  have hy'_le_y : (γ • z).im ≤ z.im := ModularGroup.im_smul_le_im_of_mem_fd hz_fd γ
  rcases le_or_gt (γ • z).im (z.im / 2) with hy'_low | hy'_high
  · have hdiff_im : (1 / 4 : ℝ) * z.im ≤ w.im - (γ • z).im := by linarith
    have hnum : ((1 / 4 : ℝ) * z.im) ^ 2 ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ ^ 2 := by
      have h1 : w.im - (γ • z).im ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ :=
        (le_abs_self _).trans (by simpa using Complex.abs_im_le_norm ((w : ℂ) - (γ • z : ℍ)))
      exact pow_le_pow_left₀ (by positivity [z.im_pos]) (hdiff_im.trans h1) 2
    have hden : 4 * w.im * (γ • z).im ≤ (5 / 2 : ℝ) * z.im ^ 2 := by
      have h1 := mul_le_mul hw_upper hy'_low (γ • z).im_pos.le (by positivity [z.im_pos])
      linarith
    have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
    rw [UpperHalfPlane.hypInvariant_def]
    calc
      (1 / 6144 : ℝ) * δ ^ 2 ≤ 1 / 40 := by linarith
      _ = ((1 / 4 : ℝ) * z.im) ^ 2 / ((5 / 2 : ℝ) * z.im ^ 2) := by
          field_simp [z.im_ne_zero]; ring
      _ ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ ^ 2 / ((5 / 2 : ℝ) * z.im ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ ^ 2 / (4 * w.im * (γ • z).im) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [w.im_pos, (γ • z).im_pos]) hden
  · have hu_self := hypInvariant_self_ge_of_bulkDomain hδ0 hδ1 hz hy2 hne1 hnen1
    have hnorm_z_sq : (δ / 8) ^ 2 ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ ^ 2 := by
      have h1 : 4 * z.im * (γ • z).im * UpperHalfPlane.hypInvariant z (γ • z) =
          ‖(z : ℂ) - (γ • z : ℍ)‖ ^ 2 := by
        rw [UpperHalfPlane.hypInvariant_def]
        field_simp [z.im_ne_zero, (γ • z).im_ne_zero]
      have h4yy' : (25 / 18 : ℝ) ≤ 4 * z.im * (γ • z).im := by nlinarith
      have h2 := mul_le_mul h4yy' hu_self (by positivity) (by positivity)
      rw [h1] at h2
      nlinarith
    have hnorm_z : δ / 8 ≤ ‖(z : ℂ) - (γ • z : ℍ)‖ :=
      le_of_sq_le_sq hnorm_z_sq (norm_nonneg _)
    have hnorm_w : δ / 16 ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ := by
      have htri : dist (z : ℂ) (γ • z : ℍ) ≤
          dist (z : ℂ) (w : ℂ) + dist (w : ℂ) (γ • z : ℍ) := dist_triangle _ _ _
      rw [dist_eq_norm (z : ℂ) (γ • z : ℍ), dist_eq_norm (w : ℂ) (γ • z : ℍ)] at htri
      linarith
    have hnum : (δ / 16) ^ 2 ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm_w 2
    have hden : 4 * w.im * (γ • z).im ≤ 24 := by
      nlinarith [w.im_pos, (γ • z).im_pos]
    rw [UpperHalfPlane.hypInvariant_def]
    calc
      (1 / 6144 : ℝ) * δ ^ 2 = (δ / 16) ^ 2 / 24 := by ring
      _ ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ ^ 2 / 24 := div_le_div_of_nonneg_right hnum (by norm_num)
      _ ≤ ‖(w : ℂ) - (γ • z : ℍ)‖ ^ 2 / (4 * w.im * (γ • z).im) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [w.im_pos, (γ • z).im_pos]) hden

private lemma rpow_one_add_bulk_le {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 + (1 / 6144 : ℝ) * δ ^ 2) ^ (-(k : ℝ) / 2 + 2) ≤
      4 * Real.exp (-(1 / 25000 : ℝ) * δ ^ 2 * k) := by
  set t : ℝ := (1 / 6144 : ℝ) * δ ^ 2
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := by dsimp only [t]; nlinarith
  have hprod : 1 ≤ (1 - t / 2) * (1 + t) := by nlinarith
  have hinv_le : (1 + t)⁻¹ ≤ Real.exp (-(t / 2)) := by
    have h1t_pos : 0 < 1 + t := by linarith
    have h1 : (1 + t)⁻¹ ≤ 1 - t / 2 := by
      calc
        (1 + t)⁻¹ = (1 + t)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (1 + t)⁻¹ * ((1 - t / 2) * (1 + t)) :=
            mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr h1t_pos.le)
        _ = 1 - t / 2 := by field_simp [h1t_pos.ne']
    exact h1.trans (by linarith [Real.add_one_le_exp (-(t / 2))])
  have hrpow : (1 + t) ^ (-(k : ℝ) / 2) ≤ Real.exp (-(1 / 25000 : ℝ) * δ ^ 2 * k) := by
    have h1 : (1 + t) ^ (-(k : ℝ) / 2) = ((1 + t)⁻¹) ^ ((k : ℝ) / 2) := by
      rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith), neg_div]
    have h2 : (Real.exp (-(t / 2))) ^ ((k : ℝ) / 2) =
        Real.exp (-(1 / 24576 : ℝ) * δ ^ 2 * k) := by
      rw [← Real.exp_mul]
      congr 1
      dsimp only [t]
      ring
    have h3 : Real.exp (-(1 / 24576 : ℝ) * δ ^ 2 * k) ≤
        Real.exp (-(1 / 25000 : ℝ) * δ ^ 2 * k) := by
      refine Real.exp_le_exp.mpr ?_
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hδ_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
      nlinarith
    rw [h1]
    exact (Real.rpow_le_rpow (by positivity) hinv_le (by positivity)).trans (h2.le.trans h3)
  have hsq : (1 + t) ^ (2 : ℝ) ≤ 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  rw [add_comm (-(k : ℝ) / 2) 2, Real.rpow_add (by linarith)]
  exact mul_le_mul hsq hrpow (by positivity) (by norm_num)

/-- Uniform off-diagonal asymptotic for the Petersson-normalized weight-`k` Bergman kernel
`CuspForm.normBergmanKernel k z w` on the excised bulk subdomain `bulkDomain δ`: there exist
absolute constants `0 < c₀ < 1` and `C > 0` such that for all even `k ≥ 4`, `0 < δ < 1`,
`z ∈ bulkDomain δ`, and `w : ℍ` with `dist (z : ℂ) (w : ℂ) ≤ c₀ * δ`,
`‖R_k(z, w) - 2 (2i √(Im z · Im w) / (z - conj w))^k‖ ≤
  C (exp(-c₀ δ² k) + Im z · exp(-k / (17 (Im z)²)))`. -/
theorem thm_bergman :
    ∃ c₀ > 0, c₀ < 1 ∧ ∃ C > 0,
      ∀ {k : ℕ}, Even k → 4 ≤ k →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ∀ z ∈ bulkDomain δ, ∀ {w : ℍ}, dist (z : ℂ) (w : ℂ) ≤ c₀ * δ →
        ‖CuspForm.normBergmanKernel k z w -
            2 * (2 * Complex.I * Real.sqrt (z.im * w.im) /
              ((z : ℂ) - star (w : ℂ))) ^ k‖ ≤
          C * (Real.exp (-c₀ * δ ^ 2 * k) +
            z.im * Real.exp (-(k : ℝ) / (17 * z.im ^ 2))) := by
  refine ⟨1 / 25000, by norm_num, by norm_num, 2000000, by norm_num, ?_⟩
  intro k hk_even hk4 δ hδ0 hδ1 z hz w hdist
  have hz_fd : z ∈ ModularGroup.fd := bulkDomain_subset_fd δ hz
  have hdist_1000 : dist (z : ℂ) (w : ℂ) ≤ 1 / 1000 := by nlinarith
  have htsum_bd := tsum_one_add_hypInvariant_sq_inv_le_of_close hz_fd hdist_1000
  have hexp1_pos : 0 < Real.exp (-(1 / 25000 : ℝ) * δ ^ 2 * k) := Real.exp_pos _
  have hexp2_pos : 0 < z.im * Real.exp (-(k : ℝ) / (17 * z.im ^ 2)) :=
    mul_pos z.im_pos (Real.exp_pos _)
  rcases le_or_gt 2 z.im with hy2 | hy2
  · have hmain := norm_normBergmanKernel_sub_main_le hk_even hk4 z w (by positivity)
      fun γ hne1 hnen1 ↦ hypInvariant_ge_of_im_ge_two hy2 hdist_1000 hne1 hnen1
    have hrpow := rpow_one_add_inv_eight_im_sq_le (k := k) hy2
    have htsum_nn : 0 ≤ ∑' γ : SL(2, ℤ), (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    calc
      ‖CuspForm.normBergmanKernel k z w -
          2 * (2 * Complex.I * Real.sqrt (z.im * w.im) / ((z : ℂ) - star (w : ℂ))) ^ k‖
          ≤ (4 * Real.exp (-(k : ℝ) / (17 * z.im ^ 2))) * (230400 * z.im) :=
            hmain.trans (mul_le_mul hrpow htsum_bd htsum_nn (by positivity))
      _ = 921600 * (z.im * Real.exp (-(k : ℝ) / (17 * z.im ^ 2))) := by ring
      _ ≤ 2000000 * (Real.exp (-(1 / 25000 : ℝ) * δ ^ 2 * k) +
            z.im * Real.exp (-(k : ℝ) / (17 * z.im ^ 2))) := by linarith
  · have hmain := norm_normBergmanKernel_sub_main_le hk_even hk4 z w (by positivity)
      fun γ hne1 hnen1 ↦ hypInvariant_ge_of_im_lt_two hδ0 hδ1 hz hy2 hdist hne1 hnen1
    have hrpow := rpow_one_add_bulk_le (k := k) hδ0 hδ1
    have htsum_nn : 0 ≤ ∑' γ : SL(2, ℤ), (1 + UpperHalfPlane.hypInvariant w (γ • z))⁻¹ ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    have htsum_lt : 230400 * z.im ≤ 460800 := by linarith
    calc
      ‖CuspForm.normBergmanKernel k z w -
          2 * (2 * Complex.I * Real.sqrt (z.im * w.im) / ((z : ℂ) - star (w : ℂ))) ^ k‖
          ≤ (4 * Real.exp (-(1 / 25000 : ℝ) * δ ^ 2 * k)) * 460800 :=
            hmain.trans (mul_le_mul hrpow (htsum_bd.trans htsum_lt) htsum_nn (by positivity))
      _ = 1843200 * Real.exp (-(1 / 25000 : ℝ) * δ ^ 2 * k) := by ring
      _ ≤ 2000000 * (Real.exp (-(1 / 25000 : ℝ) * δ ^ 2 * k) +
            z.im * Real.exp (-(k : ℝ) / (17 * z.im ^ 2))) := by linarith

end BulkBergman

/-! ### 3. Bulk Variance Asymptotics (`prop:Fk covar`) -/

section BulkVariance

/-- Uniform asymptotic on `bulkDomain δ` for the sum of squared moduli of a Petersson
orthonormal basis of normalized weight-`k` cusp forms (`eq:var asuymp Dk sum`). -/
theorem prop_bulk_variance_sum :
    ∃ c₀ > 0, ∃ C > 0,
      ∀ {k : ℕ}, Even k → 4 ≤ k →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ∀ z ∈ bulkDomain δ,
        |∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2 - ((k : ℝ) - 1) / (4 * Real.pi)| ≤
          C * ((k : ℝ) * Real.exp (-c₀ * δ ^ 2 * k) +
            z.im * (k : ℝ) * Real.exp (-(k : ℝ) / (17 * z.im ^ 2))) := by
  obtain ⟨c₀, hc₀_pos, -, C₁, hC₁_pos, hberg⟩ := thm_bergman
  refine ⟨c₀, hc₀_pos, C₁, hC₁_pos, ?_⟩
  intro k hk_even hk4 B hB δ hδ0 hδ1 z hz
  have hdiag := hberg hk_even hk4 hδ0 hδ1 z hz (w := z) (by rw [dist_self]; positivity)
  have hfac1 : 2 * Complex.I * (Real.sqrt (z.im * z.im) : ℂ) / ((z : ℂ) - star (z : ℂ)) = 1 := by
    rw [← CuspForm.normBergmanFactor_one, CuspForm.normBergmanFactor_diag_one]
  rw [hfac1, one_pow, mul_one] at hdiag
  have hre_bd : |(CuspForm.normBergmanKernel k z z).re - 2| ≤
      C₁ * (Real.exp (-c₀ * δ ^ 2 * k) + z.im * Real.exp (-(k : ℝ) / (17 * z.im ^ 2))) := by
    have hre : (CuspForm.normBergmanKernel k z z).re - 2 =
        (CuspForm.normBergmanKernel k z z - 2).re := by simp
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans hdiag
  have hdiff : (∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2) - ((k : ℝ) - 1) / (4 * Real.pi) =
      (((k : ℝ) - 1) / (8 * Real.pi)) * ((CuspForm.normBergmanKernel k z z).re - 2) := by
    rw [sum_norm_sq_normalizedCuspForm_eq_normBergmanKernel hk4 hB z]
    ring
  have hk_cast : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk1_nn : 0 ≤ (k : ℝ) - 1 := by linarith
  have hcoef_nn : 0 ≤ ((k : ℝ) - 1) / (8 * Real.pi) := div_nonneg hk1_nn (by positivity)
  have hcoef_le : ((k : ℝ) - 1) / (8 * Real.pi) ≤ (k : ℝ) := by
    have h8pi : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.two_le_pi]
    have hdiv : ((k : ℝ) - 1) / (8 * Real.pi) ≤ (k : ℝ) - 1 := div_le_self hk1_nn h8pi
    linarith
  rw [hdiff, abs_mul, abs_of_nonneg hcoef_nn]
  calc
    ((k : ℝ) - 1) / (8 * Real.pi) * |(CuspForm.normBergmanKernel k z z).re - 2|
        ≤ (k : ℝ) *
            (C₁ * (Real.exp (-c₀ * δ ^ 2 * k) + z.im * Real.exp (-(k : ℝ) / (17 * z.im ^ 2)))) :=
          mul_le_mul hcoef_le hre_bd (abs_nonneg _) (by positivity)
    _ = C₁ * ((k : ℝ) * Real.exp (-c₀ * δ ^ 2 * k) +
          z.im * (k : ℝ) * Real.exp (-(k : ℝ) / (17 * z.im ^ 2))) := by ring

/-- Uniform asymptotic on `bulkDomain δ` for the pointwise variance
`∫ u, ‖normalizedRandomCuspForm k B u z‖ ^ 2 ∂sphereProb (dimCuspForm k)` of the spherical
random cusp form field for even `k ≥ 12` with `k ≠ 14` (`prop:Fk covar`). -/
theorem prop_bulk_variance :
    ∃ c₀ > 0, ∃ C > 0,
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ∀ z ∈ bulkDomain δ,
        |(∫ u, ‖normalizedRandomCuspForm k B u z‖ ^ 2 ∂sphereProb (dimCuspForm k)) -
            ((k : ℝ) - 1) / (4 * Real.pi * dimCuspForm k)| ≤
          C * (Real.exp (-c₀ * δ ^ 2 * k) +
            z.im * Real.exp (-(k : ℝ) / (17 * z.im ^ 2))) := by
  obtain ⟨c₀, hc₀_pos, C₁, hC₁_pos, hsum⟩ := prop_bulk_variance_sum
  refine ⟨c₀, hc₀_pos, 26 * C₁, by positivity, ?_⟩
  intro k hk_even hk12 hk14 B hB δ hδ0 hδ1 z hz
  have hk4 : 4 ≤ k := by omega
  have hN_ge : (k : ℝ) / 26 ≤ (dimCuspForm k : ℝ) := div_26_le_dimCuspForm hk_even hk12 hk14
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (dimCuspForm k : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hinv_le : 1 / (dimCuspForm k : ℝ) ≤ 26 / (k : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hk_pos]
    linarith
  have hdiff : (∫ u, ‖normalizedRandomCuspForm k B u z‖ ^ 2 ∂sphereProb (dimCuspForm k)) -
      ((k : ℝ) - 1) / (4 * Real.pi * dimCuspForm k) =
      (1 / (dimCuspForm k : ℝ)) *
        ((∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2) - ((k : ℝ) - 1) / (4 * Real.pi)) := by
    rw [integral_norm_sq_normalizedRandomCuspForm_eq_covarKernel, covarKernel_diag_re]
    field_simp [hN_pos.ne', Real.pi_pos.ne']
  rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
  calc
    1 / (dimCuspForm k : ℝ) *
        |(∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2) - ((k : ℝ) - 1) / (4 * Real.pi)|
        ≤ (26 / (k : ℝ)) *
            (C₁ * ((k : ℝ) * Real.exp (-c₀ * δ ^ 2 * k) +
              z.im * (k : ℝ) * Real.exp (-(k : ℝ) / (17 * z.im ^ 2)))) :=
          mul_le_mul hinv_le (hsum hk_even hk4 hB hδ0 hδ1 z hz) (abs_nonneg _) (by positivity)
    _ = 26 * C₁ * (Real.exp (-c₀ * δ ^ 2 * k) +
          z.im * Real.exp (-(k : ℝ) / (17 * z.im ^ 2))) := by
          field_simp [hk_pos.ne']

end BulkVariance

/-! ### 4. Bulk Excision Positive-Area Lemma (`sec:proofs mean`) -/

section BulkVolume

/-- For any subset `K ⊆ ModularGroup.fd` of strictly positive hyperbolic volume, excising small
neighborhoods of the three elliptic points leaves a subset `K ∩ bulkDomain δ` of strictly
positive hyperbolic volume for some `δ ∈ Set.Ioo 0 1`. -/
theorem exists_pos_volume_inter_bulkDomain {K : Set ℍ} (hK : K ⊆ ModularGroup.fd)
    (hvol : 0 < (volume : Measure ℍ) K) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, 0 < (volume : Measure ℍ) (K ∩ bulkDomain δ) := by
  let d : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let E : ℕ → Set ℍ := fun n ↦
    ellipticNbhd (d n) 0 ∪ ellipticNbhd (d n) 1 ∪ ellipticNbhd (d n) 2
  have hd_mem : ∀ n : ℕ, d n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    dsimp only [d]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd_anti : Antitone d := fun m n hmn ↦ by
    dsimp only [d]
    have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hE_anti : Antitone E := fun m n hmn z hz ↦ by
    have hsub (j : Fin 3) : ellipticNbhd (d n) j ⊆ ellipticNbhd (d m) j :=
      fun w hw ↦ ⟨(mem_ellipticNbhd_iff _ _ _).mp hw |>.1,
        ((mem_ellipticNbhd_iff _ _ _).mp hw |>.2).trans (hd_anti hmn)⟩
    rcases hz with (h0 | h1) | h2
    · exact Or.inl (Or.inl (hsub 0 h0))
    · exact Or.inl (Or.inr (hsub 1 h1))
    · exact Or.inr (hsub 2 h2)
  have hE_meas : ∀ n, NullMeasurableSet (E n) (volume : Measure ℍ) := fun n ↦
    (((measurableSet_ellipticNbhd (d n) 0).union (measurableSet_ellipticNbhd (d n) 1)).union
      (measurableSet_ellipticNbhd (d n) 2)).nullMeasurableSet
  have hE0_sub : E 0 ⊆ ModularGroup.fd := by
    rintro z ((h0 | h1) | h2)
    · exact ((mem_ellipticNbhd_iff _ _ _).mp h0).1
    · exact ((mem_ellipticNbhd_iff _ _ _).mp h1).1
    · exact ((mem_ellipticNbhd_iff _ _ _).mp h2).1
  have hE0_fin : ∃ i, (volume : Measure ℍ) (E i) ≠ ⊤ :=
    ⟨0, (lt_of_le_of_lt (measure_mono hE0_sub) ModularGroup.volume_fd_lt_top).ne⟩
  have hInter_sub : (⋂ n : ℕ, E n) ⊆ {ellipticPoint 0, ellipticPoint 1, ellipticPoint 2} := by
    intro z hz
    rw [Set.mem_iInter] at hz
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    obtain ⟨hne0, hne1, hne2⟩ := hnot
    have hd0 : 0 < dist (z : ℂ) (ellipticPoint 0 : ℂ) :=
      dist_pos.mpr (mt UpperHalfPlane.coe_inj.mp hne0)
    have hd1 : 0 < dist (z : ℂ) (ellipticPoint 1 : ℂ) :=
      dist_pos.mpr (mt UpperHalfPlane.coe_inj.mp hne1)
    have hd2 : 0 < dist (z : ℂ) (ellipticPoint 2 : ℂ) :=
      dist_pos.mpr (mt UpperHalfPlane.coe_inj.mp hne2)
    set r : ℝ := min (dist (z : ℂ) (ellipticPoint 0 : ℂ))
      (min (dist (z : ℂ) (ellipticPoint 1 : ℂ)) (dist (z : ℂ) (ellipticPoint 2 : ℂ)))
    have hr_pos : 0 < r := lt_min hd0 (lt_min hd1 hd2)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
    have hdn_lt : d n < r := by
      dsimp only [d]
      rw [div_lt_iff₀ (by positivity)]
      have hr1 : 1 < (n : ℝ) * r := (div_lt_iff₀ hr_pos).mp hn
      nlinarith
    rcases hz n with (h0 | h1) | h2
    · have hle := ((mem_ellipticNbhd_iff _ _ _).mp h0).2
      linarith [min_le_left (dist (z : ℂ) (ellipticPoint 0 : ℂ))
        (min (dist (z : ℂ) (ellipticPoint 1 : ℂ)) (dist (z : ℂ) (ellipticPoint 2 : ℂ)))]
    · have hle := ((mem_ellipticNbhd_iff _ _ _).mp h1).2
      have hr1 : r ≤ dist (z : ℂ) (ellipticPoint 1 : ℂ) :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · have hle := ((mem_ellipticNbhd_iff _ _ _).mp h2).2
      have hr2 : r ≤ dist (z : ℂ) (ellipticPoint 2 : ℂ) :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith
  have h3_null : (volume : Measure ℍ) {ellipticPoint 0, ellipticPoint 1, ellipticPoint 2} = 0 := by
    rw [Set.insert_eq, Set.insert_eq]
    exact measure_union_null (measure_singleton _)
      (measure_union_null (measure_singleton _) (measure_singleton _))
  have hInter_null : (volume : Measure ℍ) (⋂ n : ℕ, E n) = 0 :=
    measure_mono_null hInter_sub h3_null
  have htend := MeasureTheory.tendsto_measure_iInter_atTop hE_meas hE_anti hE0_fin
  rw [hInter_null] at htend
  have hev := htend.eventually (gt_mem_nhds hvol)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨d n, hd_mem n, ?_⟩
  by_contra! hzero
  have hzero_eq : (volume : Measure ℍ) (K ∩ bulkDomain (d n)) = 0 := nonpos_iff_eq_zero.mp hzero
  have hcov : K ⊆ (K ∩ bulkDomain (d n)) ∪ E n := fun z hz ↦ by
    by_cases hzE : z ∈ E n
    · exact Or.inr hzE
    · exact Or.inl ⟨hz, by rw [bulkDomain_def]; exact ⟨hK hz, hzE⟩⟩
  have hle : (volume : Measure ℍ) K ≤ (volume : Measure ℍ) (E n) := by
    calc
      (volume : Measure ℍ) K ≤ (volume : Measure ℍ) ((K ∩ bulkDomain (d n)) ∪ E n) :=
          measure_mono hcov
      _ ≤ (volume : Measure ℍ) (K ∩ bulkDomain (d n)) + (volume : Measure ℍ) (E n) :=
          measure_union_le _ _
      _ = (volume : Measure ℍ) (E n) := by rw [hzero_eq, zero_add]
  exact not_lt_of_ge hle hn

end BulkVolume

end Papers.arxiv_2508_16813
