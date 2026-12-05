module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02432.SigmaProduct
public import Papers.arxiv_2502_02432.ThetaTripleBridge
public import Papers.arxiv_2502_02432.Defs
public import Papers.arxiv_2502_02432.ModularDefs
public import Papers.arxiv_2502_02432.EisensteinBridge

import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# Theta Product Identities and Analytic Limits of the $\widehat{A}$- and $L$-Genera

This module proves Propositions 2.1 and 2.2, Theorems 1.1 and 1.2, and Corollary 1.3 of
*Some topological genera and Jacobi forms* (`arXiv:2502.02432`):

1. **Jacobi theta product identities (`prop_2_1_theta_eq`, `prop_2_1_thetaMod_eq`)**: expresses
   $\Theta(z; \tau)$ via $\theta(z + \tau/2 + 1/2; \tau) / \eta(\tau)^3$ and relates
   $\widetilde{\Theta}(z; \tau)$ to $\Theta(z; \tau)$.
2. **Weierstrass $\sigma$--$\Theta$ relation (`prop_2_2_weierstrassSigma_eq`)**: proves
   $\sigma(z; \tau) = \frac{1}{2\pi i} e^{\frac{G_2(\tau)}{2}(2\pi i z)^2} \Theta(z; \tau)$ and
   deduces nonvanishing of $\Theta(z; \tau)$ and $\widetilde{\Theta}(z; \tau)$ away from
   $\Lambda_\tau$.
3. **Analytic limits of the $\widehat{A}$- and $L$-genera (`thm_1_1_aHat_limit`,
   `thm_1_2_lGenus_limit`)**: evaluates $\lim_{s \to 0^+} \widehat{A}(X_\tau(s); (2\pi i z)^2) =
   2\pi i z \cdot \widetilde{\Theta}(z; \tau)^{-1}$ and
   $\lim_{s \to 0^+} L(X_\tau(s); (\pi i z)^2) = \pi i z \cdot
   \frac{\widetilde{\Theta}(2z; \tau)}{\widetilde{\Theta}(z; \tau)^2}$ for all
   $z \in \mathbb{C} \setminus \Lambda_\tau$ (including half-periods $2z \in \Lambda_\tau$).
4. **Witten genus characteristic series (`wittenCharSeries_eq_div_weierstrassSigma`,
   `cor_1_3_witten_corollary`)**: relates $Q_W(z)$ to $z / \sigma(z; \tau)$ on the punctured
   convergence disk of $\Lambda_\tau$ and expresses
   $\lim_{s \to 0^+} \widehat{A}(X_\tau(s); (2\pi i z)^2)$ in terms of $G_2^\star(\tau)$ and
   $Q_W(z)$ on the full open disk $\lVert z \rVert < r$ (including $z = 0$).

## Main declarations

* `Papers.arxiv_2502_02432.prop_2_1_theta_eq`,
  `Papers.arxiv_2502_02432.prop_2_1_thetaMod_eq`: Proposition 2.1.
* `Papers.arxiv_2502_02432.prop_2_2_weierstrassSigma_eq`,
  `Papers.arxiv_2502_02432.thetaProd_ne_zero`,
  `Papers.arxiv_2502_02432.thetaMod_ne_zero`: Proposition 2.2 and lattice-complement
  nonvanishing.
* `Papers.arxiv_2502_02432.thm_1_1_aHat_limit`: Theorem 1.1.
* `Papers.arxiv_2502_02432.thm_1_2_lGenus_limit`: Theorem 1.2 for all $z \notin \Lambda_\tau$.
* `Papers.arxiv_2502_02432.wittenCharSeries_eq_div_weierstrassSigma`,
  `Papers.arxiv_2502_02432.cor_1_3_witten_corollary`: Corollary 1.3 for all $\lVert z \rVert < r$.

## Source correspondence

Corresponds to Section 1 (Theorems 1.1 and 1.2, Corollary 1.3) and Section 2.1–2.4 (Propositions
2.1 and 2.2, and the proofs of Theorems 1.1, 1.2, and Corollary 1.3) of
`GenusJacobi_Revision.tex`.

## Formalization notes

None (uses the Section 1 theta convention `jacobiThetaStd`; see `Papers.arxiv_2502_02432.Errata`).
-/

@[expose] public section

namespace Papers.arxiv_2502_02432

open Complex Filter Finset Set Topology
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Nat Real UpperHalfPlane

/-! ### 1. Propositions 2.1 and 2.2: Theta Products and Weierstrass $\sigma$ -/

noncomputable section ThetaAndSigma

/-- **Proposition 2.1 (1)**: relation between $\Theta(z; \tau)$, Dedekind's $\eta(\tau)$, and
$\theta(z + \frac{\tau}{2} + \frac{1}{2}; \tau)$. -/
theorem prop_2_1_theta_eq (z : ℂ) (τ : ℍ) :
    thetaProd z τ =
      (ModularForm.eta τ ^ 3)⁻¹ *
        (cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
          jacobiThetaStd (z + (τ : ℂ) / 2 + 1 / 2) τ) := by
  have hshift : z + (τ : ℂ) / 2 + 1 / 2 = z + (1 + (τ : ℂ)) / 2 := by ring
  rw [thetaProd_def, jacobiThetaStd_def, hshift,
    ← jacobiTheta₂_shift_div_eta_pow_three τ z]
  ring

/-- **Proposition 2.1 (2)**: relation between the modified nonholomorphic theta function
$\widetilde{\Theta}(z; \tau)$ and $\Theta(z; \tau)$. -/
theorem prop_2_1_thetaMod_eq (z : ℂ) (τ : ℍ) :
    thetaMod z τ = cexp (π / 2 * (z ^ 2 / (τ.im : ℂ))) * thetaProd z τ := by
  rw [thetaMod_def, prop_2_1_theta_eq]
  ring

/-- **Proposition 2.2**: relation between the Weierstrass $\sigma$-function of
$\Lambda_\tau = \mathbb{Z}\tau + \mathbb{Z}$ and $\Theta(z; \tau)$:
$\sigma(z; \tau) = \frac{1}{2\pi i} e^{\frac{G_2(\tau)}{2}(2\pi i z)^2} \Theta(z; \tau)$. -/
theorem prop_2_2_weierstrassSigma_eq (z : ℂ) (τ : ℍ) :
    τ.periodPair.weierstrassSigma z =
      (2 * π * Complex.I)⁻¹ *
        cexp (eisensteinG 1 τ / 2 * (2 * π * Complex.I * z) ^ 2) * thetaProd z τ := by
  have hG2 : -EisensteinSeries.G2 τ / (8 * (π : ℂ) ^ 2) = eisensteinG 1 τ / 2 := by
    rw [← eisensteinG_one_eq τ]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    rw [Complex.I_sq]
    ring
  rw [weierstrassSigma_periodPair_eq_tprod τ z, hG2, thetaProd_def]

/-- Nonvanishing of $\Theta(z; \tau)$ off the period lattice $\Lambda_\tau$. -/
theorem thetaProd_ne_zero {z : ℂ} {τ : ℍ} (hz : z ∉ τ.periodPair.lattice) :
    thetaProd z τ ≠ 0 := by
  intro h0
  have hsig : τ.periodPair.weierstrassSigma z = 0 := by
    rw [prop_2_2_weierstrassSigma_eq, h0, mul_zero]
  exact hz ((τ.periodPair.weierstrassSigma_eq_zero_iff z).mp hsig)

/-- Nonvanishing of $\widetilde{\Theta}(z; \tau)$ off the period lattice $\Lambda_\tau$. -/
theorem thetaMod_ne_zero {z : ℂ} {τ : ℍ} (hz : z ∉ τ.periodPair.lattice) :
    thetaMod z τ ≠ 0 := by
  rw [prop_2_1_thetaMod_eq]
  exact mul_ne_zero (Complex.exp_ne_zero _) (thetaProd_ne_zero hz)

end ThetaAndSigma

/-! ### 2. Euler Product for $Q_{\widehat{A}}$ and Theorem 1.1 -/

noncomputable section Theorem1AProof

private lemma summable_norm_euler_sin_term (w : ℂ) :
    Summable fun k : ℕ ↦ ‖-w ^ 2 / ((k : ℂ) + 1) ^ 2‖ := by
  have hs : Summable fun k : ℕ ↦ ‖w‖ ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    Summable.mul_left _
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two))
  refine hs.congr fun k ↦ ?_
  rw [norm_div, norm_neg, norm_pow, norm_pow,
    show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
    Complex.norm_natCast, div_eq_mul_inv]

private lemma multipliable_euler_sin_term (w : ℂ) :
    Multipliable fun k : ℕ ↦ (1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2 := by
  simpa [sub_eq_add_neg, neg_div] using
    multipliable_one_add_of_summable (summable_norm_euler_sin_term w)

private lemma pi_mul_mul_tprod_euler_sin (w : ℂ) :
    (π : ℂ) * w * ∏' k : ℕ, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2) = Complex.sin (π * w) := by
  have h1 := Complex.tendsto_euler_sin_prod w
  have h2 : Tendsto (fun n : ℕ ↦
      (π : ℂ) * w * ∏ j ∈ Finset.range n, ((1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2))
      atTop (𝓝 ((π : ℂ) * w * ∏' k : ℕ, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2))) :=
    tendsto_const_nhds.mul (multipliable_euler_sin_term w).hasProd.tendsto_prod_nat
  exact tendsto_nhds_unique h2 h1

private lemma dslope_sinh_half_mul_eq_tprod (w : ℂ) :
    dslope Complex.sinh 0 (1 / 2 * (2 * π * Complex.I * w)) =
      ∏' k : ℕ, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2) := by
  by_cases hw : w = 0
  · subst hw
    simp [dslope_same, Complex.deriv_sinh]
  · have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have harg : 1 / 2 * (2 * (π : ℂ) * Complex.I * w) = (π : ℂ) * w * Complex.I := by ring
    have hne : (π : ℂ) * w * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero hpi hw) Complex.I_ne_zero
    rw [harg, dslope_of_ne Complex.sinh hne, slope_def_field, sub_zero, Complex.sinh_zero,
      sub_zero, Complex.sinh_mul_I, ← pi_mul_mul_tprod_euler_sin w]
    field_simp [hpi, hw, Complex.I_ne_zero]

private lemma charSeriesAHat_two_pi_I_mul_sq_mul (z x : ℂ) :
    charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * x) =
      (∏' k : ℕ, ((1 : ℂ) - z ^ 2 * x / ((k : ℂ) + 1) ^ 2))⁻¹ := by
  set ζ : ℂ := Complex.sqrt x
  have hζ : ζ ^ 2 = x := by
    dsimp [ζ]
    rw [Complex.sqrt, ← Complex.cpow_nat_mul]
    norm_num
  have hsq : (2 * π * Complex.I * z) ^ 2 * x = (2 * π * Complex.I * (z * ζ)) ^ 2 := by
    rw [← hζ]
    ring
  rw [hsq, charSeriesAHat_sq, dslope_sinh_half_mul_eq_tprod]
  congr 1
  refine tprod_congr fun k ↦ ?_
  rw [mul_pow, hζ]

private def rayVal (τ : ℍ) (s : ℝ) (p : PosCoprime τ) : ℂ :=
  (((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) ^ 2 *
    ((‖(p.1.1 : ℂ) * (τ : ℂ) + p.1.2‖ ^ s : ℝ) : ℂ))⁻¹

private lemma rayVal_zero (τ : ℍ) (p : PosCoprime τ) :
    rayVal τ 0 p = (((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) ^ 2)⁻¹ := by
  simp [rayVal]

private def rayArg (τ : ℍ) (z : ℂ) (kp : ℕ × PosCoprime τ) (s : ℝ) : ℂ :=
  z ^ 2 * rayVal τ s kp.2 / ((kp.1 : ℂ) + 1) ^ 2

private def weierstrassRegDiff (τ : ℍ) (z : ℂ) (kp : ℕ × PosCoprime τ) (s : ℝ) : ℂ :=
  (1 - rayArg τ z kp s)⁻¹ * cexp (-rayArg τ z kp s) - 1

private lemma continuousOn_rayVal (τ : ℍ) (p : PosCoprime τ) :
    ContinuousOn (fun s : ℝ ↦ rayVal τ s p) (Set.Icc 0 1) := by
  have hw_pos : 0 < ‖(p.1.1 : ℂ) * (τ : ℂ) + p.1.2‖ := norm_pos_iff.mpr p.linear_ne_zero
  have hrpow : Continuous fun s : ℝ ↦
      (((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) ^ 2 *
        ((‖(p.1.1 : ℂ) * (τ : ℂ) + p.1.2‖ ^ s : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_const_rpow hw_pos.ne'))
  refine hrpow.continuousOn.inv₀ fun s _ ↦ mul_ne_zero (pow_ne_zero 2 p.linear_ne_zero) ?_
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hw_pos s).ne'

private lemma continuousOn_rayArg (τ : ℍ) (z : ℂ) (kp : ℕ × PosCoprime τ) :
    ContinuousOn (rayArg τ z kp) (Set.Icc 0 1) :=
  (continuousOn_const.mul (continuousOn_rayVal τ kp.2)).div_const _

private lemma one_sub_rayArg_zero_ne_zero (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice)
    (kp : ℕ × PosCoprime τ) : 1 - rayArg τ z kp 0 ≠ 0 := by
  intro h0
  have heq : rayArg τ z kp 0 = 1 := (sub_eq_zero.mp h0).symm
  rw [rayArg, rayVal_zero] at heq
  set w : ℂ := (kp.2.1.1 : ℂ) * (τ : ℂ) + kp.2.1.2
  have hw0 : w ≠ 0 := kp.2.linear_ne_zero
  have hk0 : ((kp.1 : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero kp.1
  have hsq : z ^ 2 = (((kp.1 : ℂ) + 1) * w) ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 2 hk0), one_mul] at heq
    have h1 := congrArg (· * w ^ 2) heq
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hw0), mul_one] at h1
    linear_combination h1
  have hmem_base : ((kp.1 : ℂ) + 1) * w ∈ τ.periodPair.lattice := by
    have heq_lat : ((kp.1 : ℂ) + 1) * w =
        (((kp.1 + 1 : ℤ) * kp.2.1.1 : ℤ) : ℂ) * (τ : ℂ) +
          (((kp.1 + 1 : ℤ) * kp.2.1.2 : ℤ) : ℂ) := by
      dsimp [w]
      push_cast
      ring
    rw [heq_lat]
    exact τ.intCast_mul_add_intCast_mem_lattice_periodPair _ _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hz (hpos ▸ hmem_base)
  · exact hz (hneg ▸ τ.periodPair.lattice.neg_mem hmem_base)

private lemma norm_inv_one_sub_mul_cexp_neg_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖(1 - u)⁻¹ * cexp (-u) - 1‖ ≤ 4 * ‖u‖ ^ 2 := by
  have h1u : 1 / 2 ≤ ‖1 - u‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at htri
    linarith
  have h1u_ne : 1 - u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hinv_le : ‖(1 - u)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hexp_le : ‖cexp (-u) - (1 - u)‖ ≤ 2 * ‖u‖ ^ 2 := by
    have hb := Complex.norm_exp_sub_one_sub_id_le (x := -u) (by rw [norm_neg]; linarith)
    rw [norm_neg] at hb
    have heq : cexp (-u) - (1 - u) = cexp (-u) - 1 - (-u) := by ring
    rw [heq]
    nlinarith [sq_nonneg ‖u‖]
  have hfac : (1 - u)⁻¹ * cexp (-u) - 1 = (1 - u)⁻¹ * (cexp (-u) - (1 - u)) := by
    field_simp [h1u_ne]
  rw [hfac, norm_mul]
  calc ‖(1 - u)⁻¹‖ * ‖cexp (-u) - (1 - u)‖
      ≤ 2 * (2 * ‖u‖ ^ 2) := mul_le_mul hinv_le hexp_le (norm_nonneg _) (by norm_num)
    _ = 4 * ‖u‖ ^ 2 := by ring

private lemma norm_rayVal_le_of_mem_Icc (τ : ℍ) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : τ.periodPair.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (p : PosCoprime τ) :
    ‖rayVal τ s p‖ ≤ max 1 (r⁻¹) * ‖(p.1.1 : ℂ) * (τ : ℂ) + p.1.2‖⁻¹ ^ 2 := by
  set w : ℂ := (p.1.1 : ℂ) * (τ : ℂ) + p.1.2
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr p.linear_ne_zero
  let l : τ.periodPair.lattice := ⟨w, τ.intCast_mul_add_intCast_mem_lattice_periodPair _ _⟩
  have hrl : r ≤ ‖w‖ := hr l p.linear_ne_zero
  have hrpow_ge : min 1 r ≤ ‖w‖ ^ s := by
    by_cases hw1 : 1 ≤ ‖w‖
    · exact (min_le_left 1 r).trans (Real.one_le_rpow hw1 hs.1)
    · push Not at hw1
      have hge1 : ‖w‖ ^ (1 : ℝ) ≤ ‖w‖ ^ s :=
        Real.rpow_le_rpow_of_exponent_ge hw_pos hw1.le hs.2
      rw [Real.rpow_one] at hge1
      exact (min_le_right 1 r).trans (hrl.trans hge1)
  have hmin_pos : 0 < min 1 r := lt_min zero_lt_one hr0
  have hinv_le : (‖w‖ ^ s)⁻¹ ≤ max 1 (r⁻¹) := by
    have h1 := inv_anti₀ hmin_pos hrpow_ge
    rcases le_total 1 r with h1r | hr1
    · rw [min_eq_left h1r, inv_one] at h1
      exact h1.trans (le_max_left 1 _)
    · rw [min_eq_right hr1] at h1
      exact h1.trans (le_max_right 1 _)
  rw [rayVal, norm_inv, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hw_pos.le s), mul_inv, mul_comm, inv_pow]
  exact mul_le_mul_of_nonneg_right hinv_le (by positivity)

private lemma summable_inv_nat_pow_four_mul_posCoprime_inv_pow_four (τ : ℍ) :
    Summable fun kp : ℕ × PosCoprime τ ↦
      (((kp.1 + 1 : ℕ) : ℝ) ^ 4)⁻¹ * ‖(kp.2.1.1 : ℂ) * (τ : ℂ) + kp.2.1.2‖⁻¹ ^ 4 := by
  have hnat : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 4)⁻¹ :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
  have hpos : Summable fun p : PosCoprime τ ↦ ‖(p.1.1 : ℂ) * (τ : ℂ) + p.1.2‖⁻¹ ^ 4 := by
    have h0 := summable_norm_xRaySet_coe τ zero_lt_two
    have h1 := (posCoprimeEquivXRaySet τ zero_le_two).summable_iff.mpr h0
    refine h1.congr fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [coe_posCoprimeEquivXRaySet, norm_inv, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) 2), Real.rpow_ofNat, mul_inv]
    ring
  exact hnat.mul_of_nonneg hpos (fun _ ↦ by positivity) (fun _ ↦ by positivity)

private lemma exists_lower_bound_upperHalfPlane_lattice (τ : ℍ) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : τ.periodPair.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖ := by
  refine ⟨min 1 τ.im, lt_min zero_lt_one τ.im_pos, fun l hl ↦ ?_⟩
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp l.2
  rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
  by_cases hm : m = 0
  · subst hm
    have hn : n ≠ 0 := fun h0 ↦ hl (by simp [← hmn, h0])
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    calc min 1 τ.im ≤ 1 := min_le_left 1 τ.im
      _ ≤ |(n : ℝ)| := hn1
      _ = ‖(l : ℂ)‖ := by rw [← hmn]; simp [Complex.norm_intCast]
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have him : |(m : ℝ)| * τ.im ≤ ‖(l : ℂ)‖ := by
      calc |(m : ℝ)| * τ.im = |((l : ℂ)).im| := by
            rw [← hmn]; simp [abs_mul, abs_of_pos τ.im_pos]
        _ ≤ ‖(l : ℂ)‖ := Complex.abs_im_le_norm (l : ℂ)
    calc min 1 τ.im ≤ τ.im := min_le_right 1 τ.im
      _ = 1 * τ.im := (one_mul _).symm
      _ ≤ |(m : ℝ)| * τ.im := mul_le_mul_of_nonneg_right hm1 τ.im_pos.le
      _ ≤ ‖(l : ℂ)‖ := him

private lemma exists_delta_weierstrassRegDiff_on (τ : ℍ) (z : ℂ) (P : PosCoprime τ → Prop)
    (hne0 : ∀ k : ℕ, ∀ p : PosCoprime τ, P p → 1 - rayArg τ z (k, p) 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ k : ℕ, ∀ p : PosCoprime τ, P p →
        ∀ s ∈ Set.Icc (0 : ℝ) δ, 1 - rayArg τ z (k, p) s ≠ 0) ∧
      (∃ u : ℕ × PosCoprime τ → ℝ, Summable u ∧
        ∀ᶠ kp in cofinite, ∀ s ∈ Set.Icc (0 : ℝ) δ, ‖weierstrassRegDiff τ z kp s‖ ≤ u kp) := by
  classical
  obtain ⟨r, hr0, hr⟩ := exists_lower_bound_upperHalfPlane_lattice τ
  set C : ℝ := ‖z‖ ^ 2 * max 1 (r⁻¹)
  let base : ℕ × PosCoprime τ → ℝ := fun kp ↦
    (((kp.1 + 1 : ℕ) : ℝ) ^ 4)⁻¹ * ‖(kp.2.1.1 : ℂ) * (τ : ℂ) + kp.2.1.2‖⁻¹ ^ 4
  have hbase : Summable base := summable_inv_nat_pow_four_mul_posCoprime_inv_pow_four τ
  let u : ℕ × PosCoprime τ → ℝ := fun kp ↦ 4 * C ^ 2 * base kp
  have hu : Summable u := hbase.mul_left _
  have hray_bound : ∀ kp : ℕ × PosCoprime τ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖rayArg τ z kp s‖ ≤ C * (((kp.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ‖(kp.2.1.1 : ℂ) * (τ : ℂ) + kp.2.1.2‖⁻¹ ^ 2 := fun kp s hs ↦ by
    rw [rayArg, norm_div, norm_mul, norm_pow, norm_pow,
      show ((kp.1 : ℂ) + 1) = ((kp.1 + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast, div_eq_mul_inv]
    calc ‖z‖ ^ 2 * ‖rayVal τ s kp.2‖ * (((kp.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹
        ≤ ‖z‖ ^ 2 * (max 1 (r⁻¹) * ‖(kp.2.1.1 : ℂ) * (τ : ℂ) + kp.2.1.2‖⁻¹ ^ 2) *
            (((kp.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          gcongr
          exact norm_rayVal_le_of_mem_Icc τ hr0 hr hs kp.2
      _ = C * (((kp.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            ‖(kp.2.1.1 : ℂ) * (τ : ℂ) + kp.2.1.2‖⁻¹ ^ 2 := by
          dsimp [C]
          ring
  have hsmall_cof : ∀ᶠ kp in cofinite, u kp ≤ 1 :=
    hu.tendsto_cofinite_zero.eventually (Iic_mem_nhds zero_lt_one)
  have hsmall_le_half : ∀ kp : ℕ × PosCoprime τ, u kp ≤ 1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖rayArg τ z kp s‖ ≤ 1 / 2 := fun kp hle s hs ↦ by
    have hsq : (C * (((kp.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ‖(kp.2.1.1 : ℂ) * (τ : ℂ) + kp.2.1.2‖⁻¹ ^ 2) ^ 2 = u kp / 4 := by
      dsimp [u, base]
      ring
    have hnonneg : 0 ≤ C * (((kp.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ‖(kp.2.1.1 : ℂ) * (τ : ℂ) + kp.2.1.2‖⁻¹ ^ 2 := by
      have : 0 ≤ max 1 (r⁻¹) := le_trans zero_le_one (le_max_left 1 _)
      dsimp [C]
      positivity
    have h1 : C * (((kp.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ‖(kp.2.1.1 : ℂ) * (τ : ℂ) + kp.2.1.2‖⁻¹ ^ 2 ≤ 1 / 2 := by
      nlinarith
    exact (hray_bound kp s hs).trans h1
  let bad : Finset (ℕ × PosCoprime τ) := hsmall_cof.toFinset
  let badP : Finset (ℕ × PosCoprime τ) := bad.filter fun kp ↦ P kp.2
  have hnhd : ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1] 0, ∀ kp ∈ badP, 1 - rayArg τ z kp s ≠ 0 := by
    refine (eventually_all_finset badP).mpr fun kp hkp ↦ ?_
    have hP : P kp.2 := (Finset.mem_filter.mp hkp).2
    have hcont : ContinuousWithinAt (fun s : ℝ ↦ 1 - rayArg τ z kp s) (Set.Icc 0 1) 0 :=
      (continuousOn_const.sub (continuousOn_rayArg τ z kp)).continuousWithinAt
        (Set.left_mem_Icc.mpr zero_le_one)
    exact hcont.eventually_ne (hne0 kp.1 kp.2 hP)
  obtain ⟨δ', hδ'0, hδ'⟩ := (Metric.nhdsWithin_basis_ball).eventually_iff.mp hnhd
  refine ⟨min 1 (δ' / 2), lt_min zero_lt_one (half_pos hδ'0), min_le_left 1 _, ?_, u, hu, ?_⟩
  · intro k p hP s hs
    have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (min_le_left 1 _)⟩
    by_cases hkp : (k, p) ∈ bad
    · refine hδ' ⟨?_, hs1⟩ (k, p) (Finset.mem_filter.mpr ⟨hkp, hP⟩)
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_right 1 _).trans_lt (half_lt_self hδ'0))
    · have hle1 : u (k, p) ≤ 1 := by
        by_contra hle
        exact hkp ((Set.Finite.mem_toFinset _).mpr hle)
      have hhalf := hsmall_le_half (k, p) hle1 s hs1
      have h1u : 1 / 2 ≤ ‖1 - rayArg τ z (k, p) s‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (rayArg τ z (k, p) s)
        rw [norm_one] at htri
        linarith
      exact norm_ne_zero_iff.mp (by linarith)
  · filter_upwards [hsmall_cof] with kp hle s hs
    have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (min_le_left 1 _)⟩
    have hhalf := hsmall_le_half kp hle s hs1
    calc ‖weierstrassRegDiff τ z kp s‖
        ≤ 4 * ‖rayArg τ z kp s‖ ^ 2 := norm_inv_one_sub_mul_cexp_neg_sub_one_le hhalf
      _ ≤ 4 * (C * (((kp.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            ‖(kp.2.1.1 : ℂ) * (τ : ℂ) + kp.2.1.2‖⁻¹ ^ 2) ^ 2 := by
          gcongr
          exact hray_bound kp s hs1
      _ = u kp := by
          dsimp [u, base]
          ring

private lemma exists_delta_weierstrassRegDiff (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ kp : ℕ × PosCoprime τ, ∀ s ∈ Set.Icc (0 : ℝ) δ, 1 - rayArg τ z kp s ≠ 0) ∧
      (∃ u : ℕ × PosCoprime τ → ℝ, Summable u ∧
        ∀ᶠ kp in cofinite, ∀ s ∈ Set.Icc (0 : ℝ) δ, ‖weierstrassRegDiff τ z kp s‖ ≤ u kp) := by
  obtain ⟨δ, hδ0, hδ1, hne, u, hu, hdom⟩ :=
    exists_delta_weierstrassRegDiff_on τ z (fun _ ↦ True) fun k p _ ↦
      one_sub_rayArg_zero_ne_zero τ hz (k, p)
  exact ⟨δ, hδ0, hδ1, fun kp s hs ↦ hne kp.1 kp.2 trivial s hs, u, hu, hdom⟩

private lemma continuousOn_finset_prod' {ι α : Type*} [TopologicalSpace α]
    (S : Finset ι) {f : ι → α → ℂ} {s : Set α}
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∏ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact continuousOn_const.congr fun x _ ↦ (Finset.prod_empty (f := fun i ↦ f i x)).symm
  | @insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x _ ↦ Finset.prod_insert (f := fun i ↦ f i x) ha

private lemma continuousOn_weierstrassRegDiff (τ : ℍ) (z : ℂ) (kp : ℕ × PosCoprime τ)
    {δ : ℝ} (hδ1 : δ ≤ 1) (hne : ∀ s ∈ Set.Icc (0 : ℝ) δ, 1 - rayArg τ z kp s ≠ 0) :
    ContinuousOn (weierstrassRegDiff τ z kp) (Set.Icc 0 δ) := by
  have hsub : Set.Icc (0 : ℝ) δ ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hδ1
  have h1 := ((continuousOn_const.sub (continuousOn_rayArg τ z kp)).mono hsub).inv₀ hne
  have h2 := Complex.continuous_exp.comp_continuousOn ((continuousOn_rayArg τ z kp).neg.mono hsub)
  exact (h1.mul h2).sub continuousOn_const

private lemma tprod_of_equiv {α β : Type*} (e : α ≃ β) {f : α → ℂ} {g : β → ℂ}
    (hfg : ∀ a, f a = g (e a)) :
    ∏' a : α, f a = ∏' b : β, g b := by
  rw [← e.tprod_eq g]
  exact tprod_congr hfg

private lemma tprod_of_equiv_uncurry {α β γ δ : Type*} (e₁ : α ≃ γ) (e₂ : β ≃ δ)
    {f : α × β → ℂ} (g : γ → δ → ℂ)
    (hfg : ∀ a b, f (a, b) = g (e₁ a) (e₂ b)) :
    ∏' ab : α × β, f ab = ∏' cd : γ × δ, g cd.1 cd.2 :=
  tprod_of_equiv (Equiv.prodCongr e₁ e₂) fun ⟨a, b⟩ ↦ by
    simpa [Equiv.prodCongr_apply] using hfg a b

private lemma summable_log_of_summable_norm_sub_one {ι : Type*} {u : ι → ℂ}
    (hsum : Summable fun i : ι ↦ ‖u i - 1‖) :
    Summable fun i : ι ↦ Complex.log (u i) := by
  have hev : ∀ᶠ i in cofinite, ‖u i - 1‖ < 1 / 2 :=
    hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine (hsum.mul_left (3 / 2)).of_norm_bounded_eventually ?_
  filter_upwards [hev] with i hi
  have hlog : Complex.log (u i) = Complex.log (1 + (u i - 1)) := by ring_nf
  rw [hlog]
  exact Complex.norm_log_one_add_half_le_self hi.le

private lemma hasProd_exp_tsum_log {ι : Type*} {u : ι → ℂ}
    (hne : ∀ i : ι, u i ≠ 0) (hsum : Summable fun i : ι ↦ ‖u i - 1‖) :
    HasProd u (cexp (∑' i : ι, Complex.log (u i))) := by
  refine ((summable_log_of_summable_norm_sub_one hsum).hasSum.cexp).congr_fun fun i ↦ ?_
  exact (Complex.exp_log (hne i)).symm

private lemma hasProd_complex_mul {ι : Type*} {f g : ι → ℂ} {a b : ℂ}
    (hf : HasProd f a) (hg : HasProd g b) :
    HasProd (fun i ↦ f i * g i) (a * b) := by
  simpa [HasProd, Finset.prod_mul_distrib] using hf.mul hg

private lemma hasProd_complex_inv {ι : Type*} {f : ι → ℂ} {a : ℂ}
    (hf : HasProd f a) (ha : a ≠ 0) :
    HasProd (fun i ↦ (f i)⁻¹) a⁻¹ := by
  simpa [HasProd, Finset.prod_inv_distrib] using hf.inv₀ ha

private lemma hasProd_complex_div {ι : Type*} {f g : ι → ℂ} {a b : ℂ}
    (hf : HasProd f a) (hg : HasProd g b) (hb : b ≠ 0) :
    HasProd (fun i ↦ f i / g i) (a / b) := by
  simpa only [div_eq_mul_inv] using hasProd_complex_mul hf (hasProd_complex_inv hg hb)

private lemma tprod_inv_of_summable_norm_sub_one {ι : Type*} {u : ι → ℂ}
    (hne : ∀ i : ι, u i ≠ 0) (hsum : Summable fun i : ι ↦ ‖u i - 1‖) :
    (∏' i : ι, (u i)⁻¹) = (∏' i : ι, u i)⁻¹ := by
  have hp := hasProd_exp_tsum_log hne hsum
  rw [hp.tprod_eq]
  exact (hasProd_complex_inv hp (Complex.exp_ne_zero _)).tprod_eq

private lemma multipliable_outer_of_summable_norm_sub_one {α β : Type*} {g : α → β → ℂ}
    (hne : ∀ a b, g a b ≠ 0)
    (hsum : Summable fun ab : α × β ↦ ‖g ab.1 ab.2 - 1‖) :
    Multipliable fun a : α ↦ ∏' b : β, g a b := by
  have hlog : Summable fun ab : α × β ↦ Complex.log (g ab.1 ab.2) :=
    summable_log_of_summable_norm_sub_one hsum
  have houter_log : Summable fun a : α ↦ ∑' b : β, Complex.log (g a b) := hlog.prod
  refine (houter_log.hasSum.cexp.congr_fun fun a ↦ ?_).multipliable
  exact (hasProd_exp_tsum_log (fun b ↦ hne a b) (hsum.prod_factor a)).tprod_eq

private lemma tprod_prod_of_summable_norm_sub_one {α β : Type*} {g : α → β → ℂ}
    (hne : ∀ a b, g a b ≠ 0)
    (hsum : Summable fun ab : α × β ↦ ‖g ab.1 ab.2 - 1‖) :
    (∏' a : α, ∏' b : β, g a b) = ∏' ab : α × β, g ab.1 ab.2 := by
  have hlog : Summable fun ab : α × β ↦ Complex.log (g ab.1 ab.2) :=
    summable_log_of_summable_norm_sub_one hsum
  have houter_log : Summable fun a : α ↦ ∑' b : β, Complex.log (g a b) := hlog.prod
  have hp_outer : HasProd (fun a : α ↦ ∏' b : β, g a b)
      (cexp (∑' a : α, ∑' b : β, Complex.log (g a b))) := by
    refine houter_log.hasSum.cexp.congr_fun fun a ↦ ?_
    exact (hasProd_exp_tsum_log (fun b ↦ hne a b) (hsum.prod_factor a)).tprod_eq
  have hp_all : HasProd (fun ab : α × β ↦ g ab.1 ab.2)
      (cexp (∑' ab : α × β, Complex.log (g ab.1 ab.2))) :=
    hasProd_exp_tsum_log (fun ab ↦ hne ab.1 ab.2) hsum
  rw [hp_outer.tprod_eq, hp_all.tprod_eq, hlog.tsum_prod]

private abbrev XRayZero (τ : ℍ) : Type :=
  {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹}

private def xRayZeroEquiv (τ : ℍ) : PosCoprime τ ≃ XRayZero τ :=
  (posCoprimeEquivXRaySet τ le_rfl).trans
    { toFun := fun x ↦ ⟨x.1, by
        rcases x.2 with ⟨m, n, hcop, hx⟩
        refine ⟨m, n, hcop, ?_⟩
        simpa using hx⟩
      invFun := fun x ↦ ⟨x.1, by
        rcases x.2 with ⟨m, n, hcop, hx⟩
        refine ⟨m, n, hcop, ?_⟩
        simpa using hx⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

private lemma coe_xRayZeroEquiv (τ : ℍ) (p : PosCoprime τ) :
    (xRayZeroEquiv τ p : ℂ) = (((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) ^ 2)⁻¹ := by
  have h1 : (xRayZeroEquiv τ p : ℂ) = (posCoprimeEquivXRaySet τ le_rfl p : ℂ) := rfl
  rw [h1, coe_posCoprimeEquivXRaySet]
  simp

private lemma tendsto_tprod_weierstrassReg (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    Tendsto
      (fun s : ℝ ↦ ∏' kp : ℕ × PosCoprime τ, (1 + weierstrassRegDiff τ z kp s))
      (𝓝[>] 0) (𝓝 (z / τ.periodPair.weierstrassSigma z)) := by
  obtain ⟨δ, hδ0, hδ1, hne, u, hu, hdom⟩ := exists_delta_weierstrassRegDiff τ hz
  have hK : IsCompact (Set.Icc (0 : ℝ) δ) := isCompact_Icc
  have hcts : ∀ kp : ℕ × PosCoprime τ, ContinuousOn (weierstrassRegDiff τ z kp) (Set.Icc 0 δ) :=
    fun kp ↦ continuousOn_weierstrassRegDiff τ z kp hδ1 (hne kp)
  have hprod_unif : HasProdUniformlyOn
      (fun (kp : ℕ × PosCoprime τ) (s : ℝ) ↦ 1 + weierstrassRegDiff τ z kp s)
      (fun s : ℝ ↦ ∏' kp : ℕ × PosCoprime τ, (1 + weierstrassRegDiff τ z kp s))
      (Set.Icc 0 δ) :=
    hu.hasProdUniformlyOn_one_add hK hdom hcts
  have hcont_on : ContinuousOn
      (fun s : ℝ ↦ ∏' kp : ℕ × PosCoprime τ, (1 + weierstrassRegDiff τ z kp s))
      (Set.Icc 0 δ) :=
    TendstoUniformlyOn.continuousOn (hasProdUniformlyOn_iff_tendstoUniformlyOn.mp hprod_unif)
      (Eventually.of_forall fun S : Finset (ℕ × PosCoprime τ) ↦
        continuousOn_finset_prod' S fun kp _ ↦ continuousOn_const.add (hcts kp)).frequently
  have hcont_at : ContinuousWithinAt
      (fun s : ℝ ↦ ∏' kp : ℕ × PosCoprime τ, (1 + weierstrassRegDiff τ z kp s))
      (Set.Icc 0 δ) 0 :=
    hcont_on.continuousWithinAt (Set.left_mem_Icc.mpr hδ0.le)
  have hval0 : (∏' kp : ℕ × PosCoprime τ, (1 + weierstrassRegDiff τ z kp 0)) =
      z / τ.periodPair.weierstrassSigma z := by
    let f0 : ℕ → XRayZero τ → ℂ := fun k x ↦
      (1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)⁻¹ *
        cexp (-(z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2))
    have hmatch0 : ∀ (k : ℕ) (p : PosCoprime τ),
        1 + weierstrassRegDiff τ z (k, p) 0 = f0 k (xRayZeroEquiv τ p) := fun k p ↦ by
      dsimp only [f0, weierstrassRegDiff, rayArg]
      rw [rayVal_zero, coe_xRayZeroEquiv]
      ring
    have hne0 : ∀ (k : ℕ) (x : XRayZero τ), f0 k x ≠ 0 := fun k x ↦ by
      have hp := hne (k, (xRayZeroEquiv τ).symm x) 0 (Set.left_mem_Icc.mpr hδ0.le)
      have h1 : 1 + weierstrassRegDiff τ z (k, (xRayZeroEquiv τ).symm x) 0 ≠ 0 := by
        simp only [weierstrassRegDiff, add_sub_cancel]
        exact mul_ne_zero (inv_ne_zero hp) (Complex.exp_ne_zero _)
      rw [hmatch0, Equiv.apply_symm_apply] at h1
      exact h1
    have hsum_reg0 : Summable fun kp : ℕ × PosCoprime τ ↦ ‖weierstrassRegDiff τ z kp 0‖ := by
      refine hu.of_norm_bounded_eventually ?_
      filter_upwards [hdom] with kp hkp
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hkp 0 (Set.left_mem_Icc.mpr hδ0.le)
    let e0 : (ℕ × PosCoprime τ) ≃ (ℕ × XRayZero τ) :=
      Equiv.prodCongr (Equiv.refl ℕ) (xRayZeroEquiv τ)
    have hsum0 : Summable fun kx : ℕ × XRayZero τ ↦ ‖f0 kx.1 kx.2 - 1‖ := by
      refine (e0.symm.summable_iff.mpr hsum_reg0).congr fun ⟨k, x⟩ ↦ ?_
      obtain ⟨p, rfl⟩ := (xRayZeroEquiv τ).surjective x
      have he0 : e0.symm (k, xRayZeroEquiv τ p) = (k, p) := by
        ext <;> simp [e0]
      simp only [Function.comp_apply, he0]
      rw [← hmatch0 k p, add_sub_cancel_left]
    have hfib_prod0 : (∏' k : ℕ, ∏' x : XRayZero τ, f0 k x) =
        ∏' kx : ℕ × XRayZero τ, f0 kx.1 kx.2 :=
      tprod_prod_of_summable_norm_sub_one hne0 hsum0
    have hstep1 := (tprod_of_equiv_uncurry
      (f := fun kp : ℕ × PosCoprime τ ↦ 1 + weierstrassRegDiff τ z kp 0)
      (Equiv.refl ℕ) (xRayZeroEquiv τ) f0 (fun k p ↦ hmatch0 k p)).trans hfib_prod0.symm
    have hstep2 : (∏' k : ℕ, ∏' x : XRayZero τ, f0 k x) =
        ∏' k : ℕ,
          ∏' x : {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹},
            (1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)⁻¹ *
              cexp (-(z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)) :=
      tprod_congr fun _ ↦ tprod_congr fun _ ↦ rfl
    exact (hstep1.trans hstep2).trans
      (div_weierstrassSigma_eq_tprod_inv_mul_exp_neg_coprime τ hz).symm
  rw [← hval0]
  refine hcont_at.tendsto.mono_left ?_
  rw [nhdsWithin_Icc_eq_nhdsGE hδ0]
  exact nhdsWithin_mono 0 Set.Ioi_subset_Ici_self

private lemma summable_norm_rayArg (τ : ℍ) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    Summable fun kp : ℕ × PosCoprime τ ↦ ‖rayArg τ z kp s‖ := by
  have h1 : Summable fun kx : ℕ × xRaySet τ s ↦
      ‖z ^ 2 * ((((kx.1 : ℂ) + 1) ^ 2)⁻¹ * (kx.2 : ℂ))‖ :=
    (((summable_prod_nat_xRaySet_inv_sq_mul τ hs).norm).mul_left ‖z ^ 2‖).congr fun kx ↦
      (norm_mul _ _).symm
  refine ((Equiv.prodCongr (Equiv.refl ℕ) (posCoprimeEquivXRaySet τ hs.le)).summable_iff.mpr
    h1).congr fun ⟨k, p⟩ ↦ ?_
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    rayArg, coe_posCoprimeEquivXRaySet, rayVal, div_eq_mul_inv, norm_mul]
  ring

private lemma summable_norm_inv_one_sub_of_summable_norm {ι : Type*} {f : ι → ℂ}
    (hne : ∀ i : ι, 1 - f i ≠ 0) (hsum : Summable fun i : ι ↦ ‖f i‖) :
    Summable fun i : ι ↦ ‖(1 - f i)⁻¹ - 1‖ := by
  have hev : ∀ᶠ i in cofinite, ‖f i‖ < 1 / 2 :=
    hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine (hsum.mul_left 2).of_norm_bounded_eventually ?_
  filter_upwards [hev] with i hi
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hsub_id : (1 - f i)⁻¹ - 1 = f i * (1 - f i)⁻¹ := by
    have hne_i := hne i
    field_simp [hne_i]
    ring
  rw [hsub_id, norm_mul, norm_inv]
  have hlow : 1 / 2 ≤ ‖1 - f i‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (f i)
    rw [norm_one] at htri
    linarith
  have hinv_le : ‖1 - f i‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc ‖f i‖ * ‖1 - f i‖⁻¹ ≤ ‖f i‖ * 2 := by gcongr
    _ = 2 * ‖f i‖ := mul_comm _ _

private lemma charSeriesAHat_rayVal_eq_tprod (τ : ℍ) (w : ℂ) (p : PosCoprime τ) (s : ℝ)
    (hne : ∀ k : ℕ, 1 - rayArg τ w (k, p) s ≠ 0) :
    charSeriesAHat ((2 * π * Complex.I * w) ^ 2 * rayVal τ s p) =
      ∏' k : ℕ, (1 - rayArg τ w (k, p) s)⁻¹ := by
  rw [charSeriesAHat_two_pi_I_mul_sq_mul]
  have hsum_k : Summable fun k : ℕ ↦ ‖(1 - rayArg τ w (k, p) s) - 1‖ := by
    refine (summable_norm_euler_sin_term (w * Complex.sqrt (rayVal τ s p))).congr fun k ↦ ?_
    have hsqrt : Complex.sqrt (rayVal τ s p) ^ 2 = rayVal τ s p := by
      rw [Complex.sqrt, ← Complex.cpow_nat_mul]
      norm_num
    rw [mul_pow, hsqrt, rayArg]
    congr 1
    ring
  exact (tprod_inv_of_summable_norm_sub_one hne hsum_k).symm

private lemma multipliable_aHatAnalytic_term (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) δ,
        Multipliable fun x : xRaySet τ s ↦
          charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * (x : ℂ)) := by
  obtain ⟨δ, hδ0, _, hne, _, _, _⟩ := exists_delta_weierstrassRegDiff τ hz
  refine ⟨δ, hδ0, fun s hs ↦ ?_⟩
  have hsIcc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2.le⟩
  have hsum_inv : Summable fun kp : ℕ × PosCoprime τ ↦ ‖(1 - rayArg τ z kp s)⁻¹ - 1‖ :=
    summable_norm_inv_one_sub_of_summable_norm (fun kp ↦ hne kp s hsIcc)
      (summable_norm_rayArg τ z hs.1)
  have hsum_g : Summable fun pk : PosCoprime τ × ℕ ↦ ‖(1 - rayArg τ z (pk.2, pk.1) s)⁻¹ - 1‖ :=
    (Equiv.prodComm (PosCoprime τ) ℕ).summable_iff.mpr hsum_inv
  have houter : Multipliable fun p : PosCoprime τ ↦
      charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * rayVal τ s p) :=
    (multipliable_outer_of_summable_norm_sub_one
      (fun p k ↦ inv_ne_zero (hne (k, p) s hsIcc)) hsum_g).congr fun p ↦
        (charSeriesAHat_rayVal_eq_tprod τ z p s fun k ↦ hne (k, p) s hsIcc).symm
  refine ((posCoprimeEquivXRaySet τ hs.1.le).multipliable_iff.mp ?_)
  exact houter.congr fun p ↦ by simp only [Function.comp_apply, coe_posCoprimeEquivXRaySet, rayVal]

private lemma aHatAnalytic_eq_prod_of_mem_Ioo (τ : ℍ) {z : ℂ}
    {δ : ℝ} (hδ1 : δ ≤ 1)
    (hne : ∀ kp : ℕ × PosCoprime τ, ∀ s ∈ Set.Icc (0 : ℝ) δ, 1 - rayArg τ z kp s ≠ 0)
    (u : ℕ × PosCoprime τ → ℝ) (hu : Summable u)
    (hdom : ∀ᶠ kp in cofinite, ∀ s ∈ Set.Icc (0 : ℝ) δ, ‖weierstrassRegDiff τ z kp s‖ ≤ u kp)
    {s : ℝ} (hs0 : 0 < s) (hsδ : s < δ) :
    aHatAnalytic τ s ((2 * π * Complex.I * z) ^ 2) =
      (∏' kp : ℕ × PosCoprime τ, (1 + weierstrassRegDiff τ z kp s)) *
        cexp (z ^ 2 * ∑' k : ℕ, ∑' x : xRaySet τ s, (((k : ℂ) + 1) ^ 2)⁻¹ * (x : ℂ)) := by
  have hsIcc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs0.le, hsδ.le⟩
  have hcts : ∀ kp : ℕ × PosCoprime τ, ContinuousOn (weierstrassRegDiff τ z kp) (Set.Icc 0 δ) :=
    fun kp ↦ continuousOn_weierstrassRegDiff τ z kp hδ1 (hne kp)
  have hmult_reg : Multipliable fun kp : ℕ × PosCoprime τ ↦ 1 + weierstrassRegDiff τ z kp s :=
    ((hu.hasProdUniformlyOn_one_add isCompact_Icc hdom hcts).hasProd hsIcc).multipliable
  have hsum_arg : Summable fun kp : ℕ × PosCoprime τ ↦ rayArg τ z kp s :=
    (summable_norm_rayArg τ z hs0).of_norm
  have hprod_both : HasProd (fun kp : ℕ × PosCoprime τ ↦ (1 - rayArg τ z kp s)⁻¹)
      ((∏' kp : ℕ × PosCoprime τ, (1 + weierstrassRegDiff τ z kp s)) *
        cexp (∑' kp : ℕ × PosCoprime τ, rayArg τ z kp s)) := by
    refine (hasProd_complex_mul hmult_reg.hasProd hsum_arg.hasSum.cexp).congr_fun fun kp ↦ ?_
    simp only [weierstrassRegDiff, add_sub_cancel, mul_assoc, Function.comp_apply,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hsum_eq : (∑' kp : ℕ × PosCoprime τ, rayArg τ z kp s) =
      z ^ 2 * ∑' k : ℕ, ∑' x : xRaySet τ s, (((k : ℂ) + 1) ^ 2)⁻¹ * (x : ℂ) := by
    rw [hsum_arg.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← (posCoprimeEquivXRaySet τ hs0.le).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    simp only [rayArg, coe_posCoprimeEquivXRaySet, rayVal, div_eq_mul_inv]
    ring
  have hsum_g : Summable fun pk : PosCoprime τ × ℕ ↦ ‖(1 - rayArg τ z (pk.2, pk.1) s)⁻¹ - 1‖ :=
    (Equiv.prodComm (PosCoprime τ) ℕ).summable_iff.mpr
      (summable_norm_inv_one_sub_of_summable_norm (fun kp ↦ hne kp s hsIcc)
        (summable_norm_rayArg τ z hs0))
  have hleft : aHatAnalytic τ s ((2 * π * Complex.I * z) ^ 2) =
      ∏' kp : ℕ × PosCoprime τ, (1 - rayArg τ z kp s)⁻¹ := by
    calc aHatAnalytic τ s ((2 * π * Complex.I * z) ^ 2)
        = ∏' p : PosCoprime τ, charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * rayVal τ s p) := by
            rw [aHatAnalytic_def]
            refine tprod_of_equiv (posCoprimeEquivXRaySet τ hs0.le).symm fun x ↦ ?_
            have hx : (x : ℂ) = rayVal τ s ((posCoprimeEquivXRaySet τ hs0.le).symm x) := by
              rw [rayVal, ← coe_posCoprimeEquivXRaySet τ hs0.le, Equiv.apply_symm_apply]
            rw [hx, mul_comm]
      _ = ∏' p : PosCoprime τ, ∏' k : ℕ, (1 - rayArg τ z (k, p) s)⁻¹ :=
            tprod_congr fun p ↦ charSeriesAHat_rayVal_eq_tprod τ z p s fun k ↦ hne (k, p) s hsIcc
      _ = ∏' pk : PosCoprime τ × ℕ, (1 - rayArg τ z (pk.2, pk.1) s)⁻¹ :=
            tprod_prod_of_summable_norm_sub_one (fun p k ↦ inv_ne_zero (hne (k, p) s hsIcc)) hsum_g
      _ = ∏' kp : ℕ × PosCoprime τ, (1 - rayArg τ z kp s)⁻¹ :=
            tprod_of_equiv (Equiv.prodComm (PosCoprime τ) ℕ) fun _ ↦ rfl
  rw [hleft, hprod_both.tprod_eq, hsum_eq]

/-- **Theorem 1.1**: for every $\tau \in \mathbb{H}$ and $z \in \mathbb{C} \setminus \Lambda_\tau$,
$\lim_{s \to 0^+} \widehat{A}(X_\tau(s); (2\pi i z)^2) =
2\pi i z \cdot \widetilde{\Theta}(z; \tau)^{-1}$. -/
theorem thm_1_1_aHat_limit (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    Tendsto (fun s : ℝ ↦ aHatAnalytic τ s ((2 * π * Complex.I * z) ^ 2))
      (𝓝[>] 0) (𝓝 (2 * π * Complex.I * z * (thetaMod z τ)⁻¹)) := by
  obtain ⟨δ, hδ0, hδ1, hne, u, hu, hdom⟩ := exists_delta_weierstrassRegDiff τ hz
  have hlim1 := tendsto_tprod_weierstrassReg τ hz
  have hlim2 : Tendsto
      (fun s : ℝ ↦ cexp (z ^ 2 * ∑' k : ℕ, ∑' x : xRaySet τ s, (((k : ℂ) + 1) ^ 2)⁻¹ * (x : ℂ)))
      (𝓝[>] 0) (𝓝 (cexp (z ^ 2 * (1 / 2 * ((2 * π * Complex.I) ^ 2 * eisensteinG2Star τ))))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (lemma_2_3_xRaySet_limit τ))
  have hprod_lim := hlim1.mul hlim2
  have heq_target : (z / τ.periodPair.weierstrassSigma z) *
      cexp (z ^ 2 * (1 / 2 * ((2 * π * Complex.I) ^ 2 * eisensteinG2Star τ))) =
      2 * π * Complex.I * z * (thetaMod z τ)⁻¹ := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
    rw [prop_2_2_weierstrassSigma_eq, prop_2_1_thetaMod_eq, eisensteinG2Star_def]
    have hexp_comb :
        cexp (z ^ 2 * (1 / 2 * ((2 * (π : ℂ) * Complex.I) ^ 2 *
            (1 / (4 * (π : ℂ) * (τ.im : ℂ)) + eisensteinG 1 τ)))) =
          cexp (eisensteinG 1 τ / 2 * (2 * (π : ℂ) * Complex.I * z) ^ 2) *
            (cexp ((π : ℂ) / 2 * (z ^ 2 / (τ.im : ℂ))))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      have h2piIz : (2 * (π : ℂ) * Complex.I * z) ^ 2 = -4 * (π : ℂ) ^ 2 * z ^ 2 := by
        calc (2 * (π : ℂ) * Complex.I * z) ^ 2
            = 4 * (π : ℂ) ^ 2 * Complex.I ^ 2 * z ^ 2 := by ring
          _ = -4 * (π : ℂ) ^ 2 * z ^ 2 := by rw [Complex.I_sq]; ring
      have h2piI : (2 * (π : ℂ) * Complex.I) ^ 2 = -4 * (π : ℂ) ^ 2 := by
        calc (2 * (π : ℂ) * Complex.I) ^ 2
            = 4 * (π : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = -4 * (π : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      rw [h2piIz, h2piI]
      field_simp [hpi, him]
      ring
    rw [hexp_comb, div_eq_mul_inv]
    have hexp1_ne : cexp (eisensteinG 1 τ / 2 * (2 * (π : ℂ) * Complex.I * z) ^ 2) ≠ 0 :=
      Complex.exp_ne_zero _
    have h2piI_ne : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have hth_ne : thetaProd z τ ≠ 0 := thetaProd_ne_zero hz
    have hexp2_ne : cexp ((π : ℂ) / 2 * (z ^ 2 / (τ.im : ℂ))) ≠ 0 :=
      Complex.exp_ne_zero _
    field_simp [hexp1_ne, h2piI_ne, hth_ne, hexp2_ne]
  rw [← heq_target]
  refine hprod_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ0] with s hs
  exact (aHatAnalytic_eq_prod_of_mem_Ioo τ hδ1 hne u hu hdom hs.1 hs.2).symm

end Theorem1AProof

/-! ### 3. Theorem 1.2 and Corollary 1.3 -/

noncomputable section Theorem1LAndCorollary

private lemma dslope_sinh_two_mul (w : ℂ) :
    dslope Complex.sinh 0 (2 * w) = Complex.cosh w * dslope Complex.sinh 0 w := by
  by_cases hw : w = 0
  · subst hw
    simp [dslope_same, Complex.deriv_sinh]
  · have h2w : 2 * w ≠ 0 := mul_ne_zero (by norm_num) hw
    rw [dslope_of_ne Complex.sinh h2w, dslope_of_ne Complex.sinh hw, slope_def_field,
      slope_def_field, sub_zero, Complex.sinh_zero, sub_zero, Complex.sinh_two_mul]
    field_simp [hw]
    ring

private lemma charSeriesL_eq_div_charSeriesAHat {w : ℂ} (hcosh : Complex.cosh w ≠ 0) :
    charSeriesL (w ^ 2) =
      charSeriesAHat ((2 * w) ^ 2) ^ 2 / charSeriesAHat ((4 * w) ^ 2) := by
  rw [charSeriesL_sq, charSeriesAHat_sq, charSeriesAHat_sq]
  have h1 : 1 / 2 * (2 * w) = w := by ring
  have h2 : 1 / 2 * (4 * w) = 2 * w := by ring
  rw [h1, h2, dslope_sinh_two_mul w]
  by_cases hd : dslope Complex.sinh 0 w = 0
  · simp [hd]
  · rw [sq, div_eq_mul_inv, mul_inv]
    field_simp [hcosh, hd]

private lemma cosh_pi_I_mul_ne_zero_of_not_odd_int {w : ℂ}
    (hodd : ∀ k : ℤ, (2 * w) ^ 2 ≠ ((2 * k + 1 : ℤ) : ℂ) ^ 2) :
    Complex.cosh (π * Complex.I * w) ≠ 0 := by
  intro h0
  have hcos : Complex.cos (π * w) = 0 := by
    have heq : π * Complex.I * w = (π * w) * Complex.I := by ring
    rwa [heq, Complex.cosh_mul_I] at h0
  rw [Complex.cos_eq_zero_iff] at hcos
  obtain ⟨k, hk⟩ := hcos
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : w = (2 * (k : ℂ) + 1) / 2 := by
    apply mul_left_cancel₀ hpi
    linear_combination hk
  apply hodd k
  rw [hw]
  push_cast
  ring

private lemma charSeriesL_eq_div_of_one_sub_rayArg_ne_zero (τ : ℍ) (z : ℂ)
    (p : PosCoprime τ) (s : ℝ)
    (hne : ∀ k : ℕ, 1 - rayArg τ (2 * z) (k, p) s ≠ 0) :
    charSeriesL ((π * Complex.I * z) ^ 2 * rayVal τ s p) =
      charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * rayVal τ s p) ^ 2 /
        charSeriesAHat ((2 * π * Complex.I * (2 * z)) ^ 2 * rayVal τ s p) := by
  set x : ℂ := rayVal τ s p
  set ζ : ℂ := Complex.sqrt x
  have hζ : ζ ^ 2 = x := by
    dsimp [ζ]
    rw [Complex.sqrt, ← Complex.cpow_nat_mul]
    norm_num
  set w : ℂ := π * Complex.I * z * ζ
  have hw_sq : w ^ 2 = (π * Complex.I * z) ^ 2 * x := by
    dsimp [w]
    rw [mul_pow, hζ]
  have h2w_sq : (2 * w) ^ 2 = (2 * π * Complex.I * z) ^ 2 * x := by
    dsimp [w]
    rw [mul_pow, mul_pow, hζ]
    ring
  have h4w_sq : (4 * w) ^ 2 = (2 * π * Complex.I * (2 * z)) ^ 2 * x := by
    dsimp [w]
    rw [mul_pow, mul_pow, hζ]
    ring
  have hcosh : Complex.cosh w ≠ 0 := by
    have hw_eq : w = π * Complex.I * (z * ζ) := by dsimp [w]; ring
    rw [hw_eq]
    refine cosh_pi_I_mul_ne_zero_of_not_odd_int fun m hm ↦ ?_
    have hx_eq : (2 * (z * ζ)) ^ 2 = (2 * z) ^ 2 * x := by rw [mul_pow, mul_pow, hζ]; ring
    rw [hx_eq] at hm
    set n : ℕ := if 0 ≤ m then m.toNat else (-m - 1).toNat
    have hsq_n : (((2 * m + 1 : ℤ) : ℂ) ^ 2) = (((2 * n : ℕ) : ℂ) + 1) ^ 2 := by
      dsimp only [n]
      split_ifs with hm0
      · have hcast : (m.toNat : ℤ) = m := by omega
        have : (2 * m + 1 : ℤ) = (2 * (m.toNat : ℤ) + 1) := by omega
        rw [this]; push_cast; ring
      · have h2m : (2 * m + 1 : ℤ) = -((2 * ((-m - 1).toNat : ℤ) + 1)) := by omega
        rw [h2m]; push_cast; ring
    apply hne (2 * n)
    rw [sub_eq_zero, rayArg]
    have hk0 : (((2 * n : ℕ) : ℂ) + 1) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by exact_mod_cast Nat.succ_ne_zero (2 * n))
    rw [eq_comm, div_eq_one_iff_eq hk0]
    exact hm.trans hsq_n
  rw [← hw_sq, ← h2w_sq, ← h4w_sq]
  exact charSeriesL_eq_div_charSeriesAHat hcosh

private lemma exists_delta_charSeriesL_ratio (τ : ℍ) {z : ℂ} (hz2 : 2 * z ∉ τ.periodPair.lattice) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) δ,
        lGenusAnalytic τ s ((π * Complex.I * z) ^ 2) =
          aHatAnalytic τ s ((2 * π * Complex.I * z) ^ 2) ^ 2 /
            aHatAnalytic τ s ((2 * π * Complex.I * (2 * z)) ^ 2) := by
  have hz : z ∉ τ.periodPair.lattice := fun hmem ↦
    hz2 (by simpa [two_mul] using τ.periodPair.lattice.add_mem hmem hmem)
  obtain ⟨δ₀, hδ₀, hδ₁, hne, u, hu, hdom⟩ := exists_delta_weierstrassRegDiff τ hz2
  obtain ⟨δ₁, hδ₁_pos, hmult₁⟩ := multipliable_aHatAnalytic_term τ hz
  obtain ⟨δ₂, hδ₂_pos, hmult₂⟩ := multipliable_aHatAnalytic_term τ hz2
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁_pos hδ₂_pos), fun s hs ↦ ?_⟩
  have hs₀ : s ∈ Set.Ioo (0 : ℝ) δ₀ := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hsIcc : s ∈ Set.Icc (0 : ℝ) δ₀ := ⟨hs₀.1.le, hs₀.2.le⟩
  have hm1 := hmult₁ s ⟨hs.1, hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hm2 := hmult₂ s ⟨hs.1, hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hterm : ∀ x : xRaySet τ s,
      charSeriesL ((π * Complex.I * z) ^ 2 * (x : ℂ)) =
        charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * (x : ℂ)) ^ 2 /
          charSeriesAHat ((2 * π * Complex.I * (2 * z)) ^ 2 * (x : ℂ)) := fun x ↦ by
    obtain ⟨p, hp⟩ := (posCoprimeEquivXRaySet τ hs.1.le).surjective x
    have hx_eq : (x : ℂ) = rayVal τ s p := by rw [← hp, coe_posCoprimeEquivXRaySet, rayVal]
    rw [hx_eq]
    exact charSeriesL_eq_div_of_one_sub_rayArg_ne_zero τ z p s fun k ↦ hne (k, p) s hsIcc
  have ha1 : aHatAnalytic τ s ((2 * π * Complex.I * z) ^ 2) =
      ∏' x : xRaySet τ s, charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * (x : ℂ)) :=
    (aHatAnalytic_def _ _ _).trans (tprod_congr fun x ↦ by congr 1; ring)
  have ha2 : aHatAnalytic τ s ((2 * π * Complex.I * (2 * z)) ^ 2) =
      ∏' x : xRaySet τ s, charSeriesAHat ((2 * π * Complex.I * (2 * z)) ^ 2 * (x : ℂ)) :=
    (aHatAnalytic_def _ _ _).trans (tprod_congr fun x ↦ by congr 1; ring)
  have hdenom_ne :
      (∏' x : xRaySet τ s, charSeriesAHat ((2 * π * Complex.I * (2 * z)) ^ 2 * (x : ℂ))) ≠ 0 := by
    rw [← ha2, aHatAnalytic_eq_prod_of_mem_Ioo τ hδ₁ hne u hu hdom hs₀.1 hs₀.2]
    have hne_reg : ∀ kp : ℕ × PosCoprime τ, 1 + weierstrassRegDiff τ (2 * z) kp s ≠ 0 := fun kp ↦ by
      simp only [weierstrassRegDiff, add_sub_cancel]
      exact mul_ne_zero (inv_ne_zero (hne kp s hsIcc)) (Complex.exp_ne_zero _)
    have hsum_reg : Summable fun kp : ℕ × PosCoprime τ ↦
        ‖(1 + weierstrassRegDiff τ (2 * z) kp s) - 1‖ := by
      refine hu.of_norm_bounded_eventually ?_
      filter_upwards [hdom] with kp hkp
      rw [add_sub_cancel_left, Real.norm_of_nonneg (norm_nonneg _)]
      exact hkp s hsIcc
    rw [(hasProd_exp_tsum_log hne_reg hsum_reg).tprod_eq]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hsq_prod : HasProd
      (fun x : xRaySet τ s ↦ charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * (x : ℂ)) ^ 2)
      ((∏' x : xRaySet τ s, charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * (x : ℂ))) ^ 2) := by
    rw [sq (∏' x : xRaySet τ s, charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * (x : ℂ)))]
    exact (hasProd_complex_mul hm1.hasProd hm1.hasProd).congr_fun fun x ↦
      sq (charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * (x : ℂ)))
  have hdiv_prod : HasProd
      (fun x : xRaySet τ s ↦ charSeriesL ((x : ℂ) * (π * Complex.I * z) ^ 2))
      (aHatAnalytic τ s ((2 * π * Complex.I * z) ^ 2) ^ 2 /
        aHatAnalytic τ s ((2 * π * Complex.I * (2 * z)) ^ 2)) := by
    rw [ha1, ha2]
    exact (hasProd_complex_div hsq_prod hm2.hasProd hdenom_ne).congr_fun fun x ↦ by
      rw [mul_comm (x : ℂ), hterm x]
  rw [lGenusAnalytic_def]
  exact hdiv_prod.tprod_eq

private lemma thetaMod_eq_zero_of_mem_lattice {z : ℂ} {τ : ℍ}
    (hz : z ∈ τ.periodPair.lattice) : thetaMod z τ = 0 := by
  have hsig : τ.periodPair.weierstrassSigma z = 0 :=
    (τ.periodPair.weierstrassSigma_eq_zero_iff z).mpr hz
  rw [prop_2_2_weierstrassSigma_eq] at hsig
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc1 : (2 * (π : ℂ) * Complex.I)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
  have hprod0 : thetaProd z τ = 0 :=
    (mul_eq_zero.mp hsig).resolve_left (mul_ne_zero hc1 (Complex.exp_ne_zero _))
  rw [prop_2_1_thetaMod_eq, hprod0, mul_zero]

private lemma exists_posCoprime_odd_of_half_period (τ : ℍ) {z : ℂ}
    (hz : z ∉ τ.periodPair.lattice) (hz2 : 2 * z ∈ τ.periodPair.lattice) :
    ∃ (p₀ : PosCoprime τ) (d : ℕ), Odd d ∧
      (2 * z) ^ 2 = (d : ℂ) ^ 2 * ((p₀.1.1 : ℂ) * (τ : ℂ) + p₀.1.2) ^ 2 := by
  have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ τ.periodPair.lattice.zero_mem)
  have h2z0 : 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz0
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hz2
  rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
  set d : ℕ := m.gcd n
  have hd_pos : 0 < d := by
    by_contra h0
    obtain ⟨hm0, hn0⟩ := Int.gcd_eq_zero_iff.mp (by omega : d = 0)
    rw [hm0, hn0] at hmn
    exact h2z0 (by simpa using hmn.symm)
  obtain ⟨m', hm'⟩ : (d : ℤ) ∣ m := Int.gcd_dvd_left m n
  obtain ⟨n', hn'⟩ : (d : ℤ) ∣ n := Int.gcd_dvd_right m n
  have hcop' : m'.gcd n' = 1 := by
    have hmul : (d : ℤ).natAbs * m'.gcd n' = d := by rw [← Int.gcd_mul_left, ← hm', ← hn']
    rw [Int.natAbs_natCast] at hmul
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by simpa [mul_one] using hmul)
  have hodd : Odd d := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨k, hk⟩
    apply hz
    have hz_eq : z =
        (((k : ℤ) * m' : ℤ) : ℂ) * (τ : ℂ) + (((k : ℤ) * n' : ℤ) : ℂ) := by
      have h2 : (2 : ℂ) * z =
          (2 : ℂ) * ((((k : ℤ) * m' : ℤ) : ℂ) * (τ : ℂ) + (((k : ℤ) * n' : ℤ) : ℂ)) := by
        rw [← hmn, hm', hn', hk]; push_cast; ring
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    rw [hz_eq]
    exact τ.intCast_mul_add_intCast_mem_lattice_periodPair _ _
  have hw' : (m' : ℂ) * (τ : ℂ) + n' ≠ 0 := fun h0 ↦
    h2z0 (by rw [← hmn, hm', hn']; push_cast; linear_combination (d : ℂ) * h0)
  rcases isPosHalfPlane_or_neg hw' with hpos | hneg
  · exact ⟨⟨(m', n'), hcop', hpos⟩, d, hodd, by rw [← hmn, hm', hn']; push_cast; ring⟩
  · refine ⟨⟨(-m', -n'), by simpa using hcop', by convert hneg using 1; push_cast; ring⟩, d, hodd,
      by rw [← hmn, hm', hn']; push_cast; ring⟩

private lemma one_sub_rayArg_zero_ne_zero_of_ne (τ : ℍ) {z : ℂ}
    {p₀ : PosCoprime τ} {d : ℕ} (hd : 0 < d)
    (hsq_z : (2 * z) ^ 2 = (d : ℂ) ^ 2 * ((p₀.1.1 : ℂ) * (τ : ℂ) + p₀.1.2) ^ 2)
    (k : ℕ) {p : PosCoprime τ} (hp : p ≠ p₀) :
    1 - rayArg τ (2 * z) (k, p) 0 ≠ 0 := by
  intro h0
  have heq : rayArg τ (2 * z) (k, p) 0 = 1 := (sub_eq_zero.mp h0).symm
  rw [rayArg, rayVal_zero] at heq
  set w : ℂ := (p.1.1 : ℂ) * (τ : ℂ) + p.1.2
  set w₀ : ℂ := (p₀.1.1 : ℂ) * (τ : ℂ) + p₀.1.2
  have hw0 : w ≠ 0 := p.linear_ne_zero
  have hk0 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hsq_kw : (2 * z) ^ 2 = (((k + 1 : ℕ) : ℂ) * w) ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 2 hk0), one_mul] at heq
    have h1 := congrArg (· * w ^ 2) heq
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hw0), mul_one] at h1
    push_cast
    linear_combination h1
  have hsq_eq : (((k + 1 : ℕ) : ℂ) * w) ^ 2 = ((d : ℂ) * w₀) ^ 2 := by
    rw [← hsq_kw, hsq_z]
    ring
  have hpos1 : IsPosHalfPlane (((k + 1 : ℕ) : ℂ) * w) := by
    rw [← Complex.ofReal_natCast, isPosHalfPlane_pos_mul (by positivity : (0 : ℝ) < (k + 1 : ℕ))]
    exact p.2.2
  have hpos2 : IsPosHalfPlane ((d : ℂ) * w₀) := by
    rw [← Complex.ofReal_natCast, isPosHalfPlane_pos_mul (by exact_mod_cast hd)]
    exact p₀.2.2
  have hlin : ((k + 1 : ℕ) : ℂ) * w = (d : ℂ) * w₀ :=
    eq_of_sq_eq_of_isPosHalfPlane hpos1 hpos2 hsq_eq
  have hlat :
      τ.periodPair.latticeEquivProd.symm ((k + 1 : ℤ) * p.1.1, (k + 1 : ℤ) * p.1.2) =
        τ.periodPair.latticeEquivProd.symm ((d : ℤ) * p₀.1.1, (d : ℤ) * p₀.1.2) := by
    ext
    simp only [τ.periodPair.latticeEquiv_symm_apply, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, mul_one, Int.cast_mul, Int.cast_add, Int.cast_natCast,
      Int.cast_one]
    have hlin' : ((k : ℂ) + 1) * ((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) =
        (d : ℂ) * ((p₀.1.1 : ℂ) * (τ : ℂ) + p₀.1.2) := by
      simpa [w, w₀] using hlin
    linear_combination hlin'
  have hpair := τ.periodPair.latticeEquivProd.symm.injective hlat
  have h1 : (k + 1 : ℤ) * p.1.1 = (d : ℤ) * p₀.1.1 := congrArg Prod.fst hpair
  have h2 : (k + 1 : ℤ) * p.1.2 = (d : ℤ) * p₀.1.2 := congrArg Prod.snd hpair
  have hgcd : k + 1 = d := by
    have hg := congrArg₂ Int.gcd h1 h2
    rw [Int.gcd_mul_left, Int.gcd_mul_left, p.2.1, p₀.2.1, mul_one, mul_one] at hg
    have hcast1 : ((k + 1 : ℤ)).natAbs = k + 1 := by omega
    have hcast2 : ((d : ℤ)).natAbs = d := Int.natAbs_natCast d
    omega
  have hd_eq : (k + 1 : ℤ) = (d : ℤ) := by exact_mod_cast hgcd
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  rw [hd_eq] at h1 h2
  exact hp (Subtype.ext (Prod.ext (mul_left_cancel₀ hd_ne h1) (mul_left_cancel₀ hd_ne h2)))

private lemma cos_pi_div_two_add_nat_mul_pi (k : ℕ) :
    Complex.cos ((π : ℂ) / 2 + (k : ℂ) * π) = 0 := by
  induction k with
  | zero => simp [Complex.cos_pi_div_two]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Complex.cos_add_pi, ih, neg_zero]

private lemma sin_pi_div_two_add_nat_mul_pi_ne_zero (k : ℕ) :
    Complex.sin ((π : ℂ) / 2 + (k : ℂ) * π) ≠ 0 := by
  induction k with
  | zero => simp [Complex.sin_pi_div_two]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Complex.sin_add_pi]
    exact neg_ne_zero.mpr ih

private lemma tendsto_charSeriesL_ray_zero (τ : ℍ) {z : ℂ} {p₀ : PosCoprime τ} {d : ℕ}
    (hodd : Odd d)
    (hsq_z : (2 * z) ^ 2 = (d : ℂ) ^ 2 * ((p₀.1.1 : ℂ) * (τ : ℂ) + p₀.1.2) ^ 2) :
    Tendsto (fun s : ℝ ↦ charSeriesL ((π * Complex.I * z) ^ 2 * rayVal τ s p₀))
      (𝓝[>] 0) (𝓝 0) := by
  set w₀ : ℂ := (p₀.1.1 : ℂ) * (τ : ℂ) + p₀.1.2
  have hw₀ : w₀ ≠ 0 := p₀.linear_ne_zero
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  let u : ℝ → ℂ := fun s ↦ π * Complex.I * (d : ℂ) / 2 * ((‖w₀‖ ^ (-s / 2) : ℝ) : ℂ)
  have hu_sq : ∀ s : ℝ, u s ^ 2 = (π * Complex.I * z) ^ 2 * rayVal τ s p₀ := fun s ↦ by
    have hrpow : ((‖w₀‖ ^ (-s / 2) : ℝ) : ℂ) ^ 2 = ((‖w₀‖ ^ s : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw₀_pos.le, Nat.cast_ofNat]
      have hexp : -s / 2 * 2 = -s := by ring
      rw [hexp, Real.rpow_neg hw₀_pos.le]
    have hz_sq : z ^ 2 = ((d : ℂ) / 2) ^ 2 * w₀ ^ 2 := by linear_combination hsq_z / 4
    have hray : rayVal τ s p₀ = (w₀ ^ 2 * ((‖w₀‖ ^ s : ℝ) : ℂ))⁻¹ := rfl
    rw [hray]
    dsimp only [u]
    rw [mul_pow, hrpow, mul_pow, hz_sq]
    have hrpow_ne : ((‖w₀‖ ^ s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hw₀_pos s).ne'
    field_simp [hw₀, hrpow_ne]
  have hfun : (fun s : ℝ ↦ charSeriesL ((π * Complex.I * z) ^ 2 * rayVal τ s p₀)) =
      fun s : ℝ ↦ Complex.cosh (u s) * (dslope Complex.sinh 0 (u s))⁻¹ :=
    funext fun s ↦ by rw [← hu_sq s, charSeriesL_sq]
  rw [hfun]
  have hu_cont : Continuous u :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp
        ((Real.continuous_const_rpow hw₀_pos.ne').comp (continuous_neg.div_const 2)))
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
    hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu0 : u 0 = π * Complex.I * (d : ℂ) / 2 := by simp [u]
  obtain ⟨k, rfl⟩ := hodd
  have harg : u 0 = ((π : ℂ) / 2 + (k : ℂ) * π) * Complex.I := by
    rw [hu0]
    push_cast
    ring
  have hcosh0 : Complex.cosh (u 0) = 0 := by
    rw [harg, Complex.cosh_mul_I, cos_pi_div_two_add_nat_mul_pi]
  have hu0_ne : u 0 ≠ 0 := by
    rw [hu0]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hd_ne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hpi Complex.I_ne_zero) hd_ne) (by norm_num)
  have hdslope_ne : dslope Complex.sinh 0 (u 0) ≠ 0 := by
    rw [dslope_of_ne Complex.sinh hu0_ne, slope_def_field, sub_zero, Complex.sinh_zero, sub_zero,
      harg, Complex.sinh_mul_I]
    exact div_ne_zero (mul_ne_zero (sin_pi_div_two_add_nat_mul_pi_ne_zero k) Complex.I_ne_zero)
      (harg ▸ hu0_ne)
  have hcont_dslope : ContinuousAt (dslope Complex.sinh 0) (u 0) :=
    (continuousAt_dslope_of_ne hu0_ne).mpr Complex.continuous_sinh.continuousAt
  have h1 : Tendsto (fun s : ℝ ↦ Complex.cosh (u s)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, hcosh0] using
      Complex.continuous_cosh.continuousAt.tendsto.comp hu_tend
  have h2 : Tendsto (fun s : ℝ ↦ (dslope Complex.sinh 0 (u s))⁻¹)
      (𝓝[>] 0) (𝓝 (dslope Complex.sinh 0 (u 0))⁻¹) :=
    (hcont_dslope.inv₀ hdslope_ne).tendsto.comp hu_tend
  simpa [zero_mul] using h1.mul h2

private lemma exists_tendsto_tprod_charSeriesAHat_subtype_ne (τ : ℍ) (p₀ : PosCoprime τ)
    (w : ℂ) (hne0 : ∀ k : ℕ, ∀ p : PosCoprime τ, p ≠ p₀ → 1 - rayArg τ w (k, p) 0 ≠ 0) :
    ∃ (δ : ℝ) (L : ℂ), 0 < δ ∧ L ≠ 0 ∧
      (∀ k : ℕ, ∀ p : PosCoprime τ, p ≠ p₀ →
        ∀ s ∈ Set.Icc (0 : ℝ) δ, 1 - rayArg τ w (k, p) s ≠ 0) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) δ,
        Multipliable (fun p : {p : PosCoprime τ // p ≠ p₀} ↦
          charSeriesAHat ((2 * π * Complex.I * w) ^ 2 * rayVal τ s p.1)) ∧
        (∏' p : {p : PosCoprime τ // p ≠ p₀},
          charSeriesAHat ((2 * π * Complex.I * w) ^ 2 * rayVal τ s p.1)) ≠ 0) ∧
      Tendsto
        (fun s : ℝ ↦ ∏' p : {p : PosCoprime τ // p ≠ p₀},
          charSeriesAHat ((2 * π * Complex.I * w) ^ 2 * rayVal τ s p.1))
        (𝓝[>] 0) (𝓝 L) := by
  classical
  obtain ⟨δ, hδ0, hδ1, hne, u, hu, hdom⟩ :=
    exists_delta_weierstrassRegDiff_on τ w (· ≠ p₀) hne0
  let P₀ := {p : PosCoprime τ // p ≠ p₀}
  let incl : ℕ × P₀ → ℕ × PosCoprime τ := fun kp ↦ (kp.1, kp.2.1)
  have hincl : Function.Injective incl := fun ⟨k₁, p₁⟩ ⟨k₂, p₂⟩ h ↦ by
    cases p₁; cases p₂; simp only [incl, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  have hu' : Summable (u ∘ incl) := hu.comp_injective hincl
  have hdom' : ∀ᶠ kp : ℕ × P₀ in cofinite, ∀ s ∈ Set.Icc (0 : ℝ) δ,
      ‖weierstrassRegDiff τ w (incl kp) s‖ ≤ (u ∘ incl) kp :=
    hincl.tendsto_cofinite.eventually hdom
  have hcts : ∀ kp : ℕ × P₀, ContinuousOn (weierstrassRegDiff τ w (incl kp)) (Set.Icc 0 δ) :=
    fun kp ↦ continuousOn_weierstrassRegDiff τ w (incl kp) hδ1 (hne kp.1 kp.2.1 kp.2.2)
  let R : ℝ → ℂ := fun s ↦ ∏' kp : ℕ × P₀, (1 + weierstrassRegDiff τ w (incl kp) s)
  have hprod_unif : HasProdUniformlyOn
      (fun (kp : ℕ × P₀) (s : ℝ) ↦ 1 + weierstrassRegDiff τ w (incl kp) s) R (Set.Icc 0 δ) :=
    hu'.hasProdUniformlyOn_one_add isCompact_Icc hdom' hcts
  have hR_cont : ContinuousOn R (Set.Icc 0 δ) :=
    TendstoUniformlyOn.continuousOn (hasProdUniformlyOn_iff_tendstoUniformlyOn.mp hprod_unif)
      (Eventually.of_forall fun S : Finset (ℕ × P₀) ↦
        continuousOn_finset_prod' S fun kp _ ↦ continuousOn_const.add (hcts kp)).frequently
  have hR_tend : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := by
    refine (hR_cont.continuousWithinAt (Set.left_mem_Icc.mpr hδ0.le)).tendsto.mono_left ?_
    rw [nhdsWithin_Icc_eq_nhdsGE hδ0]
    exact nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
  have hR_ne : ∀ s ∈ Set.Icc (0 : ℝ) δ, R s ≠ 0 := fun s hs ↦ by
    have hne_reg : ∀ kp : ℕ × P₀, 1 + weierstrassRegDiff τ w (incl kp) s ≠ 0 := fun kp ↦ by
      simp only [weierstrassRegDiff, add_sub_cancel]
      exact mul_ne_zero (inv_ne_zero (hne kp.1 kp.2.1 kp.2.2 s hs)) (Complex.exp_ne_zero _)
    have hsum_reg : Summable fun kp : ℕ × P₀ ↦ ‖(1 + weierstrassRegDiff τ w (incl kp) s) - 1‖ := by
      refine hu'.of_norm_bounded_eventually ?_
      filter_upwards [hdom'] with kp hkp
      rw [add_sub_cancel_left, Real.norm_of_nonneg (norm_nonneg _)]
      exact hkp s hs
    rw [show R s = ∏' kp : ℕ × P₀, (1 + weierstrassRegDiff τ w (incl kp) s) from rfl,
      (hasProd_exp_tsum_log hne_reg hsum_reg).tprod_eq]
    exact Complex.exp_ne_zero _
  let C0 : ℂ := ∑' k : ℕ, (((k : ℂ) + 1) ^ 2)⁻¹
  let E_arg : ℝ → ℂ := fun s ↦
    w ^ 2 * (∑' k : ℕ, ∑' x : xRaySet τ s, (((k : ℂ) + 1) ^ 2)⁻¹ * (x : ℂ)) -
      w ^ 2 * rayVal τ s p₀ * C0
  let E_lim : ℂ :=
    cexp (w ^ 2 * (1 / 2 * ((2 * π * Complex.I) ^ 2 * eisensteinG2Star τ)) -
      w ^ 2 * rayVal τ 0 p₀ * C0)
  have hE_tend : Tendsto (fun s : ℝ ↦ cexp (E_arg s)) (𝓝[>] 0) (𝓝 E_lim) := by
    have h1 := (tendsto_const_nhds (x := w ^ 2)).mul (lemma_2_3_xRaySet_limit τ)
    have hray0 : Tendsto (fun s : ℝ ↦ rayVal τ s p₀) (𝓝[>] 0) (𝓝 (rayVal τ 0 p₀)) := by
      refine ((continuousOn_rayVal τ p₀).continuousWithinAt
        (Set.left_mem_Icc.mpr zero_le_one)).tendsto.mono_left ?_
      rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
      exact nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
    have h2 := ((tendsto_const_nhds (x := w ^ 2)).mul hray0).mul (tendsto_const_nhds (x := C0))
    exact Complex.continuous_exp.continuousAt.tendsto.comp (h1.sub h2)
  have hfactor : ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      Multipliable (fun p : P₀ ↦
        charSeriesAHat ((2 * π * Complex.I * w) ^ 2 * rayVal τ s p.1)) ∧
      (∏' p : P₀, charSeriesAHat ((2 * π * Complex.I * w) ^ 2 * rayVal τ s p.1)) =
        R s * cexp (E_arg s) := fun s hs ↦ by
    have hsIcc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2.le⟩
    have hsum_norm_all := summable_norm_rayArg τ w hs.1
    have hsum_all : Summable fun kp : ℕ × PosCoprime τ ↦ rayArg τ w kp s := hsum_norm_all.of_norm
    have hsum_sub : Summable fun kp : ℕ × P₀ ↦ rayArg τ w (incl kp) s :=
      hsum_all.comp_injective hincl
    have hsum_inv_sub : Summable fun kp : ℕ × P₀ ↦ ‖(1 - rayArg τ w (incl kp) s)⁻¹ - 1‖ :=
      summable_norm_inv_one_sub_of_summable_norm (fun kp ↦ hne kp.1 kp.2.1 kp.2.2 s hsIcc)
        (hsum_norm_all.comp_injective hincl)
    let g : P₀ → ℕ → ℂ := fun p k ↦ (1 - rayArg τ w (k, p.1) s)⁻¹
    have hne_g : ∀ p k, g p k ≠ 0 := fun p k ↦ inv_ne_zero (hne k p.1 p.2 s hsIcc)
    have hsum_g : Summable fun pk : P₀ × ℕ ↦ ‖g pk.1 pk.2 - 1‖ :=
      (Equiv.prodComm P₀ ℕ).summable_iff.mpr hsum_inv_sub
    have hchar_eq : ∀ p : P₀,
        charSeriesAHat ((2 * π * Complex.I * w) ^ 2 * rayVal τ s p.1) = ∏' k : ℕ, g p k :=
      fun p ↦ charSeriesAHat_rayVal_eq_tprod τ w p.1 s fun k ↦ hne k p.1 p.2 s hsIcc
    refine ⟨(multipliable_outer_of_summable_norm_sub_one hne_g hsum_g).congr
      fun p ↦ (hchar_eq p).symm, ?_⟩
    have hprod_both : HasProd (fun kp : ℕ × P₀ ↦ (1 - rayArg τ w (incl kp) s)⁻¹)
        (R s * cexp (∑' kp : ℕ × P₀, rayArg τ w (incl kp) s)) := by
      refine (hasProd_complex_mul (hprod_unif.hasProd hsIcc) hsum_sub.hasSum.cexp).congr_fun
        fun kp ↦ ?_
      simp only [weierstrassRegDiff, add_sub_cancel, mul_assoc, Function.comp_apply,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hsum_eq : (∑' kp : ℕ × P₀, rayArg τ w (incl kp) s) = E_arg s := by
      have hsum_all' : Summable fun pk : PosCoprime τ × ℕ ↦ rayArg τ w (pk.2, pk.1) s :=
        (Equiv.prodComm (PosCoprime τ) ℕ).summable_iff.mpr hsum_all
      have hsum_sub' : Summable fun pk : P₀ × ℕ ↦ rayArg τ w (pk.2, pk.1.1) s :=
        (Equiv.prodComm P₀ ℕ).summable_iff.mpr hsum_sub
      have hsplit := hsum_all'.prod.tsum_eq_add_tsum_ite p₀
      have hfull : (∑' p : PosCoprime τ, ∑' k : ℕ, rayArg τ w (k, p) s) =
          w ^ 2 * ∑' k : ℕ, ∑' x : xRaySet τ s, (((k : ℂ) + 1) ^ 2)⁻¹ * (x : ℂ) := by
        have hcomm : (∑' pk : PosCoprime τ × ℕ, rayArg τ w (pk.2, pk.1) s) =
            ∑' kp : ℕ × PosCoprime τ, rayArg τ w kp s :=
          (Equiv.prodComm (PosCoprime τ) ℕ).tsum_eq (fun kp : ℕ × PosCoprime τ ↦ rayArg τ w kp s)
        rw [← hsum_all'.tsum_prod, hcomm, hsum_all.tsum_prod, ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [← (posCoprimeEquivXRaySet τ hs.1.le).tsum_eq, ← tsum_mul_left]
        refine tsum_congr fun p ↦ ?_
        simp only [rayArg, coe_posCoprimeEquivXRaySet, rayVal, div_eq_mul_inv]
        ring
      have hp0_sum : (∑' k : ℕ, rayArg τ w (k, p₀) s) = w ^ 2 * rayVal τ s p₀ * C0 := by
        dsimp only [C0]
        rw [← tsum_mul_left]
        exact tsum_congr fun k ↦ by simp only [rayArg, div_eq_mul_inv]
      have hrest : (∑' p : PosCoprime τ,
            if p = p₀ then (0 : ℂ) else ∑' k : ℕ, rayArg τ w (k, p) s) =
          ∑' kp : ℕ × P₀, rayArg τ w (incl kp) s := by
        let F : PosCoprime τ → ℂ := fun p ↦
          if p = p₀ then (0 : ℂ) else ∑' k : ℕ, rayArg τ w (k, p) s
        have hsupp : Function.support F ⊆ {p : PosCoprime τ | p ≠ p₀} := fun p hp heq ↦
          hp (by simp [F, heq])
        have hF_sum : HasSum F (∑' p : P₀, ∑' k : ℕ, rayArg τ w (k, p.1) s) :=
          (hasSum_subtype_iff_of_support_subset hsupp).mp
            (hsum_sub'.prod.hasSum.congr_fun fun p ↦ by simp [F, p.2])
        rw [hF_sum.tsum_eq, ← hsum_sub'.tsum_prod]
        exact (Equiv.prodComm P₀ ℕ).tsum_eq (fun kp : ℕ × P₀ ↦ rayArg τ w (incl kp) s)
      rw [hfull, hp0_sum, hrest] at hsplit
      dsimp only [E_arg]
      linear_combination -hsplit
    calc (∏' p : P₀, charSeriesAHat ((2 * π * Complex.I * w) ^ 2 * rayVal τ s p.1))
        = ∏' p : P₀, ∏' k : ℕ, g p k := tprod_congr hchar_eq
      _ = ∏' pk : P₀ × ℕ, g pk.1 pk.2 := tprod_prod_of_summable_norm_sub_one hne_g hsum_g
      _ = ∏' kp : ℕ × P₀, (1 - rayArg τ w (incl kp) s)⁻¹ :=
          tprod_of_equiv (Equiv.prodComm P₀ ℕ) fun _ ↦ rfl
      _ = R s * cexp (∑' kp : ℕ × P₀, rayArg τ w (incl kp) s) := hprod_both.tprod_eq
      _ = R s * cexp (E_arg s) := by rw [hsum_eq]
  refine ⟨δ, R 0 * E_lim, hδ0, mul_ne_zero (hR_ne 0 (Set.left_mem_Icc.mpr hδ0.le))
    (Complex.exp_ne_zero _), hne, fun s hs ↦ ⟨(hfactor s hs).1, by
      rw [(hfactor s hs).2]
      exact mul_ne_zero (hR_ne s ⟨hs.1.le, hs.2.le⟩) (Complex.exp_ne_zero _)⟩, ?_⟩
  refine (hR_tend.mul hE_tend).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ0] with s hs
  exact (hfactor s hs).2.symm

/-- **Theorem 1.2**: for every $\tau \in \mathbb{H}$ and $z \in \mathbb{C} \setminus \Lambda_\tau$,
$\lim_{s \to 0^+} L(X_\tau(s); (\pi i z)^2) = \pi i z \cdot
\frac{\widetilde{\Theta}(2z; \tau)}{\widetilde{\Theta}(z; \tau)^2}$. -/
theorem thm_1_2_lGenus_limit (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    Tendsto (fun s : ℝ ↦ lGenusAnalytic τ s ((π * Complex.I * z) ^ 2))
      (𝓝[>] 0) (𝓝 (π * Complex.I * z * (thetaMod (2 * z) τ / thetaMod z τ ^ 2))) := by
  by_cases hz2 : 2 * z ∉ τ.periodPair.lattice
  · obtain ⟨δ, hδ0, hratio⟩ := exists_delta_charSeriesL_ratio τ hz2
    have h1 := thm_1_1_aHat_limit τ hz
    have h2 := thm_1_1_aHat_limit τ hz2
    have hden_ne : 2 * π * Complex.I * (2 * z) * (thetaMod (2 * z) τ)⁻¹ ≠ 0 := by
      have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ τ.periodPair.lattice.zero_mem)
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h2_ne hpi) Complex.I_ne_zero)
          (mul_ne_zero h2_ne hz0))
        (inv_ne_zero (thetaMod_ne_zero hz2))
    have hquot := (h1.pow 2).div h2 hden_ne
    have htarget :
        (2 * π * Complex.I * z * (thetaMod z τ)⁻¹) ^ 2 /
            (2 * π * Complex.I * (2 * z) * (thetaMod (2 * z) τ)⁻¹) =
          π * Complex.I * z * (thetaMod (2 * z) τ / thetaMod z τ ^ 2) := by
      have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ τ.periodPair.lattice.zero_mem)
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hth1 : thetaMod z τ ≠ 0 := thetaMod_ne_zero hz
      have hth2 : thetaMod (2 * z) τ ≠ 0 := thetaMod_ne_zero hz2
      field_simp [hz0, hpi, Complex.I_ne_zero, hth1, hth2]
    rw [← htarget]
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ0] with s hs
    exact (hratio s hs).symm
  · push Not at hz2
    rw [thetaMod_eq_zero_of_mem_lattice hz2, zero_div, mul_zero]
    obtain ⟨p₀, d, hodd, hsq_z⟩ := exists_posCoprime_odd_of_half_period τ hz hz2
    have hd_pos : 0 < d := by rcases hodd with ⟨k, rfl⟩; omega
    obtain ⟨δ₁, L₁, hδ₁, _, _, hmult₁, hlim₁⟩ :=
      exists_tendsto_tprod_charSeriesAHat_subtype_ne τ p₀ z fun k p _ ↦
        one_sub_rayArg_zero_ne_zero τ hz (k, p)
    obtain ⟨δ₂, L₂, hδ₂, hL₂_ne, hne₂, hmult₂, hlim₂⟩ :=
      exists_tendsto_tprod_charSeriesAHat_subtype_ne τ p₀ (2 * z) fun k p hp ↦
        one_sub_rayArg_zero_ne_zero_of_ne τ hd_pos hsq_z k hp
    have hlim_prod : Tendsto
        (fun s : ℝ ↦
          charSeriesL ((π * Complex.I * z) ^ 2 * rayVal τ s p₀) *
            ((∏' p : {p : PosCoprime τ // p ≠ p₀},
                charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * rayVal τ s p.1)) ^ 2 /
              ∏' p : {p : PosCoprime τ // p ≠ p₀},
                charSeriesAHat ((2 * π * Complex.I * (2 * z)) ^ 2 * rayVal τ s p.1)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_mul] using
        (tendsto_charSeriesL_ray_zero τ hodd hsq_z).mul ((hlim₁.pow 2).div hlim₂ hL₂_ne)
    refine hlim_prod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)] with s hs
    classical
    obtain ⟨hm1, _⟩ := hmult₁ s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hm2, hden_ne⟩ := hmult₂ s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have hsIcc₂ : s ∈ Set.Icc (0 : ℝ) δ₂ := ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
    let P₀ := {p : PosCoprime τ // p ≠ p₀}
    let A₁ : ℂ := ∏' p : P₀, charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * rayVal τ s p.1)
    let A₂ : ℂ := ∏' p : P₀, charSeriesAHat ((2 * π * Complex.I * (2 * z)) ^ 2 * rayVal τ s p.1)
    have hsq_prod : HasProd
        (fun p : P₀ ↦ charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * rayVal τ s p.1) ^ 2)
        (A₁ ^ 2) := by
      rw [sq A₁]
      exact (hasProd_complex_mul hm1.hasProd hm1.hasProd).congr_fun fun p ↦
        sq (charSeriesAHat ((2 * π * Complex.I * z) ^ 2 * rayVal τ s p.1))
    have hdiv_prod : HasProd
        (fun p : P₀ ↦ charSeriesL ((π * Complex.I * z) ^ 2 * rayVal τ s p.1))
        (A₁ ^ 2 / A₂) :=
      (hasProd_complex_div hsq_prod hm2.hasProd hden_ne).congr_fun fun p ↦
        charSeriesL_eq_div_of_one_sub_rayArg_ne_zero τ z p.1 s fun k ↦
          hne₂ k p.1 p.2 s hsIcc₂
    let f : PosCoprime τ → ℂ := fun p ↦ charSeriesL ((π * Complex.I * z) ^ 2 * rayVal τ s p)
    let g : PosCoprime τ → ℂ := Function.update f p₀ 1
    have hsupp : Function.mulSupport g ⊆ {p : PosCoprime τ | p ≠ p₀} := fun p hp heq ↦
      hp (by simp [g, heq])
    have hg_prod : HasProd g (A₁ ^ 2 / A₂) :=
      (hasProd_subtype_iff_of_mulSupport_subset hsupp).mp
        (hdiv_prod.congr_fun fun p ↦ Function.update_of_ne p.2 1 f)
    have hsplit : (∏' p : PosCoprime τ, f p) = f p₀ * (A₁ ^ 2 / A₂) := by
      rw [hg_prod.multipliable.tprod_eq_mul_tprod_ite' p₀]
      congr 1
      have hite : (fun p : PosCoprime τ ↦ if p = p₀ then (1 : ℂ) else f p) = g :=
        funext fun p ↦ by by_cases hp : p = p₀ <;> simp [g, hp]
      rw [hite]
      exact hg_prod.tprod_eq
    have hlhs : lGenusAnalytic τ s ((π * Complex.I * z) ^ 2) = ∏' p : PosCoprime τ, f p := by
      rw [lGenusAnalytic_def]
      refine tprod_of_equiv (posCoprimeEquivXRaySet τ hs.1.le).symm fun x ↦ ?_
      have hx : (x : ℂ) = rayVal τ s ((posCoprimeEquivXRaySet τ hs.1.le).symm x) := by
        rw [rayVal, ← coe_posCoprimeEquivXRaySet τ hs.1.le, Equiv.apply_symm_apply]
      rw [hx, mul_comm]
    exact (hlhs.trans hsplit).symm

/-- **Witten characteristic series identity**: inside the open convergence disk
$\lVert z \rVert < r$ avoiding nonzero points of $\Lambda_\tau$, the characteristic series $Q_W(z)$
of the Witten genus satisfies $Q_W(z) = \frac{z}{\sigma(z; \tau)}$ for $z \neq 0$. -/
theorem wittenCharSeries_eq_div_weierstrassSigma (τ : ℍ) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : τ.periodPair.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖)
    {z : ℂ} (hz0 : z ≠ 0) (hzr : ‖z‖ < r) :
    wittenCharSeries τ z = z / τ.periodPair.weierstrassSigma z := by
  rw [wittenCharSeries_def, div_weierstrassSigma_eq_exp_tsum τ.periodPair hr0 hr hzr hz0]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hk2 : 2 ≤ k + 2 := by omega
  have hG := eisensteinG_eq_periodPair_G hk2 τ
  have h2k : ((2 * (k + 2) : ℕ) : ℂ) = 2 * (k : ℂ) + 4 := by push_cast; ring
  have hfac : ((2 * (k + 2)).factorial : ℂ) =
      (2 * (k : ℂ) + 4) * ((2 * (k + 2) - 1).factorial : ℂ) := by
    have hnat := Nat.mul_factorial_pred (by omega : 2 * (k + 2) ≠ 0)
    have hcast : ((2 * (k + 2)).factorial : ℂ) =
        ((2 * (k + 2) : ℕ) : ℂ) * ((2 * (k + 2) - 1).factorial : ℂ) := by
      exact_mod_cast hnat.symm
    rwa [h2k] at hcast
  rw [show 2 * k + 4 = 2 * (k + 2) by omega, ← hG, hfac, mul_pow]
  have hk4 : (2 * (k : ℂ) + 4) ≠ 0 := by
    exact_mod_cast (by omega : 2 * k + 4 ≠ 0)
  have hfac0 : ((2 * (k + 2) - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hk4, hfac0]

/-- **Corollary 1.3**: for every $\tau \in \mathbb{H}$, lower lattice bound $r > 0$, and
$\lVert z \rVert < r$,
$\lim_{s \to 0^+} \widehat{A}(X_\tau(s); (2\pi i z)^2) =
\exp\bigl((2\pi i z)^2 \cdot \frac{G_2^\star(\tau)}{2}\bigr) \cdot Q_W(z)$. -/
theorem cor_1_3_witten_corollary (τ : ℍ) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : τ.periodPair.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖)
    {z : ℂ} (hzr : ‖z‖ < r) :
    Tendsto (fun s : ℝ ↦ aHatAnalytic τ s ((2 * π * Complex.I * z) ^ 2))
      (𝓝[>] 0)
      (𝓝 (cexp ((2 * π * Complex.I * z) ^ 2 * (eisensteinG2Star τ / 2)) *
        wittenCharSeries τ z)) := by
  by_cases hz0 : z = 0
  · subst hz0
    have hlhs : (fun s : ℝ ↦ aHatAnalytic τ s ((2 * π * Complex.I * 0) ^ 2)) = fun _ ↦ 1 := by
      ext s
      simp [aHatAnalytic_def]
    have hrhs : cexp ((2 * π * Complex.I * 0) ^ 2 * (eisensteinG2Star τ / 2)) *
        wittenCharSeries τ 0 = 1 := by
      simp [wittenCharSeries_def, zero_pow (by omega : 2 * (_ + 2) ≠ 0)]
    rw [hlhs, hrhs]
    exact tendsto_const_nhds
  have hz_not_mem : z ∉ τ.periodPair.lattice := fun hmem ↦
    not_lt_of_ge (hr ⟨z, hmem⟩ hz0) hzr
  have hlim := thm_1_1_aHat_limit τ hz_not_mem
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
  have hth_ne : thetaProd z τ ≠ 0 := thetaProd_ne_zero hz_not_mem
  have hexp_ne : cexp (eisensteinG 1 τ / 2 * (2 * π * Complex.I * z) ^ 2) ≠ 0 :=
    Complex.exp_ne_zero _
  have heq : 2 * π * Complex.I * z * (thetaMod z τ)⁻¹ =
      cexp ((2 * π * Complex.I * z) ^ 2 * (eisensteinG2Star τ / 2)) * wittenCharSeries τ z := by
    rw [wittenCharSeries_eq_div_weierstrassSigma τ hr0 hr hz0 hzr,
      prop_2_1_thetaMod_eq, prop_2_2_weierstrassSigma_eq, eisensteinG2Star_def]
    have hexp_split :
        cexp ((2 * (π : ℂ) * Complex.I * z) ^ 2 *
            (1 / (4 * (π : ℂ) * (τ.im : ℂ)) + eisensteinG 1 τ) / 2) =
          (cexp ((π : ℂ) / 2 * (z ^ 2 / (τ.im : ℂ))))⁻¹ *
            cexp (eisensteinG 1 τ / 2 * (2 * (π : ℂ) * Complex.I * z) ^ 2) := by
      rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      have h2piIz : (2 * (π : ℂ) * Complex.I * z) ^ 2 = -4 * (π : ℂ) ^ 2 * z ^ 2 := by
        calc (2 * (π : ℂ) * Complex.I * z) ^ 2
            = 4 * (π : ℂ) ^ 2 * Complex.I ^ 2 * z ^ 2 := by ring
          _ = -4 * (π : ℂ) ^ 2 * z ^ 2 := by rw [Complex.I_sq]; ring
      rw [h2piIz]
      field_simp [hpi, him]
      ring
    have hmul_half : (2 * (π : ℂ) * Complex.I * z) ^ 2 *
        ((1 / (4 * (π : ℂ) * (τ.im : ℂ)) + eisensteinG 1 τ) / 2) =
        (2 * (π : ℂ) * Complex.I * z) ^ 2 *
          (1 / (4 * (π : ℂ) * (τ.im : ℂ)) + eisensteinG 1 τ) / 2 := by ring
    rw [hmul_half, hexp_split, div_eq_mul_inv]
    have h2piI_ne : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have hexp2_ne : cexp ((π : ℂ) / 2 * (z ^ 2 / (τ.im : ℂ))) ≠ 0 :=
      Complex.exp_ne_zero _
    field_simp [hexp_ne, h2piI_ne, hth_ne, hexp2_ne]
  rwa [heq] at hlim

end Theorem1LAndCorollary

end Papers.arxiv_2502_02432

end
