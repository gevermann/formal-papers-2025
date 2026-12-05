module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2511_04905.GegenbauerSeries

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stochastic Sequences with GM Fractional Increments (Theorem 2.4)

Section 2.4 of `arXiv:2511.04905` (L486–500): Theorem 2.4 (`thm_frac`) on the fractional transfer
function $|\chi_{\overline{1}}^{(D)}(e^{-i\lambda})|^{-2}$, radial Abel boundary limit,
integrability and long-memory singularity, $L^2([-\pi, \pi])$ Fourier convergence and $\ell^2$
summability of $G^+_{k^*}, G^-_{k^*}$, Hilbert stationarity and spectral density representation
$f(\lambda)$ of the causal filter, invertibility on $-1/2 < D_\nu \le 0$, and a concrete
non-vacuity witness ($r = 1$, $s = (1, 2)$, $D = (1/8, 1/8)$). Source discrepancies: none.
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace Nat ProbabilityTheory Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Fractional Transfer Function, Boundary Factorization, and Radial Abel Limit -/
section TransferAndRadialLimit
variable {r : ℕ}
/-- Fractional transfer weight $|\chi_{\overline{1}}^{(D)}(e^{-i\lambda})|^{-2}$. -/
noncomputable def fracTransferSqInv (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (lam : ℝ) : ℝ :=
  ∏ ν ∈ seasonalFreqUnion s,
    ‖1 - 2 * (Real.cos ν : ℂ) * Complex.exp (-Complex.I * (lam : ℂ)) +
      Complex.exp (-2 * Complex.I * (lam : ℂ))‖ ^ (-2 * adjustedFracOrder s D ν)
lemma fracTransferSqInv_def (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (lam : ℝ) :
    fracTransferSqInv s D lam = ∏ ν ∈ seasonalFreqUnion s,
      ‖1 - 2 * (Real.cos ν : ℂ) * Complex.exp (-Complex.I * (lam : ℂ)) +
        Complex.exp (-2 * Complex.I * (lam : ℂ))‖ ^ (-2 * adjustedFracOrder s D ν) := by rfl
/-- Boundary transfer
$\prod_{\nu \in \mathcal{M}} (1 - 2\cos\nu\,e^{-i\lambda} + e^{-2i\lambda})^{-\widetilde{D}_\nu}$.
-/
noncomputable def fracBoundaryTransfer (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (lam : ℝ) : ℂ :=
  ∏ ν ∈ seasonalFreqUnion s,
    (1 - 2 * (Real.cos ν : ℂ) * Complex.exp (-Complex.I * (lam : ℂ)) +
      Complex.exp (-2 * Complex.I * (lam : ℂ))) ^ (-(adjustedFracOrder s D ν) : ℂ)
lemma fracBoundaryTransfer_def (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (lam : ℝ) :
    fracBoundaryTransfer s D lam = ∏ ν ∈ seasonalFreqUnion s,
      (1 - 2 * (Real.cos ν : ℂ) * Complex.exp (-Complex.I * (lam : ℂ)) +
        Complex.exp (-2 * Complex.I * (lam : ℂ))) ^ (-(adjustedFracOrder s D ν) : ℂ) := by rfl
lemma fracTransferSqInv_nonneg (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (lam : ℝ) :
    0 ≤ fracTransferSqInv s D lam := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
lemma fracTransferSqInv_eq_prod_cos (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (lam : ℝ) :
    fracTransferSqInv s D lam = ∏ ν ∈ seasonalFreqUnion s,
      (2 * |Real.cos lam - Real.cos ν|) ^ (-2 * adjustedFracOrder s D ν) :=
  Finset.prod_congr rfl fun _ _ ↦ by rw [norm_quad_exp_eq]
lemma norm_sq_fracBoundaryTransfer (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (lam : ℝ) :
    ‖fracBoundaryTransfer s D lam‖ ^ 2 = fracTransferSqInv s D lam := by
  rw [fracBoundaryTransfer_def, fracTransferSqInv_def, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  rw [← Complex.ofReal_neg, Complex.norm_cpow_real, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
lemma fracBoundaryTransfer_mul_neg (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    {lam : ℝ} (hlam : ∀ ν ∈ seasonalFreqUnion s, Real.cos lam ≠ Real.cos ν) :
    fracBoundaryTransfer s D lam * fracBoundaryTransfer s (-D) lam = 1 := by
  rw [fracBoundaryTransfer_def, fracBoundaryTransfer_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ν hν ↦ ?_
  have hne : 1 - 2 * (Real.cos ν : ℂ) * Complex.exp (-Complex.I * (lam : ℂ)) +
      Complex.exp (-2 * Complex.I * (lam : ℂ)) ≠ 0 := fun h0 ↦ by
    have := norm_quad_exp_eq ν lam; rw [h0, norm_zero] at this
    exact hlam ν hν (sub_eq_zero.mp (abs_eq_zero.mp (by linarith)))
  rw [adjustedFracOrder_neg, Complex.ofReal_neg, neg_neg, ← Complex.cpow_add _ _ hne,
    neg_add_cancel, Complex.cpow_zero]

private lemma exp_neg_two_I_eq (lam : ℝ) :
    Complex.exp (-2 * Complex.I * (lam : ℂ)) = Complex.exp (-Complex.I * (lam : ℂ)) ^ 2 := by
  rw [sq, ← Complex.exp_add]; congr 1; ring
/-- Exact boundary factorization of `fracTransferSqInv` as
$\prod_{j=0}^r \|1 - e^{-i\lambda s_j}\|^{-2 D_j}$ away from $\mathcal{M}$. -/
theorem fracTransferSqInv_eq_prod_gm {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) {lam : ℝ}
    (hlam : ∀ ν ∈ seasonalFreqUnion s, Real.cos lam ≠ Real.cos ν) :
    fracTransferSqInv s D lam = ∏ j : Fin (r + 1),
      ‖1 - Complex.exp (-Complex.I * (lam : ℂ) * ((s j : ℕ) : ℂ))‖ ^ (-2 * D j) := by
  let e : ℂ := Complex.exp (-Complex.I * (lam : ℂ))
  have hne_ν : ∀ ν ∈ seasonalFreqUnion s,
      ‖1 - 2 * (Real.cos ν : ℂ) * e + e ^ 2‖ ≠ 0 := fun ν hν ↦ by
    rw [← exp_neg_two_I_eq, norm_quad_exp_eq]; have := sub_ne_zero.mpr (hlam ν hν); positivity
  have hne_j : ∀ j : Fin (r + 1),
      ‖1 - Complex.exp (-Complex.I * (lam : ℂ) * ((s j : ℕ) : ℂ))‖ ≠ 0 := fun j ↦ by
    rw [show Complex.exp (-Complex.I * (lam : ℂ) * ((s j : ℕ) : ℂ)) = e ^ (s j) by
      dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; ring,
      one_sub_pow_eq_prod_cos (hs j) e, norm_mul, norm_mul, norm_prod]
    have h0 : ‖1 - e‖ ≠ 0 := fun h ↦ hne_ν 0 (zero_mem_seasonalFreqUnion s) (by
      rw [show 1 - 2 * (Real.cos 0 : ℂ) * e + e ^ 2 = (1 - e) * (1 - e) by simp; ring,
        norm_mul, h, mul_zero])
    refine mul_ne_zero (mul_ne_zero h0 ?_) (Finset.prod_ne_zero_iff.mpr fun k hk ↦ hne_ν _
      ((mem_seasonalFreqUnion_iff s _).mpr ⟨j, (mem_seasonalFreqSet_iff _ _).mpr
        ⟨k, by rw [Finset.mem_Ioo] at hk; omega, rfl⟩⟩))
    split_ifs with hev
    · exact fun h ↦ hne_ν Real.pi ((mem_seasonalFreqUnion_iff s _).mpr
        ⟨j, (pi_mem_seasonalFreqSet_iff (hs j)).mpr hev⟩) (by
          rw [show 1 - 2 * (Real.cos Real.pi : ℂ) * e + e ^ 2 = (1 + e) * (1 + e) by
            simp [Real.cos_pi]; ring, norm_mul, h, mul_zero])
    · simp
  have heq : ∀ᶠ ρ : ℝ in 𝓝[<] 1,
      (∏ ν ∈ seasonalFreqUnion s, ‖1 - 2 * (Real.cos ν : ℂ) * ((ρ : ℂ) * e) +
          ((ρ : ℂ) * e) ^ 2‖ ^ (-2 * adjustedFracOrder s D ν)) =
        ∏ j : Fin (r + 1), ‖1 - ((ρ : ℂ) * e) ^ (s j)‖ ^ (-2 * D j) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
    have hz : ‖(ρ : ℂ) * e‖ < 1 := by
      simpa [e, mul_neg] using norm_radial_lt_one hρ.1.le hρ.2 (-lam)
    have h := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) (fracOperator_factorization_disk hs (-D) hz).1
    simp only [norm_prod, ← Finset.prod_pow, adjustedFracOrder_neg, Pi.neg_apply,
      Complex.norm_cpow_real, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)] at h
    exact (Finset.prod_congr rfl fun _ _ ↦ by congr 1; push_cast; ring).trans
      (h.symm.trans (Finset.prod_congr rfl fun _ _ ↦ by congr 1; push_cast; ring))
  have hL : Tendsto (fun ρ : ℝ ↦ ∏ ν ∈ seasonalFreqUnion s,
      ‖1 - 2 * (Real.cos ν : ℂ) * ((ρ : ℂ) * e) + ((ρ : ℂ) * e) ^ 2‖ ^
        (-2 * adjustedFracOrder s D ν)) (𝓝[<] 1) (𝓝 (fracTransferSqInv s D lam)) := by
    rw [fracTransferSqInv_def]; simp_rw [exp_neg_two_I_eq]
    refine tendsto_finsetProd _ fun ν hν ↦ ?_
    have hc : Tendsto (fun ρ : ℝ ↦ ‖1 - 2 * (Real.cos ν : ℂ) * ((ρ : ℂ) * e) + ((ρ : ℂ) * e) ^ 2‖)
        (𝓝[<] 1) (𝓝 ‖1 - 2 * (Real.cos ν : ℂ) * e + e ^ 2‖) := by
      simpa using (Continuous.tendsto (by fun_prop : Continuous fun ρ : ℝ ↦
        ‖1 - 2 * (Real.cos ν : ℂ) * ((ρ : ℂ) * e) + ((ρ : ℂ) * e) ^ 2‖) 1).mono_left
        nhdsWithin_le_nhds
    exact hc.rpow_const (p := -2 * adjustedFracOrder s D ν) (Or.inl (hne_ν ν hν))
  have hR : Tendsto (fun ρ : ℝ ↦ ∏ j : Fin (r + 1), ‖1 - ((ρ : ℂ) * e) ^ (s j)‖ ^ (-2 * D j))
      (𝓝[<] 1) (𝓝 (∏ j : Fin (r + 1),
        ‖1 - Complex.exp (-Complex.I * (lam : ℂ) * ((s j : ℕ) : ℂ))‖ ^ (-2 * D j))) :=
    tendsto_finsetProd _ fun j _ ↦ by
      have hp : Complex.exp (-Complex.I * (lam : ℂ) * ((s j : ℕ) : ℂ)) = e ^ (s j) := by
        dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; ring
      have hc : Tendsto (fun ρ : ℝ ↦ ‖1 - ((ρ : ℂ) * e) ^ (s j)‖) (𝓝[<] 1)
          (𝓝 ‖1 - Complex.exp (-Complex.I * (lam : ℂ) * ((s j : ℕ) : ℂ))‖) := by
        rw [hp]; simpa using (Continuous.tendsto (by fun_prop : Continuous fun ρ : ℝ ↦
          ‖1 - ((ρ : ℂ) * e) ^ (s j)‖) 1).mono_left nhdsWithin_le_nhds
      exact hc.rpow_const (p := -2 * D j) (Or.inl (hne_j j))
  exact tendsto_nhds_unique hL (hR.congr' (heq.mono fun _ h ↦ h.symm))

/-- Pointwise Abel radial limit of $\sum G^+_{k^*}(m) (\rho e^{-i\lambda})^m$ as $\rho \to 1^-$. -/
theorem tendsto_fracGPlus_radial (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    {lam : ℝ} (hlam : ∀ ν ∈ seasonalFreqUnion s, Real.cos lam ≠ Real.cos ν) :
    Tendsto (fun ρ : ℝ ↦ ∑' m : ℕ, (fracGPlus s D m : ℂ) *
        ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ m)
      (𝓝[<] 1) (𝓝 (fracBoundaryTransfer s D lam)) := by
  have hre_sub : ∀ {w : ℂ}, ‖w‖ < 1 → 0 < (1 - w).re := fun {w} hw ↦ by
    simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w]
  have hev : ∀ᶠ ρ : ℝ in 𝓝[<] 1,
      (∑' m : ℕ, (fracGPlus s D m : ℂ) * ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ m) =
        ∏ ν ∈ seasonalFreqUnion s,
          (1 - (ρ : ℂ) * Complex.exp (Complex.I * ((ν - lam : ℝ) : ℂ))) ^
              (-(adjustedFracOrder s D ν) : ℂ) *
          (1 - (ρ : ℂ) * Complex.exp (Complex.I * ((-ν - lam : ℝ) : ℂ))) ^
              (-(adjustedFracOrder s D ν) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
    have hz : ‖(ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))‖ < 1 := by
      simpa [mul_neg] using norm_radial_lt_one hρ.1.le hρ.2 (-lam)
    rw [(hasSum_fracGPlus_disk s D hz).tsum_eq]
    exact Finset.prod_congr rfl fun ν _ ↦ by
      rw [quad_radial_eq, mul_cpow_of_re_pos (hre_sub (norm_radial_lt_one hρ.1.le hρ.2 _))
        (hre_sub (norm_radial_lt_one hρ.1.le hρ.2 _))]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) (tendsto_finsetProd _ fun ν hν ↦ ?_)
  have hre : ∀ σ : ℝ, Real.cos σ = Real.cos ν →
      0 < (1 - Complex.exp (Complex.I * ((σ - lam : ℝ) : ℂ))).re := fun σ hσ ↦ by
    rw [Complex.sub_re, Complex.one_re, show Complex.I * ((σ - lam : ℝ) : ℂ) =
      ((σ - lam : ℝ) : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I_re]
    refine sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) fun h1 ↦ hlam ν hν ?_)
    have hsin : Real.sin (σ - lam) = 0 := by nlinarith [Real.sin_sq_add_cos_sq (σ - lam)]
    rw [← hσ, show lam = σ - (σ - lam) by ring, Real.cos_sub, h1, hsin]; ring
  have hlim := quad_radial_eq ν 1 lam
  simp only [Complex.ofReal_one, one_mul, ← exp_neg_two_I_eq] at hlim
  rw [hlim, mul_cpow_of_re_pos (hre ν rfl) (hre (-ν) (Real.cos_neg ν))]
  have h1 : ∀ σ : ℝ, Real.cos σ = Real.cos ν →
      Tendsto (fun ρ : ℝ ↦ (1 - (ρ : ℂ) * Complex.exp (Complex.I * ((σ - lam : ℝ) : ℂ))) ^
        (-(adjustedFracOrder s D ν) : ℂ)) (𝓝[<] 1)
      (𝓝 ((1 - Complex.exp (Complex.I * ((σ - lam : ℝ) : ℂ))) ^
        (-(adjustedFracOrder s D ν) : ℂ))) :=
    fun σ hσ ↦ ((continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr
      (Or.inl (hre σ hσ)))).tendsto.comp (by simpa using (Continuous.tendsto (by fun_prop :
        Continuous fun ρ : ℝ ↦ 1 - (ρ : ℂ) * Complex.exp (Complex.I * ((σ - lam : ℝ) : ℂ)))
        1))).mono_left nhdsWithin_le_nhds
  exact (h1 ν rfl).mul (h1 (-ν) (Real.cos_neg ν))

/-- Radial modulus-squared limit:
$\|\sum_m G^+_{k^*}(m) (\rho e^{-i\lambda})^m\|^2 \to
|\chi_{\overline{1}}^{(D)}(e^{-i\lambda})|^{-2}$. -/
theorem tendsto_norm_sq_fracGPlus_radial (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    {lam : ℝ} (hlam : ∀ ν ∈ seasonalFreqUnion s, Real.cos lam ≠ Real.cos ν) :
    Tendsto (fun ρ : ℝ ↦ ‖∑' m : ℕ, (fracGPlus s D m : ℂ) *
        ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ m‖ ^ 2)
      (𝓝[<] 1) (𝓝 (fracTransferSqInv s D lam)) := by
  rw [← norm_sq_fracBoundaryTransfer]; exact (tendsto_fracGPlus_radial s D hlam).norm.pow 2

end TransferAndRadialLimit

/-! ### Section 2: Integrability and Long-Memory Singularity -/
section IntegrabilityAndLongMemory
variable {r : ℕ}

private lemma integrableOn_cos_prod_rpow (M : Finset ℝ) (hM : ∀ ν ∈ M, ν ∈ Set.Icc (0 : ℝ) Real.pi)
    (e : ℝ → ℝ) (he : ∀ ν ∈ M, (ν = 0 ∨ ν = Real.pi → e ν < 1 / 4) ∧ e ν < 1 / 2) :
    IntegrableOn (fun lam : ℝ ↦ ∏ ν ∈ M, (2 * |Real.cos lam - Real.cos ν|) ^ (-2 * e ν))
      (Set.Icc (-Real.pi) Real.pi) volume := by
  let p : ℝ → ℝ := fun ν ↦ if e ν ≤ 0 then 0 else if ν = 0 ∨ ν = Real.pi then -4 * e ν else -2 * e ν
  let C : ℝ → ℝ := fun ν ↦ if e ν ≤ 0 then 4 ^ (-2 * e ν) else if ν = 0 ∨ ν = Real.pi then
    (4 / Real.pi ^ 2) ^ (-2 * e ν) else ((4 / Real.pi ^ 2) * min ν (Real.pi - ν)) ^ (-2 * e ν)
  have hsin_min : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, (2 / Real.pi) * min x (Real.pi - x) ≤ Real.sin x :=
    fun x hx ↦ by
      by_cases h : x ≤ Real.pi / 2
      · rw [min_eq_left (by linarith)]; exact Real.mul_le_sin hx.1 h
      · rw [min_eq_right (by linarith), ← Real.sin_pi_sub]
        exact Real.mul_le_sin (by linarith [hx.2]) (by linarith)
  have hsingle : ∀ ν ∈ M, ∀ lam ∈ Set.Icc (0 : ℝ) Real.pi, lam ≠ ν →
      (2 * |Real.cos lam - Real.cos ν|) ^ (-2 * e ν) ≤ C ν * |lam - ν| ^ (p ν) :=
    fun ν hν lam hlam hne ↦ by
    by_cases he0 : e ν ≤ 0
    · simp only [p, C, he0, ↓reduceIte, Real.rpow_zero, mul_one]
      exact Real.rpow_le_rpow (by positivity) (by
        have htri := abs_sub_le (Real.cos lam) 0 (Real.cos ν)
        rw [sub_zero, zero_sub, abs_neg] at htri
        linarith [Real.abs_cos_le_one lam, Real.abs_cos_le_one ν]) (by linarith)
    · push Not at he0; have hνI := hM ν hν
      have hlow_sin : (4 / Real.pi ^ 2) * |lam - ν| * min (lam + ν) (2 * Real.pi - (lam + ν)) ≤
          2 * |Real.cos lam - Real.cos ν| := by
        rw [Real.cos_sub_cos, show -2 * Real.sin ((lam + ν) / 2) * Real.sin ((lam - ν) / 2) =
          -(2 * Real.sin ((lam + ν) / 2) * Real.sin ((lam - ν) / 2)) by ring, abs_neg, abs_mul,
          abs_mul, abs_two]
        have hs1 := abs_sin_ge_of_abs_le (x := (lam - ν) / 2) (by
          rw [abs_div, abs_two, div_le_div_iff_of_pos_right two_pos, abs_le]
          exact ⟨by linarith [hlam.1, hνI.2], by linarith [hlam.2, hνI.1]⟩)
        rw [abs_div, abs_two] at hs1
        have hs2 : (2 / Real.pi) * (min (lam + ν) (2 * Real.pi - (lam + ν)) / 2) ≤
            |Real.sin ((lam + ν) / 2)| := by
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hlam.1, hνI.1])
            (by linarith [hlam.2, hνI.2])), ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2),
            show (2 * Real.pi - (lam + ν)) / 2 = Real.pi - (lam + ν) / 2 by ring]
          exact hsin_min _ ⟨by linarith [hlam.1, hνI.1], by linarith [hlam.2, hνI.2]⟩
        have hmul := mul_le_mul hs2 hs1 (by positivity) (abs_nonneg _)
        have halg : 4 * ((2 / Real.pi) * (min (lam + ν) (2 * Real.pi - (lam + ν)) / 2) *
            ((2 / Real.pi) * (|lam - ν| / 2))) =
            (4 / Real.pi ^ 2) * |lam - ν| * min (lam + ν) (2 * Real.pi - (lam + ν)) := by ring
        linarith
      have hpos : 0 < |lam - ν| := abs_pos.mpr (sub_ne_zero.mpr hne)
      by_cases h0pi : ν = 0 ∨ ν = Real.pi
      · have hmin : |lam - ν| ≤ min (lam + ν) (2 * Real.pi - (lam + ν)) := by
          rcases h0pi with rfl | rfl
          · rw [sub_zero, add_zero, abs_of_nonneg hlam.1]
            exact le_min le_rfl (by linarith [hlam.2])
          · rw [abs_of_nonpos (by linarith [hlam.2])]
            exact le_min (by linarith [hlam.1]) (by linarith)
        have hlow : (4 / Real.pi ^ 2) * |lam - ν| ^ 2 ≤ 2 * |Real.cos lam - Real.cos ν| := by
          have hnn : 0 ≤ (4 / Real.pi ^ 2) * |lam - ν| := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hmin hnn]
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast |lam - ν| 2,
          ← Real.rpow_mul (abs_nonneg _)]
        simp only [p, C, not_le.mpr he0, h0pi, ↓reduceIte]; congr 2; push_cast; ring
      · push Not at h0pi
        have hmν : 0 < min ν (Real.pi - ν) :=
          lt_min (lt_of_le_of_ne hνI.1 h0pi.1.symm) (sub_pos.mpr (lt_of_le_of_ne hνI.2 h0pi.2))
        have hmin : min ν (Real.pi - ν) ≤ min (lam + ν) (2 * Real.pi - (lam + ν)) :=
          le_min ((min_le_left _ _).trans (by linarith [hlam.1]))
            ((min_le_right _ _).trans (by linarith [hlam.2]))
        have hlow : ((4 / Real.pi ^ 2) * min ν (Real.pi - ν)) * |lam - ν| ≤
            2 * |Real.cos lam - Real.cos ν| := by
          have hnn : 0 ≤ (4 / Real.pi ^ 2) * |lam - ν| := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hmin hnn]
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (abs_nonneg _)]
        simp only [p, C, not_le.mpr he0, h0pi.1, h0pi.2, or_self, ↓reduceIte]
  have hmeas : AEStronglyMeasurable
      (fun lam : ℝ ↦ ∏ ν ∈ M, (2 * |Real.cos lam - Real.cos ν|) ^ (-2 * e ν))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    (Finset.measurable_prod M fun _ _ ↦ Measurable.pow_const (by fun_prop) _).aestronglyMeasurable
  have hint0pi : IntervalIntegrable
      (fun lam : ℝ ↦ ∏ ν ∈ M, (2 * |Real.cos lam - Real.cos ν|) ^ (-2 * e ν)) volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le]
    rcases M.eq_empty_or_nonempty with rfl | hMne
    · simp [integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)]
    · have hp_gt : ∀ ν ∈ M, -1 < p ν := fun ν hν ↦ by
        dsimp only [p]
        split_ifs with _ h2 <;> [norm_num; linarith [(he ν hν).1 h2]; linarith [(he ν hν).2]]
      have hp_le : ∀ ν : ℝ, p ν ≤ 0 := fun ν ↦ by dsimp only [p]; split_ifs <;> linarith
      have hint_abs : ∀ ν₀ ∈ M, IntegrableOn (fun lam : ℝ ↦ |lam - ν₀| ^ (p ν₀))
          (Set.Icc (0 : ℝ) Real.pi) volume := fun ν₀ hν₀ ↦ by
        rw [← intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le]; have hI := hM ν₀ hν₀
        have h1 := (intervalIntegral.intervalIntegrable_rpow'
          (hp_gt ν₀ hν₀) (a := 0) (b := ν₀)).comp_sub_left ν₀
        rw [sub_self, sub_zero] at h1
        have h2 := (intervalIntegral.intervalIntegrable_rpow'
          (hp_gt ν₀ hν₀) (a := 0) (b := Real.pi - ν₀)).comp_sub_right ν₀
        rw [zero_add, sub_add_cancel] at h2
        exact (h1.symm.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ by
          rw [Set.uIoc_of_le hI.1] at hx
          simp [abs_of_nonpos (by linarith [hx.2] : x - ν₀ ≤ 0)])).trans
          (h2.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ by
            rw [Set.uIoc_of_le hI.2] at hx
            simp [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - ν₀)]))
      have hae_notMem : ∀ᵐ lam ∂(volume.restrict (Set.Icc (0 : ℝ) Real.pi)), lam ∉ (M : Set ℝ) := by
        rw [ae_iff]; simp only [not_not]
        exact le_antisymm
          ((Measure.restrict_apply_le _ _).trans (M.finite_toSet.measure_zero volume).le) bot_le
      have hsub : Set.Icc (0 : ℝ) Real.pi ⊆ Set.Icc (-Real.pi) Real.pi :=
        fun x hx ↦ ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      refine ((integrable_finsetSum M fun ν₀ hν₀ ↦ (hint_abs ν₀ hν₀).const_mul
          (∏ ν ∈ M.erase ν₀, (|ν - ν₀| / 2) ^ (p ν))).const_mul (∏ ν ∈ M, C ν)).mono'
        (hmeas.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_notMem] with lam hlam hnotM
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)]
      obtain ⟨ν₀, hν₀, hmin⟩ := Finset.exists_min_image M (fun ν ↦ |lam - ν|) hMne
      have h1 : ∏ ν ∈ M, (2 * |Real.cos lam - Real.cos ν|) ^ (-2 * e ν) ≤
          (∏ ν ∈ M, C ν) * ∏ ν ∈ M, |lam - ν| ^ (p ν) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun ν hν ↦
          hsingle ν hν lam hlam fun heq ↦ hnotM (heq ▸ hν)
      have h2 : ∏ ν ∈ M, |lam - ν| ^ (p ν) ≤
          (∏ ν ∈ M.erase ν₀, (|ν - ν₀| / 2) ^ (p ν)) * |lam - ν₀| ^ (p ν₀) := by
        rw [← Finset.mul_prod_erase M _ hν₀, mul_comm]
        refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) fun ν hν ↦ ?_) (Real.rpow_nonneg (abs_nonneg _) _)
        obtain ⟨hne, hνM⟩ := Finset.mem_erase.mp hν
        have htri := abs_sub_le ν lam ν₀; rw [abs_sub_comm ν lam] at htri
        exact Real.rpow_le_rpow_of_nonpos (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
          (by linarith [hmin ν hνM]) (hp_le ν)
      have hCnn : 0 ≤ ∏ ν ∈ M, C ν := Finset.prod_nonneg fun ν hν ↦ by
        dsimp only [C]; split_ifs with _ _
        · exact Real.rpow_nonneg (by positivity) _
        · exact Real.rpow_nonneg (by positivity) _
        · exact Real.rpow_nonneg
            (mul_nonneg (by positivity) (le_min (hM ν hν).1 (sub_nonneg.mpr (hM ν hν).2))) _
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (Finset.single_le_sum
        (f := fun ν₁ ↦ (∏ ν ∈ M.erase ν₁, (|ν - ν₁| / 2) ^ (p ν)) * |lam - ν₁| ^ (p ν₁))
        (fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦
          Real.rpow_nonneg (div_nonneg (abs_nonneg _) two_pos.le) _)
          (Real.rpow_nonneg (abs_nonneg _) _)) hν₀)) hCnn)
  have hintNeg : IntervalIntegrable
      (fun lam : ℝ ↦ ∏ ν ∈ M, (2 * |Real.cos lam - Real.cos ν|) ^ (-2 * e ν))
      volume (-Real.pi) 0 := by simpa [Real.cos_neg] using (hint0pi.comp_sub_left 0).symm
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mp
    (hintNeg.trans hint0pi)
/-- **Theorem 2.4 (`thm_frac`, integrability)**: if $D_\nu < 1/2$ for all $\nu \in \mathcal{M}$,
then $|\chi_{\overline{1}}^{(D)}(e^{-i\lambda})|^{-2}$ is integrable on $[-\pi, \pi]$. -/
theorem integrableOn_fracTransferSqInv {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) (hD : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν < 1 / 2) :
    IntegrableOn (fracTransferSqInv s D) (Set.Icc (-Real.pi) Real.pi) volume := by
  simpa only [← fracTransferSqInv_eq_prod_cos] using
    integrableOn_cos_prod_rpow (seasonalFreqUnion s)
      (fun _ hν ↦ mem_seasonalFreqUnion_mem_Icc hs hν) (adjustedFracOrder s D) fun ν hν ↦
      ⟨fun h0pi ↦ by rw [adjustedFracOrder_def]; simp [h0pi]; linarith [hD ν hν], by
        rw [adjustedFracOrder_def]; split_ifs <;> linarith [hD ν hν]⟩
/-- **Theorem 2.4 (`thm_frac`, inverse integrability)**: if $-1/2 < D_\nu$ for all
$\nu \in \mathcal{M}$, then $|\chi_{\overline{1}}^{(D)}(e^{-i\lambda})|^2$ is integrable. -/
theorem integrableOn_fracTransferSqInv_neg {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) (hD : ∀ ν ∈ seasonalFreqUnion s, -(1 / 2 : ℝ) < combinedFracOrder s D ν) :
    IntegrableOn (fracTransferSqInv s (-D)) (Set.Icc (-Real.pi) Real.pi) volume :=
  integrableOn_fracTransferSqInv hs (-D) fun ν hν ↦ by
    rw [combinedFracOrder_neg]; linarith [hD ν hν]
/-- **Theorem 2.4 (`thm_frac`, long memory)**: if $0 < D_{\nu_0}$ for some $\nu_0 \in \mathcal{M}$,
then $|\chi_{\overline{1}}^{(D)}(e^{-i\lambda})|^{-2} \to +\infty$ as $\lambda \to \nu_0$. -/
theorem tendsto_fracTransferSqInv_atTop {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) {ν₀ : ℝ} (hν₀ : ν₀ ∈ seasonalFreqUnion s)
    (hDpos : 0 < combinedFracOrder s D ν₀) :
    Tendsto (fracTransferSqInv s D) (𝓝[≠] ν₀) atTop := by
  rw [show fracTransferSqInv s D = fun lam ↦
      (2 * |Real.cos lam - Real.cos ν₀|) ^ (-2 * adjustedFracOrder s D ν₀) *
      ∏ ν ∈ (seasonalFreqUnion s).erase ν₀,
        (2 * |Real.cos lam - Real.cos ν|) ^ (-2 * adjustedFracOrder s D ν) from
    funext fun lam ↦ by rw [fracTransferSqInv_eq_prod_cos, ← Finset.mul_prod_erase _ _ hν₀]]
  have hcos_ne : ∀ ν ∈ (seasonalFreqUnion s).erase ν₀, 2 * |Real.cos ν₀ - Real.cos ν| ≠ 0 :=
    fun ν hν ↦ by
      obtain ⟨hne, hνM⟩ := Finset.mem_erase.mp hν
      have := sub_ne_zero.mpr fun h ↦ hne (Real.injOn_cos (mem_seasonalFreqUnion_mem_Icc hs hν₀)
        (mem_seasonalFreqUnion_mem_Icc hs hνM) h).symm; positivity
  have hsin1 : ∀ᶠ lam in 𝓝[≠] ν₀, Real.sin ((lam - ν₀) / 2) ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ν₀ Real.pi_pos), self_mem_nhdsWithin]
      with lam hb hne
    rw [Metric.mem_ball, Real.dist_eq] at hb
    have hge := abs_sin_ge_of_abs_le (x := (lam - ν₀) / 2) (by rw [abs_div, abs_two]; linarith)
    rw [abs_div, abs_two] at hge
    have hpos : 0 < |lam - ν₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    exact abs_pos.mp (lt_of_lt_of_le (mul_pos (by positivity) (half_pos hpos)) hge)
  have hsin2 : ∀ᶠ lam in 𝓝[≠] ν₀, Real.sin ((lam + ν₀) / 2) ≠ 0 := by
    have hI := mem_seasonalFreqUnion_mem_Icc hs hν₀
    by_cases h0 : ν₀ = 0; · subst h0; simpa using hsin1
    · by_cases hpi : ν₀ = Real.pi
      · subst hpi; exact hsin1.mono fun lam h ↦ by
          rw [show (lam + Real.pi) / 2 = (lam - Real.pi) / 2 + Real.pi by ring,
            Real.sin_add_pi]; exact neg_ne_zero.mpr h
      · have hpos : 0 < Real.sin ν₀ :=
          Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hI.1 (Ne.symm h0)) (lt_of_le_of_ne hI.2 hpi)
        have hcont : Tendsto (fun lam : ℝ ↦ Real.sin ((lam + ν₀) / 2)) (𝓝[≠] ν₀)
            (𝓝 (Real.sin ν₀)) := by
          simpa [show (ν₀ + ν₀) / 2 = ν₀ by ring] using (Continuous.tendsto (by fun_prop :
            Continuous fun lam : ℝ ↦ Real.sin ((lam + ν₀) / 2)) ν₀).mono_left nhdsWithin_le_nhds
        exact (hcont.eventually (lt_mem_nhds hpos)).mono fun _ h ↦ h.ne'
  have hmain : Tendsto (fun lam : ℝ ↦
      (2 * |Real.cos lam - Real.cos ν₀|) ^ (-2 * adjustedFracOrder s D ν₀)) (𝓝[≠] ν₀) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by rw [adjustedFracOrder_def]; split_ifs <;> linarith)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((Continuous.tendsto (by fun_prop : Continuous fun lam : ℝ ↦
          2 * |Real.cos lam - Real.cos ν₀|) ν₀).mono_left nhdsWithin_le_nhds))
        ((hsin1.and hsin2).mono fun lam ⟨h1, h2⟩ ↦ by
          rw [Set.mem_Ioi, Real.cos_sub_cos]
          have : -2 * Real.sin ((lam + ν₀) / 2) * Real.sin ((lam - ν₀) / 2) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) h2) h1
          positivity))
  exact Filter.Tendsto.atTop_mul_pos (Finset.prod_pos fun ν hν ↦ Real.rpow_pos_of_pos
    (lt_of_le_of_ne (by positivity) (hcos_ne ν hν).symm) _) hmain
    (tendsto_finsetProd _ fun ν hν ↦ ((Continuous.tendsto (by fun_prop : Continuous fun lam : ℝ ↦
      2 * |Real.cos lam - Real.cos ν|) ν₀).mono_left nhdsWithin_le_nhds).rpow_const
      (Or.inl (hcos_ne ν hν)))

/-! ### Section 3: $L^2([-\pi, \pi])$ Boundary Limit, Parseval Identity, and $\ell^2$ Summability -/
private lemma hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private lemma h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
private lemma measurable_fracBoundaryTransfer {r : ℕ} (s : Fin (r + 1) → ℕ)
    (D : Fin (r + 1) → ℝ) : Measurable (fracBoundaryTransfer s D) := by
  have hcp : ∀ c : ℂ, Measurable (fun z : ℂ ↦ z ^ c) := fun c ↦ by
    simp_rw [Complex.cpow_def]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul_const c))
  exact Finset.measurable_prod _ fun ν _ ↦ (hcp _).comp (by fun_prop : Measurable fun lam : ℝ ↦
    1 - 2 * (Real.cos ν : ℂ) * Complex.exp (-Complex.I * (lam : ℂ)) +
      Complex.exp (-2 * Complex.I * (lam : ℂ)))
private noncomputable def radialDom {r : ℕ} (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    (lam : ℝ) : ℝ :=
  (∏ ν ∈ seasonalFreqUnion s,
    max (4 ^ (-2 * adjustedFracOrder s D ν)) ((1 / 2 : ℝ) ^ (-2 * adjustedFracOrder s D ν))) *
  ∏ ν ∈ seasonalFreqUnion s,
    (2 * |Real.cos lam - Real.cos ν|) ^ (-2 * max (adjustedFracOrder s D ν) 0)
private lemma radial_norm_sq_bound {r : ℕ} (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    {ρ : ℝ} (hρlo : (1 / 2 : ℝ) ≤ ρ) (hρhi : ρ < 1) {lam : ℝ}
    (hlam : ∀ ν ∈ seasonalFreqUnion s, Real.cos lam ≠ Real.cos ν) :
    ‖fracGPlusRadialSeries s D ρ lam‖ ^ 2 ≤ radialDom s D lam := by
  have hz : ‖(ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))‖ < 1 := by
    simpa [mul_neg] using norm_radial_lt_one (by linarith) hρhi (-lam)
  rw [fracGPlusRadialSeries_def, (hasSum_fracGPlus_disk s D hz).tsum_eq, norm_prod,
    ← Finset.prod_pow, radialDom, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun ν hν ↦ ?_
  rw [← Complex.ofReal_neg, Complex.norm_cpow_real, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _), show -(adjustedFracOrder s D ν) * ((2 : ℕ) : ℝ) =
      -2 * adjustedFracOrder s D ν by push_cast; ring]
  have hle4 : ‖1 - 2 * (Real.cos ν : ℂ) * ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) +
      ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ 2‖ ≤ 4 := by
    rw [quad_radial_eq, norm_mul]
    have hb : ∀ θ : ℝ, ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 2 := fun θ ↦
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith [norm_radial_lt_one (by linarith) hρhi θ])
    nlinarith [mul_le_mul (hb (ν - lam)) (hb (-ν - lam)) (norm_nonneg _) (by positivity)]
  have hge_half : (1 / 2 : ℝ) * (2 * |Real.cos lam - Real.cos ν|) ≤
      ‖1 - 2 * (Real.cos ν : ℂ) * ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) +
        ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ 2‖ := by
    have hlow : ∀ θ : ℝ, ρ * ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤
        ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := fun θ ↦ by
      have h1 : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 2 * (1 - Real.cos θ) := by
        simpa using norm_one_sub_radial_exp_sq 1 θ
      rw [h1, norm_one_sub_radial_exp_sq]; nlinarith [sq_nonneg (1 - ρ)]
    have hbd := quad_radial_eq ν 1 lam
    simp only [Complex.ofReal_one, one_mul, ← exp_neg_two_I_eq] at hbd
    have hpb : ‖(1 : ℂ) - Complex.exp (Complex.I * ((ν - lam : ℝ) : ℂ))‖ ^ 2 *
        ‖(1 : ℂ) - Complex.exp (Complex.I * ((-ν - lam : ℝ) : ℂ))‖ ^ 2 =
        (2 * |Real.cos lam - Real.cos ν|) ^ 2 := by
      rw [← mul_pow, ← norm_mul, ← hbd, norm_quad_exp_eq]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [quad_radial_eq, norm_mul, mul_pow]
    nlinarith [mul_le_mul (hlow (ν - lam)) (hlow (-ν - lam)) (by positivity) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ^ 2 ≤ ρ ^ 2 by nlinarith)
        (sq_nonneg (2 * |Real.cos lam - Real.cos ν|))]
  by_cases ha : adjustedFracOrder s D ν ≤ 0
  · rw [max_eq_right ha, mul_zero, Real.rpow_zero, mul_one]
    exact (Real.rpow_le_rpow (norm_nonneg _) hle4 (by linarith)).trans (le_max_left _ _)
  · push Not at ha; rw [max_eq_left ha.le]
    have hpos : 0 < 2 * |Real.cos lam - Real.cos ν| := by
      have := sub_ne_zero.mpr (hlam ν hν); positivity
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hge_half (by linarith)).trans (by
      rw [Real.mul_rpow (by positivity) hpos.le]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hpos.le _))
private lemma ae_cos_ne_seasonalFreqUnion {r : ℕ} {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j) :
    ∀ᵐ lam ∂freqMeasure, ∀ ν ∈ seasonalFreqUnion s, Real.cos lam ≠ Real.cos ν := by
  let bad : Finset ℝ := (seasonalFreqUnion s) ∪ (seasonalFreqUnion s).image Neg.neg
  have hnull : ∀ᵐ lam ∂freqMeasure, lam ∉ (bad : Set ℝ) := by
    rw [ae_iff]; simp only [not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans
      (bad.finite_toSet.measure_zero volume).le) bot_le
  filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with lam hlam hnot ν hν heq
  have hEq : |lam| = ν := Real.injOn_cos ⟨abs_nonneg lam, abs_le.mpr hlam⟩
    (mem_seasonalFreqUnion_mem_Icc hs hν) (by rw [Real.cos_abs, heq])
  rcases le_total 0 lam with h0 | h0
  · rw [abs_of_nonneg h0] at hEq
    exact hnot (Finset.mem_coe.mpr (Finset.mem_union_left _ (hEq ▸ hν)))
  · rw [abs_of_nonpos h0] at hEq
    exact hnot (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨ν, hν, by linarith⟩)))
private lemma memLp_fracBoundaryTransfer {r : ℕ} {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) (hD : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν < 1 / 2) :
    MemLp (fracBoundaryTransfer s D) 2 freqMeasure :=
  memLp2_freq (measurable_fracBoundaryTransfer s D).aestronglyMeasurable
    (by simp_rw [norm_sq_fracBoundaryTransfer]; exact integrableOn_fracTransferSqInv hs D hD)
private lemma radial_l2_tendsto_boundary {r : ℕ} {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) (hD : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν < 1 / 2) :
    Tendsto (fun ρ : ℝ ↦ if h : 0 ≤ ρ ∧ ρ < 1 then
      (memLp2_freq_cont (continuous_fracGPlusRadialSeries s D h.1 h.2)).toLp
        (fracGPlusRadialSeries s D ρ) else 0)
      (𝓝[<] 1) (𝓝 ((memLp_fracBoundaryTransfer hs D hD).toLp (fracBoundaryTransfer s D))) := by
  have hdom : IntegrableOn (radialDom s D) (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_cos_prod_rpow (seasonalFreqUnion s)
      (fun _ hν ↦ mem_seasonalFreqUnion_mem_Icc hs hν) (fun ν ↦ max (adjustedFracOrder s D ν) 0)
      fun ν hν ↦ ⟨fun h0pi ↦ max_lt (by rw [adjustedFracOrder_def]; simp [h0pi]; linarith [hD ν hν])
        (by norm_num), max_lt (by rw [adjustedFracOrder_def]; split_ifs <;> linarith [hD ν hν])
        (by norm_num)⟩).const_mul _
  have hdct : Tendsto (fun ρ : ℝ ↦ ∫ lam in (-Real.pi)..Real.pi,
      ‖fracGPlusRadialSeries s D ρ lam - fracBoundaryTransfer s D lam‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun lam ↦ 2 * (radialDom s D lam + fracTransferSqInv s D lam))
      (F := fun (ρ : ℝ) (lam : ℝ) ↦
        ‖fracGPlusRadialSeries s D ρ lam - fracBoundaryTransfer s D lam‖ ^ 2)
      (f := fun _ ↦ (0 : ℝ))
      (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with ρ hρ
          exact (((continuous_fracGPlusRadialSeries s D
            (by linarith [hρ.1]) hρ.2).aestronglyMeasurable.sub
            (measurable_fracBoundaryTransfer s D).aestronglyMeasurable).norm.pow 2))
      (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with ρ hρ
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
            (ae_cos_ne_seasonalFreqUnion hs)] with lam hlam hmem
          rw [Set.uIoc_of_le hpi_le] at hmem; rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := radial_norm_sq_bound s D hρ.1.le hρ.2 (hlam ⟨hmem.1.le, hmem.2⟩)
          have h2 := norm_sq_fracBoundaryTransfer s D lam
          have h3 := pow_le_pow_left₀ (norm_nonneg _)
            (norm_sub_le (fracGPlusRadialSeries s D ρ lam) (fracBoundaryTransfer s D lam)) 2
          nlinarith [sq_nonneg (‖fracGPlusRadialSeries s D ρ lam‖ -
            ‖fracBoundaryTransfer s D lam‖)])
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hpi_le).mpr
        ((hdom.add (integrableOn_fracTransferSqInv hs D hD)).const_mul 2))
      (by filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
            (ae_cos_ne_seasonalFreqUnion hs)] with lam hlam hmem
          rw [Set.uIoc_of_le hpi_le] at hmem
          simpa [fracGPlusRadialSeries_def] using ((tendsto_fracGPlus_radial s D
            (hlam ⟨hmem.1.le, hmem.2⟩)).sub
            (tendsto_const_nhds (x := fracBoundaryTransfer s D lam))).norm.pow 2)
    rwa [intervalIntegral.integral_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun ρ : ℝ ↦ ‖(if h : 0 ≤ ρ ∧ ρ < 1 then
      (memLp2_freq_cont (continuous_fracGPlusRadialSeries s D h.1 h.2)).toLp
        (fracGPlusRadialSeries s D ρ) else 0) -
      (memLp_fracBoundaryTransfer hs D hD).toLp (fracBoundaryTransfer s D)‖ ^ 2)
      (𝓝[<] 1) (𝓝 0) :=
    hdct.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
      have h : 0 ≤ ρ ∧ ρ < 1 := ⟨hρ.1.le, hρ.2⟩
      simp only [h, and_self, ↓reduceDIte]; rw [← MemLp.toLp_sub, l2_freq_norm_sq_eq]; rfl)
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
private lemma summable_sq_and_parseval_fracGPlus {r : ℕ} {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) (hD : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν < 1 / 2) :
    Summable (fun m : ℕ ↦ (fracGPlus s D m) ^ 2) ∧
      (∑' m : ℕ, (fracGPlus s D m) ^ 2) =
        (2 * Real.pi : ℝ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, fracTransferSqInv s D lam := by
  have hdct : Tendsto (fun ρ : ℝ ↦ ∑' m : ℕ, (fracGPlus s D m) ^ 2 * ρ ^ (2 * m)) (𝓝[<] 1)
      (𝓝 ((2 * Real.pi : ℝ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, fracTransferSqInv s D lam)) := by
    have hlim := ((radial_l2_tendsto_boundary hs D hD).norm.pow 2).const_mul (2 * Real.pi)⁻¹
    rw [l2_freq_norm_sq_eq] at hlim; simp_rw [norm_sq_fracBoundaryTransfer] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
    have h : 0 ≤ ρ ∧ ρ < 1 := ⟨hρ.1.le, hρ.2⟩
    simp only [h, and_self, ↓reduceDIte, (fracGPlusRadialSeries_l2_props s D h.1 h.2).2,
      ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_mul]
  have hfin_le : ∀ N : ℕ, ∑ m ∈ Finset.range N, (fracGPlus s D m) ^ 2 ≤
      (2 * Real.pi : ℝ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, fracTransferSqInv s D lam := fun N ↦
    le_of_tendsto_of_tendsto (by simpa using ((Continuous.tendsto (by fun_prop :
      Continuous fun ρ : ℝ ↦ ∑ m ∈ Finset.range N, (fracGPlus s D m) ^ 2 * ρ ^ (2 * m))
      1).mono_left nhdsWithin_le_nhds)) hdct (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
      exact (summable_radial_abs_sq s D hρ.1.le hρ.2).2.1.sum_le_tsum _ fun _ _ ↦
        mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1.le _))
  have hsumm := summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin_le
  refine ⟨hsumm, le_antisymm (hsumm.tsum_le_of_sum_range_le hfin_le) (le_of_tendsto hdct ?_)⟩
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
  have hle : ∀ m : ℕ, (fracGPlus s D m) ^ 2 * ρ ^ (2 * m) ≤ (fracGPlus s D m) ^ 2 := fun m ↦
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hρ.1.le hρ.2.le)
  exact (hsumm.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1.le _))
    hle).tsum_le_tsum hle hsumm
/-- **Theorem 2.4 (`thm_frac`, $\ell^2$ summability of $G^+_{k^*}$)**. -/
theorem summable_sq_fracGPlus {r : ℕ} {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) (hD : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν < 1 / 2) :
    Summable (fun m : ℕ ↦ (fracGPlus s D m) ^ 2) := (summable_sq_and_parseval_fracGPlus hs D hD).1
/-- **Theorem 2.4 (`thm_frac`, Parseval identity for $G^+_{k^*}$)**. -/
theorem tsum_sq_fracGPlus_eq_integral {r : ℕ} {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) (hD : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν < 1 / 2) :
    (∑' m : ℕ, (fracGPlus s D m) ^ 2) =
      (2 * Real.pi : ℝ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, fracTransferSqInv s D lam :=
  (summable_sq_and_parseval_fracGPlus hs D hD).2
/-- **Theorem 2.4 (`thm_frac`, $\ell^2$ summability of $G^-_{k^*}$ for invertibility)**. -/
theorem summable_sq_fracGMinus {r : ℕ} {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) (hD : ∀ ν ∈ seasonalFreqUnion s, -(1 / 2 : ℝ) < combinedFracOrder s D ν) :
    Summable (fun m : ℕ ↦ (fracGMinus s D m) ^ 2) := by
  simpa [fracGMinus_eq_fracGPlus_neg] using
    summable_sq_fracGPlus hs (-D) fun ν hν ↦ by rw [combinedFracOrder_neg]; linarith [hD ν hν]

/-- **Theorem 2.4 (`thm_frac`, $L^2([-\pi, \pi])$ Fourier convergence)**: the partial sums
$\sum_{m=0}^{N-1} G^+_{k^*}(m) e^{-i\lambda m}$ converge to `fracBoundaryTransfer s D` in
$L^2([-\pi, \pi])$. -/
theorem tendsto_integral_norm_sq_fracGPlus_sub_boundary {r : ℕ} {s : Fin (r + 1) → ℕ}
    (hs : ∀ j, 0 < s j) (D : Fin (r + 1) → ℝ)
    (hD : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν < 1 / 2) :
    Tendsto (fun N : ℕ ↦ (2 * Real.pi : ℝ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        ‖(∑ m ∈ Finset.range N, (fracGPlus s D m : ℂ) *
            Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ))) -
          fracBoundaryTransfer s D lam‖ ^ 2)
      atTop (𝓝 0) := by
  have hΦ := memLp_fracBoundaryTransfer hs D hD
  have hfc : ∀ k : ℕ, ⟪expMode k, hΦ.toLp (fracBoundaryTransfer s D)⟫_ℂ =
      ((2 * Real.pi : ℝ) : ℂ) * (fracGPlus s D k : ℂ) := fun k ↦ by
    have hrhs : Tendsto (fun ρ : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) * (fracGPlus s D k : ℂ) *
        (ρ : ℂ) ^ k) (𝓝[<] 1) (𝓝 (((2 * Real.pi : ℝ) : ℂ) * (fracGPlus s D k : ℂ))) := by
      simpa using ((Continuous.tendsto (by fun_prop : Continuous fun ρ : ℝ ↦
        ((2 * Real.pi : ℝ) : ℂ) * (fracGPlus s D k : ℂ) * (ρ : ℂ) ^ k) 1).mono_left
        nhdsWithin_le_nhds)
    exact tendsto_nhds_unique
      (tendsto_const_nhds.inner (𝕜 := ℂ) (radial_l2_tendsto_boundary hs D hD))
      (hrhs.congr' (by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
        have h : 0 ≤ ρ ∧ ρ < 1 := ⟨hρ.1.le, hρ.2⟩
        simp only [h, and_self, ↓reduceDIte, (fracGPlusRadialSeries_l2_props s D h.1 h.2).1 k]))
  have hexpand : ∀ N : ℕ, (2 * Real.pi : ℝ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      ‖(∑ m ∈ Finset.range N, (fracGPlus s D m : ℂ) *
          Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ))) - fracBoundaryTransfer s D lam‖ ^ 2 =
      ((2 * Real.pi : ℝ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, fracTransferSqInv s D lam) -
        ∑ m ∈ Finset.range N, (fracGPlus s D m) ^ 2 := fun N ↦ by
    have hSN : MemLp (fun lam : ℝ ↦ ∑ m ∈ Finset.range N, (fracGPlus s D m : ℂ) *
        Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ))) 2 freqMeasure :=
      memLp2_freq_cont (by fun_prop)
    rw [show ∫ lam in (-Real.pi)..Real.pi, ‖(∑ m ∈ Finset.range N, (fracGPlus s D m : ℂ) *
        Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ))) - fracBoundaryTransfer s D lam‖ ^ 2 =
        ‖hSN.toLp _ - hΦ.toLp _‖ ^ 2 by rw [← hSN.toLp_sub hΦ, l2_freq_norm_sq_eq]; rfl,
      norm_sub_sq (𝕜 := ℂ), l2_freq_norm_sq_eq hSN, l2_freq_norm_sq_eq hΦ, toLp_exp_sum, sum_inner]
    have hre : RCLike.re (∑ m ∈ Finset.range N,
        ⟪(fracGPlus s D m : ℂ) • expMode m, hΦ.toLp (fracBoundaryTransfer s D)⟫_ℂ) =
        (2 * Real.pi) * ∑ m ∈ Finset.range N, (fracGPlus s D m) ^ 2 := by
      have hc : ∑ m ∈ Finset.range N,
          ⟪(fracGPlus s D m : ℂ) • expMode m, hΦ.toLp (fracBoundaryTransfer s D)⟫_ℂ =
          ((2 * Real.pi * ∑ m ∈ Finset.range N, (fracGPlus s D m) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [inner_smul_left, Complex.conj_ofReal, hfc m]; push_cast; ring
      rw [hc]; exact Complex.ofReal_re _
    rw [hre]; simp_rw [norm_sq_fracBoundaryTransfer]
    have hpar := finset_parseval_exp (Finset.range N) (fracGPlus s D)
    rw [mul_add, mul_sub, hpar, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ)⁻¹) 2, mul_assoc,
      ← mul_assoc (2 * Real.pi)⁻¹, inv_mul_cancel₀ (by positivity), one_mul]; ring
  simp_rw [hexpand]
  have hts := (summable_sq_fracGPlus hs D hD).hasSum.tendsto_sum_nat
  rw [tsum_sq_fracGPlus_eq_integral hs D hD] at hts
  simpa [sub_self] using (tendsto_const_nhds (x := (2 * Real.pi : ℝ)⁻¹ *
    ∫ lam in (-Real.pi)..Real.pi, fracTransferSqInv s D lam)).sub hts
end IntegrabilityAndLongMemory

/-! ### Section 4: Theorem 2.4 (`thm_frac`) — Spectral Density, Stationarity, and Invertibility -/
section TheoremFrac
/-- GM fractional spectral density
$f(\lambda) = |\beta^{(R)}(i\lambda)|^2 |\chi_{\overline{1}}^{(R)}(e^{-i\lambda})|^{-2}
|\chi_{\overline{1}}^{(D)}(e^{-i\lambda})|^{-2} \widetilde{f}_{\overline{1}}(\lambda)$
(Theorem 2.4, L490). -/
noncomputable def fmSpectralDensity {r T : ℕ} (R s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    (fTilde : ℝ → Matrix (Fin T) (Fin T) ℂ) (lam : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  (((‖gmBeta R s lam‖ ^ 2 / ‖gmFreqChar R s (fun _ ↦ 1) lam‖ ^ 2) *
      fracTransferSqInv s D lam : ℝ) : ℂ) • fTilde lam
lemma fmSpectralDensity_def {r T : ℕ} (R s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    (fTilde : ℝ → Matrix (Fin T) (Fin T) ℂ) (lam : ℝ) :
    fmSpectralDensity R s D fTilde lam =
      (((‖gmBeta R s lam‖ ^ 2 / ‖gmFreqChar R s (fun _ ↦ 1) lam‖ ^ 2) *
        fracTransferSqInv s D lam : ℝ) : ℂ) • fTilde lam := by rfl
private lemma gmBeta_div_gmFreqChar_bounded {r : ℕ} {R s : Fin (r + 1) → ℕ}
    (hs : ∀ j, 0 < s j) : ∃ C : ℝ, 0 < C ∧ ∀ lam ∈ Set.Icc (-Real.pi) Real.pi,
      ‖gmBeta R s lam‖ ^ 2 / ‖gmFreqChar R s (fun _ ↦ 1) lam‖ ^ 2 ≤ C := by
  have hsingle : ∀ n : ℕ, 0 < n → ∃ c : ℝ, 0 < c ∧ ∀ lam ∈ Set.Icc (-Real.pi) Real.pi,
      (∏ k ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
          |lam - 2 * Real.pi * (k : ℝ) / (n : ℝ)|) ≤
        c * ‖(1 : ℂ) - Complex.exp (-Complex.I * (lam : ℂ) * ((n : ℕ) : ℂ))‖ := fun n hn ↦ by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let K : ℤ := (n / 2 : ℕ)
    refine ⟨(Real.pi / (2 * (n : ℝ))) * (2 * Real.pi) ^ (Finset.Icc (-K) K).card, by positivity,
      fun lam hlam ↦ ?_⟩
    set x := (n : ℝ) * lam / (2 * Real.pi)
    set k0 : ℤ := if x < -(K : ℝ) then -K else if (K : ℝ) < x then K else round x
    have hK : (n : ℝ) / 2 ≤ (K : ℝ) + 1 / 2 := by
      have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      have hKeq : (K : ℝ) = ((n / 2 : ℕ) : ℝ) := Int.cast_natCast (n / 2); linarith
    have hx_bd : -(n : ℝ) / 2 ≤ x ∧ x ≤ (n : ℝ) / 2 :=
      ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith [hlam.1, Real.pi_pos]),
       (div_le_iff₀ (by positivity)).mpr (by nlinarith [hlam.2, Real.pi_pos])⟩
    have hk0 : k0 ∈ Finset.Icc (-K) K ∧ |x - (k0 : ℝ)| ≤ 1 / 2 := by
      dsimp only [k0]; split_ifs with h1 h2
      · exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by
          rw [Int.cast_neg, sub_neg_eq_add, abs_le]; constructor <;> linarith⟩
      · exact ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by rw [abs_le]; constructor <;> linarith⟩
      · have hr := abs_le.mp (abs_sub_round x)
        refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, abs_sub_round x⟩
        · have : -(K : ℝ) - 1 < (round x : ℝ) := by linarith
          exact_mod_cast (show -K - 1 < round x by exact_mod_cast this) |> Int.le_of_sub_one_lt
        · have : (round x : ℝ) < (K : ℝ) + 1 := by linarith
          exact Int.lt_add_one_iff.mp (by exact_mod_cast this)
    set θ : ℝ := (n : ℝ) * lam - 2 * Real.pi * (k0 : ℝ)
    have hnorm : ‖(1 : ℂ) - Complex.exp (-Complex.I * (lam : ℂ) * ((n : ℕ) : ℂ))‖ =
        2 * |Real.sin (θ / 2)| := by
      have h1 : ‖(1 : ℂ) - Complex.exp (-(Complex.I * (θ : ℂ)))‖ ^ 2 = 2 * (1 - Real.cos θ) := by
        simpa [Real.cos_neg] using norm_one_sub_radial_exp_sq 1 (-θ)
      rw [show -(Complex.I * (θ : ℂ)) = -Complex.I * (lam : ℂ) * ((n : ℕ) : ℂ) +
        (k0 : ℂ) * (2 * Real.pi * Complex.I) by dsimp only [θ]; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] at h1
      have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
        nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [h1, hcos, mul_pow, sq_abs]; ring)
    have hlead : |lam - 2 * Real.pi * (k0 : ℝ) / (n : ℝ)| ≤ (Real.pi / (2 * (n : ℝ))) *
        ‖(1 : ℂ) - Complex.exp (-Complex.I * (lam : ℂ) * ((n : ℕ) : ℂ))‖ := by
      have hθ : |θ| = (n : ℝ) * |lam - 2 * Real.pi * (k0 : ℝ) / (n : ℝ)| := by
        rw [show θ = (n : ℝ) * (lam - 2 * Real.pi * (k0 : ℝ) / (n : ℝ)) by
          dsimp only [θ]; field_simp [hnR.ne'], abs_mul, abs_of_pos hnR]
      have hsin := abs_sin_ge_of_abs_le (x := θ / 2) (by
        rw [show θ / 2 = Real.pi * (x - (k0 : ℝ)) by
          dsimp only [θ, x]; field_simp [Real.pi_ne_zero], abs_mul, abs_of_pos Real.pi_pos]
        exact (mul_le_mul_of_nonneg_left hk0.2 Real.pi_pos.le).trans_eq (by ring))
      rw [abs_div, abs_two, hθ] at hsin; rw [hnorm]
      have := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ Real.pi / (n : ℝ))
      rwa [show Real.pi / (n : ℝ) * (2 / Real.pi * ((n : ℝ) *
        |lam - 2 * Real.pi * (k0 : ℝ) / (n : ℝ)| / 2)) = |lam - 2 * Real.pi * (k0 : ℝ) / (n : ℝ)|
        by field_simp [hnR.ne', Real.pi_ne_zero],
        show Real.pi / (n : ℝ) * |Real.sin (θ / 2)| =
          Real.pi / (2 * (n : ℝ)) * (2 * |Real.sin (θ / 2)|) by ring] at this
    have hrest : ∏ k ∈ (Finset.Icc (-K) K).erase k0,
        |lam - 2 * Real.pi * (k : ℝ) / (n : ℝ)| ≤ (2 * Real.pi) ^ (Finset.Icc (-K) K).card := by
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k hk ↦ ?_).trans (by
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ (by linarith [Real.two_le_pi]) Finset.card_erase_le)
      have hm := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)
      have hK2 : 2 * (K : ℝ) ≤ (n : ℝ) := by
        rw [show (K : ℝ) = ((n / 2 : ℕ) : ℝ) from Int.cast_natCast _]
        exact_mod_cast Nat.mul_div_le n 2
      have hkabs : |(k : ℝ)| ≤ (n : ℝ) / 2 := abs_le.mpr
        ⟨by linarith [(show -(K : ℝ) ≤ (k : ℝ) by exact_mod_cast hm.1)],
         by linarith [(show (k : ℝ) ≤ (K : ℝ) by exact_mod_cast hm.2)]⟩
      have hterm : |2 * Real.pi * (k : ℝ) / (n : ℝ)| ≤ Real.pi := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
          abs_of_pos hnR, div_le_iff₀ hnR]; nlinarith [Real.pi_pos]
      have htri := abs_sub_le lam 0 (2 * Real.pi * (k : ℝ) / (n : ℝ))
      rw [sub_zero, zero_sub, abs_neg] at htri; linarith [abs_le.mpr hlam]
    rw [← Finset.mul_prod_erase _ _ hk0.1]
    exact (mul_le_mul hlead hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  choose c hcpos hcbound using fun j : Fin (r + 1) ↦ hsingle (s j) (hs j)
  refine ⟨∏ j : Fin (r + 1), (c j) ^ (2 * R j), Finset.prod_pos fun j _ ↦ pow_pos (hcpos j) _,
    fun lam hlam ↦ ?_⟩
  rw [norm_gmBeta_eq, gmFreqChar_def, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow,
    ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) fun j _ ↦ ?_
  rw [Finset.prod_pow]; simp only [one_mul, Int.cast_natCast, norm_pow, ← pow_mul, mul_comm (R j) 2,
    ← div_pow]
  refine pow_le_pow_left₀ (div_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _))
    ?_ (2 * R j)
  by_cases hden : ‖(1 : ℂ) - Complex.exp (-Complex.I * (lam : ℂ) * ((s j : ℕ) : ℂ))‖ = 0
  · rw [hden, div_zero]; exact (hcpos j).le
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hden))).mpr (hcbound j lam hlam)

private lemma spectral_filter_convergence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : ℕ}
    (Y : ℤ → Fin T → H) (fTilde : ℝ → Matrix (Fin T) (Fin T) ℂ) {C : ℝ} (hC : 0 < C)
    (hf_meas : ∀ p q, AEStronglyMeasurable (fun lam ↦ fTilde lam p q) freqMeasure)
    (hf_bdd : ∀ᵐ lam ∂freqMeasure, ∀ p q, ‖fTilde lam p q‖ ≤ C)
    (hY_spec : ∀ s₀ t₀ : ℤ, ∀ p q : Fin T,
      ⟪Y s₀ q, Y t₀ p⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ)) * fTilde lam p q)
    {g : ℕ → ℝ} {Φ : ℝ → ℂ} (hg : Summable fun k ↦ (g k) ^ 2) (hΦ : MemLp Φ 2 freqMeasure)
    (hL2 : Tendsto (fun N ↦ (2 * Real.pi : ℝ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        ‖(∑ k ∈ Finset.range N, (g k : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ))) -
          Φ lam‖ ^ 2) atTop (𝓝 0)) :
    (∀ m p, Summable fun k : ℕ ↦ (g k : ℂ) • Y (m - (k : ℤ)) p) ∧
    (∀ s₀ t₀ : ℤ, ∀ p q : Fin T,
      ⟪∑' k : ℕ, (g k : ℂ) • Y (s₀ - (k : ℤ)) q, ∑' l : ℕ, (g l : ℂ) • Y (t₀ - (l : ℤ)) p⟫_ℂ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ)) *
            (starRingEnd ℂ (Φ lam) * Φ lam) * fTilde lam p q) := by
  have hw_mb : ∀ (s₀ t₀ : ℤ) (p q : Fin T),
      AEStronglyMeasurable (fun lam : ℝ ↦
        Complex.exp (Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ)) * fTilde lam p q) freqMeasure ∧
      ∀ᵐ lam : ℝ ∂freqMeasure, ‖Complex.exp (Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ)) *
        fTilde lam p q‖ ≤ C := fun s₀ t₀ p q ↦
    ⟨(by fun_prop : Continuous fun lam : ℝ ↦
        Complex.exp (Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ))).aestronglyMeasurable.mul
        (hf_meas p q),
     hf_bdd.mono fun lam hbd ↦ by
       rw [norm_mul, show Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ) =
         ((((t₀ - s₀ : ℤ) : ℝ) * lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
         Complex.norm_exp_ofReal_mul_I, one_mul]; exact hbd p q⟩
  have hfin : ∀ (S : Finset ℕ) (s₀ t₀ : ℤ) (p q : Fin T),
      ⟪∑ k ∈ S, (g k : ℂ) • Y (s₀ - (k : ℤ)) q, ∑ l ∈ S, (g l : ℂ) • Y (t₀ - (l : ℤ)) p⟫_ℂ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ⟪(memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦ ∑ k ∈ S, (g k : ℂ) *
            Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)))).toLp _,
         (memLp2_freq_mul_bdd (memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦
            ∑ l ∈ S, (g l : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (l : ℂ))))
          (hw_mb s₀ t₀ p q).1 (hw_mb s₀ t₀ p q).2).toLp _⟫_ℂ := fun S s₀ t₀ p q ↦ by
    rw [toLp_exp_sum, toLp_exp_sum_mul S g (hw_mb s₀ t₀ p q).1 (hw_mb s₀ t₀ p q).2,
      sum_inner, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hY_spec, expMode_def, l2_freq_inner_eq, mul_left_comm _ (((2 * Real.pi : ℝ) : ℂ)⁻¹),
      mul_left_comm _ (((2 * Real.pi : ℝ) : ℂ)⁻¹)]
    congr 3; refine intervalIntegral.integral_congr fun lam _ ↦ ?_
    rw [← Complex.exp_conj]; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      map_natCast, neg_neg]
    have he : Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) *
        (Complex.exp (-Complex.I * (lam : ℂ) * (l : ℂ)) *
          Complex.exp (Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ))) =
        Complex.exp (Complex.I * (((t₀ - (l : ℤ) - (s₀ - (k : ℤ)) : ℤ) : ℂ)) * (lam : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -fTilde lam p q * he
  have hsumm : ∀ m p, Summable fun k : ℕ ↦ (g k : ℂ) • Y (m - (k : ℤ)) p := fun m p ↦ by
    rw [summable_iff_vanishing_norm]; intro ε hε
    obtain ⟨S₀, hS₀⟩ := (summable_iff_vanishing_norm.mp hg) (ε ^ 2 / C) (by positivity)
    refine ⟨S₀, fun S hdisj ↦ ?_⟩
    have hbd_S : ‖∑ k ∈ S, (g k : ℂ) • Y (m - (k : ℤ)) p‖ ^ 2 ≤ C * ∑ k ∈ S, (g k) ^ 2 := by
      have h1 := congrArg Complex.re (hfin S m m p p)
      simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re] at h1
      refine (h1 ▸ Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hu : MemLp (fun lam : ℝ ↦ ∑ k ∈ S, (g k : ℂ) *
          Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ))) 2 freqMeasure :=
        memLp2_freq_cont (by fun_prop)
      have hcs := (norm_inner_le_norm (𝕜 := ℂ) (hu.toLp _)
        ((memLp2_freq_mul_bdd hu (hw_mb m m p p).1 (hw_mb m m p p).2).toLp _)).trans
        (mul_le_mul_of_nonneg_left
          (norm_toLp_freq_mul_bdd_le hC.le hu (hw_mb m m p p).1 (hw_mb m m p p).2) (norm_nonneg _))
      refine (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq ?_
      rw [show (2 * Real.pi : ℝ)⁻¹ * (‖hu.toLp _‖ * (C * ‖hu.toLp _‖)) =
          C * ((2 * Real.pi : ℝ)⁻¹ * ‖hu.toLp _‖ ^ 2) by ring,
        l2_freq_norm_sq_eq, finset_parseval_exp]
    have h1 := hS₀ S hdisj
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    have hsq : ‖∑ k ∈ S, (g k : ℂ) • Y (m - (k : ℤ)) p‖ ^ 2 < ε ^ 2 :=
      hbd_S.trans_lt (by rwa [← lt_div_iff₀' hC])
    nlinarith [norm_nonneg (∑ k ∈ S, (g k : ℂ) • Y (m - (k : ℤ)) p)]
  refine ⟨hsumm, fun s₀ t₀ p q ↦ ?_⟩
  have hS_l2 := l2_freq_tendsto_of_int
    (fun N ↦ memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦ ∑ k ∈ Finset.range N,
      (g k : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)))) hΦ hL2
  have hlimL := ((hsumm s₀ q).hasSum.tendsto_sum_nat).inner (𝕜 := ℂ)
    ((hsumm t₀ p).hasSum.tendsto_sum_nat)
  have hlimR := (hS_l2.inner (𝕜 := ℂ) (l2_freq_tendsto_mul_bdd hC.le _ hΦ
    (hw_mb s₀ t₀ p q).1 (hw_mb s₀ t₀ p q).2 hS_l2)).const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  rw [tendsto_nhds_unique hlimL (hlimR.congr fun N ↦ (hfin (Finset.range N) s₀ t₀ p q).symm),
    l2_freq_inner_eq]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma inner_causalFilter_right
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) (X : ℤ → H) (m : ℤ) {g : ℕ → ℝ} {Φ ψ w : ℝ → ℂ} {C : ℝ}
    (hΦ : MemLp Φ 2 freqMeasure) (hψ : MemLp ψ 2 freqMeasure)
    (hwm : AEStronglyMeasurable w freqMeasure) (hwb : ∀ᵐ lam ∂freqMeasure, ‖w lam‖ ≤ C)
    (hX : ∀ l : ℕ, ⟪u, X (m - (l : ℤ))⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ lam in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (lam : ℂ) * (l : ℂ)) * (ψ lam * w lam))
    (hsum : Summable fun l : ℕ ↦ (g l : ℂ) • X (m - (l : ℤ)))
    (hL2 : Tendsto (fun N ↦ (2 * Real.pi : ℝ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        ‖(∑ l ∈ Finset.range N, (g l : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (l : ℂ))) -
          Φ lam‖ ^ 2) atTop (𝓝 0)) :
    ⟪u, ∑' l : ℕ, (g l : ℂ) • X (m - (l : ℤ))⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ lam in (-Real.pi)..Real.pi, Φ lam * (ψ lam * w lam) := by
  have hψw := memLp2_freq_mul_bdd hψ hwm hwb
  have hv : MemLp (fun lam ↦ starRingEnd ℂ (ψ lam * w lam)) 2 freqMeasure :=
    (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable hψw.aestronglyMeasurable)).mpr
      (((memLp_two_iff_integrable_sq_norm hψw.aestronglyMeasurable).mp hψw).congr
        (ae_of_all _ fun _ ↦ by simp))
  have hS_l2 := l2_freq_tendsto_of_int
    (fun N ↦ memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦ ∑ l ∈ Finset.range N,
      (g l : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (l : ℂ)))) hΦ hL2
  have hfin : ∀ N : ℕ, ⟪u, ∑ l ∈ Finset.range N, (g l : ℂ) • X (m - (l : ℤ))⟫_ℂ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ⟪hv.toLp _, (memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦
          ∑ l ∈ Finset.range N, (g l : ℂ) *
            Complex.exp (-Complex.I * (lam : ℂ) * (l : ℂ)))).toLp _⟫_ℂ := fun N ↦ by
    rw [toLp_exp_sum, inner_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_right, inner_smul_right, hX, expMode_def, l2_freq_inner_eq, mul_left_comm]
    congr 2; exact intervalIntegral.integral_congr fun _ _ ↦ by
      rw [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) hsum.hasSum.tendsto_sum_nat)
    (((tendsto_const_nhds.inner (𝕜 := ℂ) hS_l2).const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)).congr
      fun N ↦ (hfin N).symm), l2_freq_inner_eq]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- **Theorem 2.4 (`thm_frac`, stationarity & spectral density)**: if $D_\nu < 1/2$ for all
$\nu \in \mathcal{M}$ and $Y$ is stationary with bounded PSD spectral density
$\widetilde{f}_{\overline{1}}$, then $X = \mathrm{fracCausalFilter}\,s\,D\,Y$ converges
unconditionally, is Hilbert stationary with density
$|\chi_{\overline{1}}^{(D)}(e^{-i\lambda})|^{-2}\widetilde{f}_{\overline{1}}(\lambda)$, and
$f(\lambda) = \mathrm{fmSpectralDensity}\,R\,s\,D\,\widetilde{f}_{\overline{1}}\,\lambda$ is
entrywise integrable on $[-\pi, \pi]$, PSD a.e., and satisfies the weight cancellation identity. -/
theorem thm_frac_stationary_spectralDensity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r T : ℕ} (R : Fin (r + 1) → ℕ) {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) (hD : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν < 1 / 2)
    (Y : ℤ → Fin T → H) (fTilde : ℝ → Matrix (Fin T) (Fin T) ℂ) {C : ℝ} (hC : 0 < C)
    (hf_meas : ∀ p q, AEStronglyMeasurable (fun lam ↦ fTilde lam p q) freqMeasure)
    (hf_psd : ∀ᵐ lam ∂freqMeasure, (fTilde lam).PosSemidef)
    (hf_bdd : ∀ᵐ lam ∂freqMeasure, ∀ p q, ‖fTilde lam p q‖ ≤ C)
    (hY_spec : ∀ s₀ t₀ : ℤ, ∀ p q : Fin T,
      ⟪Y s₀ q, Y t₀ p⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ)) * fTilde lam p q) :
    (∀ m p, Summable (fun k : ℕ ↦ (fracGPlus s D k : ℂ) • Y (m - (k : ℤ)) p)) ∧
    ProbabilityTheory.IsHilbertStationary (fracCausalFilter s D Y) ∧
    (∀ s₀ t₀ : ℤ, ∀ p q : Fin T,
      ⟪fracCausalFilter s D Y s₀ q, fracCausalFilter s D Y t₀ p⟫_ℂ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ)) *
            ((fracTransferSqInv s D lam : ℂ) * fTilde lam p q)) ∧
    (∀ p q, IntegrableOn (fun lam ↦ fmSpectralDensity R s D fTilde lam p q)
      (Set.Icc (-Real.pi) Real.pi) volume) ∧
    (∀ᵐ lam ∂freqMeasure, (fmSpectralDensity R s D fTilde lam).PosSemidef) ∧
    (∀ᵐ lam ∂freqMeasure,
      ((gmSpectralWeight R s (fun _ ↦ 1) lam : ℝ) : ℂ) • fmSpectralDensity R s D fTilde lam =
        ((fracTransferSqInv s D lam : ℝ) : ℂ) • fTilde lam) := by
  have hconv := spectral_filter_convergence Y fTilde hC hf_meas hf_bdd hY_spec
    (summable_sq_fracGPlus hs D hD) (memLp_fracBoundaryTransfer hs D hD)
    (tendsto_integral_norm_sq_fracGPlus_sub_boundary hs D hD)
  have hX_spec : ∀ s₀ t₀ : ℤ, ∀ p q : Fin T,
      ⟪fracCausalFilter s D Y s₀ q, fracCausalFilter s D Y t₀ p⟫_ℂ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ)) *
            ((fracTransferSqInv s D lam : ℂ) * fTilde lam p q) := fun s₀ t₀ p q ↦ by
    rw [fracCausalFilter_apply, fracCausalFilter_apply, hconv.2 s₀ t₀ p q]
    congr 1; refine intervalIntegral.integral_congr fun lam _ ↦ ?_
    rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj', ← Complex.ofReal_pow,
      norm_sq_fracBoundaryTransfer]; ring
  obtain ⟨M, hMpos, hMbound⟩ := gmBeta_div_gmFreqChar_bounded (R := R) hs
  refine ⟨hconv.1, ProbabilityTheory.isHilbertStationary_iff.mpr fun t s₀ k p q ↦ by
      rw [hX_spec (s₀ + k) (t + k), hX_spec s₀ t, show (t + k) - (s₀ + k) = t - s₀ by omega],
    hX_spec, fun p q ↦ ?_, hf_psd.mono fun lam hpsd ↦ hpsd.smul (Complex.zero_le_real.mpr
      (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (fracTransferSqInv_nonneg s D lam))), ?_⟩
  · refine ((integrableOn_fracTransferSqInv hs D hD).const_mul (M * C)).mono'
      ((Complex.continuous_ofReal.measurable.comp
        ((((continuous_gmBeta R s).norm.pow 2).measurable.div
          ((continuous_gmFreqChar R s (fun _ ↦ 1)).norm.pow 2).measurable).mul
          (Finset.measurable_prod _ fun _ _ ↦
            Measurable.pow_const (by fun_prop) _))).aestronglyMeasurable.mul (hf_meas p q)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_bdd] with lam hlam hbd
    simp only [fmSpectralDensity_def, Matrix.smul_apply, smul_eq_mul]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
      (div_nonneg (sq_nonneg _) (sq_nonneg _)) (fracTransferSqInv_nonneg s D lam))]
    nlinarith [mul_le_mul (hMbound lam hlam) (hbd p q) (norm_nonneg _) hMpos.le,
      fracTransferSqInv_nonneg s D lam]
  · let Z : Set ℝ := ⋃ j : Fin (r + 1), Set.range fun k : ℤ ↦ 2 * Real.pi * (k : ℝ) / (s j : ℝ)
    have hnull : ∀ᵐ lam ∂freqMeasure, lam ∉ Z := by
      rw [ae_iff]; simp only [not_not]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans
        ((Set.countable_iUnion fun _ ↦ Set.countable_range _).measure_zero volume).le) bot_le
    filter_upwards [hnull] with lam hnotZ
    have hbeta_ne : ‖gmBeta R s lam‖ ≠ 0 := by
      rw [norm_gmBeta_eq]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦
        pow_ne_zero _ (abs_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦
          hnotZ (Set.mem_iUnion.mpr ⟨j, k, heq.symm⟩)))
    have hfreq_ne : ‖gmFreqChar R s (fun _ ↦ 1) lam‖ ≠ 0 := by
      rw [gmFreqChar_def, norm_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      rw [norm_pow]; refine pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_))
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq.symm
      have him := congrArg Complex.im hk; simp at him
      have hsR : (s j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hs j).ne'
      exact hnotZ (Set.mem_iUnion.mpr ⟨j, -k, by push_cast; field_simp [hsR]; linarith⟩)
    rw [fmSpectralDensity_def, gmSpectralWeight_def, smul_smul, ← Complex.ofReal_mul]
    congr 2; field_simp [hbeta_ne, hfreq_ne]

/-- **Theorem 2.4 (`thm_frac`, invertibility)**: if $-1/2 < D_\nu \le 0$ for all
$\nu \in \mathcal{M}$, then $|\chi_{\overline{1}}^{(D)}(e^{-i\lambda})|^2$ is integrable,
$G^-_{k^*} \in \ell^2(\mathbb{N})$, and $\sum_{l=0}^{\infty} G^-_{k^*}(l)\,X(m - l) = Y(m)$
unconditionally in $H$ for $X = \mathrm{fracCausalFilter}\,s\,D\,Y$. -/
theorem thm_frac_invertible
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r T : ℕ} {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j) (D : Fin (r + 1) → ℝ)
    (hDlo : ∀ ν ∈ seasonalFreqUnion s, -(1 / 2 : ℝ) < combinedFracOrder s D ν)
    (hDhi : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν ≤ 0)
    (Y : ℤ → Fin T → H) (fTilde : ℝ → Matrix (Fin T) (Fin T) ℂ) {C : ℝ} (hC : 0 < C)
    (hf_meas : ∀ p q, AEStronglyMeasurable (fun lam ↦ fTilde lam p q) freqMeasure)
    (hf_psd : ∀ᵐ lam ∂freqMeasure, (fTilde lam).PosSemidef)
    (hf_bdd : ∀ᵐ lam ∂freqMeasure, ∀ p q, ‖fTilde lam p q‖ ≤ C)
    (hY_spec : ∀ s₀ t₀ : ℤ, ∀ p q : Fin T,
      ⟪Y s₀ q, Y t₀ p⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ)) * fTilde lam p q) :
    IntegrableOn (fracTransferSqInv s (-D)) (Set.Icc (-Real.pi) Real.pi) volume ∧
    Summable (fun m : ℕ ↦ (fracGMinus s D m) ^ 2) ∧
    (∀ m p, HasSum (fun l : ℕ ↦ (fracGMinus s D l : ℂ) •
        fracCausalFilter s D Y (m - (l : ℤ)) p) (Y m p)) := by
  refine ⟨integrableOn_fracTransferSqInv_neg hs D hDlo, summable_sq_fracGMinus hs D hDlo, ?_⟩
  have hDlt : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν < 1 / 2 := fun ν hν ↦
    lt_of_le_of_lt (hDhi ν hν) (by norm_num)
  have hDneg : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s (-D) ν < 1 / 2 := fun ν hν ↦ by
    rw [combinedFracOrder_neg]; linarith [hDlo ν hν]
  have hX := thm_frac_stationary_spectralDensity (fun _ ↦ 0) hs D hDlt Y fTilde hC
    hf_meas hf_psd hf_bdd hY_spec
  set B : ℝ := ∏ ν ∈ seasonalFreqUnion s, (4 : ℝ) ^ (-2 * adjustedFracOrder s D ν)
  have hBpos : 0 < B := Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _
  have hBbound : ∀ lam : ℝ, fracTransferSqInv s D lam ≤ B := fun lam ↦ by
    rw [fracTransferSqInv_eq_prod_cos]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun ν hν ↦ ?_
    have hexp : 0 ≤ -2 * adjustedFracOrder s D ν := by
      rw [adjustedFracOrder_def]; split_ifs <;> linarith [hDhi ν hν]
    have htri := abs_sub_le (Real.cos lam) 0 (Real.cos ν)
    rw [sub_zero, zero_sub, abs_neg] at htri
    exact Real.rpow_le_rpow (by positivity)
      (by linarith [Real.abs_cos_le_one lam, Real.abs_cos_le_one ν]) hexp
  have hm_sq : Measurable (fun lam : ℝ ↦ (fracTransferSqInv s D lam : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Finset.measurable_prod _ fun _ _ ↦ Measurable.pow_const (by fun_prop) _)
  have hZ := thm_frac_stationary_spectralDensity (fun _ ↦ 0) hs (-D) hDneg
    (fracCausalFilter s D Y) (fun lam ↦ ((fracTransferSqInv s D lam : ℝ) : ℂ) • fTilde lam)
    (mul_pos hBpos hC) (fun p q ↦ hm_sq.aestronglyMeasurable.mul (hf_meas p q))
    (hf_psd.mono fun lam hpsd ↦
      hpsd.smul (Complex.zero_le_real.mpr (fracTransferSqInv_nonneg s D lam)))
    (hf_bdd.mono fun lam hbd p q ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (fracTransferSqInv_nonneg s D lam)]
      exact mul_le_mul (hBbound lam) (hbd p q) (norm_nonneg _) hBpos.le)
    (fun s₀ t₀ p q ↦ by simpa [Matrix.smul_apply, smul_eq_mul] using hX.2.2.1 s₀ t₀ p q)
  intro m p
  have hZ_summ : Summable (fun l : ℕ ↦ (fracGMinus s D l : ℂ) •
      fracCausalFilter s D Y (m - (l : ℤ)) p) := by
    simpa [fracGMinus_eq_fracGPlus_neg] using hZ.1 m p
  suffices hEq : fracCausalFilter s (-D) (fracCausalFilter s D Y) m p = Y m p by
    have hs' := hZ_summ.hasSum; rw [fracCausalFilter_apply] at hEq
    rwa [show (∑' l : ℕ, (fracGMinus s D l : ℂ) • fracCausalFilter s D Y (m - (l : ℤ)) p) =
      Y m p from (tsum_congr fun l ↦ by rw [fracGMinus_eq_fracGPlus_neg]).trans hEq] at hs'
  have hZ_norm : ⟪fracCausalFilter s (-D) (fracCausalFilter s D Y) m p,
      fracCausalFilter s (-D) (fracCausalFilter s D Y) m p⟫_ℂ = ⟪Y m p, Y m p⟫_ℂ := by
    rw [hZ.2.2.1 m m p p, hY_spec m m p p]; congr 1
    rw [intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_of_le hpi_le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
      (ae_cos_ne_seasonalFreqUnion hs)] with lam hlam
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
    have hmul1 : (fracTransferSqInv s (-D) lam : ℂ) * (fracTransferSqInv s D lam : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← norm_sq_fracBoundaryTransfer, ← norm_sq_fracBoundaryTransfer,
        ← mul_pow, ← norm_mul, mul_comm, fracBoundaryTransfer_mul_neg s D hlam, norm_one, one_pow,
        Complex.ofReal_one]
    linear_combination Complex.exp (Complex.I * (((m - m : ℤ) : ℂ)) * (lam : ℂ)) *
      fTilde lam p p * hmul1
  have hYX : ∀ l : ℕ, ⟪Y m p, fracCausalFilter s D Y (m - (l : ℤ)) p⟫_ℂ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (lam : ℂ) * (l : ℂ)) *
          (fracBoundaryTransfer s D lam * fTilde lam p p) := fun l ↦ by
    have h := inner_causalFilter_right (Y m p) (fun t ↦ Y t p) (m - (l : ℤ))
      (memLp_fracBoundaryTransfer hs D hDlt)
      (memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦
        Complex.exp (-Complex.I * (lam : ℂ) * (l : ℂ)))) (hf_meas p p)
      (hf_bdd.mono fun _ h ↦ h p p) (fun k ↦ by
        rw [hY_spec]; congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by
          rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)
      (hX.1 (m - (l : ℤ)) p) (tendsto_integral_norm_sq_fracGPlus_sub_boundary hs D hDlt)
    rw [fracCausalFilter_apply, h]; congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hYZ : ⟪Y m p, fracCausalFilter s (-D) (fracCausalFilter s D Y) m p⟫_ℂ =
      ⟪Y m p, Y m p⟫_ℂ := by
    have h := inner_causalFilter_right (Y m p) (fun t ↦ fracCausalFilter s D Y t p) m
      (memLp_fracBoundaryTransfer hs (-D) hDneg) (memLp_fracBoundaryTransfer hs D hDlt)
      (hf_meas p p) (hf_bdd.mono fun _ h ↦ h p p) hYX (hZ.1 m p)
      (tendsto_integral_norm_sq_fracGPlus_sub_boundary hs (-D) hDneg)
    rw [fracCausalFilter_apply, h, hY_spec m m p p]; congr 1
    rw [intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_of_le hpi_le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
      (ae_cos_ne_seasonalFreqUnion hs)] with lam hlam
    rw [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, ← mul_assoc,
      mul_comm (fracBoundaryTransfer s (-D) lam), fracBoundaryTransfer_mul_neg s D hlam, one_mul]
  have hzero : ‖fracCausalFilter s (-D) (fracCausalFilter s D Y) m p - Y m p‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    have h1 := congrArg Complex.re hZ_norm; have h2 := congrArg Complex.re hYZ
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h1 h2
    have h3 : RCLike.re (⟪fracCausalFilter s (-D) (fracCausalFilter s D Y) m p, Y m p⟫_ℂ) =
        ‖Y m p‖ ^ 2 := by rw [← inner_conj_symm, RCLike.conj_re]; exact h2
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- **Theorem 2.4 (`thm_frac`, unified statement)**: under $-1/2 < D_\nu < 1/2$ for all
$\nu \in \mathcal{M}$, the causal fractional filter $X = \mathrm{fracCausalFilter}\,s\,D\,Y$ is
Hilbert stationary with spectral density `fmSpectralDensity R s D fTilde`, the transfer weight
$|\chi_{\overline{1}}^{(D)}(e^{-i\lambda})|^{-2}$ is the radial Abel limit of
$\|\sum_m G^+_{k^*}(m) (\rho e^{-i\lambda})^m\|^2$, long memory ($D_{\nu_0} > 0$) produces a
spectral pole at $\nu_0$, and $D_\nu \le 0$ ensures unconditional causal invertibility via
$G^-_{k^*}$. -/
theorem thm_frac
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r T : ℕ} (R : Fin (r + 1) → ℕ) {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j) (D : Fin (r + 1) → ℝ)
    (hDlo : ∀ ν ∈ seasonalFreqUnion s, -(1 / 2 : ℝ) < combinedFracOrder s D ν)
    (hDhi : ∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν < 1 / 2)
    (Y : ℤ → Fin T → H) (fTilde : ℝ → Matrix (Fin T) (Fin T) ℂ) {C : ℝ} (hC : 0 < C)
    (hf_meas : ∀ p q, AEStronglyMeasurable (fun lam ↦ fTilde lam p q) freqMeasure)
    (hf_psd : ∀ᵐ lam ∂freqMeasure, (fTilde lam).PosSemidef)
    (hf_bdd : ∀ᵐ lam ∂freqMeasure, ∀ p q, ‖fTilde lam p q‖ ≤ C)
    (hY_spec : ∀ s₀ t₀ : ℤ, ∀ p q : Fin T,
      ⟪Y s₀ q, Y t₀ p⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (((t₀ - s₀ : ℤ) : ℂ)) * (lam : ℂ)) * fTilde lam p q) :
    ProbabilityTheory.IsHilbertStationary (fracCausalFilter s D Y) ∧
    (∀ p q, IntegrableOn (fun lam ↦ fmSpectralDensity R s D fTilde lam p q)
      (Set.Icc (-Real.pi) Real.pi) volume) ∧
    (∀ᵐ lam ∂freqMeasure,
      ((gmSpectralWeight R s (fun _ ↦ 1) lam : ℝ) : ℂ) • fmSpectralDensity R s D fTilde lam =
        ((fracTransferSqInv s D lam : ℝ) : ℂ) • fTilde lam) ∧
    (∀ lam : ℝ, (∀ ν ∈ seasonalFreqUnion s, Real.cos lam ≠ Real.cos ν) →
      Tendsto (fun ρ : ℝ ↦ ‖∑' m : ℕ, (fracGPlus s D m : ℂ) *
          ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ m‖ ^ 2)
        (𝓝[<] 1) (𝓝 (fracTransferSqInv s D lam))) ∧
    (∀ ν₀ ∈ seasonalFreqUnion s, 0 < combinedFracOrder s D ν₀ →
      Tendsto (fracTransferSqInv s D) (𝓝[≠] ν₀) atTop) ∧
    ((∀ ν ∈ seasonalFreqUnion s, combinedFracOrder s D ν ≤ 0) →
      ∀ m p, HasSum (fun l : ℕ ↦ (fracGMinus s D l : ℂ) •
        fracCausalFilter s D Y (m - (l : ℤ)) p) (Y m p)) := by
  have hst := thm_frac_stationary_spectralDensity R hs D hDhi Y fTilde hC
    hf_meas hf_psd hf_bdd hY_spec
  exact ⟨hst.2.1, hst.2.2.2.1, hst.2.2.2.2.2,
    fun _ hlam ↦ tendsto_norm_sq_fracGPlus_radial s D hlam,
    fun _ hν₀ hpos ↦ tendsto_fracTransferSqInv_atTop hs D hν₀ hpos,
    fun hle ↦ (thm_frac_invertible hs D hDlo hle Y fTilde hC hf_meas hf_psd hf_bdd hY_spec).2.2⟩
end TheoremFrac

/-! ### Section 5: Concrete Non-Vacuity Witness -/
section Witness
/-- Concrete non-vacuity witness for Theorem 2.4 (`thm_frac`): $r = 1$, $s = (1, 2)$,
$D = (1/8, 1/8)$, giving $\mathcal{M} = \{0, \pi\}$, $D_0 = 1/4 \in (0, 1/2)$,
$D_\pi = 1/8 \in (0, 1/2)$, long memory at $\nu = 0$, $G^+, G^- \in \ell^2$, and a genuine
Hilbert-space white-noise sequence in $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem exists_thm_frac_witness :
    ∃ (s : Fin 2 → ℕ) (D : Fin 2 → ℝ),
      (∀ j, 0 < s j) ∧ seasonalFreqUnion s = {0, Real.pi} ∧
      combinedFracOrder s D 0 = 1 / 4 ∧ combinedFracOrder s D Real.pi = 1 / 8 ∧
      (∀ ν ∈ seasonalFreqUnion s, -(1 / 2 : ℝ) < combinedFracOrder s D ν ∧
        combinedFracOrder s D ν < 1 / 2) ∧
      IntegrableOn (fracTransferSqInv s D) (Set.Icc (-Real.pi) Real.pi) volume ∧
      Summable (fun m : ℕ ↦ (fracGPlus s D m) ^ 2) ∧
      Summable (fun m : ℕ ↦ (fracGMinus s D m) ^ 2) ∧
      Tendsto (fracTransferSqInv s D) (𝓝[≠] (0 : ℝ)) atTop ∧
      (∃ (Y : ℤ → Fin 1 → lp (fun _ : ℤ ↦ ℂ) 2),
        ProbabilityTheory.IsHilbertStationary (fracCausalFilter s D Y)) := by
  let s : Fin 2 → ℕ := ![1, 2]; let D : Fin 2 → ℝ := ![1 / 8, 1 / 8]
  have hs : ∀ j : Fin 2, 0 < s j := fun j ↦ by fin_cases j <;> simp [s]
  have hM : seasonalFreqUnion s = {0, Real.pi} := by
    ext ν; rw [mem_seasonalFreqUnion_iff, Fin.exists_fin_two]
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, seasonalFreqSet_one,
      seasonalFreqSet_two, Finset.mem_singleton, Finset.mem_insert]; tauto
  have hD0 : combinedFracOrder s D 0 = 1 / 4 := by
    rw [combinedFracOrder_zero, Fin.sum_univ_two]; norm_num [D]
  have hDpi : combinedFracOrder s D Real.pi = 1 / 8 := by
    rw [combinedFracOrder_def, Fin.sum_univ_two]
    simp only [s, D, Matrix.cons_val_zero, Matrix.cons_val_one, seasonalFreqSet_one,
      seasonalFreqSet_two, Finset.mem_singleton, Finset.mem_insert, Real.pi_ne_zero,
      ↓reduceIte, or_true]; norm_num
  have hDb : ∀ ν ∈ seasonalFreqUnion s, -(1 / 2 : ℝ) < combinedFracOrder s D ν ∧
      combinedFracOrder s D ν < 1 / 2 := fun ν hν ↦ by
    rw [hM, Finset.mem_insert, Finset.mem_singleton] at hν
    rcases hν with rfl | rfl <;> [rw [hD0]; rw [hDpi]] <;> constructor <;> norm_num
  let Y : ℤ → Fin 1 → lp (fun _ : ℤ ↦ ℂ) 2 := fun m _ ↦ lp.single 2 m (1 : ℂ)
  have hthm := thm_frac_stationary_spectralDensity (fun _ ↦ 0) hs D (fun ν hν ↦ (hDb ν hν).2)
    Y (fun _ ↦ 1) (C := 1) one_pos (fun _ _ ↦ aestronglyMeasurable_const)
    (ae_of_all _ fun _ ↦ Matrix.PosSemidef.one)
    (ae_of_all _ fun _ p q ↦ by fin_cases p; fin_cases q; simp) fun s₀ t₀ p q ↦ by
      fin_cases p; fin_cases q
      simp only [Y, lp.inner_single_left, lp.single_apply, Matrix.one_apply_eq, mul_one,
        integral_exp_int_orthog]
      by_cases hst : t₀ = s₀
      · subst hst; simp only [sub_self, ↓reduceIte, Pi.single_eq_same, RCLike.inner_apply, map_one,
          mul_one]
        rw [show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          inv_mul_cancel₀ h2pi_ne]
      · simp [hst, show t₀ - s₀ ≠ 0 by omega]
  exact ⟨s, D, hs, hM, hD0, hDpi, hDb,
    integrableOn_fracTransferSqInv hs D (fun ν hν ↦ (hDb ν hν).2),
    summable_sq_fracGPlus hs D (fun ν hν ↦ (hDb ν hν).2),
    summable_sq_fracGMinus hs D (fun ν hν ↦ (hDb ν hν).1),
    tendsto_fracTransferSqInv_atTop hs D (zero_mem_seasonalFreqUnion s) (by rw [hD0]; norm_num),
    ⟨Y, hthm.2.1⟩⟩
end Witness
end Papers.arxiv_2511_04905
