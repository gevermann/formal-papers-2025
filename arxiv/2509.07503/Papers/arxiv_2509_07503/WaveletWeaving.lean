module

public import Papers.arxiv_2509_07503.InformationPackets
public import Papers.arxiv_2509_07503.WaveletCriterion

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Wavelet Weaving of Information Packets

Formalization of wavelet weaving theorems for information packets in $L^2(\mathbb{R}, \mathbb{C})$:
wavelet scale subspaces
$V_j := \overline{\mathrm{span}}\{D_{a^j} T_{kb}\psi\}_{k \in \mathbb{Z}}$,
the irregular modulated-shift wavelet frame theorem, splitting of compactly supported
frequency-vanishing wavelet systems into $N$ woven information packets for every $N \ge 1$, the
universal-$N$ wavelet splitting property for a single fixed wavelet frame, and an explicit
bandlimited wavelet witness satisfying all hypotheses simultaneously.

## Main declarations

- Wavelet scale subspaces: `waveletScaleSubspace`, `waveletScaleSubspace_def`,
  `toSubmodule_waveletScaleSubspace`, `mem_waveletScaleSubspace_iff`,
  `waveletScaleLp_translateLp_mem_waveletScaleSubspace`,
  `waveletScaleSubspace_eq_closure_span_waveletSystemLp`.
- Irregular modulated-shift wavelet frame theorem: `isHilbertFrame_irregWaveletSystemLp_mod_shift`,
  `isHilbertFrame_wovenWaveletSystemLp`.
- Woven information packets from wavelet systems:
  `isInformationPacket_waveletScaleSubspace_arithProg`,
  `areWovenInformationPackets_waveletScaleSubspace`,
  `isHilbertFrame_waveletSystemLp_of_fourierBounds`,
  `forall_pos_areWovenInformationPackets_waveletScaleSubspace`,
  `areWovenInformationPackets_waveletScaleSubspace_of_fourier`.
- Concrete bandlimited wavelet witness: `memLp_linearBandlimitedHat`, `linearBandlimitedWaveletLp`,
  `linearBandlimitedWaveletLp_def`, `coeFn_fourierTransform_linearBandlimitedWaveletLp`,
  `linearBandlimitedWaveletLp_ne_zero`, `isHilbertFrame_wovenWaveletSystemLp_linearBandlimited`,
  `areWovenInformationPackets_linearBandlimitedWaveletLp`.

## Source correspondence

From `2025Wavelets-arXive-Version.tex` (`arXiv:2509.07503v1`,
Section 3 `\label{251901s}`):

- `\label{240908ag}` (Equation (3.3), line 861): `waveletScaleSubspace`.
- `\label{240908b}`, `\label{232412b}` (Proposition 3.4, lines 872–933):
  `isHilbertFrame_wovenWaveletSystemLp`, `isHilbertFrame_irregWaveletSystemLp_mod_shift`.
- `\label{251901p}` (Equation (3.5), line 946):
  `isInformationPacket_waveletScaleSubspace_arithProg`.
- `\label{251701f}`, `\label{232412ba}` (Theorem 3.3, lines 847–865 & 936–952):
  `areWovenInformationPackets_waveletScaleSubspace`,
  `areWovenInformationPackets_waveletScaleSubspace_of_fourier`.
- Remark 3.6(i) (lines 1004–1006, universal-$N$ wavelet splitting):
  `isHilbertFrame_waveletSystemLp_of_fourierBounds`,
  `forall_pos_areWovenInformationPackets_waveletScaleSubspace`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_07503

public section
noncomputable section

open MeasureTheory Set Filter Topology Gabor InnerProductSpace
open scoped ENNReal NNReal FourierTransform InnerProductSpace

/-! ### Wavelet scale subspaces -/

/-- The closed wavelet scale subspace
`V_j = closure (span {D_{a ^ j} T_{k b} ψ | k ∈ ℤ})` in `L²(ℝ, ℂ)`. -/
def waveletScaleSubspace (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) (ha : 0 < a) (b : ℝ)
    (j : ℤ) : ClosedSubmodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℂ (Set.range fun k : ℤ ↦
    waveletScaleLp (a ^ j) (zpow_pos ha j) (translateLp ((k : ℝ) * b) ψ))).closure

/-- Definitional equation for `waveletScaleSubspace`. -/
theorem waveletScaleSubspace_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) (ha : 0 < a) (b : ℝ)
    (j : ℤ) :
    waveletScaleSubspace ψ a ha b j =
      (Submodule.span ℂ (Set.range fun k : ℤ ↦
        waveletScaleLp (a ^ j) (zpow_pos ha j) (translateLp ((k : ℝ) * b) ψ))).closure := by
  rfl

/-- Underlying submodule of `waveletScaleSubspace ψ a ha b j`. -/
theorem toSubmodule_waveletScaleSubspace (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) (ha : 0 < a)
    (b : ℝ) (j : ℤ) :
    (waveletScaleSubspace ψ a ha b j).toSubmodule =
      (Submodule.span ℂ (Set.range fun k : ℤ ↦
        waveletScaleLp (a ^ j) (zpow_pos ha j)
          (translateLp ((k : ℝ) * b) ψ))).topologicalClosure := by
  rfl

/-- Membership characterization for `waveletScaleSubspace ψ a ha b j`. -/
theorem mem_waveletScaleSubspace_iff (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) (ha : 0 < a)
    (b : ℝ) (j : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ waveletScaleSubspace ψ a ha b j ↔
      f ∈ (Submodule.span ℂ (Set.range fun k : ℤ ↦
        waveletScaleLp (a ^ j) (zpow_pos ha j)
          (translateLp ((k : ℝ) * b) ψ))).topologicalClosure := by
  rfl

/-- Every scaled and translated generator `D_{a ^ j} (T_{k b} ψ)` lies in
`waveletScaleSubspace ψ a ha b j`. -/
theorem waveletScaleLp_translateLp_mem_waveletScaleSubspace (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (a : ℝ) (ha : 0 < a) (b : ℝ) (j k : ℤ) :
    waveletScaleLp (a ^ j) (zpow_pos ha j) (translateLp ((k : ℝ) * b) ψ) ∈
      waveletScaleSubspace ψ a ha b j :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Expresses `waveletScaleSubspace ψ a ha b j` as the closed linear span of the `j`-th fiber of
`waveletSystemLp ψ a ha b`. -/
theorem waveletScaleSubspace_eq_closure_span_waveletSystemLp (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (a : ℝ) (ha : 0 < a) (b : ℝ) (j : ℤ) :
    waveletScaleSubspace ψ a ha b j =
      (Submodule.span ℂ (Set.range fun k : ℤ ↦ waveletSystemLp ψ a ha b (j, k))).closure := by
  simp_rw [waveletSystemLp_apply]
  rfl

/-! ### Private analytic helpers for Proposition 3.4 -/

private lemma waveletScaleLp_congr_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (h : c₁ = c₂)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    waveletScaleLp c₁ hc₁ f = waveletScaleLp c₂ hc₂ f := by
  subst h
  rfl

private lemma qmp_div_pos {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun γ : ℝ ↦ γ / c) (volume : Measure ℝ) volume := by
  have h : (fun γ : ℝ ↦ γ / c) = fun γ : ℝ ↦ c⁻¹ • γ :=
    funext fun γ ↦ by rw [div_eq_inv_mul, smul_eq_mul]
  rw [h]
  exact Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc.ne')

private lemma qmp_div_add_pos {c d : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun γ : ℝ ↦ γ / c + d) (volume : Measure ℝ) volume :=
  (measurePreserving_add_right volume d).quasiMeasurePreserving.comp (qmp_div_pos hc)

private lemma ae_norm_le_of_memLp_top {φ : ℝ → ℂ} (hbdd : MemLp φ ∞ volume) :
    ∃ M : ℝ, 0 < M ∧ ∀ᵐ γ ∂volume, ‖φ γ‖ ≤ M := by
  have hlt : eLpNormEssSup φ volume < ⊤ := by
    have h := hbdd.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hbdd.aestronglyMeasurable] at h
  refine ⟨max 1 (eLpNormEssSup φ volume).toReal, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := volume)] with γ hγ
  have hle : ‖φ γ‖ ≤ (eLpNormEssSup φ volume).toReal := by
    rw [← ofReal_norm] at hγ
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hlt.ne hγ
  exact hle.trans (le_max_right _ _)

private lemma waveletOffDiagSum_eq_zero_ae_of_bandlimited {φ : ℝ → ℂ} {lam : ℤ → ℝ}
    (hlam : ∀ j, 0 < lam j) {u v b : ℝ} (huv : u < v) (hb : b ∈ Set.Ioc 0 (v - u)⁻¹)
    (hsupp : ∀ᵐ γ ∂volume, γ ∉ Set.Icc u v → φ γ = 0) :
    waveletOffDiagSum φ lam b =ᵐ[volume] 0 := by
  have h_inv_le : v - u ≤ b⁻¹ := (le_inv_comm₀ hb.1 (sub_pos.mpr huv)).mp hb.2
  have h_supp_j : ∀ j : ℤ, ∀ᵐ γ ∂volume, γ / lam j ∉ Set.Icc u v → φ (γ / lam j) = 0 :=
    fun j ↦ (qmp_div_pos (hlam j)).ae hsupp
  have h_ne_u : ∀ j : ℤ, ∀ᵐ γ ∂volume, γ / lam j ≠ u := fun j ↦
    (qmp_div_pos (hlam j)).ae (compl_mem_ae_iff.mpr (measure_singleton u))
  have h_ne_v : ∀ j : ℤ, ∀ᵐ γ ∂volume, γ / lam j ≠ v := fun j ↦
    (qmp_div_pos (hlam j)).ae (compl_mem_ae_iff.mpr (measure_singleton v))
  have h_supp_jk : ∀ p : {k : ℤ // k ≠ 0} × ℤ, ∀ᵐ γ ∂volume,
      γ / lam p.2 + (p.1.1 : ℝ) / b ∉ Set.Icc u v → φ (γ / lam p.2 + (p.1.1 : ℝ) / b) = 0 :=
    fun p ↦ (qmp_div_add_pos (hlam p.2)).ae hsupp
  filter_upwards [ae_all_iff.mpr h_supp_j, ae_all_iff.mpr h_ne_u, ae_all_iff.mpr h_ne_v,
    ae_all_iff.mpr h_supp_jk] with γ hsj hnu hnv hsjk
  rw [Pi.zero_apply, waveletOffDiagSum_apply]
  refine (tsum_congr fun k ↦ (tsum_congr fun j ↦ ?_).trans tsum_zero).trans tsum_zero
  set ω : ℝ := γ / lam j
  by_cases hω : ω ∈ Set.Icc u v
  · have hω_open : u < ω ∧ ω < v := ⟨lt_of_le_of_ne hω.1 (hnu j).symm,
      lt_of_le_of_ne hω.2 (hnv j)⟩
    have h_shift_not : ω + (k.1 : ℝ) / b ∉ Set.Icc u v := by
      intro hmem
      have hk0 : k.1 ≠ 0 := k.2
      have hbinv : 0 < b⁻¹ := inv_pos.mpr hb.1
      rcases (by omega : (1 : ℤ) ≤ k.1 ∨ k.1 ≤ -1) with hk | hk
      · have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk
        have hkb : v - u ≤ (k.1 : ℝ) / b := by
          rw [div_eq_mul_inv]
          exact h_inv_le.trans (le_mul_of_one_le_left hbinv.le hk1)
        linarith [hω_open.1, hmem.2]
      · have hk1 : (k.1 : ℝ) ≤ -1 := by exact_mod_cast hk
        have hkb : (k.1 : ℝ) / b ≤ -(v - u) := by
          rw [div_eq_mul_inv]
          have h1 : (k.1 : ℝ) * b⁻¹ ≤ (-1 : ℝ) * b⁻¹ := mul_le_mul_of_nonneg_right hk1 hbinv.le
          linarith
        linarith [hω_open.2, hmem.1]
    rw [hsjk (k, j) h_shift_not, mul_zero, eNorm_zero]
  · rw [hsj j hω, zero_mul, eNorm_zero]

private lemma exists_scale_window_of_nhds_zero {a : ℝ} (ha : 1 < a) {N : ℕ} (hN : 0 < N)
    {U : Set ℝ} (hU : U ∈ nhds (0 : ℝ)) (u v : ℝ) :
    ∃ (δ : ℝ) (J : ℤ) (K : ℕ), 0 < δ ∧ Set.Ioo (-δ) δ ⊆ U ∧
      a ^ ((N : ℤ) * J) < δ ∧ 0 < K ∧ max |u| |v| < a ^ ((N : ℤ) * (J + (K : ℤ) - 1)) := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hU
  have hδ_sub : Set.Ioo (-δ) δ ⊆ U := fun x hx ↦ hδ_ball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact abs_lt.mpr hx)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have haN_gt : (1 : ℝ) < a ^ N := one_lt_pow₀ ha hN.ne'
  have haN_pos : (0 : ℝ) < a ^ N := zero_lt_one.trans haN_gt
  let J : ℤ := ⌊Real.logb (a ^ N) (δ / 2)⌋
  have hJ_le : (a ^ N) ^ J ≤ δ / 2 := by
    rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le haN_gt (half_pos hδ_pos)]
    exact Int.floor_le _
  have haNJ_lt : a ^ ((N : ℤ) * J) < δ := by
    have hpow : a ^ ((N : ℤ) * J) = (a ^ N) ^ J := by
      rw [zpow_mul, zpow_natCast]
    rw [hpow]
    linarith [hJ_le, hδ_pos]
  have haNJ_pos : 0 < a ^ ((N : ℤ) * J) := zpow_pos ha0 _
  obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt ((max |u| |v|) / a ^ ((N : ℤ) * J)) haN_gt
  refine ⟨δ, J, K₀ + 1, hδ_pos, hδ_sub, haNJ_lt, Nat.succ_pos K₀, ?_⟩
  have h_exp : (N : ℤ) * (J + ((K₀ + 1 : ℕ) : ℤ) - 1) = (N : ℤ) * J + (N : ℤ) * (K₀ : ℤ) := by
    push_cast
    ring
  have hpow1 : a ^ ((N : ℤ) * J) = (a ^ N) ^ J := by rw [zpow_mul, zpow_natCast]
  have hpow2 : a ^ ((N : ℤ) * (K₀ : ℤ)) = (a ^ N) ^ K₀ := by
    rw [zpow_mul, zpow_natCast, zpow_natCast]
  rw [h_exp, zpow_add₀ ha0.ne', hpow1, hpow2]
  calc
    max |u| |v| = a ^ ((N : ℤ) * J) * (max |u| |v| / a ^ ((N : ℤ) * J)) := by
        field_simp [haNJ_pos.ne']
    _ < (a ^ N) ^ J * (a ^ N) ^ K₀ := by
        rw [← hpow1]
        exact mul_lt_mul_of_pos_left hK₀ haNJ_pos

private lemma exists_dyadic_band_of_ne_zero {a : ℝ} (ha : 1 < a) {N : ℕ} (hN : 0 < N)
    {γ : ℝ} (hγ : γ ≠ 0) :
    ∃ j₀ : ℤ, a ^ ((N : ℤ) * (j₀ - 1)) < |γ| ∧ |γ| ≤ a ^ ((N : ℤ) * j₀) := by
  have haN_gt : (1 : ℝ) < a ^ N := one_lt_pow₀ ha hN.ne'
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
  let j₀ : ℤ := ⌈Real.logb (a ^ N) |γ|⌉
  refine ⟨j₀, ?_, ?_⟩
  · have hpow : a ^ ((N : ℤ) * (j₀ - 1)) = (a ^ N) ^ (j₀ - 1 : ℤ) := by
      rw [zpow_mul, zpow_natCast]
    rw [hpow, ← Real.rpow_intCast, ← Real.lt_logb_iff_rpow_lt haN_gt hγ_pos, Int.cast_sub,
      Int.cast_one]
    exact sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
  · have hpow : a ^ ((N : ℤ) * j₀) = (a ^ N) ^ j₀ := by
      rw [zpow_mul, zpow_natCast]
    rw [hpow, ← Real.rpow_intCast, ← Real.logb_le_iff_le_rpow haN_gt hγ_pos]
    exact Int.le_ceil _

private lemma geometric_zpow_tail_summable (j_hi : ℤ) {c r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℤ ↦ if j_hi ≤ j then c * r ^ (j - j_hi).toNat else 0) ∧
      ∑' j : ℤ, (if j_hi ≤ j then c * r ^ (j - j_hi).toNat else 0) = c * (1 - r)⁻¹ := by
  let g : ℤ → ℝ := fun m ↦ if 0 ≤ m then c * r ^ m.toNat else 0
  have hg_nat : (fun n : ℕ ↦ g (n : ℤ)) = fun n : ℕ ↦ c * r ^ n := by
    funext n
    simp [g]
  have hg_neg : (fun n : ℕ ↦ g (-((n : ℤ) + 1))) = fun _ ↦ 0 := by
    funext n
    dsimp only [g]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hsum_nat : Summable (fun n : ℕ ↦ g (n : ℤ)) := by
    rw [hg_nat]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left c
  have hsum_neg : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) := by
    rw [hg_neg]
    exact summable_zero
  have hg_sum : Summable g := Summable.of_nat_of_neg_add_one hsum_nat hsum_neg
  have hg_tsum : ∑' m : ℤ, g m = c * (1 - r)⁻¹ := by
    rw [tsum_of_nat_of_neg_add_one hsum_nat hsum_neg, hg_nat, hg_neg, tsum_zero, add_zero,
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have heq : (fun j : ℤ ↦ if j_hi ≤ j then c * r ^ (j - j_hi).toNat else 0) ∘ Equiv.addLeft j_hi =
      g := by
    funext m
    dsimp only [Function.comp_apply, Equiv.coe_addLeft, g]
    simp only [le_add_iff_nonneg_right, add_sub_cancel_left]
  refine ⟨(Equiv.addLeft j_hi).summable_iff.mp (heq ▸ hg_sum), ?_⟩
  rw [← (Equiv.addLeft j_hi).tsum_eq
    (fun j : ℤ ↦ if j_hi ≤ j then c * r ^ (j - j_hi).toNat else 0)]
  change ∑' m : ℤ, ((fun j : ℤ ↦ if j_hi ≤ j then c * r ^ (j - j_hi).toNat else 0) ∘
    Equiv.addLeft j_hi) m = c * (1 - r)⁻¹
  rw [heq, hg_tsum]

private lemma waveletDiagSum_bounds_ae (ψhat : ℝ → ℂ) (hbdd : MemLp ψhat ∞ volume)
    {u v : ℝ} (hsupp : ∀ᵐ γ ∂volume, γ ∉ Set.Icc u v → ψhat γ = 0)
    {C D α β : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β)
    {U : Set ℝ} (hU : U ∈ nhds (0 : ℝ))
    (hU_bounds : ∀ᵐ γ ∂volume, γ ∈ U →
      C * |γ| ^ β ≤ ‖ψhat γ‖ ∧ ‖ψhat γ‖ ≤ D * |γ| ^ α)
    {a : ℝ} (ha : 1 < a) {N : ℕ} (hN : 0 < N) (ℓ : ℤ → Fin N) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ᵐ γ ∂volume,
        Summable (fun j : ℤ ↦ ‖ψhat (γ / a ^ ((N : ℤ) * j + ((ℓ j).1 : ℤ)))‖ ^ 2) ∧
        C₁ ≤ (∑' j : ℤ, ‖ψhat (γ / a ^ ((N : ℤ) * j + ((ℓ j).1 : ℤ)))‖ ^ 2) ∧
        (∑' j : ℤ, ‖ψhat (γ / a ^ ((N : ℤ) * j + ((ℓ j).1 : ℤ)))‖ ^ 2) ≤ C₂ := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  let lam : ℤ → ℝ := fun j ↦ a ^ ((N : ℤ) * j + ((ℓ j).1 : ℤ))
  have hlam : ∀ j, 0 < lam j := fun j ↦ zpow_pos ha0 _
  obtain ⟨M, hM, hM_ae⟩ := ae_norm_le_of_memLp_top hbdd
  obtain ⟨δ, J, K, hδ_pos, hδ_sub, haNJ_lt, hK_pos, hR_lt⟩ :=
    exists_scale_window_of_nhds_zero ha hN hU u v
  let r : ℝ := a ^ (-(2 * α * (N : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ha0 _
  have hr_lt_one : r < 1 := by
    have hneg : -(2 * α * (N : ℝ)) < 0 := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      nlinarith
    exact Real.rpow_lt_one_of_one_lt_of_neg ha hneg
  let c_tail : ℝ := D ^ 2 * (a ^ ((N : ℤ) * J)) ^ (2 * α)
  let C₁ : ℝ := (C * (a ^ ((N : ℤ) * J - 2 * (N : ℤ) + 1)) ^ β) ^ 2
  let C₂ : ℝ := max C₁ ((K : ℝ) * M ^ 2 + c_tail * (1 - r)⁻¹)
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, C₂, hC₁_pos, le_max_left _ _, ?_⟩
  have h_norm_j : ∀ j : ℤ, ∀ᵐ γ ∂volume, ‖ψhat (γ / lam j)‖ ≤ M :=
    fun j ↦ (qmp_div_pos (hlam j)).ae hM_ae
  have h_supp_j : ∀ j : ℤ, ∀ᵐ γ ∂volume, γ / lam j ∉ Set.Icc u v → ψhat (γ / lam j) = 0 :=
    fun j ↦ (qmp_div_pos (hlam j)).ae hsupp
  have h_U_j : ∀ j : ℤ, ∀ᵐ γ ∂volume,
      γ / lam j ∈ U → C * |γ / lam j| ^ β ≤ ‖ψhat (γ / lam j)‖ ∧ ‖ψhat (γ / lam j)‖ ≤
        D * |γ / lam j| ^ α :=
    fun j ↦ (qmp_div_pos (hlam j)).ae hU_bounds
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
    ae_all_iff.mpr h_norm_j, ae_all_iff.mpr h_supp_j, ae_all_iff.mpr h_U_j] with
    γ hγ0 hMγ hsγ hUγ
  obtain ⟨j₀, hj₀_low, hj₀_high⟩ := exists_dyadic_band_of_ne_zero ha hN hγ0
  let j_hi : ℤ := -J + j₀
  let j_lo : ℤ := -J + j₀ - (K : ℤ)
  have hj_U : ∀ j : ℤ, j_hi ≤ j → γ / lam j ∈ U := fun j hj ↦ by
    have hexp_le : (N : ℤ) * j_hi ≤ (N : ℤ) * j + ((ℓ j).1 : ℤ) := by
      have hℓ0 : (0 : ℤ) ≤ ((ℓ j).1 : ℤ) := Int.natCast_nonneg _
      have hN0 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
      nlinarith
    have hlam_ge : a ^ ((N : ℤ) * j_hi) ≤ lam j := zpow_le_zpow_right₀ ha.le hexp_le
    have hdiv_le : |γ / lam j| ≤ a ^ ((N : ℤ) * J) := by
      rw [abs_div, abs_of_pos (hlam j)]
      calc
        |γ| / lam j ≤ a ^ ((N : ℤ) * j₀) / a ^ ((N : ℤ) * j_hi) :=
          div_le_div₀ (zpow_pos ha0 _).le hj₀_high (zpow_pos ha0 _) hlam_ge
        _ = a ^ ((N : ℤ) * J) := by
          rw [← zpow_sub₀ ha0.ne']
          congr 1
          dsimp only [j_hi]
          ring
    have habs_lt : |γ / lam j| < δ := hdiv_le.trans_lt haNJ_lt
    exact hδ_sub (abs_lt.mp habs_lt)
  let f_mid : ℤ → ℝ := fun j ↦ if j ∈ Finset.Ico j_lo j_hi then M ^ 2 else 0
  let f_tail : ℤ → ℝ := fun j ↦ if j_hi ≤ j then c_tail * r ^ (j - j_hi).toNat else 0
  have hf_mid_sum : Summable f_mid ∧ ∑' j : ℤ, f_mid j = (K : ℝ) * M ^ 2 := by
    refine ⟨summable_of_ne_finset_zero (s := Finset.Ico j_lo j_hi) fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hj, ?_⟩
    rw [tsum_eq_sum (s := Finset.Ico j_lo j_hi) fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have hsum : ∑ j ∈ Finset.Ico j_lo j_hi, f_mid j =
        ∑ _ ∈ Finset.Ico j_lo j_hi, M ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h
    rw [hsum, Finset.sum_const, Int.card_Ico,
      show j_hi - j_lo = (K : ℤ) by dsimp [j_hi, j_lo]; ring, Int.toNat_natCast, nsmul_eq_mul]
  obtain ⟨hf_tail_sum, hf_tail_tsum⟩ :=
    geometric_zpow_tail_summable j_hi hr_pos.le hr_lt_one (c := c_tail)
  have hpt_le : ∀ j : ℤ, ‖ψhat (γ / lam j)‖ ^ 2 ≤ f_mid j + f_tail j := fun j ↦ by
    by_cases hj_lt_lo : j < j_lo
    · have hexp_le : (N : ℤ) * j + ((ℓ j).1 : ℤ) ≤ (N : ℤ) * j_lo := by
        have hℓ_lt : ((ℓ j).1 : ℤ) ≤ (N : ℤ) - 1 := by
          have : (ℓ j).1 < N := (ℓ j).2
          omega
        nlinarith
      have hlam_le : lam j ≤ a ^ ((N : ℤ) * j_lo) := zpow_le_zpow_right₀ ha.le hexp_le
      have hgt_R : max |u| |v| < |γ / lam j| := by
        rw [abs_div, abs_of_pos (hlam j)]
        have hdiv_ge : a ^ ((N : ℤ) * (J + (K : ℤ) - 1)) < |γ| / lam j := by
          have h1 : a ^ ((N : ℤ) * (j₀ - 1)) / a ^ ((N : ℤ) * j_lo) < |γ| / lam j := by
            have hlt1 : a ^ ((N : ℤ) * (j₀ - 1)) / lam j < |γ| / lam j :=
              div_lt_div_of_pos_right hj₀_low (hlam j)
            have hle2 : a ^ ((N : ℤ) * (j₀ - 1)) / a ^ ((N : ℤ) * j_lo) ≤
                a ^ ((N : ℤ) * (j₀ - 1)) / lam j :=
              div_le_div_of_nonneg_left (zpow_pos ha0 _).le (hlam j) hlam_le
            exact hle2.trans_lt hlt1
          refine h1.trans_eq' ?_
          rw [← zpow_sub₀ ha0.ne']
          congr 1
          dsimp only [j_lo]
          ring
        exact hR_lt.trans hdiv_ge
      have hnot : γ / lam j ∉ Set.Icc u v := fun hmem ↦ by
        have habs : |γ / lam j| ≤ max |u| |v| :=
          abs_le.mpr ⟨by linarith [hmem.1, neg_abs_le u, le_max_left |u| |v|],
            hmem.2.trans ((le_abs_self v).trans (le_max_right |u| |v|))⟩
        linarith
      rw [hsγ j hnot, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (by dsimp [f_mid]; split_ifs <;> positivity)
        (by dsimp [f_tail]; split_ifs <;> positivity)
    · have hj_ge_lo : j_lo ≤ j := le_of_not_gt hj_lt_lo
      by_cases hj_ge_hi : j_hi ≤ j
      · have hU_bd := (hUγ j (hj_U j hj_ge_hi)).2
        have hm_eq : j₀ - j = J - ((j - j_hi).toNat : ℤ) := by
          dsimp only [j_hi]
          omega
        have hlam_ge : a ^ ((N : ℤ) * j) ≤ lam j :=
          zpow_le_zpow_right₀ ha.le (le_add_of_nonneg_right (Int.natCast_nonneg _))
        have hdiv_le :
            |γ / lam j| ≤ a ^ ((N : ℤ) * J) * a ^ (-((N : ℤ) * ((j - j_hi).toNat : ℤ))) := by
          rw [abs_div, abs_of_pos (hlam j)]
          calc
            |γ| / lam j ≤ a ^ ((N : ℤ) * j₀) / a ^ ((N : ℤ) * j) :=
              div_le_div₀ (zpow_pos ha0 _).le hj₀_high (zpow_pos ha0 _) hlam_ge
            _ = a ^ ((N : ℤ) * J - (N : ℤ) * ((j - j_hi).toNat : ℤ)) := by
              rw [← zpow_sub₀ ha0.ne']
              congr 1
              calc
                (N : ℤ) * j₀ - (N : ℤ) * j = (N : ℤ) * (j₀ - j) := by ring
                _ = (N : ℤ) * (J - ((j - j_hi).toNat : ℤ)) := by rw [hm_eq]
                _ = (N : ℤ) * J - (N : ℤ) * ((j - j_hi).toNat : ℤ) := by ring
            _ = a ^ ((N : ℤ) * J) * a ^ (-((N : ℤ) * ((j - j_hi).toNat : ℤ))) := by
              rw [sub_eq_add_neg, zpow_add₀ ha0.ne']
        have h_pow_le : |γ / lam j| ^ α ≤
            (a ^ ((N : ℤ) * J)) ^ α * (a ^ (-(α * (N : ℝ)))) ^ (j - j_hi).toNat := by
          have h1 : |γ / lam j| ^ α ≤
              (a ^ ((N : ℤ) * J) * a ^ (-((N : ℤ) * ((j - j_hi).toNat : ℤ)))) ^ α :=
            Real.rpow_le_rpow (abs_nonneg _) hdiv_le hα.le
          refine h1.trans_eq ?_
          rw [Real.mul_rpow (zpow_pos ha0 _).le (zpow_pos ha0 _).le]
          congr 1
          rw [← Real.rpow_intCast a (-((N : ℤ) * ((j - j_hi).toNat : ℤ))),
            ← Real.rpow_mul ha0.le, ← Real.rpow_natCast (a ^ (-(α * (N : ℝ)))) _,
            ← Real.rpow_mul ha0.le]
          congr 1
          push_cast
          ring
        have hsq_le : ‖ψhat (γ / lam j)‖ ^ 2 ≤ c_tail * r ^ (j - j_hi).toNat := by
          have hsq1 : ‖ψhat (γ / lam j)‖ ^ 2 ≤ (D * |γ / lam j| ^ α) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hU_bd 2
          have hsq2 : (D * |γ / lam j| ^ α) ^ 2 ≤
              (D * ((a ^ ((N : ℤ) * J)) ^ α *
                (a ^ (-(α * (N : ℝ)))) ^ (j - j_hi).toNat)) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            exact mul_le_mul_of_nonneg_left h_pow_le hD.le
          have h_aJ : ((a ^ ((N : ℤ) * J)) ^ α) ^ 2 = (a ^ ((N : ℤ) * J)) ^ (2 * α) := by
            rw [← Real.rpow_natCast ((a ^ ((N : ℤ) * J)) ^ α) 2,
              ← Real.rpow_mul (zpow_pos ha0 _).le]
            congr 1
            norm_num
            ring
          have h_ar : ((a ^ (-(α * (N : ℝ)))) ^ (j - j_hi).toNat) ^ 2 =
              r ^ (j - j_hi).toNat := by
            dsimp only [r]
            rw [← pow_mul, mul_comm (j - j_hi).toNat 2, pow_mul,
              ← Real.rpow_natCast (a ^ (-(α * (N : ℝ)))) 2, ← Real.rpow_mul ha0.le]
            congr 2
            norm_num
            ring
          refine hsq1.trans (hsq2.trans_eq ?_)
          dsimp only [c_tail]
          rw [mul_pow, mul_pow, h_aJ, h_ar, mul_assoc]
        have htail_eq : f_tail j = c_tail * r ^ (j - j_hi).toNat :=
          ite_eq_left_iff.mpr fun h ↦ absurd hj_ge_hi h
        have hmid_nn : 0 ≤ f_mid j := by dsimp [f_mid]; split_ifs <;> positivity
        linarith
      · have hj_lt_hi : j < j_hi := lt_of_not_ge hj_ge_hi
        have hmem_Ico : j ∈ Finset.Ico j_lo j_hi := Finset.mem_Ico.mpr ⟨hj_ge_lo, hj_lt_hi⟩
        have hmid_eq : f_mid j = M ^ 2 := ite_eq_left_iff.mpr fun h ↦ absurd hmem_Ico h
        have htail_eq : f_tail j = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj_lt_hi)
        have hnorm_sq : ‖ψhat (γ / lam j)‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hMγ j) 2
        linarith
  have hsum : Summable (fun j : ℤ ↦ ‖ψhat (γ / lam j)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt_le (hf_mid_sum.1.add hf_tail_sum)
  refine ⟨hsum, ?_, ?_⟩
  · have hU_low := (hUγ j_hi (hj_U j_hi le_rfl)).1
    have hlam_le : lam j_hi ≤ a ^ ((N : ℤ) * j_hi + ((N : ℤ) - 1)) := by
      have hℓ_le : ((ℓ j_hi).1 : ℤ) ≤ (N : ℤ) - 1 := by
        have : (ℓ j_hi).1 < N := (ℓ j_hi).2
        omega
      exact zpow_le_zpow_right₀ ha.le (add_le_add_right hℓ_le _)
    have hdiv_ge : a ^ ((N : ℤ) * J - 2 * (N : ℤ) + 1) ≤ |γ / lam j_hi| := by
      rw [abs_div, abs_of_pos (hlam j_hi)]
      have h1 : a ^ ((N : ℤ) * (j₀ - 1)) / a ^ ((N : ℤ) * j_hi + ((N : ℤ) - 1)) ≤ |γ| / lam j_hi :=
        div_le_div₀ (abs_nonneg γ) hj₀_low.le (hlam j_hi) hlam_le
      refine h1.trans_eq' ?_
      rw [← zpow_sub₀ ha0.ne']
      congr 1
      dsimp only [j_hi]
      ring
    have h_low_norm : C * (a ^ ((N : ℤ) * J - 2 * (N : ℤ) + 1)) ^ β ≤ ‖ψhat (γ / lam j_hi)‖ :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zpow_pos ha0 _).le hdiv_ge hβ.le) hC.le).trans
        hU_low
    have h_low_sq : C₁ ≤ ‖ψhat (γ / lam j_hi)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h_low_norm 2
    exact h_low_sq.trans (hsum.le_tsum j_hi fun _ _ ↦ sq_nonneg _)
  · have htsum_le : ∑' j : ℤ, ‖ψhat (γ / lam j)‖ ^ 2 ≤ ∑' j : ℤ, (f_mid j + f_tail j) :=
      hsum.tsum_le_tsum hpt_le (hf_mid_sum.1.add hf_tail_sum)
    rw [hf_mid_sum.1.tsum_add hf_tail_sum, hf_mid_sum.2, hf_tail_tsum] at htsum_le
    exact htsum_le.trans (le_max_right _ _)

/-! ### Proposition 3.4: Irregular modulated-shift wavelet frames -/

/-- **Irregular modulated-shift wavelet frame theorem**: if `ψ ∈ L²(ℝ, ℂ)` has bounded Fourier
transform `ψ̂` supported a.e. in `[u, v]` (`u < v`) and satisfying
`C |γ|^β ≤ ‖ψ̂(γ)‖ ≤ D |γ|^α` a.e. on a neighborhood `U ∈ nhds 0` (`C, D, α, β > 0`), then for
every `a > 1`, `b ∈ (0, (v - u)⁻¹]`, `N > 0`, and choice `ℓ : ℤ → Fin N`, the irregular wavelet
system `irregWaveletSystemLp ψ (fun j ↦ a ^ ((N : ℤ) * j + ((ℓ j).1 : ℤ))) _ b` is a Hilbert
frame for `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_irregWaveletSystemLp_mod_shift (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hbdd : MemLp (Lp.fourierTransformₗᵢ ℝ ℂ ψ) ∞ volume)
    {u v : ℝ} (huv : u < v)
    (hsupp : ∀ᵐ γ ∂volume, γ ∉ Set.Icc u v → (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ = 0)
    {C D α β : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β)
    {U : Set ℝ} (hU : U ∈ nhds (0 : ℝ))
    (hU_bounds : ∀ᵐ γ ∂volume, γ ∈ U →
      C * |γ| ^ β ≤ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ∧
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ≤ D * |γ| ^ α)
    {a b : ℝ} (ha : 1 < a) (hb : b ∈ Set.Ioc 0 (v - u)⁻¹)
    {N : ℕ} (hN : 0 < N) (ℓ : ℤ → Fin N) :
    ∃ A B : ℝ, IsHilbertFrame ℂ
      (irregWaveletSystemLp ψ (fun j : ℤ ↦ a ^ ((N : ℤ) * j + ((ℓ j).1 : ℤ)))
        (fun _ ↦ zpow_pos (zero_lt_one.trans ha) _) b) A B := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  let lam : ℤ → ℝ := fun j ↦ a ^ ((N : ℤ) * j + ((ℓ j).1 : ℤ))
  have hlam : ∀ j, 0 < lam j := fun j ↦ zpow_pos ha0 _
  have hoff : waveletOffDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam b =ᵐ[volume] 0 :=
    waveletOffDiagSum_eq_zero_ae_of_bandlimited hlam huv hb hsupp
  obtain ⟨C₁, C₂, hC₁, hC₁₂, hdiag⟩ :=
    waveletDiagSum_bounds_ae (Lp.fourierTransformₗᵢ ℝ ℂ ψ) hbdd hsupp hC hD hα hβ hU hU_bounds
      ha hN ℓ
  exact ⟨C₁ / b, C₂ / b,
    isHilbertFrame_irregWaveletSystemLp_of_offDiag_zero hlam hb.1 hC₁ hC₁₂ ψ hoff hdiag⟩

/-- **Woven wavelet frame theorem**: under the hypotheses of
`isHilbertFrame_irregWaveletSystemLp_mod_shift`, the doubly-scaled wavelet family
`{(D_{a ^ (ℓ j)} D_{a ^ (N j)} T_{k b} ψ)}_{j, k ∈ ℤ}` is a Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_wovenWaveletSystemLp (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hbdd : MemLp (Lp.fourierTransformₗᵢ ℝ ℂ ψ) ∞ volume)
    {u v : ℝ} (huv : u < v)
    (hsupp : ∀ᵐ γ ∂volume, γ ∉ Set.Icc u v → (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ = 0)
    {C D α β : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β)
    {U : Set ℝ} (hU : U ∈ nhds (0 : ℝ))
    (hU_bounds : ∀ᵐ γ ∂volume, γ ∈ U →
      C * |γ| ^ β ≤ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ∧
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ≤ D * |γ| ^ α)
    {a b : ℝ} (ha : 1 < a) (hb : b ∈ Set.Ioc 0 (v - u)⁻¹)
    {N : ℕ} (hN : 0 < N) (ℓ : ℤ → Fin N) :
    ∃ A B : ℝ, IsHilbertFrame ℂ
      (fun jk : ℤ × ℤ ↦
        waveletScaleLp (a ^ ((ℓ jk.1).1 : ℤ)) (zpow_pos (zero_lt_one.trans ha) _)
          (waveletScaleLp (a ^ ((N : ℤ) * jk.1)) (zpow_pos (zero_lt_one.trans ha) _)
            (translateLp ((jk.2 : ℝ) * b) ψ))) A B := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨A, B, hf⟩ := isHilbertFrame_irregWaveletSystemLp_mod_shift ψ hbdd huv hsupp hC hD hα hβ
    hU hU_bounds ha hb hN ℓ
  refine ⟨A, B, ?_⟩
  have heq : (fun jk : ℤ × ℤ ↦
      waveletScaleLp (a ^ ((ℓ jk.1).1 : ℤ)) (zpow_pos ha0 _)
        (waveletScaleLp (a ^ ((N : ℤ) * jk.1)) (zpow_pos ha0 _)
          (translateLp ((jk.2 : ℝ) * b) ψ))) =
      irregWaveletSystemLp ψ (fun j : ℤ ↦ a ^ ((N : ℤ) * j + ((ℓ j).1 : ℤ)))
        (fun j ↦ zpow_pos ha0 _) b := by
    funext jk
    rw [irregWaveletSystemLp_apply, waveletScaleLp_mul]
    refine waveletScaleLp_congr_pos _ _ ?_ _
    rw [← zpow_add₀ ha0.ne', add_comm]
  rwa [heq]

/-! ### Theorem 3.3 and Remark 3.6(i): Woven wavelet information packets -/

/-- **Woven wavelet information packets**: under the bandlimited and near-zero decay/growth
assumptions on `ψ`, the `N` arithmetic-progression families
`ℓ ↦ (j ↦ waveletScaleSubspace ψ a _ b ((N : ℤ) * j + (ℓ.1 : ℤ)))` form woven information packets
in `L²(ℝ, ℂ)`. -/
theorem areWovenInformationPackets_waveletScaleSubspace (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hbdd : MemLp (Lp.fourierTransformₗᵢ ℝ ℂ ψ) ∞ volume)
    {u v : ℝ} (huv : u < v)
    (hsupp : ∀ᵐ γ ∂volume, γ ∉ Set.Icc u v → (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ = 0)
    {C D α β : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β)
    {U : Set ℝ} (hU : U ∈ nhds (0 : ℝ))
    (hU_bounds : ∀ᵐ γ ∂volume, γ ∈ U →
      C * |γ| ^ β ≤ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ∧
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ≤ D * |γ| ^ α)
    {a b : ℝ} (ha : 1 < a) (hb : b ∈ Set.Ioc 0 (v - u)⁻¹)
    {N : ℕ} (hN : 0 < N) :
    AreWovenInformationPackets
      (fun (ℓ : Fin N) (j : ℤ) ↦
        waveletScaleSubspace ψ a (zero_lt_one.trans ha) b ((N : ℤ) * j + (ℓ.1 : ℤ))) := by
  refine areWovenInformationPackets_iff_forall_choice.mpr fun ℓ ↦ ?_
  obtain ⟨_, _, hf⟩ := isHilbertFrame_irregWaveletSystemLp_mod_shift ψ hbdd huv hsupp hC hD hα hβ
    hU hU_bounds ha hb hN ℓ
  have hinfo := isInformationPacket_closure_span_fiber_of_isHilbertFrame hf
  simp_rw [irregWaveletSystemLp_apply] at hinfo
  simpa only [waveletScaleSubspace_def] using hinfo

/-- **Arithmetic-progression wavelet information packet**: each individual residue class
`j ↦ waveletScaleSubspace ψ a _ b ((N : ℤ) * j + (ℓ.1 : ℤ))` (`ℓ : Fin N`) is an information
packet in `L²(ℝ, ℂ)`. -/
theorem isInformationPacket_waveletScaleSubspace_arithProg (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hbdd : MemLp (Lp.fourierTransformₗᵢ ℝ ℂ ψ) ∞ volume)
    {u v : ℝ} (huv : u < v)
    (hsupp : ∀ᵐ γ ∂volume, γ ∉ Set.Icc u v → (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ = 0)
    {C D α β : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β)
    {U : Set ℝ} (hU : U ∈ nhds (0 : ℝ))
    (hU_bounds : ∀ᵐ γ ∂volume, γ ∈ U →
      C * |γ| ^ β ≤ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ∧
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ≤ D * |γ| ^ α)
    {a b : ℝ} (ha : 1 < a) (hb : b ∈ Set.Ioc 0 (v - u)⁻¹)
    {N : ℕ} (hN : 0 < N) (ℓ : Fin N) :
    IsInformationPacket
      (fun j : ℤ ↦
        waveletScaleSubspace ψ a (zero_lt_one.trans ha) b ((N : ℤ) * j + (ℓ.1 : ℤ))) :=
  (areWovenInformationPackets_iff.mp
    (areWovenInformationPackets_waveletScaleSubspace ψ hbdd huv hsupp hC hD hα hβ
      hU hU_bounds ha hb hN)).1 ℓ

/-- Under the bandlimited and near-zero decay/growth assumptions on `ψ`, the full standard
wavelet system `waveletSystemLp ψ a _ b` is itself a Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_waveletSystemLp_of_fourierBounds (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hbdd : MemLp (Lp.fourierTransformₗᵢ ℝ ℂ ψ) ∞ volume)
    {u v : ℝ} (huv : u < v)
    (hsupp : ∀ᵐ γ ∂volume, γ ∉ Set.Icc u v → (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ = 0)
    {C D α β : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β)
    {U : Set ℝ} (hU : U ∈ nhds (0 : ℝ))
    (hU_bounds : ∀ᵐ γ ∂volume, γ ∈ U →
      C * |γ| ^ β ≤ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ∧
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ≤ D * |γ| ^ α)
    {a b : ℝ} (ha : 1 < a) (hb : b ∈ Set.Ioc 0 (v - u)⁻¹) :
    ∃ A B : ℝ, IsHilbertFrame ℂ
      (waveletSystemLp ψ a (zero_lt_one.trans ha) b) A B := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨A, B, hf⟩ := isHilbertFrame_irregWaveletSystemLp_mod_shift ψ hbdd huv hsupp hC hD hα hβ
    hU hU_bounds ha hb one_pos (fun _ ↦ 0)
  refine ⟨A, B, ?_⟩
  have heq : irregWaveletSystemLp ψ (fun j : ℤ ↦ a ^ ((1 : ℤ) * j + ((0 : Fin 1).1 : ℤ)))
      (fun j ↦ zpow_pos ha0 _) b = waveletSystemLp ψ a ha0 b := by
    funext jk
    rw [waveletSystemLp_apply, irregWaveletSystemLp_apply]
    refine waveletScaleLp_congr_pos _ _ ?_ _
    simp
  rwa [← heq]

/-- **Universal-`N` wavelet splitting**: for a fixed wavelet `ψ` and fixed parameters `a > 1`,
`b ∈ (0, (v - u)⁻¹]`, `waveletSystemLp ψ a _ b` is a Hilbert frame and simultaneously splits into
`N` woven information packets for every `N > 0`. -/
theorem forall_pos_areWovenInformationPackets_waveletScaleSubspace
    (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hbdd : MemLp (Lp.fourierTransformₗᵢ ℝ ℂ ψ) ∞ volume)
    {u v : ℝ} (huv : u < v)
    (hsupp : ∀ᵐ γ ∂volume, γ ∉ Set.Icc u v → (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ = 0)
    {C D α β : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β)
    {U : Set ℝ} (hU : U ∈ nhds (0 : ℝ))
    (hU_bounds : ∀ᵐ γ ∂volume, γ ∈ U →
      C * |γ| ^ β ≤ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ∧
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) γ‖ ≤ D * |γ| ^ α)
    {a b : ℝ} (ha : 1 < a) (hb : b ∈ Set.Ioc 0 (v - u)⁻¹) :
    (∃ A B : ℝ, IsHilbertFrame ℂ
      (waveletSystemLp ψ a (zero_lt_one.trans ha) b) A B) ∧
    ∀ N : ℕ, 0 < N →
      AreWovenInformationPackets
        (fun (ℓ : Fin N) (j : ℤ) ↦
          waveletScaleSubspace ψ a (zero_lt_one.trans ha) b ((N : ℤ) * j + (ℓ.1 : ℤ))) :=
  ⟨isHilbertFrame_waveletSystemLp_of_fourierBounds ψ hbdd huv hsupp hC hD hα hβ hU hU_bounds ha hb,
    fun _ hN ↦ areWovenInformationPackets_waveletScaleSubspace ψ hbdd huv hsupp hC hD hα hβ
      hU hU_bounds ha hb hN⟩

/-- Concrete-function (`ψ_fn ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`) corollary using the pointwise Fourier
transform `𝓕 ψ_fn`: boundedness of `𝓕 ψ_fn` holds automatically by `L¹` integrability of
`ψ_fn`. -/
theorem areWovenInformationPackets_waveletScaleSubspace_of_fourier (ψ_fn : ℝ → ℂ)
    (hψ_int : Integrable ψ_fn volume) (hψ_mem : MemLp ψ_fn 2 volume)
    {u v : ℝ} (huv : u < v) (hsupp : ∀ γ : ℝ, γ ∉ Set.Icc u v → 𝓕 ψ_fn γ = 0)
    {C D α β : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β)
    {U : Set ℝ} (hU : U ∈ nhds (0 : ℝ))
    (hU_bounds : ∀ γ ∈ U, C * |γ| ^ β ≤ ‖𝓕 ψ_fn γ‖ ∧ ‖𝓕 ψ_fn γ‖ ≤ D * |γ| ^ α)
    {a b : ℝ} (ha : 1 < a) (hb : b ∈ Set.Ioc 0 (v - u)⁻¹)
    {N : ℕ} (hN : 0 < N) :
    AreWovenInformationPackets
      (fun (ℓ : Fin N) (j : ℤ) ↦
        waveletScaleSubspace (hψ_mem.toLp ψ_fn) a (zero_lt_one.trans ha) b
          ((N : ℤ) * j + (ℓ.1 : ℤ))) := by
  have hae : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hψ_mem.toLp ψ_fn)) : ℝ → ℂ) =ᵐ[volume] 𝓕 ψ_fn :=
    hψ_int.coeFn_fourier_toLp hψ_mem
  have hbdd : MemLp (Lp.fourierTransformₗᵢ ℝ ℂ (hψ_mem.toLp ψ_fn)) ∞ volume := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (∫ x : ℝ, ‖ψ_fn x‖ ∂volume) ?_
    filter_upwards [hae] with γ hγ
    rw [hγ, Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
    dsimp only
    rw [Circle.norm_smul]
  have hsupp_ae : ∀ᵐ γ ∂volume, γ ∉ Set.Icc u v →
      (Lp.fourierTransformₗᵢ ℝ ℂ (hψ_mem.toLp ψ_fn) : ℝ → ℂ) γ = 0 :=
    hae.mono fun γ hγ hnot ↦ hγ.trans (hsupp γ hnot)
  have hU_ae : ∀ᵐ γ ∂volume, γ ∈ U →
      C * |γ| ^ β ≤ ‖(Lp.fourierTransformₗᵢ ℝ ℂ (hψ_mem.toLp ψ_fn) : ℝ → ℂ) γ‖ ∧
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ (hψ_mem.toLp ψ_fn) : ℝ → ℂ) γ‖ ≤ D * |γ| ^ α :=
    hae.mono fun γ hγ hmem ↦ by rw [hγ]; exact hU_bounds γ hmem
  exact areWovenInformationPackets_waveletScaleSubspace (hψ_mem.toLp ψ_fn) hbdd huv hsupp_ae
    hC hD hα hβ hU hU_ae ha hb hN

/-! ### Intended-domain joint non-vacuity witness -/

/-- Membership of the compactly supported linear frequency profile
`γ ↦ 1_{[-1, 1]}(γ) * |γ|` in `L²(ℝ, ℂ)`. -/
theorem memLp_linearBandlimitedHat :
    MemLp (fun γ : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun γ ↦ ((|γ| : ℝ) : ℂ)) γ) 2 volume := by
  have hmeas : Measurable (fun γ : ℝ ↦ ((|γ| : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_abs |>.measurable
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr ?_
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1
    (ae_restrict_of_forall_mem measurableSet_Icc fun γ hγ ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (abs_nonneg γ)]
  exact abs_le.mpr hγ

/-- Concrete bandlimited wavelet `linearBandlimitedWaveletLp : L²(ℝ, ℂ)` defined via the inverse
Fourier transform so that its Fourier transform is a.e. `1_{[-1, 1]}(γ) * |γ|`. -/
def linearBandlimitedWaveletLp : Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (MemLp.toLp (fun γ : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun γ ↦ ((|γ| : ℝ) : ℂ)) γ)
      memLp_linearBandlimitedHat)

/-- Definitional equation for `linearBandlimitedWaveletLp`. -/
theorem linearBandlimitedWaveletLp_def :
    linearBandlimitedWaveletLp =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm
        (MemLp.toLp (fun γ : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun γ ↦ ((|γ| : ℝ) : ℂ)) γ)
          memLp_linearBandlimitedHat) := by
  rfl

/-- Almost-everywhere Fourier transform of `linearBandlimitedWaveletLp`:
`𝓕 linearBandlimitedWaveletLp =ᵐ[volume] 1_{[-1, 1]}(γ) * |γ|`. -/
theorem coeFn_fourierTransform_linearBandlimitedWaveletLp :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ linearBandlimitedWaveletLp) : ℝ → ℂ) =ᵐ[volume]
      fun γ : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun γ ↦ ((|γ| : ℝ) : ℂ)) γ := by
  rw [linearBandlimitedWaveletLp_def, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
  exact memLp_linearBandlimitedHat.coeFn_toLp

/-- Non-degeneracy: `linearBandlimitedWaveletLp` is nonzero in `L²(ℝ, ℂ)`. -/
theorem linearBandlimitedWaveletLp_ne_zero : linearBandlimitedWaveletLp ≠ 0 := by
  intro h0
  have hft0 : Lp.fourierTransformₗᵢ ℝ ℂ linearBandlimitedWaveletLp = 0 := by
    rw [h0, map_zero]
  have hae0 : (fun γ : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun γ ↦ ((|γ| : ℝ) : ℂ)) γ)
      =ᵐ[volume] 0 :=
    coeFn_fourierTransform_linearBandlimitedWaveletLp.symm.trans
      (hft0 ▸ (Lp.coeFn_zero ℂ 2 volume))
  have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆
      {γ : ℝ | (Set.Icc (-1 : ℝ) 1).indicator (fun γ ↦ ((|γ| : ℝ) : ℂ)) γ ≠ 0} := by
    intro γ hγ
    have hmem : γ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hγ.1], hγ.2.le⟩
    simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hmem, ne_eq, Complex.ofReal_eq_zero,
      abs_eq_zero]
    linarith [hγ.1]
  have hvol0 : volume (Set.Ioo (1 / 2 : ℝ) 1) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae0)
  rw [Real.volume_Ioo] at hvol0
  have hpos : (0 : ℝ) < 1 - 1 / 2 := by norm_num
  exact (ENNReal.ofReal_pos.mpr hpos).ne' hvol0

private lemma linearBandlimited_fourier_hypotheses :
    MemLp (Lp.fourierTransformₗᵢ ℝ ℂ linearBandlimitedWaveletLp) ∞ volume ∧
    (∀ᵐ γ ∂volume, γ ∉ Set.Icc (-1 : ℝ) 1 →
      (Lp.fourierTransformₗᵢ ℝ ℂ linearBandlimitedWaveletLp : ℝ → ℂ) γ = 0) ∧
    (∀ᵐ γ ∂volume, γ ∈ Set.Ioo (-1 : ℝ) 1 →
      (1 : ℝ) * |γ| ^ (1 : ℝ) ≤
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ linearBandlimitedWaveletLp : ℝ → ℂ) γ‖ ∧
      ‖(Lp.fourierTransformₗᵢ ℝ ℂ linearBandlimitedWaveletLp : ℝ → ℂ) γ‖ ≤
        (1 : ℝ) * |γ| ^ (1 : ℝ)) := by
  have hae := coeFn_fourierTransform_linearBandlimitedWaveletLp
  refine ⟨memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 ?_, ?_, ?_⟩
  · filter_upwards [hae] with γ hγ
    rw [hγ]
    by_cases hmem : γ ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hmem, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg γ)]
      exact abs_le.mpr hmem
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact zero_le_one
  · filter_upwards [hae] with γ hγ hnot
    rw [hγ, Set.indicator_of_notMem hnot]
  · filter_upwards [hae] with γ hγ hmem
    have hIcc : γ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hmem.1.le, hmem.2.le⟩
    rw [hγ, Set.indicator_of_mem hIcc, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg γ),
      one_mul, Real.rpow_one]
    exact ⟨le_rfl, le_rfl⟩

/-- Verification of the woven wavelet frame property on the intended-domain witness
`linearBandlimitedWaveletLp`. -/
theorem isHilbertFrame_wovenWaveletSystemLp_linearBandlimited {a b : ℝ} (ha : 1 < a)
    (hb : b ∈ Set.Ioc 0 (1 / 2)) {N : ℕ} (hN : 0 < N) (ℓ : ℤ → Fin N) :
    ∃ A B : ℝ, IsHilbertFrame ℂ
      (fun jk : ℤ × ℤ ↦
        waveletScaleLp (a ^ ((ℓ jk.1).1 : ℤ)) (zpow_pos (zero_lt_one.trans ha) _)
          (waveletScaleLp (a ^ ((N : ℤ) * jk.1)) (zpow_pos (zero_lt_one.trans ha) _)
            (translateLp ((jk.2 : ℝ) * b) linearBandlimitedWaveletLp))) A B := by
  obtain ⟨hbdd, hsupp, hU⟩ := linearBandlimited_fourier_hypotheses
  have hb' : b ∈ Set.Ioc 0 ((1 : ℝ) - (-1 : ℝ))⁻¹ := by
    simpa only [show ((1 : ℝ) - (-1 : ℝ))⁻¹ = 1 / 2 by norm_num] using hb
  exact isHilbertFrame_wovenWaveletSystemLp linearBandlimitedWaveletLp hbdd
    (by norm_num : (-1 : ℝ) < 1) hsupp one_pos one_pos one_pos one_pos
    (Ioo_mem_nhds (by norm_num) (by norm_num)) hU ha hb' hN ℓ

/-- **Intended-domain joint non-vacuity witness** for woven wavelet information packets:
for every `a > 1`, `b ∈ (0, 1/2]`, and `N > 0`, `linearBandlimitedWaveletLp` induces `N` woven
information packets in `L²(ℝ, ℂ)`. -/
theorem areWovenInformationPackets_linearBandlimitedWaveletLp {a b : ℝ} (ha : 1 < a)
    (hb : b ∈ Set.Ioc 0 (1 / 2)) {N : ℕ} (hN : 0 < N) :
    AreWovenInformationPackets
      (fun (ℓ : Fin N) (j : ℤ) ↦
        waveletScaleSubspace linearBandlimitedWaveletLp a (zero_lt_one.trans ha) b
          ((N : ℤ) * j + (ℓ.1 : ℤ))) := by
  obtain ⟨hbdd, hsupp, hU⟩ := linearBandlimited_fourier_hypotheses
  have hb' : b ∈ Set.Ioc 0 ((1 : ℝ) - (-1 : ℝ))⁻¹ := by
    simpa only [show ((1 : ℝ) - (-1 : ℝ))⁻¹ = 1 / 2 by norm_num] using hb
  exact areWovenInformationPackets_waveletScaleSubspace linearBandlimitedWaveletLp hbdd
    (by norm_num : (-1 : ℝ) < 1) hsupp one_pos one_pos one_pos one_pos
    (Ioo_mem_nhds (by norm_num) (by norm_num)) hU ha hb' hN

end
end

end Papers.arxiv_2509_07503
