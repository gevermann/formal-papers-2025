module
/- Source paper attribution (adapted work):
   Title: "On the weak uniform Diophantine exponent of a real number"
     (Russian original: "О слабой равномерной диофантовой экспоненте вещественного числа")
   Author: Oleg N. German (О. Н. Герман)
   Copyright © 2025 Oleg N. German
   Source: https://arxiv.org/abs/2507.03554 (arXiv:2507.03554v1, submitted 2025-07-04)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (see CC BY 4.0, Section 5).
   Adaptation notice: Adapted into an AI-generated Lean 4 formalization from the source preprint;
     no endorsement by the original author or licensor is implied. -/

public import Papers.arxiv_2507_03554.RealExponents

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lattice Diophantine Exponents and Symmetries (`arXiv:2507.03554v1`, §3, §4.3)

This module establishes the properties of the lattice Diophantine exponents $\omega(\Lambda)$,
$\hat\omega(\Lambda)$, and $\hat{\hat\omega}(\Lambda)$ from Section 3 of `arXiv:2507.03554v1`:

- Pointwise characterizations of $\hat{\hat\omega}(\Lambda)$
  (`\label{eq:weak_uniform_lattice_exponents_system}`, `weak_exp_real_number.tex:L391`) and
  $\omega(\Lambda)$ (`regularLatticeExponent_eq_pointwise`).
- Fundamental Minkowski chain $\omega(\Lambda) \ge \hat{\hat\omega}(\Lambda) \ge
  \hat\omega(\Lambda) \ge 0$ (`zero_le_strongUniformLatticeExponent`,
  `zero_le_weakUniformLatticeExponent`, `strongUniformLatticeExponent_le_weakUniform`,
  `weakUniformLatticeExponent_le_regular`, `weak_exp_real_number.tex:L262-265`).
- Vanishing $\omega(\Lambda) = \hat{\hat\omega}(\Lambda) = 0$ whenever $\Pi(\mathbf{z})$ is bounded
  away from zero on $\Lambda \setminus \{\mathbf{0}\}$ (`weak_exp_real_number.tex:L271`).
- Symmetries $\hat{\hat\omega}(\Lambda_{-\theta}) = \hat{\hat\omega}(\Lambda_\theta)$ and
  $\hat{\hat\omega}(\Lambda_{\theta^{-1}}) = \hat{\hat\omega}(\Lambda_\theta)$ ($\theta \ne 0$),
  plus $\hat{\hat\omega}(\Lambda_\theta) = \omega(\Lambda_\theta) = \infty$ for $\theta \in
  \mathbb{Q}$ (`\label{t:spectrum_of_the_weak_for_lattices}`, rational part).
-/

@[expose] public section

namespace Papers.arxiv_2507_03554

open Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Pointwise characterizations of $\hat{\hat\omega}(\Lambda)$ and $\omega(\Lambda)$ -/

/-- Perturbation helper: any point $\mathbf{z} \in \mathbb{R}^d$ ($d \ge 1$) with
$|\mathbf{z}| \le t$ ($t > 0$) and $\Pi(\mathbf{z}) \le t^{-\gamma}$ is contained in an
axis-aligned box $\mathcal{P}(\boldsymbol\lambda)$ with strictly positive side lengths
$\lambda_i > 0$, $|\boldsymbol\lambda| \le t$, and $\Pi(\boldsymbol\lambda) \le t^{-\gamma}$. -/
theorem exists_pos_lam_coordParallelepiped {d : ℕ} [NeZero d] {t γ : ℝ} (ht : 0 < t)
    {z : Fin d → ℝ} (hnorm : ‖z‖ ≤ t) (hpi : geomMeanAbs z ≤ t ^ (-γ)) :
    ∃ lam : Fin d → ℝ,
      (∀ i, 0 < lam i) ∧ ‖lam‖ ≤ t ∧ geomMeanAbs lam ≤ t ^ (-γ) ∧
      z ∈ coordParallelepiped lam := by
  by_cases hnz : ∀ i : Fin d, z i ≠ 0
  · refine ⟨fun i ↦ |z i|, fun i ↦ abs_pos.mpr (hnz i), ?_, ?_, fun i ↦ le_rfl⟩
    · rw [norm_eq_sup'_abs]
      rw [norm_eq_sup'_abs] at hnorm
      simpa using hnorm
    · rwa [geomMeanAbs_abs]
  · have hex0 : ∃ i₀ : Fin d, z i₀ = 0 := by
      by_contra hall
      exact hnz fun i hi ↦ hall ⟨i, hi⟩
    obtain ⟨i₀, hi₀⟩ := hex0
    let M : ℝ := max ‖z‖ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM_ge1 : 1 ≤ M := le_max_right _ _
    let ε : ℝ := min (min t 1) ((t ^ (-γ) / M) ^ d) / 2
    have hm_pos : 0 < min (min t 1) ((t ^ (-γ) / M) ^ d) :=
      lt_min (lt_min ht zero_lt_one)
        (pow_pos (div_pos (Real.rpow_pos_of_pos ht _) hM_pos) d)
    have hε_pos : 0 < ε := by
      dsimp [ε]
      linarith
    have hε_le_t : ε ≤ t := by
      have h1 : min (min t 1) ((t ^ (-γ) / M) ^ d) ≤ t :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      dsimp [ε]
      linarith
    have hε_le_M : ε ≤ M := by
      have h1 : min (min t 1) ((t ^ (-γ) / M) ^ d) ≤ 1 :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      dsimp [ε]
      linarith
    have hε_le_pow : ε ≤ (t ^ (-γ) / M) ^ d := by
      have h1 : min (min t 1) ((t ^ (-γ) / M) ^ d) ≤ (t ^ (-γ) / M) ^ d := min_le_right _ _
      dsimp [ε]
      linarith
    let lam : Fin d → ℝ := fun i ↦ if z i = 0 then ε else |z i|
    have hlam_pos : ∀ i, 0 < lam i := by
      intro i
      dsimp [lam]
      split_ifs with h0
      · exact hε_pos
      · exact abs_pos.mpr h0
    refine ⟨lam, hlam_pos, ?_, ?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg ht.le]
      intro i
      rw [Real.norm_eq_abs, abs_of_pos (hlam_pos i)]
      dsimp [lam]
      split_ifs with h0
      · exact hε_le_t
      · exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i) hnorm
    · rw [geomMeanAbs_eq_rpow_prod]
      have hprod_le : ∏ i : Fin d, |lam i| ≤ (t ^ (-γ)) ^ d := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ |lam i|) (Finset.mem_univ i₀)]
        have h_i₀ : |lam i₀| = ε := by simp [lam, hi₀, abs_of_pos hε_pos]
        have h_erase : ∏ i ∈ Finset.univ.erase i₀, |lam i| ≤ M ^ (d - 1) := by
          have hbound : ∀ i ∈ Finset.univ.erase i₀, |lam i| ≤ M := by
            intro i _
            rw [abs_of_pos (hlam_pos i)]
            dsimp [lam]
            split_ifs with h0
            · exact hε_le_M
            · exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i)
                (le_max_left _ _)
          have hcard : (Finset.univ.erase i₀).card = d - 1 := by simp
          rw [← hcard]
          have haux : ∀ s : Finset (Fin d), (∀ i ∈ s, |lam i| ≤ M) →
              ∏ i ∈ s, |lam i| ≤ M ^ s.card := by
            intro s hs
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.card_cons, pow_succ']
              exact mul_le_mul (hs a (Finset.mem_cons_self a s))
                (ih fun j hj ↦ hs j (Finset.mem_cons_of_mem hj))
                (Finset.prod_nonneg fun j _ ↦ abs_nonneg _) hM_pos.le
          exact haux _ hbound
        calc |lam i₀| * ∏ i ∈ Finset.univ.erase i₀, |lam i|
            ≤ (t ^ (-γ) / M) ^ d * M ^ (d - 1) := by
              rw [h_i₀]
              exact mul_le_mul hε_le_pow h_erase (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                (pow_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) hM_pos.le) d)
          _ ≤ (t ^ (-γ) / M) ^ d * M ^ d := by
            refine mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hM_ge1 (Nat.sub_le d 1))
              (pow_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) hM_pos.le) d)
          _ = (t ^ (-γ)) ^ d := by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero d hM_pos.ne')]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      calc (∏ i : Fin d, |lam i|) ^ (1 / (d : ℝ))
          ≤ ((t ^ (-γ)) ^ d) ^ (1 / (d : ℝ)) :=
            Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hprod_le
              (one_div_nonneg.mpr (Nat.cast_nonneg d))
        _ = t ^ (-γ) := by
          rw [← Real.rpow_natCast (t ^ (-γ)) d,
            ← Real.rpow_mul (Real.rpow_nonneg ht.le _), mul_one_div_cancel hd_ne, Real.rpow_one]
    · intro i
      dsimp [lam]
      split_ifs with h0
      · simp [h0, hε_pos.le]
      · exact le_rfl

/-- **Equation (6b)** (`\label{eq:weak_uniform_lattice_exponents_system}`,
`weak_exp_real_number.tex:L389-395`): for $d \ge 1$, $\hat{\hat\omega}(\Lambda)$ equals the
supremum of $\gamma \in \mathbb{R}$ such that for every sufficiently large $t$, there exists a
nonzero $\mathbf{z} \in \Lambda$ with $|\mathbf{z}| \le t$ and $\Pi(\mathbf{z}) \le t^{-\gamma}$. -/
theorem weakUniformLatticeExponent_eq_pointwise {d : ℕ} [NeZero d]
    (Λ : Submodule ℤ (Fin d → ℝ)) :
    weakUniformLatticeExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
        ∀ᶠ t : ℝ in atTop, ∃ z ∈ Λ, z ≠ 0 ∧ ‖z‖ ≤ t ∧ geomMeanAbs z ≤ t ^ (-γ) }) := by
  rw [weakUniformLatticeExponent_def]
  congr 2
  ext γ
  change (∀ᶠ t : ℝ in atTop, _) ↔ (∀ᶠ t : ℝ in atTop, _)
  constructor
  · intro h
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t ht ht_pos
    obtain ⟨lam, hlam_pos, hlam_norm, hlam_pi, z, hzΛ, hzne, hz_box⟩ := ht
    refine ⟨z, hzΛ, hzne, ?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg ht_pos.le]
      intro i
      rw [Real.norm_eq_abs]
      exact le_trans (hz_box i)
        (le_trans (by simpa [Real.norm_eq_abs, abs_of_pos (hlam_pos i)] using norm_le_pi_norm lam i)
          hlam_norm)
    · refine le_trans (geomMeanAbs_mono fun i ↦ ?_) hlam_pi
      rw [abs_of_pos (hlam_pos i)]
      exact hz_box i
  · intro h
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t ht ht_pos
    obtain ⟨z, hzΛ, hzne, hznorm, hzpi⟩ := ht
    obtain ⟨lam, hlam_pos, hlam_norm, hlam_pi, hz_box⟩ :=
      exists_pos_lam_coordParallelepiped ht_pos hznorm hzpi
    exact ⟨lam, hlam_pos, hlam_norm, hlam_pi, z, hzΛ, hzne, hz_box⟩

/-- Pointwise characterization of the regular lattice exponent $\omega(\Lambda)$ (`d ≥ 1`). -/
theorem regularLatticeExponent_eq_pointwise {d : ℕ} [NeZero d]
    (Λ : Submodule ℤ (Fin d → ℝ)) :
    regularLatticeExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
        ∃ᶠ t : ℝ in atTop, ∃ z ∈ Λ, z ≠ 0 ∧ ‖z‖ ≤ t ∧ geomMeanAbs z ≤ t ^ (-γ) }) := by
  rw [regularLatticeExponent_def]
  congr 2
  ext γ
  change (∃ᶠ t : ℝ in atTop, _) ↔ (∃ᶠ t : ℝ in atTop, _)
  constructor
  · intro h
    rw [frequently_atTop] at h ⊢
    intro T
    obtain ⟨t, htT, lam, hlam_pos, hlam_norm, hlam_pi, z, hzΛ, hzne, hz_box⟩ := h (max T 1)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T 1) htT)
    refine ⟨t, le_trans (le_max_left T 1) htT, z, hzΛ, hzne, ?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg ht_pos.le]
      intro i
      rw [Real.norm_eq_abs]
      exact le_trans (hz_box i)
        (le_trans (by simpa [Real.norm_eq_abs, abs_of_pos (hlam_pos i)] using norm_le_pi_norm lam i)
          hlam_norm)
    · refine le_trans (geomMeanAbs_mono fun i ↦ ?_) hlam_pi
      rw [abs_of_pos (hlam_pos i)]
      exact hz_box i
  · intro h
    rw [frequently_atTop] at h ⊢
    intro T
    obtain ⟨t, htT, z, hzΛ, hzne, hznorm, hzpi⟩ := h (max T 1)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T 1) htT)
    obtain ⟨lam, hlam_pos, hlam_norm, hlam_pi, hz_box⟩ :=
      exists_pos_lam_coordParallelepiped ht_pos hznorm hzpi
    exact ⟨t, le_trans (le_max_left T 1) htT, lam, hlam_pos, hlam_norm, hlam_pi, z, hzΛ, hzne,
      hz_box⟩

/-! ### Minkowski lower bounds and comparison chain (`weak_exp_real_number.tex:L262-265`) -/

/-- Minkowski's Convex Body Theorem applied to $\mathcal{P}(\boldsymbol\lambda)$: for any full-rank
discrete $\mathbb{Z}$-lattice $\Lambda \subset \mathbb{R}^d$ ($d \ge 1$), there exists a constant
$C_\Lambda > 0$ such that every positive tuple $\boldsymbol\lambda \in \mathbb{R}_+^d$ with
$\Pi(\boldsymbol\lambda) \ge C_\Lambda$ admits a nonzero lattice point in
$\mathcal{P}(\boldsymbol\lambda)$. -/
theorem exists_ne_zero_mem_coordParallelepiped_of_geomMeanAbs_ge {d : ℕ} [NeZero d]
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ C > (0 : ℝ), ∀ lam : Fin d → ℝ, (∀ i, 0 < lam i) → C ≤ geomMeanAbs lam →
      ∃ z ∈ Λ, z ≠ 0 ∧ z ∈ coordParallelepiped lam := by
  let bZ := Module.Free.chooseBasis ℤ Λ
  let bR := bZ.ofZLatticeBasis ℝ Λ
  have hspan : Submodule.span ℤ (Set.range bR) = Λ := bZ.ofZLatticeBasis_span ℝ
  let F : Set (Fin d → ℝ) := ZSpan.fundamentalDomain bR
  have hfund : IsAddFundamentalDomain Λ.toAddSubgroup F volume := by
    rw [← hspan]
    exact ZSpan.isAddFundamentalDomain' bR volume
  have hF_bdd : Bornology.IsBounded F := ZSpan.fundamentalDomain_isBounded bR
  have hF_lt_top : volume F < ⊤ := hF_bdd.measure_lt_top
  let V : ℝ := (volume F).toReal + 1
  have hV_pos : 0 < V := by
    dsimp [V]
    positivity
  refine ⟨V ^ (1 / (d : ℝ)), Real.rpow_pos_of_pos hV_pos _, fun lam hlam_pos hC ↦ ?_⟩
  have hprod_ge : V ≤ ∏ i : Fin d, lam i := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hV_pos.le _) hC (Nat.cast_nonneg d)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [← Real.rpow_mul hV_pos.le, one_div_mul_cancel hd_ne, Real.rpow_one,
      Real.rpow_natCast, geomMeanAbs_pow_eq_prod] at hp
    simpa [fun i ↦ abs_of_pos (hlam_pos i)] using hp
  have hbox_eq : coordParallelepiped lam = Set.Icc (-lam) lam := by
    ext z
    simp [Set.mem_Icc, Pi.le_def, abs_le, forall_and]
  have hvol_box : volume (coordParallelepiped lam) =
      ENNReal.ofReal (2 ^ d * ∏ i : Fin d, lam i) := by
    rw [hbox_eq, Real.volume_Icc_pi]
    have hprod_eq : (∏ i : Fin d, ENNReal.ofReal (lam i - (-lam) i)) =
        ENNReal.ofReal (∏ i : Fin d, (2 * lam i)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg
        (fun i _ ↦ by change 0 ≤ lam i - -lam i; linarith [hlam_pos i])]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change lam i - -lam i = 2 * lam i
      ring
    rw [hprod_eq]
    congr 1
    simp [Finset.prod_mul_distrib]
  have hvol_lt :
      volume F * 2 ^ Module.finrank ℝ (Fin d → ℝ) < volume (coordParallelepiped lam) := by
    rw [Module.finrank_fin_fun, hvol_box]
    have hF_eq : volume F = ENNReal.ofReal (volume F).toReal :=
      (ENNReal.ofReal_toReal hF_lt_top.ne).symm
    have h2_eq : (2 : ℝ≥0∞) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [hF_eq, h2_eq, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    have hpos_rhs : 0 < (2 : ℝ) ^ d * ∏ i : Fin d, lam i :=
      mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ hlam_pos i)
    refine (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr ?_
    have hlt_V : (volume F).toReal < V := by dsimp [V]; linarith
    have hpos_2d : (0 : ℝ) < 2 ^ d := by positivity
    nlinarith
  have hsymm : ∀ x ∈ coordParallelepiped lam, -x ∈ coordParallelepiped lam :=
    fun x hx ↦ neg_mem_coordParallelepiped_iff.mpr hx
  have hconv : Convex ℝ (coordParallelepiped lam) := by
    rw [hbox_eq]
    exact convex_Icc (-lam) lam
  have hcount : Countable Λ.toAddSubgroup := by
    change Countable Λ
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund hsymm hconv hvol_lt
  exact ⟨x.1, x.2, fun h0 ↦ hx0 (Subtype.ext h0), hxs⟩

/-- Minkowski lower bound $\hat\omega(\Lambda) \ge 0$ (`weak_exp_real_number.tex:L264-265`). -/
theorem zero_le_strongUniformLatticeExponent {d : ℕ} [NeZero d]
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (0 : EReal) ≤ strongUniformLatticeExponent Λ := by
  obtain ⟨C, _, hMink⟩ := exists_ne_zero_mem_coordParallelepiped_of_geomMeanAbs_ge Λ
  have hneg_mem : ∀ γ : ℝ, γ < 0 → γ ∈ { γ : ℝ |
      ∀ᶠ t : ℝ in atTop, ∀ lam : Fin d → ℝ,
        (∀ i, 0 < lam i) → ‖lam‖ = t → geomMeanAbs lam = t ^ (-γ) →
        ∃ z ∈ Λ, z ≠ 0 ∧ z ∈ coordParallelepiped lam } := by
    intro γ hγ
    have hpow_top : Tendsto (fun t : ℝ ↦ t ^ (-γ)) atTop atTop :=
      tendsto_rpow_atTop (by linarith : 0 < -γ)
    filter_upwards [hpow_top.eventually (eventually_ge_atTop C)] with t ht lam hlam_pos _ hpi
    exact hMink lam hlam_pos (hpi ▸ ht)
  by_contra! hlt
  induction hsup : strongUniformLatticeExponent Λ using EReal.rec with
  | bot =>
    have hle : ((-1 : ℝ) : EReal) ≤ ⊥ := hsup ▸ le_erealSup_of_mem (hneg_mem (-1) (by norm_num))
    exact not_le_of_gt (EReal.bot_lt_coe (-1)) hle
  | coe r =>
    rw [hsup] at hlt
    have hr : r < 0 := EReal.coe_lt_coe_iff.mp hlt
    have hle : (((r / 2 : ℝ)) : EReal) ≤ (r : EReal) :=
      hsup ▸ le_erealSup_of_mem (hneg_mem (r / 2) (by linarith))
    linarith [EReal.coe_le_coe_iff.mp hle]
  | top =>
    rw [hsup] at hlt
    exact not_top_lt hlt

/-- Minkowski lower bound $\hat{\hat\omega}(\Lambda) \ge 0$
(`weak_exp_real_number.tex:L263-265`). -/
theorem zero_le_weakUniformLatticeExponent {d : ℕ} [NeZero d]
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (0 : EReal) ≤ weakUniformLatticeExponent Λ := by
  obtain ⟨C, _, hMink⟩ := exists_ne_zero_mem_coordParallelepiped_of_geomMeanAbs_ge Λ
  have hneg_mem : ∀ γ : ℝ, -1 ≤ γ → γ < 0 → γ ∈ { γ : ℝ |
      ∀ᶠ t : ℝ in atTop, ∃ lam : Fin d → ℝ,
        (∀ i, 0 < lam i) ∧ ‖lam‖ ≤ t ∧ geomMeanAbs lam ≤ t ^ (-γ) ∧
        ∃ z ∈ Λ, z ≠ 0 ∧ z ∈ coordParallelepiped lam } := by
    intro γ hγ_ge hγ_lt
    have hpow_top : Tendsto (fun t : ℝ ↦ t ^ (-γ)) atTop atTop :=
      tendsto_rpow_atTop (by linarith : 0 < -γ)
    filter_upwards [hpow_top.eventually (eventually_ge_atTop C),
      eventually_ge_atTop (1 : ℝ)] with t htC ht1
    let lam : Fin d → ℝ := fun _ ↦ t ^ (-γ)
    have hlam_pos : ∀ i, 0 < lam i := fun _ ↦ Real.rpow_pos_of_pos (by linarith) _
    have hpi_eq : geomMeanAbs lam = t ^ (-γ) := by
      rw [geomMeanAbs_eq_rpow_prod]
      have hp : (∏ i : Fin d, |lam i|) = (t ^ (-γ)) ^ d := by
        simp [lam, abs_of_pos (Real.rpow_pos_of_pos (by linarith) (-γ))]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg (by linarith) _),
        mul_one_div_cancel hd_ne, Real.rpow_one]
    have hnorm_le : ‖lam‖ ≤ t := by
      rw [pi_norm_le_iff_of_nonneg (by linarith)]
      intro i
      rw [Real.norm_eq_abs, abs_of_pos (hlam_pos i)]
      calc t ^ (-γ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
        _ = t := Real.rpow_one t
    exact ⟨lam, hlam_pos, hnorm_le, hpi_eq.le, hMink lam hlam_pos (hpi_eq.symm ▸ htC)⟩
  by_contra! hlt
  induction hsup : weakUniformLatticeExponent Λ using EReal.rec with
  | bot =>
    have hle : ((-1 / 2 : ℝ) : EReal) ≤ ⊥ :=
      hsup ▸ le_erealSup_of_mem (hneg_mem (-1 / 2) (by norm_num) (by norm_num))
    exact not_le_of_gt (EReal.bot_lt_coe (-1 / 2)) hle
  | coe r =>
    rw [hsup] at hlt
    have hr : r < 0 := EReal.coe_lt_coe_iff.mp hlt
    let γ : ℝ := max (r / 2) (-1)
    have hle : (γ : EReal) ≤ (r : EReal) :=
      hsup ▸ le_erealSup_of_mem (hneg_mem γ (le_max_right _ _) (max_lt (by linarith) (by norm_num)))
    have hγr : γ ≤ r := EReal.coe_le_coe_iff.mp hle
    have hr2 : r / 2 ≤ γ := le_max_left _ _
    linarith
  | top =>
    rw [hsup] at hlt
    exact not_top_lt hlt

/-- Comparison $\hat\omega(\Lambda) \le \hat{\hat\omega}(\Lambda)$ for full-rank lattices in
$\mathbb{R}^d$ with $d \ge 2$ (`weak_exp_real_number.tex:L263-264`). -/
theorem strongUniformLatticeExponent_le_weakUniform {d : ℕ} (hd : 2 ≤ d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    strongUniformLatticeExponent Λ ≤ weakUniformLatticeExponent Λ := by
  have _ : NeZero d := ⟨by omega⟩
  refine erealSup_le fun γ hγ ↦ ?_
  by_cases hγ0 : γ < 0
  · exact le_trans (EReal.coe_le_coe_iff.mpr hγ0.le) (zero_le_weakUniformLatticeExponent Λ)
  · have hγ0' : 0 ≤ γ := not_lt.mp hγ0
    apply le_erealSup_of_mem
    change ∀ᶠ t : ℝ in atTop, _
    filter_upwards [hγ, eventually_gt_atTop (1 : ℝ)] with t ht ht1
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let lam : Fin d → ℝ := fun i ↦
      if i = i₀ then t ^ (-(d : ℝ) * γ - ((d : ℝ) - 1)) else t
    have hlam_pos : ∀ i, 0 < lam i := by
      intro i
      dsimp [lam]
      split_ifs
      · exact Real.rpow_pos_of_pos ht_pos _
      · exact ht_pos
    have hlam_i₀_le : lam i₀ ≤ t := by
      dsimp [lam]
      have hexp : -(d : ℝ) * γ - ((d : ℝ) - 1) ≤ 1 := by
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      calc t ^ (-(d : ℝ) * γ - ((d : ℝ) - 1)) ≤ t ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht1.le hexp
        _ = t := Real.rpow_one t
    have hlam_norm : ‖lam‖ = t := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg ht_pos.le]
        intro i
        rw [Real.norm_eq_abs, abs_of_pos (hlam_pos i)]
        dsimp [lam]
        split_ifs
        · exact hlam_i₀_le
        · exact le_rfl
      · have hi₁ : lam i₁ = t := by
          dsimp [lam, i₀, i₁]
        simpa [Real.norm_eq_abs, hi₁, abs_of_pos ht_pos] using norm_le_pi_norm lam i₁
    have hlam_pi : geomMeanAbs lam = t ^ (-γ) := by
      rw [geomMeanAbs_eq_rpow_prod]
      have hprod : (∏ i : Fin d, |lam i|) = t ^ (-(d : ℝ) * γ) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ |lam i|) (Finset.mem_univ i₀)]
        have hi₀ : |lam i₀| = t ^ (-(d : ℝ) * γ - ((d : ℝ) - 1)) := by
          dsimp [lam]
          exact abs_of_pos (Real.rpow_pos_of_pos ht_pos _)
        have herase : ∏ i ∈ Finset.univ.erase i₀, |lam i| = t ^ (d - 1) := by
          have heq : ∀ i ∈ Finset.univ.erase i₀, |lam i| = t := by
            intro i hi
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp [lam, hne, abs_of_pos ht_pos]
          rw [Finset.prod_congr rfl heq, Finset.prod_const]
          simp
        rw [hi₀, herase, ← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht_pos]
        congr 1
        have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d)
        rw [hd1]
        ring
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hprod, ← Real.rpow_mul ht_pos.le]
      congr 1
      field_simp [hd_ne]
    exact ⟨lam, hlam_pos, hlam_norm.le, hlam_pi.le, ht lam hlam_pos hlam_norm hlam_pi⟩

/-- Comparison $\hat{\hat\omega}(\Lambda) \le \omega(\Lambda)$
(`weak_exp_real_number.tex:L262-263`). -/
theorem weakUniformLatticeExponent_le_regular {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) :
    weakUniformLatticeExponent Λ ≤ regularLatticeExponent Λ :=
  erealSup_mono fun _ hγ ↦ hγ.frequently

/-- Section 3 (`weak_exp_real_number.tex:L271`): whenever $\Pi(\mathbf{z})$ is bounded away from
zero on $\Lambda \setminus \{\mathbf{0}\}$, both $\omega(\Lambda) = 0$ and
$\hat{\hat\omega}(\Lambda) = 0$. -/
theorem regularLatticeExponent_eq_zero_of_geomMeanAbs_bddBelow_pos {d : ℕ} [NeZero d]
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ z ∈ Λ, z ≠ 0 → c ≤ geomMeanAbs z) :
    regularLatticeExponent Λ = 0 ∧ weakUniformLatticeExponent Λ = 0 := by
  have h0_le_w : (0 : EReal) ≤ weakUniformLatticeExponent Λ :=
    zero_le_weakUniformLatticeExponent Λ
  have hw_le_r : weakUniformLatticeExponent Λ ≤ regularLatticeExponent Λ :=
    weakUniformLatticeExponent_le_regular Λ
  have hr_le_0 : regularLatticeExponent Λ ≤ 0 := by
    rw [regularLatticeExponent_eq_pointwise]
    refine erealSup_le fun γ hγ ↦ ?_
    change (γ : EReal) ≤ ((0 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    by_contra! hγ_pos
    have htend : Tendsto (fun t : ℝ ↦ t ^ (-γ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hγ_pos
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hc_pos))
    obtain ⟨t, htT₀, z, hzΛ, hzne, -, hzpi⟩ := frequently_atTop.mp hγ T₀
    have hlt : t ^ (-γ) < c := hT₀ t htT₀
    linarith [hc z hzΛ hzne]
  exact ⟨le_antisymm hr_le_0 (le_trans h0_le_w hw_le_r),
    le_antisymm (le_trans hw_le_r hr_le_0) h0_le_w⟩

/-! ### Symmetries and rational evaluation of $\Lambda_\theta$ -/

/-- Sign-flipping the first coordinate maps $\Lambda_\theta$ bijectively onto $\Lambda_{-\theta}$,
preserving $|\cdot|$ and $\Pi(\cdot)$. -/
@[simp]
theorem weakUniformLatticeExponent_thetaLattice_neg (θ : ℝ) :
    weakUniformLatticeExponent (thetaLattice (-θ)) =
      weakUniformLatticeExponent (thetaLattice θ) := by
  rw [weakUniformLatticeExponent_eq_pointwise, weakUniformLatticeExponent_eq_pointwise]
  congr 2
  ext γ
  change (∀ᶠ t : ℝ in atTop, _) ↔ (∀ᶠ t : ℝ in atTop, _)
  refine eventually_congr (Eventually.of_forall fun t ↦ ?_)
  let flip : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![-z 0, z 1]
  have hflip_norm : ∀ z, ‖flip z‖ = ‖z‖ := by
    intro z; rw [norm_fin_two, norm_fin_two]; simp [flip]
  have hflip_pi : ∀ z, geomMeanAbs (flip z) = geomMeanAbs z := by
    intro z
    have hsq : geomMeanAbs (flip z) ^ 2 = geomMeanAbs z ^ 2 := by
      rw [geomMeanAbs_sq_two, geomMeanAbs_sq_two]; simp [flip]
    nlinarith [geomMeanAbs_nonneg (flip z), geomMeanAbs_nonneg z]
  have hflip_mem :
      ∀ {α : ℝ} {z : Fin 2 → ℝ}, z ∈ thetaLattice α → flip z ∈ thetaLattice (-α) := by
    intro α z hz
    obtain ⟨x, y, rfl⟩ := mem_thetaLattice_iff.mp hz
    refine mem_thetaLattice_iff.mpr ⟨x, -y, ?_⟩
    ext i
    fin_cases i
    · simp [flip]
      ring
    · simp [flip]
  constructor
  · rintro ⟨z, hz, hzne, hzn, hzp⟩
    refine ⟨flip z, ?_, ?_, by rwa [hflip_norm], by rwa [hflip_pi]⟩
    · simpa using hflip_mem hz
    · intro h0
      have h00 : -z 0 = 0 := by simpa [flip] using congr_fun h0 0
      have h01 : z 1 = 0 := by simpa [flip] using congr_fun h0 1
      apply hzne
      ext i
      fin_cases i
      · simp [neg_eq_zero.mp h00]
      · simp [h01]
  · rintro ⟨z, hz, hzne, hzn, hzp⟩
    refine ⟨flip z, hflip_mem hz, ?_, by rwa [hflip_norm], by rwa [hflip_pi]⟩
    intro h0
    have h00 : -z 0 = 0 := by simpa [flip] using congr_fun h0 0
    have h01 : z 1 = 0 := by simpa [flip] using congr_fun h0 1
    apply hzne
    ext i
    fin_cases i
    · simp [neg_eq_zero.mp h00]
    · simp [h01]

/-- Inversion symmetry $\hat{\hat\omega}(\Lambda_{\theta^{-1}}) = \hat{\hat\omega}(\Lambda_\theta)$
for $\theta \ne 0$: $\Lambda_{\theta^{-1}}$ is homothetic (up to a coordinate sign flip) to
$\Lambda_\theta$ with scale factor $|\theta|^{-1}$. -/
theorem weakUniformLatticeExponent_thetaLattice_inv {θ : ℝ} (hθ : θ ≠ 0) :
    weakUniformLatticeExponent (thetaLattice θ⁻¹) =
      weakUniformLatticeExponent (thetaLattice θ) := by
  suffices hle : ∀ α : ℝ, α ≠ 0 →
      weakUniformLatticeExponent (thetaLattice α) ≤
        weakUniformLatticeExponent (thetaLattice α⁻¹) by
    exact le_antisymm (by simpa [inv_inv] using hle θ⁻¹ (inv_ne_zero hθ)) (hle θ hθ)
  intro α hα
  rw [weakUniformLatticeExponent_eq_pointwise, weakUniformLatticeExponent_eq_pointwise]
  apply erealSup_le_of_forall_lt
  intro γ hγ γ' hγ'
  let c : ℝ := |α|⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (abs_pos.mpr hα)
  have hpow_lim : Tendsto (fun s : ℝ ↦ c ^ (1 + γ) * s ^ (γ' - γ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < γ - γ')).const_mul
      (c ^ (1 + γ))).congr fun s ↦ by rw [show -(γ - γ') = γ' - γ by ring]
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hγ
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds zero_lt_one))
  rw [Set.mem_ofPred, eventually_atTop]
  refine ⟨max (c * max T₀ 1) (max S₁ 1), fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one
    (le_trans (le_max_right S₁ 1) (le_trans (le_max_right _ _) hs))
  let t : ℝ := s / c
  have ht_ge_T₀ : T₀ ≤ t := by
    have h1 : c * max T₀ 1 ≤ s := le_trans (le_max_left _ _) hs
    have h2 : max T₀ 1 ≤ s / c := (le_div_iff₀' hc_pos).mpr h1
    exact le_trans (le_max_left T₀ 1) h2
  obtain ⟨z, hzΛ, hzne, hznorm, hzpi⟩ := hT₀ t ht_ge_T₀
  obtain ⟨x, y, rfl⟩ := mem_thetaLattice_iff.mp hzΛ
  let w : Fin 2 → ℝ := thetaLatticeVec α⁻¹ y x
  have hw_eq : w = α⁻¹ • ![-thetaLatticeVec α x y 0, thetaLatticeVec α x y 1] := by
    ext i
    fin_cases i <;>
      simp only [w, Fin.zero_eta, Fin.mk_one, thetaLatticeVec_zero_apply,
        thetaLatticeVec_one_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul] <;>
      field_simp [hα] <;> ring
  have hw_ne : w ≠ 0 := by
    rw [ne_eq, thetaLatticeVec_eq_zero_iff]
    have hxy : ¬(x = 0 ∧ y = 0) := by rwa [← thetaLatticeVec_eq_zero_iff α x y]
    omega
  have hw_norm : ‖w‖ = c * ‖thetaLatticeVec α x y‖ := by
    rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_inv, norm_fin_two, norm_fin_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
  have hw_pi : geomMeanAbs w = c * geomMeanAbs (thetaLatticeVec α x y) := by
    rw [hw_eq, geomMeanAbs_smul, abs_inv]
    have hflip : geomMeanAbs ![-thetaLatticeVec α x y 0, thetaLatticeVec α x y 1] =
        geomMeanAbs (thetaLatticeVec α x y) := by
      have hsq : geomMeanAbs ![-thetaLatticeVec α x y 0, thetaLatticeVec α x y 1] ^ 2 =
          geomMeanAbs (thetaLatticeVec α x y) ^ 2 := by
        rw [geomMeanAbs_sq_two, geomMeanAbs_sq_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
      nlinarith [geomMeanAbs_nonneg ![-thetaLatticeVec α x y 0, thetaLatticeVec α x y 1],
        geomMeanAbs_nonneg (thetaLatticeVec α x y)]
    rw [hflip]
  refine ⟨w, thetaLatticeVec_mem α⁻¹ y x, hw_ne, ?_, ?_⟩
  · rw [hw_norm]
    calc c * ‖thetaLatticeVec α x y‖ ≤ c * t := mul_le_mul_of_nonneg_left hznorm hc_pos.le
      _ = s := mul_div_cancel₀ s hc_pos.ne'
  · rw [hw_pi]
    have hs_S₁ : S₁ ≤ s := le_trans (le_max_left S₁ 1) (le_trans (le_max_right _ _) hs)
    have hlt1 : c ^ (1 + γ) * s ^ (γ' - γ) < 1 := hS₁ s hs_S₁
    calc c * geomMeanAbs (thetaLatticeVec α x y)
        ≤ c * t ^ (-γ) := mul_le_mul_of_nonneg_left hzpi hc_pos.le
      _ = c ^ (1 : ℝ) * (s ^ (-γ) * c ^ γ) := by
        dsimp [t]
        rw [Real.rpow_one, Real.div_rpow hs_pos.le hc_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hc_pos.le, neg_neg]
      _ = c ^ (1 + γ) * s ^ (-γ) := by
        rw [← mul_assoc, mul_comm (c ^ (1 : ℝ)) (s ^ (-γ)), mul_assoc, ← Real.rpow_add hc_pos,
          mul_comm]
      _ = (c ^ (1 + γ) * s ^ (γ' - γ)) * s ^ (-γ') := by
        rw [mul_assoc, ← Real.rpow_add hs_pos]
        congr 2
        ring
      _ ≤ 1 * s ^ (-γ') := mul_le_mul_of_nonneg_right hlt1.le (Real.rpow_nonneg hs_pos.le _)
      _ = s ^ (-γ') := one_mul _

/-- **Theorem 2 (rational part)** (`\label{t:spectrum_of_the_weak_for_lattices}`,
`weak_exp_real_number.tex:L428, L905`): if $\theta \in \mathbb{Q}$, then
$\hat{\hat\omega}(\Lambda_\theta) = \infty$ and $\omega(\Lambda_\theta) = \infty$. -/
theorem weakUniformLatticeExponent_thetaLattice_of_rat {θ : ℝ} (hθ : ∃ r : ℚ, (r : ℝ) = θ) :
    weakUniformLatticeExponent (thetaLattice θ) = ⊤ := by
  obtain ⟨r, rfl⟩ := hθ
  rw [weakUniformLatticeExponent_eq_pointwise]
  apply erealSup_eq_top_of_univ
  intro γ
  let z : Fin 2 → ℝ := thetaLatticeVec (r : ℝ) (r.den : ℤ) r.num
  have hz_ne : z ≠ 0 := by
    rw [ne_eq, thetaLatticeVec_eq_zero_iff]
    have := r.den_nz
    omega
  have hz_pi : geomMeanAbs z = 0 := by
    have h0 : z 0 = 0 := by
      simp only [z, thetaLatticeVec_zero_apply, Int.cast_natCast, Rat.cast_def]
      have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      rw [div_mul_cancel₀ _ hd, sub_self]
    have hsq : geomMeanAbs z ^ 2 = 0 := by rw [geomMeanAbs_sq_two, h0]; simp
    nlinarith [geomMeanAbs_nonneg z]
  rw [Set.mem_ofPred, eventually_atTop]
  refine ⟨max ‖z‖ 1, fun t ht ↦ ?_⟩
  refine ⟨z, thetaLatticeVec_mem _ _ _, hz_ne, le_trans (le_max_left _ _) ht, ?_⟩
  rw [hz_pi]
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
  exact Real.rpow_nonneg ht_pos.le _

theorem regularLatticeExponent_thetaLattice_of_rat {θ : ℝ} (hθ : ∃ r : ℚ, (r : ℝ) = θ) :
    regularLatticeExponent (thetaLattice θ) = ⊤ := by
  rw [eq_top_iff, ← weakUniformLatticeExponent_thetaLattice_of_rat hθ]
  exact weakUniformLatticeExponent_le_regular (thetaLattice θ)

end Papers.arxiv_2507_03554
