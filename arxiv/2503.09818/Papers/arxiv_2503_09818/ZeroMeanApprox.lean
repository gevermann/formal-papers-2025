module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.FunctionSpaces

import Papers.arxiv_2503_09818.PolarHarmonicModes
import Papers.arxiv_2503_09818.RadialModes
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Zero-Mean Finite-Mode Approximation at $t = 0$

This module proves `exists_zeroMean_t_zero_approx_seq`, constructing for every zero-spherical-mean
weight-bounded continuous function `f ∈ zeroMeanC0Subspace N p` a sequence of finite-mode
zero-mean right-hand sides `g_m ∈ zeroMeanC0Subspace N p` together with exact `t = 0` solutions
`φ_m ∈ zeroMeanC1Subspace N p` of `L_0^κ φ_m = g_m`, satisfying `‖g_m‖ ≤ ‖f‖ + 1 / (m + 1)` and
converging uniformly to `f` on every compact subset of `puncturedBall N 1`.

## Main declarations

- `Papers.arxiv_2503_09818.exists_zeroMean_t_zero_approx_seq`: dense finite-mode approximation
  and exact `t = 0` solvability on `zeroMeanC0Subspace N p` for `3 ≤ N`, `N / (N - 1) < p < 2`,
  and `κ = ±p`.

## Source correspondence

Corresponds to the `t = 0` density / finite-mode approximation step bridging Lemma 2.8 to
Proposition 2.2 in
`main.tex`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal MvPolynomial RealInnerProductSpace

namespace Papers.arxiv_2503_09818

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)
private noncomputable abbrev UnitS (N : ℕ) := sphere (0 : Euc N) 1
private noncomputable abbrev sphMeas (N : ℕ) : Measure (UnitS N) :=
  (volume : Measure (Euc N)).toSphere

private lemma coe_finset_sum_weightedC0 {N : ℕ} {p : ℝ} {ι : Type*} (s : Finset ι)
    (g : ι → WeightedC0Space N p) (x : Euc N) :
    (∑ i ∈ s, g i : WeightedC0Space N p) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma solvesLt_finset_sum {N : ℕ} {p t κ : ℝ} {ι : Type*} (s : Finset ι)
    (Φ : ι → WeightedC1ZeroSpace N p) (G : ι → WeightedC0Space N p)
    (h : ∀ i ∈ s, solvesLt N p t κ (Φ i) (G i)) :
    solvesLt N p t κ (∑ i ∈ s, Φ i : WeightedC1ZeroSpace N p)
      (∑ i ∈ s, G i : WeightedC0Space N p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [WeightedC1ZeroSpace.coe_zero, WeightedC0Space.coe_zero] using solvesLt_zero N p t κ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, WeightedC1ZeroSpace.coe_add,
      WeightedC0Space.coe_add]
    exact solvesLt_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma zeroMeanPartC0_eq_self_of_mem {N : ℕ} {p : ℝ} {f : WeightedC0Space N p}
    (hf : f ∈ zeroMeanC0Subspace N p) :
    (zeroMeanPartC0 f : WeightedC0Space N p) = f := by
  have hrad : radialMeanC0 f = 0 := by
    refine WeightedC0Space.ext_puncturedBall fun x hx ↦ ?_
    obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx
    have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hr1 : ENNReal.ofReal ‖x‖ < 1 := by
      simpa [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx1
    have hmean := (hasZeroSphericalMeanOn_def _ _ _).mp
      (mem_zeroMeanC0Subspace_iff.mp hf) ‖x‖ hr0 hr1
    rw [radialMeanC0_apply_of_mem_puncturedBall f hx, TauCeti.sphericalMean_eq_integral]
    simp [hmean]
  rw [coe_zeroMeanPartC0, hrad, sub_zero]

private lemma zeroMeanPartC0_radial_polarHarmonicC0_eq_zero {N : ℕ} {p Mb : ℝ} (hN : 1 ≤ N)
    {b : ℝ → ℝ} {Y : C(UnitS N, ℝ)} (hY0 : ∃ c : ℝ, ∀ θ, Y θ = c)
    (hb_cont : ContinuousOn b (Ioo 0 1)) (hMb : 0 ≤ Mb)
    (hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ Mb) :
    (zeroMeanPartC0 (polarHarmonicC0 (p := p) b Y hb_cont hMb hb_bdd) :
      WeightedC0Space N p) = 0 := by
  obtain ⟨c, hc⟩ := hY0
  let T := polarHarmonicC0 (p := p) b Y hb_cont hMb hb_bdd
  have hrad : radialMeanC0 T = T := by
    refine WeightedC0Space.ext_puncturedBall fun x hx ↦ ?_
    obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx
    have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have : Nontrivial (Euc N) := inferInstance
    have : NeZero (sphMeas N) := ⟨(volume : Measure (Euc N)).toSphere_ne_zero⟩
    have hT_sphere : ∀ θ : UnitS N, T (‖x‖ • (θ : Euc N)) = b ‖x‖ * c := fun θ ↦ by
      have hnorm : ‖‖x‖ • (θ : Euc N)‖ = ‖x‖ := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
      have hmem : ‖x‖ • (θ : Euc N) ∈ puncturedBall N 1 :=
        mem_puncturedBall_iff.mpr ⟨hnorm.trans_lt hx1, norm_ne_zero_iff.mp (by linarith)⟩
      rw [polarHarmonicC0_apply_of_mem_puncturedBall b Y hb_cont hMb hb_bdd hmem,
        polarHarmonicFun_smul_sphere b Y hr0 θ, hc θ]
    have hTx : T x = b ‖x‖ * c := by
      rw [polarHarmonicC0_apply_of_mem_puncturedBall b Y hb_cont hMb hb_bdd hx,
        polarHarmonicFun_of_ne_zero b Y hx0, hc]
    rw [radialMeanC0_apply_of_mem_puncturedBall T hx, TauCeti.sphericalMean_eq_integral, hTx]
    simp_rw [zero_add, hT_sphere, integral_const, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ measureReal_univ_ne_zero, one_mul]
  rw [coe_zeroMeanPartC0, hrad, sub_self]

private lemma exists_fischer_decomp {N : ℕ} (hN : 1 ≤ N) :
    ∀ (d : ℕ) (P : MvPolynomial (Fin N) ℝ), P.IsHomogeneous d →
      ∃ H : ℕ → MvPolynomial (Fin N) ℝ,
        (∀ j ≤ d / 2, H j ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ (d - 2 * j)) ∧
        P = ∑ j ∈ Finset.range (d / 2 + 1), MvPolynomial.normSq (Fin N) ℝ ^ j * H j := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro P hP
    rcases lt_or_ge d 2 with hd | hd
    · have hharm : P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ d := by
        rw [MvPolynomial.harmonicSubmodule_eq_of_le_one (by omega)]
        exact hP
      refine ⟨fun _ ↦ P, fun j hj ↦ ?_, ?_⟩
      · have hj0 : j = 0 := by omega
        subst hj0
        simpa using hharm
      · have hd2 : d / 2 = 0 := Nat.div_eq_of_lt hd
        simp [hd2]
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      have hmem : P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ (e + 2) ⊔
          (MvPolynomial.homogeneousSubmodule (Fin N) ℝ e).map
            (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin N) ℝ)) := by
        rw [MvPolynomial.harmonicSubmodule_sup_map_mulLeft_normSq e]
        exact hP
      obtain ⟨h, hh, _, ⟨q, hq, rfl⟩, hadd⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨H', hH'_mem, hq_eq⟩ := ih e (by omega) q hq
      let H : ℕ → MvPolynomial (Fin N) ℝ := fun j ↦ match j with | 0 => h | j + 1 => H' j
      refine ⟨H, fun j hj ↦ ?_, ?_⟩
      · cases j with
        | zero => simpa [H] using hh
        | succ j =>
          have hje : j ≤ e / 2 := by omega
          simpa [H, show e + 2 - 2 * (j + 1) = e - 2 * j by omega] using hH'_mem j hje
      · have hdiv : (e + 2) / 2 + 1 = (e / 2 + 1) + 1 := by omega
        rw [hdiv, Finset.sum_range_succ']
        simp only [H, pow_zero, one_mul]
        have hmul : ∑ x ∈ Finset.range (e / 2 + 1),
            MvPolynomial.normSq (Fin N) ℝ ^ (x + 1) * H' x =
            MvPolynomial.normSq (Fin N) ℝ * q := by
          rw [hq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ', mul_assoc]
        rw [LinearMap.mulLeft_apply, ← hmul, add_comm] at hadd
        exact hadd.symm

private lemma exists_poly_approx_on_closedBall {N : ℕ} {F : Euc N → ℝ} (hF : Continuous F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : MvPolynomial (Fin N) ℝ,
      ∀ x ∈ closedBall (0 : Euc N) 1, |MvPolynomial.eval x Q - F x| ≤ δ := by
  let B := closedBall (0 : Euc N) 1
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let ballCoord (i : Fin N) : C(B, ℝ) :=
    ⟨fun x ↦ (x : Euc N) i, (EuclideanSpace.proj i).continuous.comp continuous_subtype_val⟩
  let ballEval : MvPolynomial (Fin N) ℝ →ₐ[ℝ] C(B, ℝ) := MvPolynomial.aeval ballCoord
  have hsep : ballEval.range.SeparatesPoints := by
    intro u v huv
    obtain ⟨i, hi⟩ : ∃ i : Fin N, (u : Euc N) i ≠ (v : Euc N) i := by
      by_contra! h
      exact huv (Subtype.ext (PiLp.ext h))
    refine ⟨ballEval (MvPolynomial.X i), Set.mem_image_of_mem _
      (AlgHom.mem_range_self _ (MvPolynomial.X i)), ?_⟩
    simp only [ballEval, MvPolynomial.aeval_X]
    exact hi
  let FC : C(B, ℝ) := ⟨fun x ↦ F x.1, hF.comp continuous_subtype_val⟩
  obtain ⟨⟨g, Q, hQ⟩, hg_dist⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      ballEval.range hsep FC δ hδ
  change ballEval Q = g at hQ
  refine ⟨Q, fun x hx ↦ ?_⟩
  let xB : B := ⟨x, hx⟩
  have hball : ballEval Q xB = MvPolynomial.eval x Q := by
    change (MvPolynomial.aeval ballCoord Q) xB = _
    rw [← ContinuousMap.evalAlgHom_apply ℝ ℝ xB, MvPolynomial.comp_aeval_apply]
    simp only [ContinuousMap.evalAlgHom_apply, MvPolynomial.aeval_eq_eval]
    rfl
  have hpt : |ballEval Q xB - FC xB| ≤ ‖g - FC‖ := by
    rw [← Real.norm_eq_abs, ← ContinuousMap.sub_apply, ← hQ]
    exact ContinuousMap.norm_coe_le_norm (ballEval Q - FC) xB
  rw [hball] at hpt
  exact hpt.trans hg_dist.le

private lemma exists_smooth_cutoffs (m : ℕ) :
    let a : ℝ := 1 / ((m : ℝ) + 4)
    let b : ℝ := 1 - 1 / ((m : ℝ) + 4)
    ∃ χ ψ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ r, χ r ∈ Icc 0 1) ∧
        (∀ r ∈ Icc (2 * a) (1 - 2 * a), χ r = 1) ∧ tsupport χ ⊆ Ioo a b ∧
      ContDiff ℝ ∞ ψ ∧ (∀ r, ψ r ∈ Icc 0 1) ∧
        (∀ r ∈ Icc a b, ψ r = 1) ∧ tsupport ψ ⊆ Ioo (a / 2) ((1 + b) / 2) := by
  intro a b
  have hm : (4 : ℝ) ≤ (m : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by positivity) hm
  have hsub1 : Icc (2 * a) (1 - 2 * a) ⊆ Ioo a b := fun r hr ↦
    ⟨by linarith [hr.1], by dsimp [b]; linarith [hr.2]⟩
  obtain ⟨χ, hχ_cd, hχ_rng, hχ_one, _, hχ_ts⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hsub1
  have hsub2 : Icc a b ⊆ Ioo (a / 2) ((1 + b) / 2) := fun r hr ↦
    ⟨by linarith [hr.1], by dsimp [b]; linarith [hr.2]⟩
  obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, _, hψ_ts⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hsub2
  exact ⟨χ, ψ, hχ_cd, fun r ↦ hχ_rng (mem_range_self r),
    fun r hr ↦ interior_subset (hχ_one hr), hχ_ts,
    hψ_cd, fun r ↦ hψ_rng (mem_range_self r),
    fun r hr ↦ interior_subset (hψ_one hr), hψ_ts⟩

private lemma continuous_cutoff_mul_weightedC0 {N : ℕ} {p a b : ℝ} (ha : 0 < a) (hb : b < 1)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ_ts : tsupport χ ⊆ Ioo a b)
    (f : WeightedC0Space N p) :
    Continuous (fun x : Euc N ↦ χ ‖x‖ * f x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ puncturedBall N 1
  · exact ((hχ_cont.comp continuous_norm).continuousOn.mul
      f.continuousOn_puncturedBall).continuousAt ((isOpen_puncturedBall N 1).mem_nhds hx)
  · have hzero : (fun y : Euc N ↦ χ ‖y‖ * f y) =ᶠ[𝓝 x] 0 := by
      have hcases : ‖x‖ < a ∨ b < ‖x‖ := by
        by_cases hx0 : x = 0
        · left; simp [hx0, ha]
        · right
          have h1 : 1 ≤ ‖x‖ := by
            by_contra! hlt
            exact hx (mem_puncturedBall_iff.mpr ⟨hlt, hx0⟩)
          linarith
      rcases hcases with hx_lo | hx_hi
      · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx_lo] with y hy
        have hnot : ‖y‖ ∉ tsupport χ := fun hm ↦ by linarith [(hχ_ts hm).1]
        simp [image_eq_zero_of_notMem_tsupport hnot]
      · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx_hi] with y hy
        have hnot : ‖y‖ ∉ tsupport χ := fun hm ↦ by linarith [(hχ_ts hm).2]
        simp [image_eq_zero_of_notMem_tsupport hnot]
    exact continuousAt_const.congr_of_eventuallyEq hzero

private lemma continuous_eval_poly {N : ℕ} (Q : MvPolynomial (Fin N) ℝ) :
    Continuous (fun x : Euc N ↦ MvPolynomial.eval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p₁ p₂ hp₁ hp₂ => simp_rw [map_add]; fun_prop
  | mul_X p₁ i hp₁ =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    have hi : Continuous (fun x : Euc N ↦ x i) := (EuclideanSpace.proj i).continuous
    fun_prop

private lemma eval_normSq_pow_mul_harmonic {N d j : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ (d - 2 * j)) (hj : j ≤ d / 2)
    (ψ : ℝ → ℝ) {x : Euc N} (hx : x ≠ 0) :
    ψ ‖x‖ * MvPolynomial.eval x (MvPolynomial.normSq (Fin N) ℝ ^ j * P) =
      polarHarmonicFun (fun r ↦ ψ r * r ^ d) (MvPolynomial.sphereEval P) x := by
  have hP_hom : P.IsHomogeneous (d - 2 * j) := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
  have hnorm_sq : MvPolynomial.eval x (MvPolynomial.normSq (Fin N) ℝ) = ‖x‖ ^ 2 := by
    rw [MvPolynomial.eval_normSq, EuclideanSpace.real_norm_sq_eq]
  have heval_P : MvPolynomial.eval x P = ‖x‖ ^ (d - 2 * j) * MvPolynomial.sphereEval P
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ :=
    hP_hom.eval_eq_norm_pow_mul_sphereEval hx
  rw [map_mul, map_pow, hnorm_sq, heval_P, polarHarmonicFun_of_ne_zero _ _ hx, ← pow_mul]
  set Yval := MvPolynomial.sphereEval P
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
  calc ψ ‖x‖ * (‖x‖ ^ (2 * j) * (‖x‖ ^ (d - 2 * j) * Yval))
      = ψ ‖x‖ * (‖x‖ ^ (2 * j) * ‖x‖ ^ (d - 2 * j)) * Yval := by ring
    _ = ψ ‖x‖ * ‖x‖ ^ d * Yval := by
      rw [← pow_add, show 2 * j + (d - 2 * j) = d by omega]

private lemma term_t_zero_solution {N d j : ℕ} {p κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_rng : ∀ r, ψ r ∈ Icc 0 1)
    (H : MvPolynomial (Fin N) ℝ)
    (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ (d - 2 * j)) :
    let b : ℝ → ℝ := fun r ↦ ψ r * r ^ d
    have hb_cont : ContinuousOn b (Ioo 0 1) :=
      (hψ_cd.continuous.mul (continuous_pow d)).continuousOn
    have hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ 1 := fun r hr ↦ by
      have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
      have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
      have hb_le : |b r| ≤ 1 := by
        dsimp [b]
        rw [abs_of_nonneg (mul_nonneg (hψ_rng r).1 (pow_nonneg hr.1.le d))]
        calc ψ r * r ^ d
            ≤ 1 * 1 := mul_le_mul (hψ_rng r).2 (pow_le_one₀ hr.1.le hr.2.le)
                (pow_nonneg hr.1.le d) zero_le_one
          _ = 1 := one_mul 1
      have hpow_le : r ^ (sigmaParam p + 2) ≤ 1 :=
        Real.rpow_le_one hr.1.le hr.2.le (by linarith)
      calc r ^ (sigmaParam p + 2) * |b r|
          ≤ 1 * 1 := mul_le_mul hpow_le hb_le (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    let T := polarHarmonicC0 (p := p) b (MvPolynomial.sphereEval H) hb_cont zero_le_one hb_bdd
    ∃ φ : WeightedC1ZeroSpace N p,
      φ ∈ zeroMeanC1Subspace N p ∧
      solvesLt N p 0 κ φ (zeroMeanPartC0 T : WeightedC0Space N p) := by
  intro b hb_cont hb_bdd T
  have hN1 : 1 ≤ N := by omega
  rcases Nat.eq_zero_or_pos (d - 2 * j) with hk0 | hk_pos
  · have hH0 : H ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ 0 := by rwa [hk0] at hH
    have hY0 : MvPolynomial.sphereEval H ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) 0 :=
      MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hH0
    have hconst := exists_eq_const_of_mem_sphericalHarmonicSubmodule_zero hY0
    have hT0 : (zeroMeanPartC0 T : WeightedC0Space N p) = 0 :=
      zeroMeanPartC0_radial_polarHarmonicC0_eq_zero hN1 hconst hb_cont zero_le_one hb_bdd
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [hT0, WeightedC1ZeroSpace.coe_zero, WeightedC0Space.coe_zero]
    exact solvesLt_zero N p 0 κ
  · set k : ℕ := d - 2 * j
    have hY : MvPolynomial.sphereEval H ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k :=
      MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hH
    have hT_zm : T ∈ zeroMeanC0Subspace N p :=
      polarHarmonicC0_mem_zeroMeanC0Subspace hk_pos b hY hb_cont zero_le_one hb_bdd
    have hT_eq : (zeroMeanPartC0 T : WeightedC0Space N p) = T := zeroMeanPartC0_eq_self_of_mem hT_zm
    have hμ : (N : ℝ) - 1 ≤ sphereEigenvalue N k := le_sphereEigenvalue_of_one_le hN1 hk_pos
    obtain ⟨C, hC_pos, hsol⟩ :=
      exists_eulerModeZeroT_solution hN hp_lo hp_hi hκ hμ
    obtain ⟨ha_cd, ha_cont, ha1, hode, ha_bdd⟩ := hsol zero_le_one b hb_cont hb_bdd
    let a := eulerModeZeroT N p κ (sphereEigenvalue N k) b
    let φ := polarHarmonicC1 (p := p) a hY (ha_cd.of_le one_le_two) ha_cont ha1
      (mul_nonneg hC_pos.le zero_le_one) ha_bdd
    refine ⟨φ, polarHarmonicC1_mem_zeroMeanC1Subspace hk_pos a hY _ ha_cont ha1 _ ha_bdd, ?_⟩
    rw [hT_eq]
    refine solvesLt_polarHarmonicC1 hN hp_lo le_rfl hY ha_cd ha_cont ha1 hb_cont _ ha_bdd
      zero_le_one hb_bdd fun r hr ↦ ?_
    simpa only [zero_mul, add_zero] using hode r hr

private lemma exists_zeroMean_t_zero_approx_at {N : ℕ} {p κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p)
    (f : WeightedC0Space N p) (hf : f ∈ zeroMeanC0Subspace N p) (m : ℕ) :
    ∃ (g : WeightedC0Space N p) (φ : WeightedC1ZeroSpace N p),
      g ∈ zeroMeanC0Subspace N p ∧
      φ ∈ zeroMeanC1Subspace N p ∧
      solvesLt N p 0 κ φ g ∧
      ‖g‖ ≤ ‖f‖ + 1 / ((m : ℝ) + 1) ∧
      (∀ x ∈ puncturedBall N 1,
        ‖x‖ ^ (sigmaParam p + 2) * |g x - f x| ≤ 1 / ((m : ℝ) + 1) +
          (if ‖x‖ ∈ Icc (2 * (1 / ((m : ℝ) + 4))) (1 - 2 * (1 / ((m : ℝ) + 4))) then 0
          else 2 * ‖f‖)) := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hN1 : 1 ≤ N := by omega
  set a : ℝ := 1 / ((m : ℝ) + 4)
  set b : ℝ := 1 - 1 / ((m : ℝ) + 4)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by positivity) hm4
  have hb_lt : b < 1 := by dsimp [b]; linarith
  obtain ⟨χ, ψ, hχ_cd, hχ_rng, hχ_one, hχ_ts, hψ_cd, hψ_rng, hψ_one, _⟩ := exists_smooth_cutoffs m
  let F : Euc N → ℝ := fun x ↦ χ ‖x‖ * f x
  have hF_cont : Continuous F :=
    continuous_cutoff_mul_weightedC0 ha_pos hb_lt hχ_cd.continuous hχ_ts f
  have hF_bdd : ∀ x ∈ puncturedBall N 1, ‖x‖ ^ (sigmaParam p + 2) * |F x| ≤ ‖f‖ := fun x hx ↦ by
    have hχ_abs : |χ ‖x‖| ≤ 1 := by
      rw [abs_of_nonneg (hχ_rng ‖x‖).1]
      exact (hχ_rng ‖x‖).2
    calc ‖x‖ ^ (sigmaParam p + 2) * |χ ‖x‖ * f x|
        = |χ ‖x‖| * (‖x‖ ^ (sigmaParam p + 2) * |f x|) := by rw [abs_mul]; ring
      _ ≤ 1 * ‖f‖ := mul_le_mul hχ_abs (f.le_norm_of_mem_puncturedBall hx)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (abs_nonneg _)) zero_le_one
      _ = ‖f‖ := one_mul _
  let F_C0 : WeightedC0Space N p :=
    WeightedC0Space.ofContinuousOn F hF_cont.continuousOn f.norm_nonneg hF_bdd
  have hF_zm : F_C0 ∈ zeroMeanC0Subspace N p := by
    rw [mem_zeroMeanC0Subspace_iff, hasZeroSphericalMeanOn_def]
    intro r hr0 hr1
    have hr_lt : r < 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa [ENNReal.ofReal_one] using hr1)
    have hmem : ∀ θ : UnitS N, r • (θ : Euc N) ∈ puncturedBall N 1 := fun θ ↦ by
      have hn : ‖r • (θ : Euc N)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
      exact mem_puncturedBall_iff.mpr ⟨hn.trans_lt hr_lt, norm_ne_zero_iff.mp (by linarith)⟩
    have heq : ∀ θ : UnitS N, F_C0 (r • (θ : Euc N)) = χ r * f (r • (θ : Euc N)) := fun θ ↦ by
      have hn : ‖r • (θ : Euc N)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
      rw [WeightedC0Space.ofContinuousOn_apply_of_mem _ _ _ _ (hmem θ)]
      simp [F, hn]
    simp_rw [heq, integral_const_mul,
      (hasZeroSphericalMeanOn_def _ _ _).mp (mem_zeroMeanC0Subspace_iff.mp hf) r hr0 hr1, mul_zero]
  have hF_norm : ‖F_C0‖ ≤ ‖f‖ := WeightedC0Space.norm_ofContinuousOn_le _ _ _ _
  have hψF : ∀ x : Euc N, ψ ‖x‖ * F x = F x := fun x ↦ by
    by_cases hx : ‖x‖ ∈ Icc a b
    · simp [F, hψ_one ‖x‖ hx]
    · have hnot : ‖x‖ ∉ tsupport χ := fun hm ↦ hx (Ioo_subset_Icc_self (hχ_ts hm))
      simp [F, image_eq_zero_of_notMem_tsupport hnot]
  set δ : ℝ := 1 / (2 * ((m : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨Q, hQ⟩ := exists_poly_approx_on_closedBall hF_cont hδ
  have hQ_decomp : ∀ d : ℕ, ∃ H : ℕ → MvPolynomial (Fin N) ℝ,
      (∀ j ≤ d / 2, H j ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ (d - 2 * j)) ∧
      Q.homogeneousComponent d =
        ∑ j ∈ Finset.range (d / 2 + 1), MvPolynomial.normSq (Fin N) ℝ ^ j * H j :=
    fun d ↦ exists_fischer_decomp hN1 d (Q.homogeneousComponent d)
      (MvPolynomial.homogeneousComponent_isHomogeneous d Q)
  choose H hH_mem hH_eq using hQ_decomp
  let bProf (d : ℕ) : ℝ → ℝ := fun r ↦ ψ r * r ^ d
  have hb_cont (d : ℕ) : ContinuousOn (bProf d) (Ioo 0 1) :=
    (hψ_cd.continuous.mul (continuous_pow d)).continuousOn
  have hb_bdd (d : ℕ) : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |bProf d r| ≤ 1 :=
    fun r hr ↦ by
      have hle1 : |bProf d r| ≤ 1 := by
        dsimp [bProf]
        rw [abs_of_nonneg (mul_nonneg (hψ_rng r).1 (pow_nonneg hr.1.le d))]
        calc ψ r * r ^ d
            ≤ 1 * 1 := mul_le_mul (hψ_rng r).2 (pow_le_one₀ hr.1.le hr.2.le)
                (pow_nonneg hr.1.le d) zero_le_one
          _ = 1 := one_mul 1
      calc r ^ (sigmaParam p + 2) * |bProf d r|
          ≤ 1 * 1 := mul_le_mul (Real.rpow_le_one hr.1.le hr.2.le (by linarith)) hle1
              (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  let termC0 (d j : ℕ) : WeightedC0Space N p :=
    polarHarmonicC0 (p := p) (bProf d) (MvPolynomial.sphereEval (H d j))
      (hb_cont d) zero_le_one (hb_bdd d)
  let q_fun : Euc N → ℝ := fun x ↦ ψ ‖x‖ * MvPolynomial.eval x Q
  have hq_cont : Continuous q_fun := (hψ_cd.continuous.comp continuous_norm).mul
    (continuous_eval_poly Q)
  have hq_bdd : ∃ Cq ≥ 0, ∀ x ∈ puncturedBall N 1, ‖x‖ ^ (sigmaParam p + 2) * |q_fun x| ≤ Cq := by
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Euc N) 1).exists_bound_of_continuousOn
      hq_cont.continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have hx_cl : x ∈ closedBall (0 : Euc N) 1 :=
      mem_closedBall_zero_iff.mpr (mem_puncturedBall_iff.mp hx).1.le
    have hpow : ‖x‖ ^ (sigmaParam p + 2) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg x) (mem_puncturedBall_iff.mp hx).1.le (by linarith)
    calc ‖x‖ ^ (sigmaParam p + 2) * |q_fun x|
        ≤ 1 * max M0 0 := mul_le_mul hpow ((hM0 x hx_cl).trans (le_max_left _ _))
          (abs_nonneg _) zero_le_one
      _ = max M0 0 := one_mul _
  obtain ⟨Cq, hCq0, hCq⟩ := hq_bdd
  let q_C0 : WeightedC0Space N p :=
    WeightedC0Space.ofContinuousOn q_fun hq_cont.continuousOn hCq0 hCq
  have hq_sum : q_C0 = ∑ d ∈ Finset.range (Q.totalDegree + 1),
      ∑ j ∈ Finset.range (d / 2 + 1), termC0 d j := by
    refine WeightedC0Space.ext_puncturedBall fun x hx ↦ ?_
    have hx0 : x ≠ 0 := (mem_puncturedBall_iff.mp hx).2
    rw [WeightedC0Space.ofContinuousOn_apply_of_mem _ _ _ _ hx, coe_finset_sum_weightedC0]
    simp_rw [coe_finset_sum_weightedC0]
    have hQ_eq : Q = ∑ d ∈ Finset.range (Q.totalDegree + 1),
        ∑ j ∈ Finset.range (d / 2 + 1), MvPolynomial.normSq (Fin N) ℝ ^ j * H d j := by
      conv_lhs => rw [(MvPolynomial.sum_homogeneousComponent (φ := Q)).symm]
      refine Finset.sum_congr rfl fun d _ ↦ hH_eq d
    have hrhs : (∑ d ∈ Finset.range (Q.totalDegree + 1),
        ∑ j ∈ Finset.range (d / 2 + 1), termC0 d j x) =
        ∑ d ∈ Finset.range (Q.totalDegree + 1),
          ∑ j ∈ Finset.range (d / 2 + 1),
            ψ ‖x‖ * MvPolynomial.eval x (MvPolynomial.normSq (Fin N) ℝ ^ j * H d j) := by
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ d / 2 := by
        have := Finset.mem_range.mp hj
        omega
      rw [polarHarmonicC0_apply_of_mem_puncturedBall _ _ _ _ _ hx]
      exact (eval_normSq_pow_mul_harmonic (hH_mem d j hj') hj' ψ hx0).symm
    rw [hrhs]
    conv_lhs => dsimp only [q_fun]; rw [hQ_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
  let g : WeightedC0Space N p := (zeroMeanPartC0 q_C0 : WeightedC0Space N p)
  have hg_zm : g ∈ zeroMeanC0Subspace N p := (zeroMeanPartC0 q_C0).2
  have hg_sum : g = ∑ d ∈ Finset.range (Q.totalDegree + 1),
      ∑ j ∈ Finset.range (d / 2 + 1), (zeroMeanPartC0 (termC0 d j) : WeightedC0Space N p) := by
    dsimp only [g]
    rw [hq_sum, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_sum, Submodule.coe_sum]
  have hterm_sol : ∀ d ∈ Finset.range (Q.totalDegree + 1), ∀ j ∈ Finset.range (d / 2 + 1),
      ∃ φ_dj : WeightedC1ZeroSpace N p, φ_dj ∈ zeroMeanC1Subspace N p ∧
        solvesLt N p 0 κ φ_dj (zeroMeanPartC0 (termC0 d j) : WeightedC0Space N p) := by
    intro d _ j hj
    have hj' : j ≤ d / 2 := by have := Finset.mem_range.mp hj; omega
    exact term_t_zero_solution hN hp_lo hp_hi hκ hψ_cd hψ_rng (H d j) (hH_mem d j hj')
  let Φ : ℕ → ℕ → WeightedC1ZeroSpace N p := fun d j ↦
    if hd : d ∈ Finset.range (Q.totalDegree + 1) then
      if hj : j ∈ Finset.range (d / 2 + 1) then
        Classical.choose (hterm_sol d hd j hj)
      else 0
    else 0
  let φ : WeightedC1ZeroSpace N p :=
    ∑ d ∈ Finset.range (Q.totalDegree + 1), ∑ j ∈ Finset.range (d / 2 + 1), Φ d j
  have hφ_zm : φ ∈ zeroMeanC1Subspace N p := by
    refine Submodule.sum_mem _ fun d hd ↦ Submodule.sum_mem _ fun j hj ↦ ?_
    dsimp only [Φ]
    split_ifs
    exact (Classical.choose_spec (hterm_sol d hd j hj)).1
  have hφ_sol : solvesLt N p 0 κ φ g := by
    rw [hg_sum]
    refine solvesLt_finset_sum _ _ _ fun d hd ↦ ?_
    refine solvesLt_finset_sum _ _ _ fun j hj ↦ ?_
    dsimp only [Φ]
    split_ifs
    exact (Classical.choose_spec (hterm_sol d hd j hj)).2
  have hqF_norm : ‖q_C0 - F_C0‖ ≤ δ := by
    refine (WeightedC0Space.norm_le_iff hδ.le).mpr fun x hx ↦ ?_
    rw [WeightedC0Space.sub_apply, WeightedC0Space.ofContinuousOn_apply_of_mem _ _ _ _ hx,
      WeightedC0Space.ofContinuousOn_apply_of_mem _ _ _ _ hx]
    have hx_cl : x ∈ closedBall (0 : Euc N) 1 :=
      mem_closedBall_zero_iff.mpr (mem_puncturedBall_iff.mp hx).1.le
    have hdiff : q_fun x - F x = ψ ‖x‖ * (MvPolynomial.eval x Q - F x) := by
      dsimp only [q_fun]
      conv_lhs => rw [← hψF x]
      ring
    rw [hdiff, abs_mul]
    have hψ_abs : |ψ ‖x‖| ≤ 1 := by
      rw [abs_of_nonneg (hψ_rng ‖x‖).1]
      exact (hψ_rng ‖x‖).2
    have hpow : ‖x‖ ^ (sigmaParam p + 2) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg x) (mem_puncturedBall_iff.mp hx).1.le (by linarith)
    calc ‖x‖ ^ (sigmaParam p + 2) * (|ψ ‖x‖| * |MvPolynomial.eval x Q - F x|)
        ≤ 1 * (1 * δ) := mul_le_mul hpow (mul_le_mul hψ_abs (hQ x hx_cl) (abs_nonneg _)
          zero_le_one) (by positivity) zero_le_one
      _ = δ := by ring
  have hgF_norm : ‖g - F_C0‖ ≤ 1 / ((m : ℝ) + 1) := by
    have hsub : g - F_C0 = (zeroMeanPartC0 (q_C0 - F_C0) : WeightedC0Space N p) := by
      dsimp only [g]
      rw [map_sub, Submodule.coe_sub, zeroMeanPartC0_eq_self_of_mem hF_zm]
    rw [hsub]
    calc ‖(zeroMeanPartC0 (q_C0 - F_C0) : WeightedC0Space N p)‖
        ≤ 2 * ‖q_C0 - F_C0‖ := norm_zeroMeanPartC0_le (q_C0 - F_C0)
      _ ≤ 2 * δ := mul_le_mul_of_nonneg_left hqF_norm (by positivity)
      _ = 1 / ((m : ℝ) + 1) := by dsimp [δ]; field_simp
  have hg_norm : ‖g‖ ≤ ‖f‖ + 1 / ((m : ℝ) + 1) := by
    calc ‖g‖ = ‖F_C0 + (g - F_C0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖F_C0‖ + ‖g - F_C0‖ := norm_add_le _ _
      _ ≤ ‖f‖ + 1 / ((m : ℝ) + 1) := add_le_add hF_norm hgF_norm
  refine ⟨g, φ, hg_zm, hφ_zm, hφ_sol, hg_norm, fun x hx ↦ ?_⟩
  have h1 : ‖x‖ ^ (sigmaParam p + 2) * |g x - F_C0 x| ≤ 1 / ((m : ℝ) + 1) := by
    simpa [WeightedC0Space.sub_apply] using
      ((g - F_C0).le_norm_of_mem_puncturedBall hx).trans hgF_norm
  have h2 : ‖x‖ ^ (sigmaParam p + 2) * |F_C0 x - f x| ≤
      if ‖x‖ ∈ Icc (2 * a) (1 - 2 * a) then 0 else 2 * ‖f‖ := by
    rw [WeightedC0Space.ofContinuousOn_apply_of_mem _ _ _ _ hx]
    split_ifs with hmem
    · simp [F, hχ_one ‖x‖ hmem]
    · have htri : |F x - f x| ≤ |F x| + |f x| := by
        simpa [sub_eq_add_neg] using abs_add_le (F x) (-f x)
      calc ‖x‖ ^ (sigmaParam p + 2) * |F x - f x|
          ≤ ‖x‖ ^ (sigmaParam p + 2) * |F x| + ‖x‖ ^ (sigmaParam p + 2) * |f x| := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (norm_nonneg x) _)
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (hF_bdd x hx) (f.le_norm_of_mem_puncturedBall hx)
        _ = 2 * ‖f‖ := (two_mul ‖f‖).symm
  have htri : |g x - f x| ≤ |g x - F_C0 x| + |F_C0 x - f x| := by
    simpa using abs_add_le (g x - F_C0 x) (F_C0 x - f x)
  calc ‖x‖ ^ (sigmaParam p + 2) * |g x - f x|
      ≤ ‖x‖ ^ (sigmaParam p + 2) * |g x - F_C0 x| + ‖x‖ ^ (sigmaParam p + 2) * |F_C0 x - f x| := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (norm_nonneg x) _)
    _ ≤ 1 / ((m : ℝ) + 1) +
        (if ‖x‖ ∈ Icc (2 * a) (1 - 2 * a) then 0 else 2 * ‖f‖) := add_le_add h1 h2

/-- **`t = 0` finite-mode approximation and exact solvability on `zeroMeanC0Subspace N p`.**
For `3 ≤ N`, `N / (N - 1) < p < 2`, `κ = ±p`, and every `f ∈ zeroMeanC0Subspace N p`, there exist
sequences `g_seq` in `zeroMeanC0Subspace N p` and `φ_seq` in `zeroMeanC1Subspace N p` such that
`L_0^κ (φ_seq m) = g_seq m` weakly on `B_1 \ {0}`, `‖g_seq m‖ ≤ ‖f‖ + 1 / (m + 1)` for all `m`,
and `g_seq m → f` uniformly on every compact subset `K ⊆ puncturedBall N 1`. -/
theorem exists_zeroMean_t_zero_approx_seq {N : ℕ} {p κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p)
    (f : WeightedC0Space N p) (hf : f ∈ zeroMeanC0Subspace N p) :
    ∃ (g_seq : ℕ → WeightedC0Space N p) (φ_seq : ℕ → WeightedC1ZeroSpace N p),
      (∀ m, g_seq m ∈ zeroMeanC0Subspace N p) ∧
      (∀ m, φ_seq m ∈ zeroMeanC1Subspace N p) ∧
      (∀ m, solvesLt N p 0 κ (φ_seq m) (g_seq m)) ∧
      (∀ m, ‖g_seq m‖ ≤ ‖f‖ + 1 / ((m : ℝ) + 1)) ∧
      (∀ K ⊆ puncturedBall N 1, IsCompact K →
        TendstoUniformlyOn (fun m x ↦ g_seq m x) f atTop K) := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  choose g_seq φ_seq hg_zm hφ_zm hsol hnorm hpt using
    fun m : ℕ ↦ exists_zeroMean_t_zero_approx_at hN hp_lo hp_hi hκ f hf m
  refine ⟨g_seq, φ_seq, hg_zm, hφ_zm, hsol, hnorm, fun K hK_sub hK_cpt ↦ ?_⟩
  let U : ℕ → Set (Euc N) := fun n ↦
    {x | 2 * (1 / ((n : ℝ) + 4)) < ‖x‖ ∧ ‖x‖ < 1 - 2 * (1 / ((n : ℝ) + 4))}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_mono : Monotone U := fun m n hmn x hx ↦ by
    have hm4 : (0 : ℝ) < (m : ℝ) + 4 := by positivity
    have hle : 1 / ((n : ℝ) + 4) ≤ 1 / ((m : ℝ) + 4) :=
      div_le_div_of_nonneg_left zero_le_one hm4 (by gcongr)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK_cov : K ⊆ ⋃ n : ℕ, U n := fun x hx ↦ by
    obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp (hK_sub hx)
    have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set η : ℝ := min ‖x‖ (1 - ‖x‖) / 2
    have hη : 0 < η := by positivity
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hn4 : 1 / ((n : ℝ) + 4) ≤ 1 / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have h2 : 2 * (1 / ((n : ℝ) + 4)) < min ‖x‖ (1 - ‖x‖) := by
      dsimp only [η] at hn
      linarith
    exact ⟨lt_of_lt_of_le h2 (min_le_left _ _), by linarith [lt_of_lt_of_le h2 (min_le_right _ _)]⟩
  obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover U hU_open hK_cov
  set M₀ : ℕ := s.sup id
  have hK_UM₀ : ∀ m ≥ M₀, ∀ x ∈ K,
      ‖x‖ ∈ Icc (2 * (1 / ((m : ℝ) + 4))) (1 - 2 * (1 / ((m : ℝ) + 4))) := fun m hm x hx ↦ by
    obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hxm := hU_mono ((Finset.le_sup hn).trans hm) hxn
    exact ⟨hxm.1.le, hxm.2.le⟩
  set r₀ : ℝ := 2 * (1 / ((M₀ : ℝ) + 4))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_pow : 0 < r₀ ^ (sigmaParam p + 2) := Real.rpow_pos_of_pos hr₀_pos _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt (mul_pos hε hr₀_pow)
  refine eventually_atTop.mpr ⟨max M₀ M₁, fun m hm x hx ↦ ?_⟩
  have hm0 : M₀ ≤ m := (le_max_left _ _).trans hm
  have hm1 : M₁ ≤ m := (le_max_right _ _).trans hm
  have hx_mem := hK_UM₀ m hm0 x hx
  have hpt_m := hpt m x (hK_sub hx)
  simp only [hx_mem, ↓reduceIte, add_zero] at hpt_m
  have hx_r0 : r₀ ≤ ‖x‖ := (hK_UM₀ M₀ le_rfl x hx).1
  have hpow_le : r₀ ^ (sigmaParam p + 2) ≤ ‖x‖ ^ (sigmaParam p + 2) :=
    Real.rpow_le_rpow hr₀_pos.le hx_r0 (by linarith)
  have hmul : r₀ ^ (sigmaParam p + 2) * |g_seq m x - f x| ≤ 1 / ((m : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)).trans hpt_m
  have hm_lt : 1 / ((m : ℝ) + 1) < r₀ ^ (sigmaParam p + 2) * ε :=
    ((div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hm1)).trans_lt hM₁).trans_eq (mul_comm _ _)
  rw [dist_comm, Real.dist_eq]
  have hdiv : |g_seq m x - f x| ≤ (1 / ((m : ℝ) + 1)) / r₀ ^ (sigmaParam p + 2) :=
    (le_div_iff₀' hr₀_pow).mpr hmul
  exact hdiv.trans_lt ((div_lt_iff₀' hr₀_pow).mpr hm_lt)

end Papers.arxiv_2503_09818
