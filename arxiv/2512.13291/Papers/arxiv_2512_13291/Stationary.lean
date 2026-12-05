module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.QuenchingCriteria
import Papers.arxiv_2512_13291.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stationary Solutions Near Zero, Global Bounds, and Universal Quenching

Formalization of Lemma 2.5, Lemma 3.1, and Lemma 3.2(i) of `arXiv:2512.13291`:
* `Papers.arxiv_2512_13291.kernelOp_sub_id_injective` and
  `Papers.arxiv_2512_13291.kernelOp_sub_id_isInvertible`: injectivity and Banach-space
  invertibility of $K_J - I$ on $C(\overline{\Omega}, \mathbb{R})$ via the maximum principle,
  connectedness of $\overline{\Omega}$, and the Fredholm alternative.
* `Papers.arxiv_2512_13291.exists_stationarySolution_near_zero`: existence of stationary solutions
  for small positive parameters $(\lambda, \mu) \in U' \cap ((0, \infty) \times (0, \infty))$ via
  the Implicit Function Theorem around $(0, 0, 1, 1)$ (Lemma 2.5 / `lema.existenciaestacionarias`).
* `Papers.arxiv_2512_13291.global_solution_eventually_le_one`,
  `Papers.arxiv_2512_13291.stationarySolution_bounds`, and
  `Papers.arxiv_2512_13291.no_stationarySolution_of_ge_one`: eventual upper bound $u, v \le 1$
  for global solutions, sharp bounds $\mu^{1/q} < w \le 1$, $\lambda^{1/p} < z \le 1$ on
  stationary solutions, and nonexistence for $\lambda \ge 1$ or $\mu \ge 1$
  (Lemma 3.1 / `lema.globalesmenorque1`).
* `Papers.arxiv_2512_13291.unit_init_quenching_implies_not_global` and
  `Papers.arxiv_2512_13291.unit_init_quenching_implies_all_quench`: if the classical solution
  $(u_1, v_1)$ with unit initial data $(1, 1)$ quenches in finite time, then no global classical
  solution exists and every solution quenches in finite time (Lemma 3.2(i) / `lema.1quencheatodo`).

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex` (arXiv:2512.13291):
  Section 2 (Lemma 2.5 / `lema.existenciaestacionarias`) and Section 3 (Lemma 3.1 /
  `lema.globalesmenorque1` and Lemma 3.2(i) / `lema.1quencheatodo`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2512_13291

/-! ### Section 2.5: Invertibility of `K_J - I` and Small-Parameter Stationary Solutions -/

section SmallParamStationary

/-- Every nonempty open subset of `closure Ω` has strictly positive `domainMeasure Ω`. -/
private lemma domainMeasure_pos_of_isOpen {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {U : Set (closure Ω)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    0 < domainMeasure Ω U := by
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU_open
  obtain ⟨⟨x, hx_cl⟩, hx_V⟩ := hU_ne
  have hVO_ne : (V ∩ Ω).Nonempty :=
    mem_closure_iff.mp hx_cl V hV_open hx_V
  have hVO_pos : 0 < volume (V ∩ Ω) :=
    (hV_open.inter hΩ.isOpen).measure_pos volume hVO_ne
  have hmeas : MeasurableEmbedding (Subtype.val : closure Ω → EuclideanSpace ℝ (Fin N)) :=
    MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet
  rw [domainMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
    hmeas.measurableSet_image' _ (hV_open.preimage continuous_subtype_val).measurableSet,
    Measure.restrict_apply (hmeas.measurableSet_image'
      (hV_open.preimage continuous_subtype_val).measurableSet)]
  have himg : Subtype.val '' ((Subtype.val : closure Ω → EuclideanSpace ℝ (Fin N)) ⁻¹' V) ∩ Ω =
      V ∩ Ω := by
    ext y
    constructor
    · rintro ⟨⟨⟨w, _⟩, hwV, rfl⟩, hyO⟩
      exact ⟨hwV, hyO⟩
    · rintro ⟨hyV, hyO⟩
      exact ⟨⟨⟨y, subset_closure hyO⟩, hyV, rfl⟩, hyO⟩
  rwa [himg]

/-- If `z ∈ C(closure Ω, ℝ)` satisfies `K_J z = z`, then `z ≤ 0` everywhere on `closure Ω`. -/
private lemma kernelOp_fixpoint_nonpos {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {z : C(closure Ω, ℝ)}
    (hz : kernelOp Ω hΩ.isBounded J hJ.continuous z = z) (x : closure Ω) :
    z x ≤ 0 := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ.isBounded
  by_contra hpos
  push Not at hpos
  obtain ⟨x₀, hx₀⟩ := exists_spatialMin_eq hΩ.nonempty hΩ.isBounded (-z)
  have hmax : ∀ y : closure Ω, z y ≤ z x₀ := by
    intro y
    have hle := spatialMin_le hΩ.isBounded (-z) y
    rw [← hx₀] at hle
    simp only [ContinuousMap.neg_apply] at hle
    linarith
  have hz₀_pos : 0 < z x₀ := lt_of_lt_of_le hpos (hmax x)
  let S : Set (closure Ω) := {y : closure Ω | z y = z x₀}
  have hS_closed : IsClosed S := isClosed_eq z.continuous continuous_const
  obtain ⟨δ, hδ, hJ_pos⟩ := hJ.exists_ball_pos
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x₁ hx₁
    refine ⟨δ, hδ, fun y hy_ball ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hx₁ ⊢
    by_contra hy_ne
    have hy_lt : z y < z x₁ :=
      lt_of_le_of_ne ((hmax y).trans_eq hx₁.symm) (by rw [hx₁]; exact hy_ne)
    let g : closure Ω → ℝ := fun w ↦ J (x₁.1 - w.1) * (z x₁ - z w)
    have hg_cont : Continuous g :=
      (hJ.continuous.comp (continuous_const.sub continuous_subtype_val)).mul
        (continuous_const.sub z.continuous)
    have hg_nonneg : ∀ w : closure Ω, 0 ≤ g w := fun w ↦
      mul_nonneg (hJ.nonneg _) (sub_nonneg.mpr ((hmax w).trans_eq hx₁.symm))
    have hg_pos_y : 0 < g y := by
      refine mul_pos (hJ_pos _ ?_) (sub_pos.mpr hy_lt)
      simpa [Metric.mem_ball, dist_zero_right, Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
        using hy_ball
    let U_y : Set (closure Ω) := {w : closure Ω | 0 < g w}
    have hUy_open : IsOpen U_y := isOpen_lt continuous_const hg_cont
    have hUy_meas : 0 < domainMeasure Ω U_y := domainMeasure_pos_of_isOpen hΩ hUy_open ⟨y, hg_pos_y⟩
    have hg_int : Integrable g (domainMeasure Ω) := hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace g)
    have hint_pos : 0 < ∫ w : closure Ω, g w ∂(domainMeasure Ω) := by
      rw [integral_pos_iff_support_of_nonneg_ae (.of_forall hg_nonneg) hg_int]
      have hsub : U_y ⊆ Function.support g := fun w hw ↦ ne_of_gt hw
      exact hUy_meas.trans_le (measure_mono hsub)
    have hint_eq : ∫ w : closure Ω, g w ∂(domainMeasure Ω) =
        z x₁ * kernelOp Ω hΩ.isBounded J hJ.continuous 1 x₁ -
        kernelOp Ω hΩ.isBounded J hJ.continuous z x₁ := by
      have h1 : g = fun w : closure Ω ↦
          z x₁ * J (x₁.1 - w.1) - J (x₁.1 - w.1) * z w := funext fun w ↦ by dsimp [g]; ring
      have hi1 : Integrable (fun w : closure Ω ↦ z x₁ * J (x₁.1 - w.1)) (domainMeasure Ω) :=
        (continuous_const.mul (hJ.continuous.comp
          (continuous_const.sub continuous_subtype_val))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun w : closure Ω ↦ J (x₁.1 - w.1) * z w) (domainMeasure Ω) :=
        ((hJ.continuous.comp (continuous_const.sub continuous_subtype_val)).mul
          z.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_j : (∫ w : closure Ω, J (x₁.1 - w.1) ∂(domainMeasure Ω)) =
          ∫ y in Ω, J (x₁.1 - y) :=
        integral_domainMeasure_coe Ω (fun y ↦ J (x₁.1 - y))
      rw [h1, integral_sub hi1 hi2, integral_const_mul, hint_j, kernelOp_apply_one, kernelOp_def]
    have hK1 : kernelOp Ω hΩ.isBounded J hJ.continuous 1 x₁ ≤ 1 :=
      kernelOp_le_one hΩ.isBounded hJ (fun _ ↦ le_refl 1) x₁
    have hKz : kernelOp Ω hΩ.isBounded J hJ.continuous z x₁ = z x₁ := by
      rw [hz]
    have hzx₁_pos : 0 < z x₁ := hx₁.symm ▸ hz₀_pos
    have hmul : z x₁ * kernelOp Ω hΩ.isBounded J hJ.continuous 1 x₁ ≤ z x₁ * 1 :=
      mul_le_mul_of_nonneg_left hK1 hzx₁_pos.le
    linarith
  have : ConnectedSpace (closure Ω) := isConnected_iff_connectedSpace.mp hΩ.isConnected_closure
  have hS_univ : S = Set.univ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h_emp | h_univ
    · exfalso
      have hx₀_in : x₀ ∈ S := rfl
      rw [h_emp] at hx₀_in
      exact hx₀_in
    · exact h_univ
  have hz_const : ∀ y : closure Ω, z y = z x₀ := by
    intro y
    have hy : y ∈ S := hS_univ ▸ Set.mem_univ y
    exact hy
  obtain ⟨x_lt, hx_lt⟩ := exists_kernelOp_one_lt_one hΩ hJ
  have hKz_lt : kernelOp Ω hΩ.isBounded J hJ.continuous z x_lt = z x_lt := by rw [hz]
  have hKz_eq : kernelOp Ω hΩ.isBounded J hJ.continuous z x_lt =
      z x₀ * kernelOp Ω hΩ.isBounded J hJ.continuous 1 x_lt := by
    have hz_eq : z = ContinuousMap.const (closure Ω) (z x₀) := ContinuousMap.ext hz_const
    rw [hz_eq, kernelOp_apply_const, kernelOp_apply_one, ContinuousMap.const_apply]
  rw [hz_const x_lt] at hKz_lt
  nlinarith

/-- Injectivity of $K_J - I$ on $C(\overline{\Omega}, \mathbb{R})$ (Lemma 2.5). -/
theorem kernelOp_sub_id_injective {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J) :
    Function.Injective
      (kernelOp Ω hΩ.isBounded J hJ.continuous - ContinuousLinearMap.id ℝ C(closure Ω, ℝ)) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hz
  have hneg : kernelOp Ω hΩ.isBounded J hJ.continuous (-z) = -z := by
    rw [map_neg, hz]
  ext x
  simp only [ContinuousMap.zero_apply]
  have h1 : z x ≤ 0 := kernelOp_fixpoint_nonpos hΩ hJ hz x
  have h2 : -(z x) ≤ 0 := by
    have h := kernelOp_fixpoint_nonpos hΩ hJ hneg x
    simpa using h
  linarith

/-- Invertibility of $K_J - I$ as a bounded linear operator on $C(\overline{\Omega}, \mathbb{R})$
via the Fredholm alternative (Lemma 2.5). -/
theorem kernelOp_sub_id_isInvertible {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J) :
    (kernelOp Ω hΩ.isBounded J hJ.continuous -
      ContinuousLinearMap.id ℝ C(closure Ω, ℝ)).IsInvertible := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let K_J := kernelOp Ω hΩ.isBounded J hJ.continuous
  have hcomp : IsCompactOperator K_J := isCompactOperator_kernelOp Ω hΩ.isBounded J hJ.continuous
  rcases hcomp.hasEigenvalue_or_mem_resolventSet (one_ne_zero (α := ℝ)) with heig | hres
  · exfalso
    rw [Module.End.hasEigenvalue_iff] at heig
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
    rw [Module.End.mem_eigenspace_iff, one_smul] at hz_mem
    have hinj := kernelOp_sub_id_injective hΩ hJ
    have h0 : (K_J - ContinuousLinearMap.id ℝ C(closure Ω, ℝ)) z =
        (K_J - ContinuousLinearMap.id ℝ C(closure Ω, ℝ)) 0 := by
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
        map_zero, sub_eq_zero]
      exact hz_mem
    exact hz_ne (hinj h0)
  · rw [spectrum.mem_resolventSet_iff] at hres
    have halg : algebraMap ℝ (C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ)) 1 =
        ContinuousLinearMap.id ℝ C(closure Ω, ℝ) := by
      ext f
      simp
    rw [halg] at hres
    have hunit : IsUnit (K_J - ContinuousLinearMap.id ℝ C(closure Ω, ℝ)) := by
      have hneg : -(ContinuousLinearMap.id ℝ C(closure Ω, ℝ) - K_J) =
          K_J - ContinuousLinearMap.id ℝ C(closure Ω, ℝ) := by abel
      rw [← hneg]
      exact hres.neg
    obtain ⟨u, hu⟩ := hunit
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := (u⁻¹ : _)) ?_ ?_
    · rw [← hu]
      exact u.mul_inv
    · rw [← hu]
      exact u.inv_mul

/-- Smooth cutoff function on `ℝ` equal to `1 - s` for `s ≤ 1/2` and strictly positive everywhere,
used to define the Nemytskii operator `g ↦ (1 - g)^(-r)` globally on `C(closure Ω, ℝ)`. -/
private def safeOneSub (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 1 - s else 1 / 2

private lemma safeOneSub_pos (s : ℝ) : 0 < safeOneSub s := by
  dsimp [safeOneSub]
  split_ifs with h <;> linarith

private lemma safeOneSub_eq_of_le {s : ℝ} (hs : s ≤ 1 / 2) : safeOneSub s = 1 - s := by
  dsimp [safeOneSub]
  split_ifs with h
  · rfl
  · exact absurd hs h

private lemma continuous_safeOneSub : Continuous safeOneSub := by
  have heq : safeOneSub = fun s ↦ max (1 - s) (1 / 2) := by
    ext s
    dsimp [safeOneSub]
    split_ifs with h
    · exact (max_eq_left (by linarith)).symm
    · exact (max_eq_right (by linarith)).symm
  rw [heq]
  exact (continuous_const.sub continuous_id).max continuous_const

/-- Second-order Taylor bound for `s ↦ (1 - s) ^ (-r)` on `[-1/2, 1/2]`. -/
private lemma rpow_one_sub_taylor_bound (r : ℝ) :
    ∃ C ≥ 0, ∀ s₁ s₂ : ℝ, |s₁| ≤ 1 / 2 → |s₂| ≤ 1 / 2 →
      |(1 - s₁) ^ (-r) - (1 - s₂) ^ (-r) - r * (s₁ - s₂)| ≤
        C * max |s₁| |s₂| * |s₁ - s₂| := by
  let M₂ : ℝ := |r * (r + 1)| * max ((1 / 2 : ℝ) ^ (-r - 2)) ((3 / 2 : ℝ) ^ (-r - 2))
  have hM₂_nn : 0 ≤ M₂ := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
  refine ⟨M₂, hM₂_nn, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  obtain ⟨hs₁_lo, hs₁_hi⟩ := abs_le.mp hs₁
  obtain ⟨hs₂_lo, hs₂_hi⟩ := abs_le.mp hs₂
  let h : ℝ → ℝ := fun s ↦ (1 - s) ^ (-r) - r * s
  let h' : ℝ → ℝ := fun s ↦ r * (1 - s) ^ (-r - 1) - r
  have hh_deriv : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt h (h' s) s := by
    intro s hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-r)) ((-r) * (1 - s) ^ (-r - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl h1s.ne')).comp s hd1
    have hd3 : HasDerivAt (fun t : ℝ ↦ r * t) r s := by
      simpa using (hasDerivAt_id s).const_mul r
    convert hd2.sub hd3 using 1
    dsimp [h']
    ring
  have hh'_bound : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖h' s‖ ≤ M₂ * |s| := by
    intro s hs
    let g : ℝ → ℝ := fun t ↦ r * (1 - t) ^ (-r - 1)
    let g' : ℝ → ℝ := fun t ↦ r * (r + 1) * (1 - t) ^ (-r - 2)
    have hg_deriv : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g (g' t) t := by
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hd2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (-r - 1))
          ((-r - 1) * (1 - t) ^ (-r - 1 - 1) * (-1)) t :=
        (Real.hasDerivAt_rpow_const (Or.inl h1t.ne')).comp t hd1
      convert hd2.const_mul r using 1
      dsimp [g']
      have hexp : -r - 1 - 1 = -r - 2 := by ring
      rw [hexp]
      ring
    have hg'_bound : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖g' t‖ ≤ M₂ := by
      intro t ht
      have h1t_lo : 1 / 2 ≤ 1 - t := by linarith [ht.2]
      have h1t_hi : 1 - t ≤ 3 / 2 := by linarith [ht.1]
      dsimp [g', M₂]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hexp : 0 ≤ -r - 2
      · exact (Real.rpow_le_rpow (by linarith) h1t_hi hexp).trans (le_max_right _ _)
      · push Not at hexp
        exact (Real.rpow_le_rpow_of_nonpos (by positivity) h1t_lo hexp.le).trans (le_max_left _ _)
    have hlip := (convex_Icc (-(1 / 2 : ℝ)) (1 / 2)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (C := ⟨M₂, hM₂_nn⟩)
      (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt)
      (fun t ht ↦ Subtype.mk_le_mk.mpr (hg'_bound t ht))
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hdist := hlip.dist_le_mul s hs 0 h0_mem
    dsimp [g, Real.dist_eq] at hdist
    simp only [sub_zero, Real.one_rpow, mul_one] at hdist
    change |r * (1 - s) ^ (-r - 1) - r| ≤ M₂ * |s| at hdist
    simpa [h', Real.norm_eq_abs] using hdist
  let I_seg : Set ℝ := Set.Icc (min s₁ s₂) (max s₁ s₂)
  have hI_sub : I_seg ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := fun s hs ↦
    ⟨le_trans (le_min hs₁_lo hs₂_lo) hs.1, le_trans hs.2 (max_le hs₁_hi hs₂_hi)⟩
  have hlip_h : ∀ s ∈ I_seg, ‖h' s‖ ≤ M₂ * max |s₁| |s₂| := by
    intro s hs
    refine (hh'_bound s (hI_sub hs)).trans (mul_le_mul_of_nonneg_left ?_ hM₂_nn)
    have hs_abs : |s| ≤ max |s₁| |s₂| := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hlo : -max |s₁| |s₂| ≤ min s₁ s₂ :=
          le_min (by linarith [neg_abs_le s₁, le_max_left |s₁| |s₂|])
            (by linarith [neg_abs_le s₂, le_max_right |s₁| |s₂|])
        exact hlo.trans hs.1
      · have hhi : max s₁ s₂ ≤ max |s₁| |s₂| :=
          max_le ((le_abs_self s₁).trans (le_max_left _ _))
            ((le_abs_self s₂).trans (le_max_right _ _))
        exact hs.2.trans hhi
    exact hs_abs
  have hC2_nn : 0 ≤ M₂ * max |s₁| |s₂| :=
    mul_nonneg hM₂_nn ((abs_nonneg s₁).trans (le_max_left _ _))
  have hlip2 := (convex_Icc (min s₁ s₂) (max s₁ s₂)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (C := ⟨M₂ * max |s₁| |s₂|, hC2_nn⟩)
    (fun s hs ↦ (hh_deriv s (hI_sub hs)).hasDerivWithinAt)
    (fun s hs ↦ Subtype.mk_le_mk.mpr (hlip_h s hs))
  have hs₁_seg : s₁ ∈ I_seg := ⟨min_le_left _ _, le_max_left _ _⟩
  have hs₂_seg : s₂ ∈ I_seg := ⟨min_le_right _ _, le_max_right _ _⟩
  have hdist2 := hlip2.dist_le_mul s₁ hs₁_seg s₂ hs₂_seg
  dsimp [h, Real.dist_eq] at hdist2
  change |(1 - s₁) ^ (-r) - r * s₁ - ((1 - s₂) ^ (-r) - r * s₂)| ≤
    M₂ * max |s₁| |s₂| * |s₁ - s₂| at hdist2
  have heq : (1 - s₁) ^ (-r) - r * s₁ - ((1 - s₂) ^ (-r) - r * s₂) =
      (1 - s₁) ^ (-r) - (1 - s₂) ^ (-r) - r * (s₁ - s₂) := by ring
  rwa [heq] at hdist2

/-- Nemytskii power operator $g \mapsto (1 - g)^{-r}$ on $C(\overline{\Omega}, \mathbb{R})$ (with
positive cutoff outside $g \le 1/2$). -/
private def nemytskiiInvPow {X : Type*} [TopologicalSpace X] (r : ℝ) (g : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x ↦ (safeOneSub (g x)) ^ (-r),
    (continuous_safeOneSub.comp g.continuous).rpow_const fun _ ↦ Or.inl (safeOneSub_pos _).ne'⟩

private lemma nemytskiiInvPow_zero {X : Type*} [TopologicalSpace X] (r : ℝ) :
    nemytskiiInvPow r (0 : C(X, ℝ)) = 1 := by
  ext x
  simp [nemytskiiInvPow, safeOneSub]

private lemma nemytskiiInvPow_apply_of_norm_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (r : ℝ) {g : C(X, ℝ)} (hg : ‖g‖ ≤ 1 / 2) (x : X) :
    nemytskiiInvPow r g x = (1 - g x) ^ (-r) := by
  have hx : g x ≤ 1 / 2 := (le_abs_self _).trans ((g.norm_coe_le_norm x).trans hg)
  simp [nemytskiiInvPow, safeOneSub_eq_of_le hx]

/-- Strict Fréchet differentiability of `nemytskiiInvPow r` at `0` with derivative `r • id`. -/
private lemma hasStrictFDerivAt_nemytskiiInvPow {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (r : ℝ) :
    HasStrictFDerivAt (nemytskiiInvPow r) (r • ContinuousLinearMap.id ℝ C(X, ℝ))
      (0 : C(X, ℝ)) := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  obtain ⟨C, hC_nn, hC⟩ := rpow_one_sub_taylor_bound r
  intro c hc
  let δ : ℝ := min (1 / 2) (c / (C + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc (by linarith))
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff] at hp
  have hp1 : ‖p.1‖ < δ := hp.1
  have hp2 : ‖p.2‖ < δ := hp.2
  have hp1_half : ‖p.1‖ ≤ 1 / 2 := hp1.le.trans (min_le_left _ _)
  have hp2_half : ‖p.2‖ ≤ 1 / 2 := hp2.le.trans (min_le_left _ _)
  rw [ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))]
  intro x
  simp only [ContinuousMap.sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  rw [nemytskiiInvPow_apply_of_norm_le r hp1_half x,
    nemytskiiInvPow_apply_of_norm_le r hp2_half x]
  have hx1 : |p.1 x| ≤ 1 / 2 := (p.1.norm_coe_le_norm x).trans hp1_half
  have hx2 : |p.2 x| ≤ 1 / 2 := (p.2.norm_coe_le_norm x).trans hp2_half
  have hstep := hC (p.1 x) (p.2 x) hx1 hx2
  have hmax_le : max |p.1 x| |p.2 x| ≤ δ :=
    max_le ((p.1.norm_coe_le_norm x).trans hp1.le) ((p.2.norm_coe_le_norm x).trans hp2.le)
  have hdiff_le : |p.1 x - p.2 x| ≤ ‖p.1 - p.2‖ := by
    simpa [ContinuousMap.sub_apply] using (p.1 - p.2).norm_coe_le_norm x
  have hCδ : C * max |p.1 x| |p.2 x| ≤ c := by
    calc C * max |p.1 x| |p.2 x|
        ≤ C * δ := mul_le_mul_of_nonneg_left hmax_le hC_nn
      _ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_nn
      _ ≤ (C + 1) * (c / (C + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le (by linarith))
      _ = c := mul_div_cancel₀ c (by linarith)
  exact hstep.trans (mul_le_mul hCδ hdiff_le (abs_nonneg _) hc.le)

/-- Existence of stationary solutions near $(\lambda, \mu) = (0, 0)$ (Lemma 2.5,
`lema.existenciaestacionarias`). -/
theorem exists_stationarySolution_near_zero {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {p q alpha beta : ℝ} :
    ∃ U' : Set (ℝ × ℝ), IsOpen U' ∧ (0, 0) ∈ U' ∧
      ∀ lam mu : ℝ, (lam, mu) ∈ U' ∩ (Set.Ioi 0 ×ˢ Set.Ioi 0) →
        ∃ w z : C(closure Ω, ℝ), IsStationarySolution Ω J lam mu p q alpha beta w z := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let K_J := kernelOp Ω hΩ.isBounded J hJ.continuous
  let L_op : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ) :=
    K_J - ContinuousLinearMap.id ℝ C(closure Ω, ℝ)
  let F : (ℝ × ℝ) × (C(closure Ω, ℝ) × C(closure Ω, ℝ)) →
      C(closure Ω, ℝ) × C(closure Ω, ℝ) := fun P ↦
    (L_op P.2.1 + P.1.1 • (nemytskiiInvPow p P.2.2 * nemytskiiInvPow alpha P.2.1),
     L_op P.2.2 + P.1.2 • (nemytskiiInvPow q P.2.1 * nemytskiiInvPow beta P.2.2))
  have hF0 : F ((0, 0), (0, 0)) = (0, 0) := by
    ext x <;> simp [F, L_op]
  let d_lam := (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L
    ContinuousLinearMap.fst ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ))).smulRight
    (1 : C(closure Ω, ℝ))
  let d_mu := (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L
    ContinuousLinearMap.fst ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ))).smulRight
    (1 : C(closure Ω, ℝ))
  have hφ : HasStrictFDerivAt
      (fun P : (ℝ × ℝ) × (C(closure Ω, ℝ) × C(closure Ω, ℝ)) ↦ P.2.1)
      (ContinuousLinearMap.fst ℝ C(closure Ω, ℝ) C(closure Ω, ℝ) ∘L
        ContinuousLinearMap.snd ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ)))
      ((0, 0), (0, 0)) :=
    (ContinuousLinearMap.fst ℝ C(closure Ω, ℝ) C(closure Ω, ℝ)).hasStrictFDerivAt.comp
      ((0, 0), (0, 0))
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ))).hasStrictFDerivAt
  have hγ : HasStrictFDerivAt
      (fun P : (ℝ × ℝ) × (C(closure Ω, ℝ) × C(closure Ω, ℝ)) ↦ P.2.2)
      (ContinuousLinearMap.snd ℝ C(closure Ω, ℝ) C(closure Ω, ℝ) ∘L
        ContinuousLinearMap.snd ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ)))
      ((0, 0), (0, 0)) :=
    (ContinuousLinearMap.snd ℝ C(closure Ω, ℝ) C(closure Ω, ℝ)).hasStrictFDerivAt.comp
      ((0, 0), (0, 0))
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ))).hasStrictFDerivAt
  have hd_term1 : HasStrictFDerivAt
      (fun P : (ℝ × ℝ) × (C(closure Ω, ℝ) × C(closure Ω, ℝ)) ↦
        P.1.1 • (nemytskiiInvPow p P.2.2 * nemytskiiInvPow alpha P.2.1))
      d_lam ((0, 0), (0, 0)) := by
    have hlam : HasStrictFDerivAt
        (fun P : (ℝ × ℝ) × (C(closure Ω, ℝ) × C(closure Ω, ℝ)) ↦ P.1.1) _ ((0, 0), (0, 0)) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.comp ((0, 0), (0, 0))
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ))).hasStrictFDerivAt
    have hprod :=
      ((hasStrictFDerivAt_nemytskiiInvPow (X := closure Ω) p).comp ((0, 0), (0, 0)) hγ).mul
      ((hasStrictFDerivAt_nemytskiiInvPow (X := closure Ω) alpha).comp ((0, 0), (0, 0)) hφ)
    convert hlam.smul hprod using 1
    apply ContinuousLinearMap.ext
    rintro ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩
    ext x
    simp [d_lam, ContinuousLinearMap.smulRight_apply, nemytskiiInvPow_zero]
  have hd_term2 : HasStrictFDerivAt
      (fun P : (ℝ × ℝ) × (C(closure Ω, ℝ) × C(closure Ω, ℝ)) ↦
        P.1.2 • (nemytskiiInvPow q P.2.1 * nemytskiiInvPow beta P.2.2))
      d_mu ((0, 0), (0, 0)) := by
    have hmu : HasStrictFDerivAt
        (fun P : (ℝ × ℝ) × (C(closure Ω, ℝ) × C(closure Ω, ℝ)) ↦ P.1.2) _ ((0, 0), (0, 0)) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.comp ((0, 0), (0, 0))
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ))).hasStrictFDerivAt
    have hprod :=
      ((hasStrictFDerivAt_nemytskiiInvPow (X := closure Ω) q).comp ((0, 0), (0, 0)) hφ).mul
      ((hasStrictFDerivAt_nemytskiiInvPow (X := closure Ω) beta).comp ((0, 0), (0, 0)) hγ)
    convert hmu.smul hprod using 1
    apply ContinuousLinearMap.ext
    rintro ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩
    ext x
    simp [d_mu, ContinuousLinearMap.smulRight_apply, nemytskiiInvPow_zero]
  have hd_F : HasStrictFDerivAt F
      (ContinuousLinearMap.prod
        (L_op ∘L ContinuousLinearMap.fst ℝ C(closure Ω, ℝ) C(closure Ω, ℝ) ∘L
          ContinuousLinearMap.snd ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ)) + d_lam)
        (L_op ∘L ContinuousLinearMap.snd ℝ C(closure Ω, ℝ) C(closure Ω, ℝ) ∘L
          ContinuousLinearMap.snd ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ)) + d_mu))
      ((0, 0), (0, 0)) :=
    ((L_op.hasStrictFDerivAt.comp ((0, 0), (0, 0)) hφ).add hd_term1).prodMk
      ((L_op.hasStrictFDerivAt.comp ((0, 0), (0, 0)) hγ).add hd_term2)
  have hinv_L : L_op.IsInvertible := kernelOp_sub_id_isInvertible hΩ hJ
  have hinv_F' :
      ((ContinuousLinearMap.prod
        (L_op ∘L ContinuousLinearMap.fst ℝ C(closure Ω, ℝ) C(closure Ω, ℝ) ∘L
          ContinuousLinearMap.snd ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ)) + d_lam)
        (L_op ∘L ContinuousLinearMap.snd ℝ C(closure Ω, ℝ) C(closure Ω, ℝ) ∘L
          ContinuousLinearMap.snd ℝ (ℝ × ℝ) (C(closure Ω, ℝ) × C(closure Ω, ℝ)) + d_mu)) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ)
          (C(closure Ω, ℝ) × C(closure Ω, ℝ))).IsInvertible := by
    obtain ⟨e, he⟩ := hinv_L
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (e.symm : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ)).prodMap
        (e.symm : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ))) ?_ ?_
    · ext ⟨u, v⟩ <;> simp [d_lam, d_mu, ContinuousLinearMap.smulRight_apply, ← he]
    · ext ⟨u, v⟩ <;> simp [d_lam, d_mu, ContinuousLinearMap.smulRight_apply, ← he]
  let ψ := hd_F.implicitFunctionOfProdDomain hinv_F'
  have hev_eq := hd_F.eventually_apply_implicitFunctionOfProdDomain hinv_F'
  have hev_small : ∀ᶠ param in 𝓝 ((0 : ℝ), (0 : ℝ)), ‖ψ param‖ < 1 / 2 := by
    have ht := (hd_F.tendsto_implicitFunctionOfProdDomain hinv_F').norm
    simp only [Prod.norm_def, norm_zero, max_self] at ht
    exact ht (gt_mem_nhds (by norm_num))
  obtain ⟨U', hU'_sub, hU'_open, hU'_mem⟩ := eventually_nhds_iff.mp (hev_eq.and hev_small)
  refine ⟨U', hU'_open, hU'_mem, fun lam mu hmem ↦ ?_⟩
  obtain ⟨hFeq, hψ_small⟩ := hU'_sub (lam, mu) hmem.1
  rw [hF0] at hFeq
  let φ : C(closure Ω, ℝ) := (ψ (lam, mu)).1
  let γ : C(closure Ω, ℝ) := (ψ (lam, mu)).2
  have hφ_half : ‖φ‖ ≤ 1 / 2 := (norm_fst_le (ψ (lam, mu))).trans hψ_small.le
  have hγ_half : ‖γ‖ ≤ 1 / 2 := (norm_snd_le (ψ (lam, mu))).trans hψ_small.le
  let w : C(closure Ω, ℝ) := 1 - φ
  let z : C(closure Ω, ℝ) := 1 - γ
  refine ⟨w, z, (isStationarySolution_iff Ω J lam mu p q alpha beta w z).mpr ⟨?_, ?_⟩⟩
  · intro x
    have hxφ : φ x ≤ 1 / 2 := (le_abs_self _).trans ((φ.norm_coe_le_norm x).trans hφ_half)
    have hxγ : γ x ≤ 1 / 2 := (le_abs_self _).trans ((γ.norm_coe_le_norm x).trans hγ_half)
    have hwx : w x = 1 - φ x := rfl
    have hzx : z x = 1 - γ x := rfl
    exact ⟨by linarith, by linarith⟩
  · intro x
    have hF1 : (F ((lam, mu), (φ, γ))).1 x = 0 :=
      congrArg (fun p : C(closure Ω, ℝ) × C(closure Ω, ℝ) ↦ p.1 x) hFeq
    have hF2 : (F ((lam, mu), (φ, γ))).2 x = 0 :=
      congrArg (fun p : C(closure Ω, ℝ) × C(closure Ω, ℝ) ↦ p.2 x) hFeq
    dsimp [F, L_op] at hF1 hF2
    simp only [ContinuousMap.sub_apply, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply] at hF1 hF2
    rw [nemytskiiInvPow_apply_of_norm_le p hγ_half x,
      nemytskiiInvPow_apply_of_norm_le alpha hφ_half x] at hF1
    rw [nemytskiiInvPow_apply_of_norm_le q hφ_half x,
      nemytskiiInvPow_apply_of_norm_le beta hγ_half x] at hF2
    have hdiff_w : nonlocalDiff Ω J w x = -(K_J φ x - φ x) := by
      rw [nonlocalDiff_eq_kernelOp_sub hΩ.isBounded hΩ.measurableSet hJ]
      have hw1 : w - 1 = -φ := by
        ext y
        simp [w]
      rw [hw1, map_neg, ContinuousMap.neg_apply, ContinuousMap.neg_apply]
      ring
    have hdiff_z : nonlocalDiff Ω J z x = -(K_J γ x - γ x) := by
      rw [nonlocalDiff_eq_kernelOp_sub hΩ.isBounded hΩ.measurableSet hJ]
      have hz1 : z - 1 = -γ := by
        ext y
        simp [z]
      rw [hz1, map_neg, ContinuousMap.neg_apply, ContinuousMap.neg_apply]
      ring
    have hw_eq : w x = 1 - φ x := rfl
    have hz_eq : z x = 1 - γ x := rfl
    rw [hdiff_w, hdiff_z, hw_eq, hz_eq]
    exact ⟨by linarith, by linarith⟩

end SmallParamStationary

/-! ### Section 3.1: Eventual Bounds on Global Solutions and Stationary Solution Bounds -/

section StationaryBounds

/-- Time-shifted classical solution on $[0, \infty)$ starting from $t_0 \ge 0$. -/
theorem isClassicalSolution_shift_top {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {hΩ_bdd : Bornology.IsBounded Ω}
    {J : EuclideanSpace ℝ (Fin N) → ℝ} {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ ⊤ u v)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta (u t₀) (v t₀) ⊤
      (fun t ↦ u (t + t₀)) (fun t ↦ v (t + t₀)) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  have hmap : ∀ t ∈ timeInterval (⊤ : WithTop ℝ), t + t₀ ∈ timeInterval (⊤ : WithTop ℝ) := by
    intro t ht
    rw [timeInterval_top, Set.mem_Ici] at ht ⊢
    linarith
  have hcd_all : ContDiffOn ℝ ∞ (fun t ↦ (u t, v t)) (timeInterval ⊤) :=
    ((isClassicalSolution_iff Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ ⊤ u v).mp hsol).2.1
  refine (isClassicalSolution_iff Ω hΩ_bdd J lam mu p q alpha beta (u t₀) (v t₀) ⊤
    (fun t ↦ u (t + t₀)) (fun t ↦ v (t + t₀))).mpr
    ⟨WithTop.coe_lt_top 0, hcd_all.comp (contDiff_id.add contDiff_const).contDiffOn hmap,
      by simp, by simp, fun t ht x ↦ ⟨hsol.u_pos (hmap t ht) x, hsol.v_pos (hmap t ht) x⟩, ?_⟩
  intro t ht x
  have hshift : HasDerivWithinAt (fun s : ℝ ↦ s + t₀) 1 (timeInterval ⊤) t := by
    simpa using ((hasDerivAt_id t).add_const t₀).hasDerivWithinAt
  have hdu := (hsol.hasDerivWithinAt_u (hmap t ht) x).comp t hshift hmap
  have hdv := (hsol.hasDerivWithinAt_v (hmap t ht) x).comp t hshift hmap
  rw [mul_one] at hdu hdv
  exact ⟨hdu, hdv⟩

/-- Helper for Case (i) of Lemma 3.1: if `u₀ ≤ 1` and `v₀ ≤ 1` everywhere, then `u t ≤ 1` and
`v t ≤ 1` for all `t ∈ [0, ∞)`. -/
theorem global_le_one_of_init_le_one {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v)
    (hu₀ : ∀ x : closure Ω, u₀ x ≤ 1) (hv₀ : ∀ x : closure Ω, v₀ x ≤ 1) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, u t x ≤ 1 ∧ v t x ≤ 1 := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hbar := isSupersolution_const hΩ.isBounded hΩ.measurableSet hJ hp
    (le_refl 1) (le_refl 1) (fun x ↦ ⟨hu₀ x, hv₀ x⟩)
  have hcomp := comparison_principle hΩ hJ hp hbar hsol.isSubsolution_of_zero
    (fun _ ↦ ⟨le_refl _, le_refl _⟩)
  intro t ht x
  have ht' : t ∈ shiftedTimeInterval 0 (min (⊤ : WithTop ℝ) ⊤) := by
    rwa [min_self, shiftedTimeInterval_top]
  exact hcomp t ht' x

private lemma contDiff_constMap_aff {X : Type*} [TopologicalSpace X] [CompactSpace X] (a b : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ ContinuousMap.const X (a - b * t)) := by
  have heq : (fun t : ℝ ↦ ContinuousMap.const X (a - b * t)) =
      fun t : ℝ ↦ (a - b * t) • (1 : C(X, ℝ)) := by
    ext t x
    simp
  rw [heq]
  exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).smul contDiff_const

/-- Linear-in-time spatially constant supersolution comparison on `[0, t₀]` for global solutions
(shared core for Cases (ii), (iii), and (iv) of Lemma 3.1). -/
private lemma global_le_affine_supersolution {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v)
    {M₀ K₀ c_u c_v t₀ : ℝ} (ht₀_pos : 0 < t₀) (hc_u : 0 ≤ c_u) (hc_v : 0 ≤ c_v)
    (hinit : ∀ x : closure Ω, u₀ x ≤ M₀ ∧ v₀ x ≤ K₀)
    (hU_lo : 1 ≤ M₀ - c_u * t₀) (hV_lo : 1 ≤ K₀ - c_v * t₀)
    (hr_u : c_u ≤ lam * K₀ ^ (-p) * M₀ ^ (-alpha))
    (hr_v : c_v ≤ mu * M₀ ^ (-q) * K₀ ^ (-beta)) (x : closure Ω) :
    u t₀ x ≤ M₀ - c_u * t₀ ∧ v t₀ x ≤ K₀ - c_v * t₀ := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let U_val : ℝ → ℝ := fun t ↦ M₀ - c_u * t
  let V_val : ℝ → ℝ := fun t ↦ K₀ - c_v * t
  let U_bar : ℝ → C(closure Ω, ℝ) := fun t ↦ ContinuousMap.const _ (U_val t)
  let V_bar : ℝ → C(closure Ω, ℝ) := fun t ↦ ContinuousMap.const _ (V_val t)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (hU_lo.trans (by nlinarith))
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (hV_lo.trans (by nlinarith))
  have hUV_bnd : ∀ t ∈ Set.Icc 0 t₀,
      1 ≤ U_val t ∧ U_val t ≤ M₀ ∧ 1 ≤ V_val t ∧ V_val t ≤ K₀ := fun t ht ↦
    ⟨by dsimp [U_val]; nlinarith [ht.2], by dsimp [U_val]; nlinarith [ht.1],
     by dsimp [V_val]; nlinarith [ht.2], by dsimp [V_val]; nlinarith [ht.1]⟩
  have hbar : IsSupersolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ 0 (t₀ : WithTop ℝ)
      U_bar V_bar := by
    refine (isSupersolution_iff Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ 0 (t₀ : WithTop ℝ)
      U_bar V_bar).mpr ⟨WithTop.coe_lt_coe.mpr ht₀_pos,
      ((contDiff_constMap_aff M₀ c_u).prodMk (contDiff_constMap_aff K₀ c_v)).contDiffOn,
      fun y ↦ ⟨by simpa [U_bar, U_val] using (hinit y).1,
               by simpa [V_bar, V_val] using (hinit y).2⟩, ?_, ?_⟩
    · intro t ht _
      rw [shiftedTimeInterval_coe] at ht
      obtain ⟨h1, -, h2, -⟩ := hUV_bnd t ⟨ht.1, ht.2.le⟩
      exact ⟨zero_lt_one.trans_le h1, zero_lt_one.trans_le h2⟩
    · intro t ht y
      have hudiff := uniqueDiffOn_shiftedTimeInterval (WithTop.coe_lt_coe.mpr ht₀_pos) t ht
      have hdU : derivWithin (fun s ↦ U_bar s y) (shiftedTimeInterval 0 (t₀ : WithTop ℝ)) t =
          -c_u :=
        (((hasDerivAt_id t).const_mul c_u).const_sub M₀ |>.hasDerivWithinAt).derivWithin hudiff
          |>.trans (by ring)
      have hdV : derivWithin (fun s ↦ V_bar s y) (shiftedTimeInterval 0 (t₀ : WithTop ℝ)) t =
          -c_v :=
        (((hasDerivAt_id t).const_mul c_v).const_sub K₀ |>.hasDerivWithinAt).derivWithin hudiff
          |>.trans (by ring)
      rw [hdU, hdV]
      rw [shiftedTimeInterval_coe] at ht
      obtain ⟨hU1, hU2, hV1, hV2⟩ := hUV_bnd t ⟨ht.1, ht.2.le⟩
      have hU_pos : 0 < U_val t := zero_lt_one.trans_le hU1
      have hV_pos : 0 < V_val t := zero_lt_one.trans_le hV1
      have hd1 := nonlocalDiff_const_le_zero hΩ.isBounded hΩ.measurableSet hJ hU1 y
      have hd2 := nonlocalDiff_const_le_zero hΩ.isBounded hΩ.measurableSet hJ hV1 y
      have h1 : c_u ≤ lam * (V_bar t y) ^ (-p) * (U_bar t y) ^ (-alpha) := by
        simp only [U_bar, V_bar, ContinuousMap.const_apply]
        refine hr_u.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hV_pos hV2 (neg_nonpos.mpr hp.p_pos.le)) hp.lam_pos.le)
          (Real.rpow_le_rpow_of_nonpos hU_pos hU2 (neg_nonpos.mpr hp.alpha_pos.le))
          (Real.rpow_nonneg hM₀_pos.le _)
          (mul_nonneg hp.lam_pos.le (Real.rpow_nonneg hV_pos.le _)))
      have h2 : c_v ≤ mu * (U_bar t y) ^ (-q) * (V_bar t y) ^ (-beta) := by
        simp only [U_bar, V_bar, ContinuousMap.const_apply]
        refine hr_v.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hU_pos hU2 (neg_nonpos.mpr hp.q_pos.le)) hp.mu_pos.le)
          (Real.rpow_le_rpow_of_nonpos hV_pos hV2 (neg_nonpos.mpr hp.beta_pos.le))
          (Real.rpow_nonneg hK₀_pos.le _)
          (mul_nonneg hp.mu_pos.le (Real.rpow_nonneg hU_pos.le _)))
      exact ⟨by linarith, by linarith⟩
  have hcomp := comparison_principle hΩ hJ hp hbar hsol.isSubsolution_of_zero
    (fun _ ↦ ⟨le_refl _, le_refl _⟩)
  have : (nhdsWithin t₀ (Set.Iio t₀)).NeBot := inferInstance
  have hcu : ContinuousAt (fun t ↦ u t x) t₀ :=
    ((ContinuousMap.evalCLM ℝ x).continuous.comp_continuousOn hsol.continuousOn_u).continuousAt
      (by rw [timeInterval_top]; exact Ici_mem_nhds ht₀_pos)
  have hcv : ContinuousAt (fun t ↦ v t x) t₀ :=
    ((ContinuousMap.evalCLM ℝ x).continuous.comp_continuousOn hsol.continuousOn_v).continuousAt
      (by rw [timeInterval_top]; exact Ici_mem_nhds ht₀_pos)
  have hlu := hcu.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio t₀))
  have hlv := hcv.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio t₀))
  have hlU : Tendsto U_val (nhdsWithin t₀ (Set.Iio t₀)) (nhds (U_val t₀)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto t₀).mono_left
      nhdsWithin_le_nhds
  have hlV : Tendsto V_val (nhdsWithin t₀ (Set.Iio t₀)) (nhds (V_val t₀)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto t₀).mono_left
      nhdsWithin_le_nhds
  have hev_mem : ∀ᶠ t in nhdsWithin t₀ (Set.Iio t₀),
      t ∈ shiftedTimeInterval 0 (min (t₀ : WithTop ℝ) ⊤) := by
    filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds ht₀_pos), self_mem_nhdsWithin] with t ht0 ht1
    rw [min_top_right, shiftedTimeInterval_coe]
    exact ⟨ht0, ht1⟩
  refine ⟨le_of_tendsto_of_tendsto hlu hlU (hev_mem.mono fun t ht ↦ (hcomp t ht x).1),
          le_of_tendsto_of_tendsto hlv hlV (hev_mem.mono fun t ht ↦ (hcomp t ht x).2)⟩

/-- Helper for Case (ii) of Lemma 3.1: if `‖u₀‖ ≤ 1 < ‖v₀‖`, then `u, v ≤ 1` eventually. -/
private lemma global_eventually_le_one_case_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace (closure Ω)]
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v)
    (hu₀_norm : ‖u₀‖ ≤ 1) (hv₀_norm : 1 < ‖v₀‖) :
    ∃ t₁ ≥ (0 : ℝ), ∀ t ≥ t₁, ∀ x : closure Ω, u t x ≤ 1 ∧ v t x ≤ 1 := by
  let K₀ : ℝ := ‖v₀‖
  have hK₀_pos : 0 < K₀ := zero_lt_one.trans hv₀_norm
  let C : ℝ := mu * K₀ ^ (-beta)
  have hC_pos : 0 < C := mul_pos hp.mu_pos (Real.rpow_pos_of_pos hK₀_pos _)
  let t₁ : ℝ := (K₀ - 1) / C
  have ht₁_pos : 0 < t₁ := div_pos (sub_pos.mpr hv₀_norm) hC_pos
  have hVt₁ : K₀ - C * t₁ = 1 := by
    dsimp [t₁]
    linarith [mul_div_cancel₀ (K₀ - 1) hC_pos.ne']
  have hat_t₁ : ∀ x : closure Ω, u t₁ x ≤ 1 ∧ v t₁ x ≤ 1 := by
    intro x
    have h := global_le_affine_supersolution hΩ hJ hp hsol ht₁_pos (le_refl 0) hC_pos.le
      (fun y ↦ ⟨(le_abs_self _).trans ((u₀.norm_coe_le_norm y).trans hu₀_norm),
                (le_abs_self _).trans (v₀.norm_coe_le_norm y)⟩)
      (by norm_num) (by linarith)
      (mul_nonneg (mul_nonneg hp.lam_pos.le (Real.rpow_nonneg hK₀_pos.le _))
        (Real.rpow_nonneg zero_le_one _))
      (by simp [C, K₀]) x
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hafter := global_le_one_of_init_le_one hΩ hJ hp
    (isClassicalSolution_shift_top hsol ht₁_pos.le)
    (fun x ↦ (hat_t₁ x).1) (fun x ↦ (hat_t₁ x).2)
  refine ⟨t₁, ht₁_pos.le, fun t ht x ↦ ?_⟩
  have h1 := hafter (t - t₁) (sub_nonneg.mpr ht) x
  rwa [sub_add_cancel] at h1

/-- Helper for Case (iii) of Lemma 3.1: if `‖v₀‖ ≤ 1 < ‖u₀‖`, then `u, v ≤ 1` eventually. -/
private lemma global_eventually_le_one_case_iii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace (closure Ω)]
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v)
    (hv₀_norm : ‖v₀‖ ≤ 1) (hu₀_norm : 1 < ‖u₀‖) :
    ∃ t₁ ≥ (0 : ℝ), ∀ t ≥ t₁, ∀ x : closure Ω, u t x ≤ 1 ∧ v t x ≤ 1 := by
  have hp_swap : IsPosParams mu lam q p beta alpha :=
    (isPosParams_iff mu lam q p beta alpha).mpr
      ⟨hp.mu_pos, hp.lam_pos, hp.q_pos, hp.p_pos, hp.beta_pos, hp.alpha_pos⟩
  have hsol_swap : IsClassicalSolution Ω hΩ.isBounded J mu lam q p beta alpha v₀ u₀ ⊤ v u := by
    have hcd_all := ((isClassicalSolution_iff Ω hΩ.isBounded J lam mu p q alpha beta
      u₀ v₀ ⊤ u v).mp hsol).2.1
    refine (isClassicalSolution_iff Ω hΩ.isBounded J mu lam q p beta alpha v₀ u₀ ⊤ v u).mpr
      ⟨hsol.pos_time, (contDiff_snd.prodMk contDiff_fst).comp_contDiffOn hcd_all,
        hsol.v_init, hsol.u_init,
        fun t ht x ↦ ⟨hsol.v_pos ht x, hsol.u_pos ht x⟩,
        fun t ht x ↦ ⟨hsol.hasDerivWithinAt_v ht x, hsol.hasDerivWithinAt_u ht x⟩⟩
  obtain ⟨t₁, ht₁_nn, ht₁⟩ := global_eventually_le_one_case_ii hΩ hJ hp_swap hsol_swap
    hv₀_norm hu₀_norm
  exact ⟨t₁, ht₁_nn, fun t ht x ↦ ⟨(ht₁ t ht x).2, (ht₁ t ht x).1⟩⟩

/-- Eventual upper bound $u, v \le 1$ for every globally defined classical solution (Lemma 3.1,
first part of `lema.globalesmenorque1`, proving all four cases (i)--(iv)). -/
theorem global_solution_eventually_le_one {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v) :
    ∃ t₁ ≥ (0 : ℝ), ∀ t ≥ t₁, ∀ x : closure Ω, u t x ≤ 1 ∧ v t x ≤ 1 := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  by_cases hu₀ : ‖u₀‖ ≤ 1
  · by_cases hv₀ : ‖v₀‖ ≤ 1
    · refine ⟨0, le_refl 0, global_le_one_of_init_le_one hΩ hJ hp hsol ?_ ?_⟩
      · exact fun x ↦ (le_abs_self _).trans ((u₀.norm_coe_le_norm x).trans hu₀)
      · exact fun x ↦ (le_abs_self _).trans ((v₀.norm_coe_le_norm x).trans hv₀)
    · exact global_eventually_le_one_case_ii hΩ hJ hp hsol hu₀ (lt_of_not_ge hv₀)
  · by_cases hv₀ : ‖v₀‖ ≤ 1
    · exact global_eventually_le_one_case_iii hΩ hJ hp hsol hv₀ (lt_of_not_ge hu₀)
    · push Not at hu₀ hv₀
      let M₀ : ℝ := ‖u₀‖
      let K₀ : ℝ := ‖v₀‖
      have hM₀_pos : 0 < M₀ := zero_lt_one.trans hu₀
      have hK₀_pos : 0 < K₀ := zero_lt_one.trans hv₀
      let c_u : ℝ := lam * K₀ ^ (-p) * M₀ ^ (-alpha)
      let c_v : ℝ := mu * M₀ ^ (-q) * K₀ ^ (-beta)
      have hcu_pos : 0 < c_u := mul_pos (mul_pos hp.lam_pos (Real.rpow_pos_of_pos hK₀_pos _))
        (Real.rpow_pos_of_pos hM₀_pos _)
      have hcv_pos : 0 < c_v := mul_pos (mul_pos hp.mu_pos (Real.rpow_pos_of_pos hM₀_pos _))
        (Real.rpow_pos_of_pos hK₀_pos _)
      let t_u : ℝ := (M₀ - 1) / c_u
      let t_v : ℝ := (K₀ - 1) / c_v
      let t₀ : ℝ := min t_u t_v
      have ht₀_pos : 0 < t₀ :=
        lt_min (div_pos (sub_pos.mpr hu₀) hcu_pos) (div_pos (sub_pos.mpr hv₀) hcv_pos)
      have hU_lo : 1 ≤ M₀ - c_u * t₀ := by
        have htu : c_u * t₀ ≤ M₀ - 1 := by
          calc c_u * t₀
              ≤ c_u * t_u := mul_le_mul_of_nonneg_left (min_le_left _ _) hcu_pos.le
            _ = M₀ - 1 := mul_div_cancel₀ (M₀ - 1) hcu_pos.ne'
        linarith
      have hV_lo : 1 ≤ K₀ - c_v * t₀ := by
        have htv : c_v * t₀ ≤ K₀ - 1 := by
          calc c_v * t₀
              ≤ c_v * t_v := mul_le_mul_of_nonneg_left (min_le_right _ _) hcv_pos.le
            _ = K₀ - 1 := mul_div_cancel₀ (K₀ - 1) hcv_pos.ne'
        linarith
      have hat_t₀ : ∀ x : closure Ω, u t₀ x ≤ M₀ - c_u * t₀ ∧ v t₀ x ≤ K₀ - c_v * t₀ :=
        global_le_affine_supersolution hΩ hJ hp hsol ht₀_pos hcu_pos.le hcv_pos.le
          (fun y ↦ ⟨(le_abs_self _).trans (u₀.norm_coe_le_norm y),
                    (le_abs_self _).trans (v₀.norm_coe_le_norm y)⟩)
          hU_lo hV_lo (le_refl _) (le_refl _)
      have hshift := isClassicalSolution_shift_top hsol ht₀_pos.le
      rcases le_total t_u t_v with hmin | hmin
      · have hUt₀ : M₀ - c_u * t₀ = 1 := by
          dsimp [t₀]
          rw [min_eq_left hmin, mul_div_cancel₀ (M₀ - 1) hcu_pos.ne']
          ring
        have hu_t₀_norm : ‖u t₀‖ ≤ 1 := by
          rw [ContinuousMap.norm_le _ zero_le_one]
          intro x
          rw [Real.norm_of_nonneg (hsol.u_pos (by rw [timeInterval_top]; exact ht₀_pos.le) x).le]
          exact (hat_t₀ x).1.trans_eq hUt₀
        by_cases hv_t₀_norm : ‖v t₀‖ ≤ 1
        · have hafter := global_le_one_of_init_le_one hΩ hJ hp hshift
            (fun x ↦ (le_abs_self _).trans ((u t₀).norm_coe_le_norm x |>.trans hu_t₀_norm))
            (fun x ↦ (le_abs_self _).trans ((v t₀).norm_coe_le_norm x |>.trans hv_t₀_norm))
          refine ⟨t₀, ht₀_pos.le, fun t ht x ↦ ?_⟩
          have h1 := hafter (t - t₀) (sub_nonneg.mpr ht) x
          rwa [sub_add_cancel] at h1
        · obtain ⟨t₂, ht₂_nn, ht₂⟩ := global_eventually_le_one_case_ii hΩ hJ hp hshift
            hu_t₀_norm (lt_of_not_ge hv_t₀_norm)
          refine ⟨t₀ + t₂, add_nonneg ht₀_pos.le ht₂_nn, fun t ht x ↦ ?_⟩
          have h1 := ht₂ (t - t₀) (by linarith) x
          rwa [sub_add_cancel] at h1
      · have hVt₀ : K₀ - c_v * t₀ = 1 := by
          dsimp [t₀]
          rw [min_eq_right hmin, mul_div_cancel₀ (K₀ - 1) hcv_pos.ne']
          ring
        have hv_t₀_norm : ‖v t₀‖ ≤ 1 := by
          rw [ContinuousMap.norm_le _ zero_le_one]
          intro x
          rw [Real.norm_of_nonneg (hsol.v_pos (by rw [timeInterval_top]; exact ht₀_pos.le) x).le]
          exact (hat_t₀ x).2.trans_eq hVt₀
        by_cases hu_t₀_norm : ‖u t₀‖ ≤ 1
        · have hafter := global_le_one_of_init_le_one hΩ hJ hp hshift
            (fun x ↦ (le_abs_self _).trans ((u t₀).norm_coe_le_norm x |>.trans hu_t₀_norm))
            (fun x ↦ (le_abs_self _).trans ((v t₀).norm_coe_le_norm x |>.trans hv_t₀_norm))
          refine ⟨t₀, ht₀_pos.le, fun t ht x ↦ ?_⟩
          have h1 := hafter (t - t₀) (sub_nonneg.mpr ht) x
          rwa [sub_add_cancel] at h1
        · obtain ⟨t₂, ht₂_nn, ht₂⟩ := global_eventually_le_one_case_iii hΩ hJ hp hshift
            hv_t₀_norm (lt_of_not_ge hu_t₀_norm)
          refine ⟨t₀ + t₂, add_nonneg ht₀_pos.le ht₂_nn, fun t ht x ↦ ?_⟩
          have h1 := ht₂ (t - t₀) (by linarith) x
          rwa [sub_add_cancel] at h1

/-- Pointwise bounds on every stationary solution $(w, z)$ (Lemma 3.1, second part of
`lema.globalesmenorque1`): $\mu^{1/q} < w(x) \le 1$ and $\lambda^{1/p} < z(x) \le 1$ for all
$x \in \overline{\Omega}$. -/
theorem stationarySolution_bounds {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {w z : C(closure Ω, ℝ)}
    (hs : IsStationarySolution Ω J lam mu p q alpha beta w z) (x : closure Ω) :
    mu ^ (1 / q) < w x ∧ w x ≤ 1 ∧ lam ^ (1 / p) < z x ∧ z x ≤ 1 := by
  have hglob := (isStationarySolution_iff_isClassicalSolution hΩ.isBounded).mp hs
  obtain ⟨t₁, _, ht₁⟩ := global_solution_eventually_le_one hΩ hJ hp hglob
  have hw_le : ∀ y : closure Ω, w y ≤ 1 := fun y ↦ (ht₁ t₁ (le_refl t₁) y).1
  have hz_le : ∀ y : closure Ω, z y ≤ 1 := fun y ↦ (ht₁ t₁ (le_refl t₁) y).2
  obtain ⟨hpos, heq⟩ := (isStationarySolution_iff Ω J lam mu p q alpha beta w z).mp hs
  have hw_pos : 0 < w x := (hpos x).1
  have hz_pos : 0 < z x := (hpos x).2
  have hw_gt : mu ^ (1 / q) < w x := by
    by_contra hle
    push Not at hle
    have h1 : nonlocalDiff Ω J z x < 1 := by
      have hsub := nonlocalDiff_le_one_sub hΩ.isBounded hΩ.measurableSet hJ hz_le x
      linarith
    have h2 : nonlocalDiff Ω J z x = mu * (w x) ^ (-q) * (z x) ^ (-beta) := by
      linarith [(heq x).2]
    have hzb_ge : 1 ≤ (z x) ^ (-beta) := by
      simpa using Real.rpow_le_rpow_of_nonpos hz_pos (hz_le x) (neg_nonpos.mpr hp.beta_pos.le)
    have hwq_le : (w x) ^ q ≤ mu := by
      calc (w x) ^ q
          ≤ (mu ^ (1 / q)) ^ q := Real.rpow_le_rpow hw_pos.le hle hp.q_pos.le
        _ = mu := by rw [← Real.rpow_mul hp.mu_pos.le, one_div_mul_cancel hp.q_pos.ne',
            Real.rpow_one]
    have hmw_ge : 1 ≤ mu * (w x) ^ (-q) := by
      rw [Real.rpow_neg hw_pos.le]
      exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hw_pos q)).mpr (by linarith)
    have hprod_ge : 1 ≤ mu * (w x) ^ (-q) * (z x) ^ (-beta) :=
      one_le_mul_of_one_le_of_one_le hmw_ge hzb_ge
    linarith
  have hz_gt : lam ^ (1 / p) < z x := by
    by_contra hle
    push Not at hle
    have h1 : nonlocalDiff Ω J w x < 1 := by
      have hsub := nonlocalDiff_le_one_sub hΩ.isBounded hΩ.measurableSet hJ hw_le x
      linarith
    have h2 : nonlocalDiff Ω J w x = lam * (z x) ^ (-p) * (w x) ^ (-alpha) := by
      linarith [(heq x).1]
    have hwa_ge : 1 ≤ (w x) ^ (-alpha) := by
      simpa using Real.rpow_le_rpow_of_nonpos hw_pos (hw_le x) (neg_nonpos.mpr hp.alpha_pos.le)
    have hzp_le : (z x) ^ p ≤ lam := by
      calc (z x) ^ p
          ≤ (lam ^ (1 / p)) ^ p := Real.rpow_le_rpow hz_pos.le hle hp.p_pos.le
        _ = lam := by rw [← Real.rpow_mul hp.lam_pos.le, one_div_mul_cancel hp.p_pos.ne',
            Real.rpow_one]
    have hmz_ge : 1 ≤ lam * (z x) ^ (-p) := by
      rw [Real.rpow_neg hz_pos.le]
      exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hz_pos p)).mpr (by linarith)
    have hprod_ge : 1 ≤ lam * (z x) ^ (-p) * (w x) ^ (-alpha) :=
      one_le_mul_of_one_le_of_one_le hmz_ge hwa_ge
    linarith
  exact ⟨hw_gt, hw_le x, hz_gt, hz_le x⟩

/-- Nonexistence of stationary solutions when $\lambda \ge 1$ or $\mu \ge 1$ (Corollary of
Lemma 3.1). -/
theorem no_stationarySolution_of_ge_one {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    (hge : 1 ≤ lam ∨ 1 ≤ mu) :
    ¬∃ w z : C(closure Ω, ℝ), IsStationarySolution Ω J lam mu p q alpha beta w z := by
  rintro ⟨w, z, hs⟩
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty_closure
  obtain ⟨hw_gt, hw_le, hz_gt, hz_le⟩ := stationarySolution_bounds hΩ hJ hp hs ⟨x₀, hx₀⟩
  rcases hge with hlam | hmu
  · have h1 : 1 ≤ lam ^ (1 / p) := Real.one_le_rpow hlam (one_div_nonneg.mpr hp.p_pos.le)
    linarith
  · have h1 : 1 ≤ mu ^ (1 / q) := Real.one_le_rpow hmu (one_div_nonneg.mpr hp.q_pos.le)
    linarith

end StationaryBounds

/-! ### Section 3.2(i): Unit-Initial-Data Quenching Implies Universal Quenching -/

section UnitInitQuenching

/-- Lemma 3.2(i), core contradiction (`lema.1quencheatodo`): if a classical solution $(u_1, v_1)$
with unit initial data $(1, 1)$ quenches at finite time $T_1$, then no globally defined classical
solution $(u, v)$ can exist for the same parameters. -/
theorem unit_init_quenching_implies_not_global {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {T₁ : ℝ} {u₁ v₁ : ℝ → C(closure Ω, ℝ)}
    (hsol₁ : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta 1 1 (T₁ : WithTop ℝ) u₁ v₁)
    (hq₁ : Quenches T₁ u₁ v₁)
    {u₀ v₀ : C(closure Ω, ℝ)} {u v : ℝ → C(closure Ω, ℝ)} :
    ¬IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  intro hglob
  obtain ⟨t₁, ht₁_nn, ht₁⟩ := global_solution_eventually_le_one hΩ hJ hp hglob
  have hshift := isClassicalSolution_shift_top hglob ht₁_nn
  have hcomp := comparison_principle hΩ hJ hp hsol₁.isSupersolution_of_zero
    hshift.isSubsolution_of_zero (fun x ↦ ⟨(ht₁ t₁ (le_refl t₁) x).1, (ht₁ t₁ (le_refl t₁) x).2⟩)
  have hT₁_pos : 0 < T₁ := hq₁.pos_time
  have hcont_min : ContinuousOn
      (fun t ↦ min (spatialMin (u (t + t₁))) (spatialMin (v (t + t₁)))) (Set.Icc 0 T₁) :=
    ((continuous_spatialMin hΩ.nonempty hΩ.isBounded).comp_continuousOn
      (hglob.continuousOn_u.comp (continuous_id.add continuous_const).continuousOn
        fun t ht ↦ by rw [timeInterval_top, Set.mem_Ici]; dsimp; linarith [ht.1])).inf
    ((continuous_spatialMin hΩ.nonempty hΩ.isBounded).comp_continuousOn
      (hglob.continuousOn_v.comp (continuous_id.add continuous_const).continuousOn
        fun t ht ↦ by rw [timeInterval_top, Set.mem_Ici]; linarith [ht.1]))
  obtain ⟨t_m, ht_m, hmin_t⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hT₁_pos.le) hcont_min
  let m₀ : ℝ := min (spatialMin (u (t_m + t₁))) (spatialMin (v (t_m + t₁)))
  have hm₀_pos : 0 < m₀ := by
    have hmem : t_m + t₁ ∈ timeInterval ⊤ := by
      rw [timeInterval_top, Set.mem_Ici]; linarith [ht_m.1]
    exact lt_min (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded _ (hglob.u_pos hmem))
      (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded _ (hglob.v_pos hmem))
  have hev_ge : ∀ᶠ t in nhdsWithin T₁ (Set.Iio T₁),
      m₀ ≤ min (spatialMin (u₁ t)) (spatialMin (v₁ t)) := by
    filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds hT₁_pos), self_mem_nhdsWithin] with t ht0 htT
    have ht_sh : t ∈ shiftedTimeInterval 0 (min (T₁ : WithTop ℝ) ⊤) := by
      rw [min_top_right, shiftedTimeInterval_coe]; exact ⟨ht0, htT⟩
    exact (hmin_t ⟨ht0, htT.le⟩).trans (min_le_min
      (spatialMin_mono hΩ.nonempty hΩ.isBounded fun x ↦ (hcomp t ht_sh x).1)
      (spatialMin_mono hΩ.nonempty hΩ.isBounded fun x ↦ (hcomp t ht_sh x).2))
  obtain ⟨t_bad, hge, hlt⟩ :=
    (hev_ge.and_frequently (((quenches_iff T₁ u₁ v₁).mp hq₁).2.2 m₀ hm₀_pos)).exists
  linarith

/-- Lemma 3.2(i) (`lema.1quencheatodo`): if $(u_1, v_1)$ with unit initial data $(1, 1)$ quenches
in finite time, then for every positive initial datum $(u_0, v_0)$, its maximal classical
solution quenches in finite time. -/
theorem unit_init_quenching_implies_all_quench {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {T₁ : ℝ} {u₁ v₁ : ℝ → C(closure Ω, ℝ)}
    (hsol₁ : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta 1 1 (T₁ : WithTop ℝ) u₁ v₁)
    (hq₁ : Quenches T₁ u₁ v₁)
    {u₀ v₀ : C(closure Ω, ℝ)} (hpos₀ : ∀ x : closure Ω, 0 < u₀ x ∧ 0 < v₀ x) :
    ∃ (T_fin : ℝ) (u v : ℝ → C(closure Ω, ℝ)),
      IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ (T_fin : WithTop ℝ) u v ∧
      Quenches T_fin u v := by
  have hwp := (afjWellPosednessHypothesis_iff Ω J lam mu p q alpha beta).mp
    (afjWellPosedness Ω J lam mu p q alpha beta)
  obtain ⟨T, u, v, hsol, hdich, -⟩ := hwp hΩ hJ hp u₀ v₀ hpos₀
  rcases hdich with rfl | ⟨T_fin, rfl, hq⟩
  · exact False.elim (unit_init_quenching_implies_not_global hΩ hJ hp hsol₁ hq₁ hsol)
  · exact ⟨T_fin, u, v, hsol, hq⟩

/-- Strict convexity lower bound for $(A, B) \mapsto A^{-r} B^{-s}$ on $(0, \infty)^2$. -/
theorem rpow_prod_convex_sub_gt {r s A B w z : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hA : 0 < A) (hB : 0 < B) (hw : 0 < w) (hz : 0 < z) (hne : A ≠ w ∨ B ≠ z) :
    -r * w ^ (-r - 1) * z ^ (-s) * (A - w) - s * w ^ (-r) * z ^ (-s - 1) * (B - z) <
      A ^ (-r) * B ^ (-s) - w ^ (-r) * z ^ (-s) := by
  let u : ℝ → ℝ := fun θ ↦ w + θ * (A - w)
  let v : ℝ → ℝ := fun θ ↦ z + θ * (B - z)
  let g : ℝ → ℝ := fun θ ↦ (u θ) ^ (-r) * (v θ) ^ (-s)
  let g' : ℝ → ℝ := fun θ ↦
    (-r * (u θ) ^ (-r - 1) * (A - w)) * (v θ) ^ (-s) +
    (u θ) ^ (-r) * (-s * (v θ) ^ (-s - 1) * (B - z))
  let g'' : ℝ → ℝ := fun θ ↦
    (u θ) ^ (-r - 2) * (v θ) ^ (-s - 2) *
      (r * (r + 1) * (A - w) ^ 2 * (v θ) ^ 2 +
       2 * r * s * (A - w) * (B - z) * u θ * v θ +
       s * (s + 1) * (B - z) ^ 2 * (u θ) ^ 2)
  have hu_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < u θ := fun θ hθ ↦ by
    have h1 : u θ = (1 - θ) * w + θ * A := by dsimp [u]; ring
    rw [h1]
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · simp [hw]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ.2) hw.le) (mul_pos h0 hA)
  have hv_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < v θ := fun θ hθ ↦ by
    have h1 : v θ = (1 - θ) * z + θ * B := by dsimp [v]; ring
    rw [h1]
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · simp [hz]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ.2) hz.le) (mul_pos h0 hB)
  have hg_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' θ) θ := fun θ hθ ↦ by
    have hdu : HasDerivAt u (A - w) θ := by
      simpa [u] using ((hasDerivAt_id θ).mul_const (A - w)).const_add w
    have hdv : HasDerivAt v (B - z) θ := by
      simpa [v] using ((hasDerivAt_id θ).mul_const (B - z)).const_add z
    convert (hdu.rpow_const (Or.inl (hu_pos θ hθ).ne') (p := -r)).mul
      (hdv.rpow_const (Or.inl (hv_pos θ hθ).ne') (p := -s)) using 1
    dsimp [g']; ring
  have hg'_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' θ) θ := fun θ hθ ↦ by
    have hu := hu_pos θ hθ
    have hv := hv_pos θ hθ
    have hdu : HasDerivAt u (A - w) θ := by
      simpa [u] using ((hasDerivAt_id θ).mul_const (A - w)).const_add w
    have hdv : HasDerivAt v (B - z) θ := by
      simpa [v] using ((hasDerivAt_id θ).mul_const (B - z)).const_add z
    have hsp : ∀ {x t : ℝ}, 0 < x →
        x ^ (-t - 1) = x ^ (-t - 2) * x ∧ x ^ (-t) = x ^ (-t - 2) * x ^ 2 := fun {x t} hx ↦
      ⟨by rw [← Real.rpow_add_one hx.ne']; congr 1; ring,
       by rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hx]; congr 1; push_cast; ring⟩
    convert (((hdu.rpow_const (Or.inl hu.ne') (p := -r - 1)).const_mul (-r)).mul_const
        (A - w) |>.mul (hdv.rpow_const (Or.inl hv.ne') (p := -s))).add
      ((hdu.rpow_const (Or.inl hu.ne') (p := -r)).mul
        (((hdv.rpow_const (Or.inl hv.ne') (p := -s - 1)).const_mul (-s)).mul_const (B - z)))
      using 1
    dsimp [g'']
    have eu2 : -r - 1 - 1 = -r - 2 := by ring
    have ev2 : -s - 1 - 1 = -s - 2 := by ring
    rw [eu2, ev2, (hsp (t := r) hu).1, (hsp (t := r) hu).2,
      (hsp (t := s) hv).1, (hsp (t := s) hv).2]
    ring
  have hg''_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < g'' θ := fun θ hθ ↦ by
    have hu := hu_pos θ hθ
    have hv := hv_pos θ hθ
    dsimp [g'']
    refine mul_pos (mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hv _)) ?_
    let X : ℝ := (A - w) * v θ
    let Y : ℝ := (B - z) * u θ
    have hid : r * (r + 1) * (A - w) ^ 2 * (v θ) ^ 2 +
        2 * r * s * (A - w) * (B - z) * u θ * v θ +
        s * (s + 1) * (B - z) ^ 2 * (u θ) ^ 2 = r * X ^ 2 + s * Y ^ 2 + (r * X + s * Y) ^ 2 := by
      dsimp [X, Y]; ring
    rw [hid]
    have hsum_pos : 0 < r * X ^ 2 + s * Y ^ 2 := by
      rcases hne with hAw | hBz
      · exact add_pos_of_pos_of_nonneg
          (mul_pos hr (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hAw) hv.ne')))
          (mul_nonneg hs.le (sq_nonneg Y))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le (sq_nonneg X))
          (mul_pos hs (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hBz) hu.ne')))
    linarith [sq_nonneg (r * X + s * Y)]
  obtain ⟨ξ, hξ, hg_mvt⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun θ hθ ↦ (hg_deriv θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ hg_deriv θ ⟨hθ.1.le, hθ.2.le⟩)
  obtain ⟨η, hη, hg'_mvt⟩ := exists_hasDerivAt_eq_slope g' g'' hξ.1
    (fun θ hθ ↦ (hg'_deriv θ ⟨hθ.1, hθ.2.trans hξ.2.le⟩).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ hg'_deriv θ ⟨hθ.1.le, hθ.2.le.trans hξ.2.le⟩)
  have hg''_η : 0 < g'' η := hg''_pos η ⟨hη.1.le, hη.2.le.trans hξ.2.le⟩
  have hg'_lt : g' 0 < g' ξ := by
    have hsub := (div_pos_iff_of_pos_right (sub_pos.mpr hξ.1)).mp (hg'_mvt ▸ hg''_η)
    linarith
  have hg1 : g 1 - g 0 = g' ξ := by simpa using hg_mvt.symm
  have hg0 : g 0 = w ^ (-r) * z ^ (-s) := by simp [g, u, v]
  have hg1_val : g 1 = A ^ (-r) * B ^ (-s) := by
    dsimp [g, u, v]; ring_nf
  have hg'0 : g' 0 =
      -r * w ^ (-r - 1) * z ^ (-s) * (A - w) - s * w ^ (-r) * z ^ (-s - 1) * (B - z) := by
    dsimp [g', u, v]; simp only [zero_mul, add_zero]; ring
  linarith

/-- Dini's theorem for an antitone family `u : ℝ → C(X, ℝ)` on $[0, \infty)$ converging pointwise on
a compact space `X` to a continuous limit `w : C(X, ℝ)`. -/
theorem dini_uniform_of_antitoneOn {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {u : ℝ → C(X, ℝ)} {w : C(X, ℝ)}
    (hanti : ∀ x : X, AntitoneOn (fun t ↦ u t x) (Set.Ici 0))
    (hge : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : X, w x ≤ u t x)
    (hlim : ∀ x : X, Tendsto (fun t ↦ u t x) atTop (nhds (w x))) :
    Tendsto u atTop (nhds w) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let U : ℕ → Set X := fun n ↦ {x : X | u (n : ℝ) x - w x < ε}
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun n ↦ isOpen_lt ((u n).continuous.sub w.continuous) continuous_const) fun x _ ↦ by
      obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp ((hlim x).comp tendsto_natCast_atTop_atTop) ε hε
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      have hd := hn n (le_refl n)
      dsimp only [Function.comp_apply] at hd
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge n (Nat.cast_nonneg n) x))] at hd
  refine ⟨(s.sup id : ℕ), fun t ht ↦ ?_⟩
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro x
  obtain ⟨n, hn_mem, hxn⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  have hn_le : (n : ℝ) ≤ t := (Nat.cast_le.mpr (Finset.le_sup (f := id) hn_mem)).trans ht
  have ht_nn : (0 : ℝ) ≤ t := (Nat.cast_nonneg (s.sup id)).trans ht
  have hle_t : u t x ≤ u (n : ℝ) x := hanti x (Nat.cast_nonneg n) ht_nn hn_le
  rw [ContinuousMap.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hge t ht_nn x))]
  have hxn' : u (n : ℝ) x - w x < ε := hxn
  linarith

end UnitInitQuenching

end Papers.arxiv_2512_13291
