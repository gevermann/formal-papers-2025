module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudianor O. Alves, Rui Ding, Chao Ji,
   "Existence and multiplicity of normalized solutions for the generalized
   Kadomtsev-Petviashvili equation in $\mathbb{R}^2$", arXiv:2506.04967,
   https://arxiv.org/abs/2506.04967. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04967.Supercritical

import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.FractionalCompactness
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.Pohozaev
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.ProfileSplitting
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# $L^2$-Supercritical Normalized Ground State (`arXiv:2506.04967v1`, Section 4 Part 2 & Theorem 1.3)

Formalizes the remainder of Section 4 and **Theorem 1.3** of
Alves, Ding, and Ji (`arXiv:2506.04967v1`) in the $L^2$-supercritical pure-power regime
`10 / 3 < q < 6` under standard Lean axioms:

* **Lemma 4.3**: boundedness, asymptotic homogeneous norm and Lagrange
  multiplier convergence (`λ < 0`), and weak-limit PDE passage `ps_seq_bounded_and_weak_limit`
  for Jeanjean Palais--Smale--Pohozaev sequences.
* **Lemma 4.4**: Pohozaev membership for normalized solutions and constrained
  critical points (`mem_pohozaevSet_of_isNormalizedSolution`,
  `mem_pohozaevSet_of_sphereDeriv_eq_zero`).
* **Lemma 4.6**: unique scaling projection `powerScaleMaxTime` onto
  `pohozaevSet` realizing the strict global maximum of `t ↦ powerEnergy q (kpScale u t)`
  (`existsUnique_kpScale_mem_pohozaevSet`).
* **Lemma 4.7**: Pohozaev and critical-point lower bounds (`gammaLevel_le_of_mem_pohozaevSet`,
  `gammaLevel_le_of_sphereDeriv_eq_zero`) and infimum characterizations
  (`gammaLevel_eq_sInf_pohozaevSet`, `gammaLevel_eq_sInf_critical`).
* **Lemma 4.8** (`\label{profile}`, repaired): profile decomposition modulo translations for
  bounded sphere Palais--Smale sequences with uniformly negative multipliers
  (`profile_decomposition_supercritical`).
* **Lemma 4.9**: strict scaling monotonicity `gammaLevel_strict_mul` and
  strict subadditivity `gammaLevel_strict_subadd_two`, `gammaLevel_strict_subadd`.
* **Theorem 1.3**: existence of a normalized ground state solution at level
  `gammaLevel q a` with negative multiplier (`exists_normalized_ground_state_supercritical`),
  plus concrete non-vacuity check `supercritical_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04967

open Filter MeasureTheory Metric Set PlanarKP TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Private algebraic and analytic helpers -/

private lemma bddAbove_of_tendsto {f : ℕ → ℝ} {L : ℝ} (h : Tendsto f atTop (𝓝 L)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, f n ≤ B := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 zero_lt_one
  let B : ℝ := (∑ i ∈ Finset.range N, |f i|) + |L| + 1
  refine ⟨B, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hle : |f n| ≤ ∑ i ∈ Finset.range N, |f i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i)) (Finset.mem_range.mpr hn)
    have h1 := (le_abs_self (f n)).trans hle
    dsimp only [B]
    linarith [abs_nonneg L]
  · have hdist := hN n (not_lt.mp hn)
    rw [Real.dist_eq] at hdist
    have h1 : f n ≤ L + 1 := by linarith [(abs_lt.mp hdist).2]
    dsimp only [B]
    have hsum : 0 ≤ ∑ i ∈ Finset.range N, |f i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg (f i)
    linarith [le_abs_self L]

private lemma homoNormSq_sub_powerPohozaev_eq {q : ℝ} (hq : q ≠ 0) (u : PlanarKPEnergy) :
    (q - 2) * powerEnergy q u - powerPohozaev q u = ((3 * q - 10) / 6) * homoNormSq u := by
  rw [powerEnergy_def, powerPohozaev_def]
  field_simp [hq]
  ring

private lemma integral_abs_rpow_eq_of_powerEnergy {q : ℝ} (hq : q ≠ 0) (u : PlanarKPEnergy) :
    (∫ z : E₂, |u.val z| ^ q) = q * ((1 / 2 : ℝ) * homoNormSq u - powerEnergy q u) := by
  rw [powerEnergy_def]
  field_simp [hq]
  ring

private lemma fderiv_powerEnergy_self {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6) (u : PlanarKPEnergy) :
    fderiv ℝ (powerEnergy q) u u = homoNormSq u - ∫ z : E₂, |u.val z| ^ q := by
  rw [powerEnergy_eq_kpCombinedFunctional hq2 hq6,
    fderiv_kpCombinedFunctional_apply 1 0 hq2 le_rfl hq6 u u, homoInner_self,
    kpCombinedNonlin_self_integral_eq 1 0 hq2 le_rfl hq6 u]
  ring

private lemma tendsto_integral_abs_rpow_of_ps {q a : ℝ} (hq10 : 10 / 3 < q)
    {u : ℕ → PlanarKPEnergy}
    (hJ : Tendsto (fun n ↦ powerEnergy q (u n)) atTop (𝓝 (gammaLevel q a)))
    (hH : Tendsto (fun n ↦ homoNormSq (u n)) atTop
      (𝓝 ((6 * (q - 2) / (3 * q - 10)) * gammaLevel q a))) :
    Tendsto (fun n ↦ ∫ z : E₂, |(u n).val z| ^ q) atTop
      (𝓝 ((4 * q / (3 * q - 10)) * gammaLevel q a)) := by
  have hq0 : q ≠ 0 := by linarith
  have hq10_ne : 3 * q - 10 ≠ 0 := by linarith
  have hfun : (fun n ↦ ∫ z : E₂, |(u n).val z| ^ q) =
      fun n ↦ q * ((1 / 2 : ℝ) * homoNormSq (u n) - powerEnergy q (u n)) :=
    funext fun n ↦ integral_abs_rpow_eq_of_powerEnergy hq0 (u n)
  have hlim := ((hH.const_mul (1 / 2 : ℝ)).sub hJ).const_mul q
  have heq : q * ((1 / 2 : ℝ) * ((6 * (q - 2) / (3 * q - 10)) * gammaLevel q a) -
      gammaLevel q a) = (4 * q / (3 * q - 10)) * gammaLevel q a := by
    refine mul_left_cancel₀ hq10_ne ?_
    calc (3 * q - 10) * (q * ((1 / 2 : ℝ) * ((6 * (q - 2) / (3 * q - 10)) * gammaLevel q a) -
            gammaLevel q a))
        = q * ((1 / 2 : ℝ) * (((3 * q - 10) * (6 * (q - 2) / (3 * q - 10))) * gammaLevel q a) -
            (3 * q - 10) * gammaLevel q a) := by ring
      _ = q * ((1 / 2 : ℝ) * ((6 * (q - 2)) * gammaLevel q a) -
            (3 * q - 10) * gammaLevel q a) := by rw [mul_div_cancel₀ _ hq10_ne]
      _ = ((3 * q - 10) * (4 * q / (3 * q - 10))) * gammaLevel q a := by
          rw [mul_div_cancel₀ _ hq10_ne]; ring
      _ = (3 * q - 10) * ((4 * q / (3 * q - 10)) * gammaLevel q a) := by ring
  rw [← hfun, heq] at hlim
  exact hlim

/-! ### Lemma 4.3: Boundedness and weak-limit PDE -/

/-- **Lemma 4.3**:
Let `10 / 3 < q < 6`, `0 < a`, and let `(u n)` be a constrained Palais--Smale sequence for
`powerEnergy q` on `sphere a` at level `gammaLevel q a` satisfying `powerPohozaev q (u n) → 0`.
Then `(u n)` is bounded in `PlanarKPEnergy`, `homoNormSq (u n)` converges to
`(6 * (q - 2) / (3 * q - 10)) * gammaLevel q a`, the Lagrange multipliers
`sphereMultiplier (powerEnergy q) (u n)` converge to
`lam = -2 * (6 - q) / (3 * q - 10) * (gammaLevel q a / a ^ 2) < 0`, and a subsequence of
`(u n)` converges weakly in `PlanarKPEnergy` to a weak solution `u₀` of the stationary KP-II
equation with multiplier `lam`. -/
theorem ps_seq_bounded_and_weak_limit {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a)
    {u : ℕ → PlanarKPEnergy} (hPS : IsSpherePSSeq (powerEnergy q) a (gammaLevel q a) u)
    (hP : Tendsto (fun n ↦ powerPohozaev q (u n)) atTop (𝓝 0)) :
    (∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) ∧
      Tendsto (fun n ↦ homoNormSq (u n)) atTop
        (𝓝 ((6 * (q - 2) / (3 * q - 10)) * gammaLevel q a)) ∧
      (let lam := -2 * (6 - q) / (3 * q - 10) * (gammaLevel q a / a ^ 2)
      lam < 0 ∧ Tendsto (fun n ↦ sphereMultiplier (powerEnergy q) (u n)) atTop (𝓝 lam)) ∧
      ∃ (u₀ : PlanarKPEnergy) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (u (φ n))) atTop
          (𝓝 (toWeakSpace ℝ PlanarKPEnergy u₀)) ∧
        IsWeakSolution (powerNonlin q) u₀
          (-2 * (6 - q) / (3 * q - 10) * (gammaLevel q a / a ^ 2)) := by
  rcases (isSpherePSSeq_iff _ _ _ _).mp hPS with ⟨hu_sph, hJ_lim, hD_lim⟩
  have hq2 : 2 < q := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hq10_pos : 0 < 3 * q - 10 := by linarith
  have hH_fun : (fun n ↦ homoNormSq (u n)) = fun n ↦
      (6 / (3 * q - 10)) * ((q - 2) * powerEnergy q (u n) - powerPohozaev q (u n)) := by
    ext n
    rw [homoNormSq_sub_powerPohozaev_eq hq0]
    field_simp [hq10_pos.ne']
  have hH_lim_aux : Tendsto (fun n ↦
      (6 / (3 * q - 10)) * ((q - 2) * powerEnergy q (u n) - powerPohozaev q (u n)))
      atTop (𝓝 ((6 / (3 * q - 10)) * ((q - 2) * gammaLevel q a - 0))) :=
    ((hJ_lim.const_mul (q - 2)).sub hP).const_mul (6 / (3 * q - 10))
  have hH_eq : (6 / (3 * q - 10)) * ((q - 2) * gammaLevel q a - 0) =
      (6 * (q - 2) / (3 * q - 10)) * gammaLevel q a := by ring
  have hH_lim : Tendsto (fun n ↦ homoNormSq (u n)) atTop
      (𝓝 ((6 * (q - 2) / (3 * q - 10)) * gammaLevel q a)) := by
    rw [hH_fun, ← hH_eq]
    exact hH_lim_aux
  obtain ⟨B_H, hB_H0, hB_H⟩ := bddAbove_of_tendsto hH_lim
  let M : ℝ := Real.sqrt (a ^ 2 + B_H)
  have hu_bdd : ∀ n, ‖u n‖ ≤ M := fun n ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sq_eq_val_add_homoNormSq, norm_val_of_mem_sphere ha.le (hu_sph n)]
    linarith [hB_H n]
  have hI_lim : Tendsto (fun n ↦ ∫ z : E₂, |(u n).val z| ^ q) atTop
      (𝓝 ((4 * q / (3 * q - 10)) * gammaLevel q a)) :=
    tendsto_integral_abs_rpow_of_ps hq10 hJ_lim hH_lim
  have hγ_pos : 0 < gammaLevel q a := gammaLevel_pos hq10 hq6 ha
  let lam : ℝ := -2 * (6 - q) / (3 * q - 10) * (gammaLevel q a / a ^ 2)
  have hlam_neg : lam < 0 := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have h6q : 0 < 6 - q := by linarith
    have hnum : 0 < 2 * (6 - q) / (3 * q - 10) * (gammaLevel q a / a ^ 2) := by positivity
    calc lam = -(2 * (6 - q) / (3 * q - 10) * (gammaLevel q a / a ^ 2)) := by
          dsimp only [lam]; ring
      _ < 0 := neg_lt_zero.mpr hnum
  have hfd_lim : Tendsto (fun n ↦ fderiv ℝ (powerEnergy q) (u n) (u n)) atTop
      (𝓝 (lam * a ^ 2)) := by
    have hfun : (fun n ↦ fderiv ℝ (powerEnergy q) (u n) (u n)) =
        fun n ↦ homoNormSq (u n) - ∫ z : E₂, |(u n).val z| ^ q :=
      funext fun n ↦ fderiv_powerEnergy_self hq2 hq6 (u n)
    have hlim := hH_lim.sub hI_lim
    have heq : (6 * (q - 2) / (3 * q - 10)) * gammaLevel q a -
        (4 * q / (3 * q - 10)) * gammaLevel q a = lam * a ^ 2 := by
      refine mul_left_cancel₀ hq10_pos.ne' ?_
      have ha2_ne : a ^ 2 ≠ 0 := (sq_pos_of_pos ha).ne'
      dsimp only [lam]
      calc (3 * q - 10) * ((6 * (q - 2) / (3 * q - 10)) * gammaLevel q a -
              (4 * q / (3 * q - 10)) * gammaLevel q a)
          = ((3 * q - 10) * (6 * (q - 2) / (3 * q - 10))) * gammaLevel q a -
              ((3 * q - 10) * (4 * q / (3 * q - 10))) * gammaLevel q a := by ring
        _ = (6 * (q - 2)) * gammaLevel q a - (4 * q) * gammaLevel q a := by
            rw [mul_div_cancel₀ _ hq10_pos.ne', mul_div_cancel₀ _ hq10_pos.ne']
        _ = ((3 * q - 10) * (-2 * (6 - q) / (3 * q - 10))) *
              ((gammaLevel q a / a ^ 2) * a ^ 2) := by
            rw [mul_div_cancel₀ _ hq10_pos.ne', div_mul_cancel₀ _ ha2_ne]; ring
        _ = (3 * q - 10) * (-2 * (6 - q) / (3 * q - 10) * (gammaLevel q a / a ^ 2) * a ^ 2) := by
            ring
    rw [← hfun, heq] at hlim
    exact hlim
  have hdiff_lim : Tendsto (fun n ↦ fderiv ℝ (powerEnergy q) (u n) (u n) -
      sphereMultiplier (powerEnergy q) (u n) * a ^ 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmul0 : Tendsto (fun n ↦ ‖sphereDeriv (powerEnergy q) (u n)‖ * M) atTop (𝓝 0) := by
      simpa using hD_lim.mul_const M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs]
    exact (abs_fderiv_self_sub_sphereMultiplier_mul_sq_le ha (hu_sph n) (powerEnergy q)).trans
      (mul_le_mul_of_nonneg_left (hu_bdd n) (norm_nonneg _))
  have hmul_sq_lim : Tendsto (fun n ↦ sphereMultiplier (powerEnergy q) (u n) * a ^ 2) atTop
      (𝓝 (lam * a ^ 2)) := by
    have hsub := hfd_lim.sub hdiff_lim
    simp only [sub_sub_cancel, sub_zero] at hsub
    exact hsub
  have hmul_lim : Tendsto (fun n ↦ sphereMultiplier (powerEnergy q) (u n)) atTop (𝓝 lam) := by
    have hdiv := hmul_sq_lim.div_const (a ^ 2)
    have ha2_ne : a ^ 2 ≠ 0 := (sq_pos_of_pos ha).ne'
    simpa only [mul_div_cancel_right₀ _ ha2_ne] using hdiv
  obtain ⟨C₆, hC₆, hbd6⟩ := exists_norm_lpSix_le
  have hu6 : ∀ n, eLpNorm ((u n : E₂ → ℝ)) 6 (volume : Measure E₂) ≤ ENNReal.ofReal (C₆ * M) :=
    fun n ↦ (hbd6 (u n)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hu_bdd n) hC₆.le))
  obtain ⟨u₀, φ, hφ, hweak_sub, hloc_sub, _, _⟩ :=
    exists_subseq_tendsto_lp_restrict_of_mem_bounded ENNReal.ofReal_ne_top u hu_bdd hu6
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hq_lt6 : ENNReal.ofReal q < 6 := by
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 from (ENNReal.ofReal_ofNat (n := 6)).symm]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hq6
  have hPS_sub : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional 1 0 q q) (u (φ n)) -
      sphereMultiplier (powerEnergy q) (u (φ n)) • kpValDual (u (φ n))‖) atTop (𝓝 0) := by
    have heq : (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional 1 0 q q) (u (φ n)) -
        sphereMultiplier (powerEnergy q) (u (φ n)) • kpValDual (u (φ n))‖) =
        fun n ↦ ‖sphereDeriv (powerEnergy q) (u (φ n))‖ := funext fun n ↦ by
      rw [← powerEnergy_eq_kpCombinedFunctional hq2 hq6,
        norm_fderiv_sub_sphereMultiplier_eq ha (hu_sph (φ n)) (powerEnergy q)]
    rw [heq]
    exact hD_lim.comp hφ.tendsto_atTop
  have hweak_pde := weak_limit_pde 1 0 hq2 le_rfl hq6 (fun n ↦ hu_bdd (φ n)) hweak_sub
    (fun K hKm hKb ↦ ⟨hloc_sub K hKm hKb _ hq_ge1 hq_lt6, hloc_sub K hKm hKb _ hq_ge1 hq_lt6⟩)
    (hmul_lim.comp hφ.tendsto_atTop) hPS_sub
  have hu₀_sol : IsWeakSolution (powerNonlin q) u₀ lam := by
    rw [isWeakSolution_iff_inner, powerNonlin_eq_kpCombinedNonlin]
    exact hweak_pde
  exact ⟨⟨M, hu_bdd⟩, hH_lim, ⟨hlam_neg, hmul_lim⟩, u₀, φ, hφ, hweak_sub, hu₀_sol⟩

/-! ### Lemma 4.4: Pohozaev membership of weak solutions -/

/-- **Lemma 4.4**:
Every normalized weak solution `(u, lam) ∈ S(a) × ℝ` of the pure-power KP-II equation
(`2 < q < 6`) satisfies the Pohozaev identity `powerPohozaev q u = 0`, i.e.,
`u ∈ pohozaevSet q a`. -/
theorem mem_pohozaevSet_of_isNormalizedSolution {q a : ℝ} (hq2 : 2 < q) (hq6 : q < 6)
    {u : PlanarKPEnergy} {lam : ℝ} (hsol : IsNormalizedSolution (powerNonlin q) a u lam) :
    u ∈ pohozaevSet q a := by
  rcases (isNormalizedSolution_iff _ _ _ _).mp hsol with ⟨hu_sph, hu_weak⟩
  rw [isWeakSolution_iff_dx_antiderivDy] at hu_weak
  have hweak1 : ∀ v : PlanarKPEnergy,
      ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ - lam * ⟪u.val, v.val⟫_ℝ -
        ∫ z : E₂, (1 * |u.val z| ^ (q - 2) * u.val z) * v.val z = 0 := fun v ↦ by
    simpa only [one_mul, powerNonlin_def] using hu_weak v
  have hpoh := pohozaev_identity_power_of_weak hq2 hq6 hweak1
  refine mem_pohozaevSet_iff.mpr ⟨hu_sph, ?_⟩
  rw [powerPohozaev_def]
  linarith

/-- Corollary of **Lemma 4.4**: every constrained critical point `w ∈ S(a)` with
`sphereDeriv (powerEnergy q) w = 0` (`2 < q < 6`, `0 < a`) lies in `pohozaevSet q a`. -/
theorem mem_pohozaevSet_of_sphereDeriv_eq_zero {q a : ℝ} (hq2 : 2 < q) (hq6 : q < 6)
    (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a)
    (hcrit : sphereDeriv (powerEnergy q) u = 0) :
    u ∈ pohozaevSet q a := by
  obtain ⟨lam, hsol⟩ := (sphereDeriv_powerEnergy_eq_zero_iff hq2 hq6 ha hu).mp hcrit
  exact mem_pohozaevSet_of_isNormalizedSolution hq2 hq6 hsol

/-! ### Lemma 4.6: Unique projection onto the Pohozaev manifold -/

/-- The unique scaling time `t(u)` where `t ↦ powerEnergy q (kpScale u t)` achieves its
global maximum and `kpScale u (t(u)) ∈ pohozaevSet q a`. -/
def powerScaleMaxTime (q : ℝ) (u : PlanarKPEnergy) : ℝ :=
  Real.log (((2 / 3 : ℝ) * homoNormSq u) / (((q - 2) / q) * ∫ z : E₂, |u.val z| ^ q)) /
    (q - 10 / 3)

/-- Definitional unfolding lemma for `powerScaleMaxTime`. -/
theorem powerScaleMaxTime_def (q : ℝ) (u : PlanarKPEnergy) :
    powerScaleMaxTime q u =
      Real.log (((2 / 3 : ℝ) * homoNormSq u) / (((q - 2) / q) * ∫ z : E₂, |u.val z| ^ q)) /
        (q - 10 / 3) := by rfl

private lemma powerPohozaev_kpScale_factor {q : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (u : PlanarKPEnergy) (t : ℝ) :
    powerPohozaev q (kpScale u t) =
      Real.exp (4 / 3 * t) *
        ((2 / 3 : ℝ) * homoNormSq u -
          (((q - 2) / q) * ∫ z : E₂, |u.val z| ^ q) * Real.exp ((q - 10 / 3) * t)) := by
  rw [powerPohozaev_kpScale (by linarith) hq6.le u t]
  have hexp : Real.exp ((q - 2) * t) = Real.exp (4 / 3 * t) * Real.exp ((q - 10 / 3) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private lemma powerPohozaev_kpScale_eq_exp_sub {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      powerPohozaev q (kpScale u t) =
        C * (Real.exp ((q - 10 / 3) * powerScaleMaxTime q u) - Real.exp ((q - 10 / 3) * t)) := by
  have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere ha hu
  have hH : 0 < homoNormSq u := homoNormSq_pos_of_ne_zero hu_ne
  have hI : 0 < ∫ z : E₂, |u.val z| ^ q := integral_abs_rpow_val_pos hu_ne (by linarith) hq6.le
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hq10_pos : 0 < q - 10 / 3 := by linarith
  let A : ℝ := (2 / 3 : ℝ) * homoNormSq u
  let B : ℝ := ((q - 2) / q) * ∫ z : E₂, |u.val z| ^ q
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  refine ⟨Real.exp (4 / 3 * t) * B, by positivity, ?_⟩
  have hexp_max : Real.exp ((q - 10 / 3) * powerScaleMaxTime q u) = A / B := by
    rw [powerScaleMaxTime_def, mul_div_cancel₀ _ hq10_pos.ne']
    exact Real.exp_log (div_pos hA hB)
  rw [powerPohozaev_kpScale_factor hq10 hq6 u t, hexp_max]
  calc Real.exp (4 / 3 * t) * (A - B * Real.exp ((q - 10 / 3) * t))
      = Real.exp (4 / 3 * t) * (B * (A / B) - B * Real.exp ((q - 10 / 3) * t)) := by
          rw [mul_div_cancel₀ _ hB.ne']
    _ = Real.exp (4 / 3 * t) * B * (A / B - Real.exp ((q - 10 / 3) * t)) := by ring

private lemma powerPohozaev_kpScale_pos_of_lt {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) {t : ℝ}
    (ht : t < powerScaleMaxTime q u) :
    0 < powerPohozaev q (kpScale u t) := by
  obtain ⟨C, hC, hEq⟩ := powerPohozaev_kpScale_eq_exp_sub hq10 hq6 ha hu t
  rw [hEq]
  exact mul_pos hC (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht (by linarith))))

private lemma powerPohozaev_kpScale_neg_of_gt {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) {t : ℝ}
    (ht : powerScaleMaxTime q u < t) :
    powerPohozaev q (kpScale u t) < 0 := by
  obtain ⟨C, hC, hEq⟩ := powerPohozaev_kpScale_eq_exp_sub hq10 hq6 ha hu t
  rw [hEq]
  exact mul_neg_of_pos_of_neg hC
    (sub_neg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht (by linarith))))

/-- Characterization of when `kpScale u t` belongs to `pohozaevSet q a` (**Lemma 4.6**). -/
theorem kpScale_mem_pohozaevSet_iff {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a)
    {u : PlanarKPEnergy} (hu : u ∈ sphere a) (t : ℝ) :
    kpScale u t ∈ pohozaevSet q a ↔ t = powerScaleMaxTime q u := by
  rw [mem_pohozaevSet_iff, and_iff_right (kpScale_mem_sphere hu t)]
  constructor
  · intro hP
    rcases lt_trichotomy t (powerScaleMaxTime q u) with hlt | rfl | hgt
    · exact absurd hP (powerPohozaev_kpScale_pos_of_lt hq10 hq6 ha hu hlt).ne'
    · rfl
    · exact absurd hP (powerPohozaev_kpScale_neg_of_gt hq10 hq6 ha hu hgt).ne
  · rintro rfl
    obtain ⟨C, _, hEq⟩ :=
      powerPohozaev_kpScale_eq_exp_sub hq10 hq6 ha hu (powerScaleMaxTime q u)
    rw [hEq, sub_self, mul_zero]

/-- `kpScale u (powerScaleMaxTime q u)` belongs to `pohozaevSet q a` (**Lemma 4.6**). -/
theorem kpScale_powerScaleMaxTime_mem_pohozaevSet {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    kpScale u (powerScaleMaxTime q u) ∈ pohozaevSet q a :=
  (kpScale_mem_pohozaevSet_iff hq10 hq6 ha hu _).mpr rfl

/-- Strict global maximality of `powerEnergy q (kpScale u (powerScaleMaxTime q u))`
(**Lemma 4.6**). -/
theorem powerEnergy_kpScale_lt_of_ne {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a)
    {u : PlanarKPEnergy} (hu : u ∈ sphere a) {t : ℝ} (ht : t ≠ powerScaleMaxTime q u) :
    powerEnergy q (kpScale u t) < powerEnergy q (kpScale u (powerScaleMaxTime q u)) := by
  have hq2 : 2 < q := by linarith
  let t₀ := powerScaleMaxTime q u
  let φ : ℝ → ℝ := fun s ↦ powerEnergy q (kpScale u s)
  have hφ_cont : Continuous φ := fun_prop_or_cont
  rcases ht.lt_or_gt with hlt | hgt
  · have hmono : StrictMonoOn φ (Iic t₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic t₀) hφ_cont.continuousOn fun s hs ↦ ?_
      rw [interior_Iic] at hs
      dsimp only [φ]
      rw [deriv_powerEnergy_kpScale hq2 hq6 u s]
      exact powerPohozaev_kpScale_pos_of_lt hq10 hq6 ha hu hs
    exact hmono (mem_Iic.mpr hlt.le) (mem_Iic.mpr le_rfl) hlt
  · have hanti : StrictAntiOn φ (Ici t₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici t₀) hφ_cont.continuousOn fun s hs ↦ ?_
      rw [interior_Ici] at hs
      dsimp only [φ]
      rw [deriv_powerEnergy_kpScale hq2 hq6 u s]
      exact powerPohozaev_kpScale_neg_of_gt hq10 hq6 ha hu hs
    exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
where
  fun_prop_or_cont : Continuous (fun s : ℝ ↦ powerEnergy q (kpScale u s)) :=
    (continuous_powerEnergy (by linarith) hq6).comp (continuous_kpScale_right u)

/-- Non-strict global maximality of `powerEnergy q (kpScale u (powerScaleMaxTime q u))`. -/
theorem powerEnergy_kpScale_le_maxTime {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a)
    {u : PlanarKPEnergy} (hu : u ∈ sphere a) (t : ℝ) :
    powerEnergy q (kpScale u t) ≤ powerEnergy q (kpScale u (powerScaleMaxTime q u)) := by
  rcases eq_or_ne t (powerScaleMaxTime q u) with rfl | ht
  · exact le_rfl
  · exact (powerEnergy_kpScale_lt_of_ne hq10 hq6 ha hu ht).le

/-- **Lemma 4.6**:
For `10 / 3 < q < 6`, `0 < a`, and `u ∈ sphere a`, there is a unique `t₀ : ℝ`
(namely `t₀ = powerScaleMaxTime q u`) such that `kpScale u t₀ ∈ pohozaevSet q a` and
`powerEnergy q (kpScale u ·)` attains its strict global maximum at `t₀`. -/
theorem existsUnique_kpScale_mem_pohozaevSet {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    ∃! t₀ : ℝ,
      kpScale u t₀ ∈ pohozaevSet q a ∧
        (∀ t : ℝ, t ≠ t₀ → powerEnergy q (kpScale u t) < powerEnergy q (kpScale u t₀)) ∧
        kpScale u (powerScaleMaxTime q u) ∈ pohozaevSet q a := by
  refine ⟨powerScaleMaxTime q u,
    ⟨kpScale_powerScaleMaxTime_mem_pohozaevSet hq10 hq6 ha hu,
      fun t ht ↦ powerEnergy_kpScale_lt_of_ne hq10 hq6 ha hu ht,
      kpScale_powerScaleMaxTime_mem_pohozaevSet hq10 hq6 ha hu⟩,
    fun t₀ ht₀ ↦ (kpScale_mem_pohozaevSet_iff hq10 hq6 ha hu t₀).mp ht₀.1⟩

/-! ### Lemma 4.7 (lower bound): Mountain-pass energy bounds Pohozaev & critical sets -/

/-- **Lemma 4.7 (lower bound on `\mathcal{P}(a)`)**:
For `10 / 3 < q < 6` and `0 < a`, every `v ∈ pohozaevSet q a` satisfies
`gammaLevel q a ≤ powerEnergy q v`. -/
theorem gammaLevel_le_of_mem_pohozaevSet {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) {v : PlanarKPEnergy} (hv : v ∈ pohozaevSet q a) :
    gammaLevel q a ≤ powerEnergy q v := by
  have hq2 : 2 < q := by linarith
  have hv_sph : v ∈ sphere a := (mem_pohozaevSet_iff.mp hv).1
  have hK : 0 < supercritK q a := supercritK_pos (by linarith) ha
  obtain ⟨⟨hH_bot, _⟩, ⟨hH_top, hJ_bot⟩⟩ := supercritical_scaling_limits hq10 hq6 ha hv_sph
  have hH_neg_bot : Tendsto (fun t : ℝ ↦ homoNormSq (kpScale v (-t))) atTop (𝓝 0) :=
    hH_bot.comp tendsto_neg_atTop_atBot
  obtain ⟨t₀, ⟨⟨ht₀_pos, ht₀_A⟩, ht₀_C1⟩, ht₀_C2⟩ :=
    (((eventually_gt_atTop (0 : ℝ)).and
      (hH_neg_bot.eventually (gt_mem_nhds hK))).and
      (hH_top.eventually (eventually_ge_atTop (2 * supercritK q a)))).and
      (hJ_bot.eventually (eventually_le_atBot (0 : ℝ))) |>.exists
  let v₁ : PlanarKPEnergy := kpScale v (-t₀)
  let v₂ : PlanarKPEnergy := kpScale v t₀
  have hv₁A : v₁ ∈ supercritSetA a (supercritK q a) :=
    mem_supercritSetA_iff.mpr ⟨kpScale_mem_sphere hv_sph (-t₀), ht₀_A.le⟩
  have hv₂C : v₂ ∈ supercritSetC q a (supercritK q a) :=
    mem_supercritSetC_iff.mpr ⟨kpScale_mem_sphere hv_sph t₀, ht₀_C1, ht₀_C2⟩
  have hγ_eq := gammaLevel_eq_of_mem_AC hq10 hq6 ha hv₁A hv₂C
  let γ : C(Icc (0 : ℝ) 1, PlanarKPEnergy) :=
    ⟨fun s ↦ kpScale v ((2 * (s : ℝ) - 1) * t₀),
      (continuous_kpScale_right v).comp
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul
          continuous_const)⟩
  have hγ_mem : γ ∈ Variational.spherePaths valCLM a v₁ v₂ := by
    rw [Variational.mem_spherePaths_iff]
    refine ⟨fun s ↦ ?_, ?_, ?_⟩
    · rw [valCLM_apply]
      exact norm_val_of_mem_sphere ha.le (kpScale_mem_sphere hv_sph _)
    · change kpScale v ((2 * (0 : ℝ) - 1) * t₀) = v₁
      dsimp only [v₁]
      congr 1
      ring
    · change kpScale v ((2 * (1 : ℝ) - 1) * t₀) = v₂
      dsimp only [v₂]
      congr 1
      ring
  have hbdd : BddBelow {s | ∃ η ∈ Variational.spherePaths valCLM a v₁ v₂,
      s = ⨆ t, powerEnergy q (η t)} := by
    refine ⟨powerEnergy q v₁, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    have hη0 : η ⟨0, by simp⟩ = v₁ := (Variational.mem_spherePaths_iff.mp hη).2.1
    have hbdd_η : BddAbove (range fun t ↦ powerEnergy q (η t)) :=
      (isCompact_range ((continuous_powerEnergy hq2 hq6).comp η.continuous)).bddAbove
    calc powerEnergy q v₁ = powerEnergy q (η ⟨0, by simp⟩) := by rw [hη0]
      _ ≤ ⨆ t, powerEnergy q (η t) := le_ciSup hbdd_η ⟨0, by simp⟩
  have hle_sup : gammaLevel q a ≤ ⨆ s, powerEnergy q (γ s) := by
    rw [hγ_eq, Variational.sphereMountainPassLevel_def]
    exact csInf_le hbdd ⟨γ, hγ_mem, rfl⟩
  have h0_max : 0 = powerScaleMaxTime q v := by
    refine ((kpScale_mem_pohozaevSet_iff hq10 hq6 ha hv_sph 0).mp ?_)
    rwa [kpScale_zero]
  have hsup_le : ⨆ s, powerEnergy q (γ s) ≤ powerEnergy q v := by
    refine ciSup_le fun s ↦ ?_
    change powerEnergy q (kpScale v ((2 * (s : ℝ) - 1) * t₀)) ≤ powerEnergy q v
    have hmax := powerEnergy_kpScale_le_maxTime hq10 hq6 ha hv_sph ((2 * (s : ℝ) - 1) * t₀)
    rwa [← h0_max, kpScale_zero] at hmax
  exact hle_sup.trans hsup_le

/-- **Lemma 4.7 (lower bound on critical points)**:
For `10 / 3 < q < 6` and `0 < a`, every `w ∈ sphere a` with `sphereDeriv (powerEnergy q) w = 0`
satisfies `gammaLevel q a ≤ powerEnergy q w`. -/
theorem gammaLevel_le_of_sphereDeriv_eq_zero {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) {w : PlanarKPEnergy} (hw : w ∈ sphere a)
    (hcrit : sphereDeriv (powerEnergy q) w = 0) :
    gammaLevel q a ≤ powerEnergy q w :=
  gammaLevel_le_of_mem_pohozaevSet hq10 hq6 ha
    (mem_pohozaevSet_of_sphereDeriv_eq_zero (by linarith) hq6 ha hw hcrit)

/-! ### Lemma 4.8 (`\label{profile}`, repaired): Profile decomposition on `S(a)` -/

/-- **Lemma 4.8** (`\label{profile}`, repaired):
Every bounded constrained Palais--Smale sequence `(u n)` for `powerEnergy q` on `sphere a` at
level `c` whose multipliers satisfy `sphereMultiplier (powerEnergy q) (u n) ≤ -η` eventually
(`η > 0`) admits a subsequence decomposing into finitely many (`0 < N`) nonzero weak solutions
`w j` with a common negative multiplier `lam₀ < 0`, diverging translation centers, strong remainder
vanishing in `PlanarKPEnergy`, `L²`-mass splitting, and energy splitting. -/
theorem profile_decomposition_supercritical {q a c : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) {u : ℕ → PlanarKPEnergy} (hu_bdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    (hPS : IsSpherePSSeq (powerEnergy q) a c u)
    (hlam_neg : ∃ η > 0, ∀ᶠ n in atTop, sphereMultiplier (powerEnergy q) (u n) ≤ -η) :
    ∃ (N : ℕ) (w : Fin N → PlanarKPEnergy) (z : Fin N → ℕ → E₂) (φ : ℕ → ℕ) (lam₀ : ℝ),
      StrictMono φ ∧ 0 < N ∧ lam₀ < 0 ∧
      Tendsto (fun n ↦ sphereMultiplier (powerEnergy q) (u (φ n))) atTop (𝓝 lam₀) ∧
      (∀ j : Fin N, w j ≠ 0) ∧
      (∀ j : Fin N, IsWeakSolution (powerNonlin q) (w j) lam₀) ∧
      (∀ i j : Fin N, i ≠ j → Tendsto (fun n ↦ ‖z i n - z j n‖) atTop atTop) ∧
      Tendsto (fun n ↦ ‖u (φ n) - ∑ j : Fin N, translate (z j n) (w j)‖) atTop (𝓝 0) ∧
      (∑ j : Fin N, ‖(w j).val‖ ^ 2 = a ^ 2) ∧
      (∑ j : Fin N, powerEnergy q (w j) = c) := by
  have hq2 : 2 < q := by linarith
  rcases (isSpherePSSeq_iff _ _ _ _).mp hPS with ⟨hu_sph, hJ_lim, hD_lim⟩
  obtain ⟨η, hη_pos, hlam_ev⟩ := hlam_neg
  have hu_sph' : ∀ n, ‖(u n).val‖ = a := fun n ↦ norm_val_of_mem_sphere ha.le (hu_sph n)
  have hJ_lim' : Tendsto (fun n ↦ kpCombinedFunctional 1 0 q q (u n)) atTop (𝓝 c) := by
    simpa only [← powerEnergy_eq_kpCombinedFunctional hq2 hq6] using hJ_lim
  let lam_seq : ℕ → ℝ := fun n ↦ sphereMultiplier (powerEnergy q) (u n)
  have hPS_fun : (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional 1 0 q q) (u n) -
      lam_seq n • ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂))
        (u n).val : _ →L[ℝ] ℝ).comp valCLM)‖) =
      fun n ↦ ‖sphereDeriv (powerEnergy q) (u n)‖ := funext fun n ↦ by
    rw [← powerEnergy_eq_kpCombinedFunctional hq2 hq6, ← kpValDual_def (u n)]
    exact norm_fderiv_sub_sphereMultiplier_eq ha (hu_sph n) (powerEnergy q)
  have hPS' : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional 1 0 q q) (u n) -
      lam_seq n • ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂))
        (u n).val : _ →L[ℝ] ℝ).comp valCLM)‖) atTop (𝓝 0) := by
    rw [hPS_fun]
    exact hD_lim
  obtain ⟨N, w, z, φ, lam₀, hφ, hN, hlam₀_le, hlam₀_lim, hw_ne, hw_pde, hsep, hrem, _, ha_sp,
    hc_sp⟩ :=
    PaperLib.PlanarKP.exists_profile_decomposition_of_ps 1 0 hq2 le_rfl hq6 ha hη_pos
      hu_sph' hu_bdd hJ_lim' hlam_ev hPS'
  have hlam₀_lt : lam₀ < 0 := lt_of_le_of_lt hlam₀_le (neg_lt_zero.mpr hη_pos)
  have hw_sol : ∀ j : Fin N, IsWeakSolution (powerNonlin q) (w j) lam₀ := fun j ↦ by
    rw [isWeakSolution_iff_inner, powerNonlin_eq_kpCombinedNonlin]
    exact hw_pde j
  have hc_sp' : ∑ j : Fin N, powerEnergy q (w j) = c := by
    simpa only [← powerEnergy_eq_kpCombinedFunctional hq2 hq6] using hc_sp
  exact ⟨N, w, z, φ, lam₀, hφ, hN, hlam₀_lt, hlam₀_lim, hw_ne, hw_sol, hsep, hrem, ha_sp, hc_sp'⟩

/-! ### Lemma 4.9: Strict scaling and subadditivity of `\gamma(a)` -/

private lemma smul_mem_sphere {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ) {u : PlanarKPEnergy}
    (hu : u ∈ sphere a) : θ • u ∈ sphere (θ * a) := by
  rw [mem_sphere_iff_norm_val (mul_nonneg hθ ha), val_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hθ, norm_val_of_mem_sphere ha hu]

private lemma integral_abs_rpow_smul {q θ : ℝ} (hθ : 0 ≤ θ) (u : PlanarKPEnergy) :
    (∫ z : E₂, |(θ • u).val z| ^ q) = θ ^ q * ∫ z : E₂, |u.val z| ^ q := by
  have hae : (fun z : E₂ ↦ |(θ • u).val z| ^ q) =ᵐ[volume] fun z ↦ θ ^ q * |u.val z| ^ q := by
    filter_upwards [Lp.coeFn_smul θ u.val] with z hz
    rw [val_smul, hz, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hθ,
      Real.mul_rpow hθ (abs_nonneg _)]
  rw [integral_congr_ae hae, integral_const_mul]

private lemma powerEnergy_smul {q θ : ℝ} (hθ : 0 ≤ θ) (u : PlanarKPEnergy) :
    powerEnergy q (θ • u) =
      θ ^ 2 * powerEnergy q u - ((θ ^ q - θ ^ 2) / q) * ∫ z : E₂, |u.val z| ^ q := by
  rw [powerEnergy_def, powerEnergy_def, homoNormSq_smul, integral_abs_rpow_smul hθ]
  ring

private lemma powerScaleMaxTime_smul {q θ : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (hθ : 0 < θ)
    {u : PlanarKPEnergy} (hu : u ≠ 0) :
    powerScaleMaxTime q (θ • u) =
      Real.log (θ ^ (2 - q) * (((2 / 3 : ℝ) * homoNormSq u) /
        (((q - 2) / q) * ∫ z : E₂, |u.val z| ^ q))) / (q - 10 / 3) := by
  have hH : 0 < homoNormSq u := homoNormSq_pos_of_ne_zero hu
  have hI : 0 < ∫ z : E₂, |u.val z| ^ q := integral_abs_rpow_val_pos hu (by linarith) hq6.le
  have hq0 : q ≠ 0 := by linarith
  have hq2 : q - 2 ≠ 0 := by linarith
  rw [powerScaleMaxTime_def, homoNormSq_smul, integral_abs_rpow_smul hθ.le]
  congr 2
  have hpow : θ ^ (2 : ℝ) / θ ^ q = θ ^ (2 - q) := by rw [← Real.rpow_sub hθ]
  rw [← hpow, Real.rpow_two]
  field_simp [hθ.ne', hq0, hq2, hI.ne']

/-- **Lemma 4.9 (scaling step)**:
For `10 / 3 < q < 6`, `0 < a`, and `1 < θ`, `gammaLevel q (θ * a) < θ ^ 2 * gammaLevel q a`. -/
theorem gammaLevel_strict_mul {q a θ : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a)
    (hθ : 1 < θ) :
    gammaLevel q (θ * a) < θ ^ 2 * gammaLevel q a := by
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hq2 : 2 < q := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hq2_pos : 0 < q - 2 := by linarith
  have hq10_pos : 0 < 3 * q - 10 := by linarith
  have hq10_sub : 0 < q - 10 / 3 := by linarith
  obtain ⟨u, hPS, hP⟩ := exists_jeanjean_ps_seq hq10 hq6 ha
  obtain ⟨_, hH_lim, _, _, _, _, _, _⟩ := ps_seq_bounded_and_weak_limit hq10 hq6 ha hPS hP
  rcases (isSpherePSSeq_iff _ _ _ _).mp hPS with ⟨hu_sph, hJ_lim, _⟩
  let L_H : ℝ := (6 * (q - 2) / (3 * q - 10)) * gammaLevel q a
  let L_q : ℝ := (4 * q / (3 * q - 10)) * gammaLevel q a
  have hγ_pos : 0 < gammaLevel q a := gammaLevel_pos hq10 hq6 ha
  have hL_H_pos : 0 < L_H := by dsimp only [L_H]; positivity
  have hL_q_pos : 0 < L_q := by dsimp only [L_q]; positivity
  have hI_lim : Tendsto (fun n ↦ ∫ z : E₂, |(u n).val z| ^ q) atTop (𝓝 L_q) :=
    tendsto_integral_abs_rpow_of_ps hq10 hJ_lim hH_lim
  let ratio : ℕ → ℝ := fun n ↦
    ((2 / 3 : ℝ) * homoNormSq (u n)) / (((q - 2) / q) * ∫ z : E₂, |(u n).val z| ^ q)
  have hratio_lim : Tendsto ratio atTop (𝓝 1) := by
    have hnum : Tendsto (fun n ↦ (2 / 3 : ℝ) * homoNormSq (u n)) atTop (𝓝 ((2 / 3 : ℝ) * L_H)) :=
      hH_lim.const_mul (2 / 3 : ℝ)
    have hden : Tendsto (fun n ↦ ((q - 2) / q) * ∫ z : E₂, |(u n).val z| ^ q) atTop
        (𝓝 (((q - 2) / q) * L_q)) :=
      hI_lim.const_mul ((q - 2) / q)
    have hden_pos : 0 < ((q - 2) / q) * L_q := by positivity
    have hdiv := hnum.div hden hden_pos.ne'
    have heq : ((2 / 3 : ℝ) * L_H) / (((q - 2) / q) * L_q) = 1 := by
      dsimp only [L_H, L_q]
      rw [div_eq_one_iff_eq hden_pos.ne']
      refine mul_left_cancel₀ hq10_pos.ne' (mul_left_cancel₀ hq0 ?_)
      calc q * ((3 * q - 10) * ((2 / 3 : ℝ) * ((6 * (q - 2) / (3 * q - 10)) * gammaLevel q a)))
          = q * ((2 / 3 : ℝ) * ((3 * q - 10) * (6 * (q - 2) / (3 * q - 10))) *
              gammaLevel q a) := by ring
        _ = q * ((2 / 3 : ℝ) * (6 * (q - 2)) * gammaLevel q a) := by
            rw [mul_div_cancel₀ _ hq10_pos.ne']
        _ = (q - 2) * ((3 * q - 10) * (4 * q / (3 * q - 10))) * gammaLevel q a := by
            rw [mul_div_cancel₀ _ hq10_pos.ne']; ring
        _ = q * ((3 * q - 10) * (((q - 2) / q) * ((4 * q / (3 * q - 10)) *
              gammaLevel q a))) := by
            field_simp [hq0]
    rw [heq] at hdiv
    exact hdiv
  let t : ℕ → ℝ := fun n ↦ powerScaleMaxTime q (u n)
  let t' : ℕ → ℝ := fun n ↦ powerScaleMaxTime q (θ • u n)
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have hfun : t = fun n ↦ Real.log (ratio n) / (q - 10 / 3) :=
      funext fun n ↦ powerScaleMaxTime_def q (u n)
    have hlog : Tendsto (fun n ↦ Real.log (ratio n)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_lim
    rw [hfun]
    simpa [Real.log_one] using hlog.div_const (q - 10 / 3)
  let t'₀ : ℝ := Real.log (θ ^ (2 - q)) / (q - 10 / 3)
  have ht'_lim : Tendsto t' atTop (𝓝 t'₀) := by
    have hfun : t' = fun n ↦ Real.log (θ ^ (2 - q) * ratio n) / (q - 10 / 3) :=
      funext fun n ↦
        powerScaleMaxTime_smul hq10 hq6 hθ_pos (ne_zero_of_mem_sphere ha (hu_sph n))
    have hmul : Tendsto (fun n ↦ θ ^ (2 - q) * ratio n) atTop (𝓝 (θ ^ (2 - q))) := by
      simpa using hratio_lim.const_mul (θ ^ (2 - q))
    have harg_ne : θ ^ (2 - q) ≠ 0 := (Real.rpow_pos_of_pos hθ_pos _).ne'
    have hlog : Tendsto (fun n ↦ Real.log (θ ^ (2 - q) * ratio n)) atTop
        (𝓝 (Real.log (θ ^ (2 - q)))) :=
      (Real.continuousAt_log harg_ne).tendsto.comp hmul
    rw [hfun]
    exact hlog.div_const (q - 10 / 3)
  have hJ_t_lim : Tendsto (fun n ↦ powerEnergy q (kpScale (u n) (t n))) atTop
      (𝓝 (gammaLevel q a)) := by
    have hfun : (fun n ↦ powerEnergy q (kpScale (u n) (t n))) = fun n ↦
        (1 / 2 : ℝ) * Real.exp (4 / 3 * t n) * homoNormSq (u n) -
          (1 / q) * Real.exp ((q - 2) * t n) * ∫ z : E₂, |(u n).val z| ^ q :=
      funext fun n ↦ powerEnergy_kpScale hq2.le hq6.le (u n) (t n)
    have ht1 : Tendsto (fun n ↦ 4 / 3 * t n) atTop (𝓝 0) := by
      simpa using ht_lim.const_mul (4 / 3 : ℝ)
    have he1 : Tendsto (fun n ↦ Real.exp (4 / 3 * t n)) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp ht1
      change Tendsto (fun n ↦ Real.exp (4 / 3 * t n)) atTop (𝓝 (Real.exp 0)) at h
      rwa [Real.exp_zero] at h
    have ht2 : Tendsto (fun n ↦ (q - 2) * t n) atTop (𝓝 0) := by
      simpa using ht_lim.const_mul (q - 2)
    have he2 : Tendsto (fun n ↦ Real.exp ((q - 2) * t n)) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp ht2
      change Tendsto (fun n ↦ Real.exp ((q - 2) * t n)) atTop (𝓝 (Real.exp 0)) at h
      rwa [Real.exp_zero] at h
    have hlim := (((he1.const_mul (1 / 2 : ℝ)).mul hH_lim).sub
      ((he2.const_mul (1 / q)).mul hI_lim))
    have heq : (1 / 2 : ℝ) * 1 * L_H - (1 / q) * 1 * L_q = gammaLevel q a := by
      refine mul_left_cancel₀ hq10_pos.ne' ?_
      dsimp only [L_H, L_q]
      calc (3 * q - 10) * ((1 / 2 : ℝ) * 1 * ((6 * (q - 2) / (3 * q - 10)) * gammaLevel q a) -
              (1 / q) * 1 * ((4 * q / (3 * q - 10)) * gammaLevel q a))
          = (1 / 2 : ℝ) * ((3 * q - 10) * (6 * (q - 2) / (3 * q - 10))) * gammaLevel q a -
              (1 / q) * ((3 * q - 10) * (4 * q / (3 * q - 10))) * gammaLevel q a := by ring
        _ = (1 / 2 : ℝ) * (6 * (q - 2)) * gammaLevel q a -
              (1 / q) * (4 * q) * gammaLevel q a := by
            rw [mul_div_cancel₀ _ hq10_pos.ne', mul_div_cancel₀ _ hq10_pos.ne']
        _ = (3 * q - 10) * gammaLevel q a := by
            have hq_inv : (1 / q) * (4 * q) = 4 := by
              rw [one_div, mul_comm 4 q, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
            rw [hq_inv]; ring
    rw [← hfun, heq] at hlim
    exact hlim
  let c_q : ℝ := Real.exp ((q - 2) * t'₀) * L_q
  have hc_q_pos : 0 < c_q := mul_pos (Real.exp_pos _) hL_q_pos
  have hI_t'_lim : Tendsto (fun n ↦ ∫ z : E₂, |(kpScale (u n) (t' n)).val z| ^ q) atTop
      (𝓝 c_q) := by
    have hfun : (fun n ↦ ∫ z : E₂, |(kpScale (u n) (t' n)).val z| ^ q) =
        fun n ↦ Real.exp ((q - 2) * t' n) * ∫ z : E₂, |(u n).val z| ^ q :=
      funext fun n ↦ integral_abs_rpow_kpScale hq2.le hq6.le (u n) (t' n)
    have he : Tendsto (fun n ↦ Real.exp ((q - 2) * t' n)) atTop
        (𝓝 (Real.exp ((q - 2) * t'₀))) :=
      (Real.continuous_exp.tendsto _).comp (ht'_lim.const_mul (q - 2))
    rw [hfun]
    exact he.mul hI_lim
  have hpoint : ∀ n, gammaLevel q (θ * a) ≤
      θ ^ 2 * powerEnergy q (kpScale (u n) (t n)) -
        ((θ ^ q - θ ^ 2) / q) * ∫ z : E₂, |(kpScale (u n) (t' n)).val z| ^ q := fun n ↦ by
    have hθu_sph : θ • u n ∈ sphere (θ * a) := smul_mem_sphere ha.le hθ_pos.le (hu_sph n)
    have hpoh : kpScale (θ • u n) (t' n) ∈ pohozaevSet q (θ * a) :=
      kpScale_powerScaleMaxTime_mem_pohozaevSet hq10 hq6 (mul_pos hθ_pos ha) hθu_sph
    have hle1 : gammaLevel q (θ * a) ≤ powerEnergy q (kpScale (θ • u n) (t' n)) :=
      gammaLevel_le_of_mem_pohozaevSet hq10 hq6 (mul_pos hθ_pos ha) hpoh
    have hle2 : powerEnergy q (kpScale (u n) (t' n)) ≤ powerEnergy q (kpScale (u n) (t n)) :=
      powerEnergy_kpScale_le_maxTime hq10 hq6 ha (hu_sph n) (t' n)
    have hexp : powerEnergy q (kpScale (θ • u n) (t' n)) =
        θ ^ 2 * powerEnergy q (kpScale (u n) (t' n)) -
          ((θ ^ q - θ ^ 2) / q) * ∫ z : E₂, |(kpScale (u n) (t' n)).val z| ^ q := by
      rw [kpScale_smul, powerEnergy_smul hθ_pos.le]
    have hle3 : θ ^ 2 * powerEnergy q (kpScale (u n) (t' n)) ≤
        θ ^ 2 * powerEnergy q (kpScale (u n) (t n)) :=
      mul_le_mul_of_nonneg_left hle2 (sq_nonneg θ)
    linarith
  have hrhs_lim : Tendsto (fun n ↦ θ ^ 2 * powerEnergy q (kpScale (u n) (t n)) -
      ((θ ^ q - θ ^ 2) / q) * ∫ z : E₂, |(kpScale (u n) (t' n)).val z| ^ q) atTop
      (𝓝 (θ ^ 2 * gammaLevel q a - ((θ ^ q - θ ^ 2) / q) * c_q)) :=
    (hJ_t_lim.const_mul (θ ^ 2)).sub (hI_t'_lim.const_mul ((θ ^ q - θ ^ 2) / q))
  have hlim_le : gammaLevel q (θ * a) ≤
      θ ^ 2 * gammaLevel q a - ((θ ^ q - θ ^ 2) / q) * c_q :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (.of_forall hpoint)
  have hpow_lt : θ ^ 2 < θ ^ q := by
    rw [← Real.rpow_two θ]
    exact Real.rpow_lt_rpow_of_exponent_lt hθ hq2
  have hrem_pos : 0 < ((θ ^ q - θ ^ 2) / q) * c_q := by
    have hq_pos : 0 < q := by linarith
    positivity
  linarith

/-- **Lemma 4.9 (binary subadditivity)**:
For `10 / 3 < q < 6` and `a, a₁, a₂ > 0` with `a ^ 2 = a₁ ^ 2 + a₂ ^ 2`,
`gammaLevel q a < gammaLevel q a₁ + gammaLevel q a₂`. -/
theorem gammaLevel_strict_subadd_two {q a a₁ a₂ : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hsq : a ^ 2 = a₁ ^ 2 + a₂ ^ 2) :
    gammaLevel q a < gammaLevel q a₁ + gammaLevel q a₂ := by
  have ha₁_lt : a₁ < a := by nlinarith
  have ha₂_lt : a₂ < a := by nlinarith
  have h1 : gammaLevel q a < (a / a₁) ^ 2 * gammaLevel q a₁ := by
    simpa only [div_mul_cancel₀ a ha₁.ne'] using
      gammaLevel_strict_mul hq10 hq6 ha₁ ((one_lt_div ha₁).mpr ha₁_lt)
  have h2 : gammaLevel q a < (a / a₂) ^ 2 * gammaLevel q a₂ := by
    simpa only [div_mul_cancel₀ a ha₂.ne'] using
      gammaLevel_strict_mul hq10 hq6 ha₂ ((one_lt_div ha₂).mpr ha₂_lt)
  have hm1 : (a₁ ^ 2 / a ^ 2) * gammaLevel q a < gammaLevel q a₁ := by
    have hmul := mul_lt_mul_of_pos_left h1 (by positivity : 0 < a₁ ^ 2 / a ^ 2)
    have hid : (a₁ ^ 2 / a ^ 2) * ((a / a₁) ^ 2 * gammaLevel q a₁) = gammaLevel q a₁ := by
      field_simp [ha.ne', ha₁.ne']
    rwa [hid] at hmul
  have hm2 : (a₂ ^ 2 / a ^ 2) * gammaLevel q a < gammaLevel q a₂ := by
    have hmul := mul_lt_mul_of_pos_left h2 (by positivity : 0 < a₂ ^ 2 / a ^ 2)
    have hid : (a₂ ^ 2 / a ^ 2) * ((a / a₂) ^ 2 * gammaLevel q a₂) = gammaLevel q a₂ := by
      field_simp [ha.ne', ha₂.ne']
    rwa [hid] at hmul
  have hadd : (a₁ ^ 2 / a ^ 2) * gammaLevel q a + (a₂ ^ 2 / a ^ 2) * gammaLevel q a =
      ((a₁ ^ 2 + a₂ ^ 2) / a ^ 2) * gammaLevel q a := by ring
  have hsum : ((a₁ ^ 2 + a₂ ^ 2) / a ^ 2) * gammaLevel q a = gammaLevel q a := by
    rw [← hsq, div_self (sq_pos_of_pos ha).ne', one_mul]
  linarith

/-- **Lemma 4.9 (general subadditivity)**:
For `k ≥ 2`, `10 / 3 < q < 6`, and `a, as 0, ..., as (k - 1) > 0` with
`a ^ 2 = ∑ i, (as i) ^ 2`, `gammaLevel q a < ∑ i, gammaLevel q (as i)`. -/
theorem gammaLevel_strict_subadd :
    ∀ {k : ℕ}, 2 ≤ k → ∀ {q a : ℝ} {as : Fin k → ℝ},
      10 / 3 < q → q < 6 → 0 < a → (∀ i, 0 < as i) → a ^ 2 = ∑ i, (as i) ^ 2 →
        gammaLevel q a < ∑ i, gammaLevel q (as i) := by
  intro k hk q a as hq10 hq6 ha has hsq
  have hterm : ∀ i : Fin k, ((as i) ^ 2 / a ^ 2) * gammaLevel q a < gammaLevel q (as i) := by
    intro i
    have hasi : 0 < as i := has i
    let j : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hij : j ≠ i := by
      intro h
      have hval := congrArg Fin.val h
      dsimp only [j] at hval
      rcases lt_or_eq_of_le (show i.1 + 1 ≤ k from i.2) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hval
        omega
      · rw [heq, Nat.mod_self] at hval
        omega
    have hle_sum : (as i) ^ 2 + (as j) ^ 2 ≤ ∑ m : Fin k, (as m) ^ 2 := by
      have := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun m ↦ (as m) ^ 2)
        (Finset.mem_univ i)
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
      have hsingle := Finset.single_le_sum (fun m _ ↦ sq_nonneg (as m)) hj_mem
      linarith
    have hai_lt : as i < a := by nlinarith [sq_pos_of_pos (has j)]
    have h1 : gammaLevel q a < (a / as i) ^ 2 * gammaLevel q (as i) := by
      simpa only [div_mul_cancel₀ a hasi.ne'] using
        gammaLevel_strict_mul hq10 hq6 hasi ((one_lt_div hasi).mpr hai_lt)
    have hmul := mul_lt_mul_of_pos_left h1 (by positivity : 0 < (as i) ^ 2 / a ^ 2)
    have hid : ((as i) ^ 2 / a ^ 2) * ((a / as i) ^ 2 * gammaLevel q (as i)) =
        gammaLevel q (as i) := by
      field_simp [ha.ne', hasi.ne']
    rwa [hid] at hmul
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne (fun i _ ↦ hterm i)
  have hsum_eq : (∑ i : Fin k, ((as i) ^ 2 / a ^ 2) * gammaLevel q a) = gammaLevel q a := by
    rw [← Finset.sum_mul, ← Finset.sum_div, ← hsq, div_self (sq_pos_of_pos ha).ne', one_mul]
  rwa [hsum_eq] at hsum_lt

/-! ### Theorem 1.3, Lemma 4.7 equalities, and non-vacuity witness -/

/-- **Theorem 1.3**:
For `10 / 3 < q < 6` and any `a > 0`, the pure-power KP-II equation admits a normalized
ground state solution `(u, lam) ∈ S(a) × ℝ` with `lam < 0` and
`powerEnergy q u = gammaLevel q a`. -/
theorem exists_normalized_ground_state_supercritical {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) :
    ∃ (u : PlanarKPEnergy) (lam : ℝ),
      lam < 0 ∧
      IsNormalizedSolution (powerNonlin q) a u lam ∧
      IsNormalizedGroundState (powerNonlin q) (powerEnergy q) a u ∧
      powerEnergy q u = gammaLevel q a := by
  have hq2 : 2 < q := by linarith
  obtain ⟨u_seq, hPS, hP⟩ := exists_jeanjean_ps_seq hq10 hq6 ha
  obtain ⟨hu_bdd, _, ⟨hlam_neg, hMul_lim⟩, _, _, _, _, _⟩ :=
    ps_seq_bounded_and_weak_limit hq10 hq6 ha hPS hP
  let lam_lim : ℝ := -2 * (6 - q) / (3 * q - 10) * (gammaLevel q a / a ^ 2)
  let η : ℝ := -lam_lim / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hlam_ev : ∀ᶠ n in atTop, sphereMultiplier (powerEnergy q) (u_seq n) ≤ -η :=
    (hMul_lim.eventually (gt_mem_nhds (by dsimp only [η]; linarith : lam_lim < -η))).mono
      fun _ h ↦ h.le
  obtain ⟨N, w, _, _, lam₀, _, hN_pos, hlam₀_neg, _, hw_ne, hw_sol, _, _, ha_sum, hJ_sum⟩ :=
    profile_decomposition_supercritical hq10 hq6 ha hu_bdd hPS ⟨η, hη_pos, hlam_ev⟩
  let as : Fin N → ℝ := fun j ↦ ‖(w j).val‖
  have has_pos : ∀ j, 0 < as j := fun j ↦
    norm_pos_iff.mpr fun h0 ↦ hw_ne j (ext_val (by simpa using h0))
  have hw_le : ∀ j, gammaLevel q (as j) ≤ powerEnergy q (w j) := fun j ↦ by
    have hj_sph : w j ∈ sphere (as j) := (mem_sphere_iff_norm_val (has_pos j).le).mpr rfl
    have hj_norm : IsNormalizedSolution (powerNonlin q) (as j) (w j) lam₀ :=
      (isNormalizedSolution_iff _ _ _ _).mpr ⟨hj_sph, hw_sol j⟩
    exact gammaLevel_le_of_mem_pohozaevSet hq10 hq6 (has_pos j)
      (mem_pohozaevSet_of_isNormalizedSolution hq2 hq6 hj_norm)
  have hN_eq : N = 1 := by
    by_contra hN_ne
    have hN_ge2 : 2 ≤ N := by omega
    have hsub := gammaLevel_strict_subadd hN_ge2 hq10 hq6 ha has_pos ha_sum.symm
    have hsum_le : (∑ j : Fin N, gammaLevel q (as j)) ≤ ∑ j : Fin N, powerEnergy q (w j) :=
      Finset.sum_le_sum fun j _ ↦ hw_le j
    linarith
  let j₀ : Fin N := ⟨0, hN_pos⟩
  have huniv : (Finset.univ : Finset (Fin N)) = {j₀} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  have hj₀_norm_sq : ‖(w j₀).val‖ ^ 2 = a ^ 2 := by
    simpa [huniv] using ha_sum
  have hj₀_sph : w j₀ ∈ sphere a := by
    rw [mem_sphere_iff_norm_val ha.le]
    nlinarith [has_pos j₀]
  have hj₀_energy : powerEnergy q (w j₀) = gammaLevel q a := by
    simpa [huniv] using hJ_sum
  have hj₀_norm : IsNormalizedSolution (powerNonlin q) a (w j₀) lam₀ :=
    (isNormalizedSolution_iff _ _ _ _).mpr ⟨hj₀_sph, hw_sol j₀⟩
  have hj₀_crit : sphereDeriv (powerEnergy q) (w j₀) = 0 :=
    (sphereDeriv_powerEnergy_eq_zero_iff hq2 hq6 ha hj₀_sph).mpr ⟨lam₀, hj₀_norm⟩
  have hj₀_gs : IsNormalizedGroundState (powerNonlin q) (powerEnergy q) a (w j₀) := by
    rw [isNormalizedGroundState_iff]
    refine ⟨⟨lam₀, hj₀_norm⟩, hj₀_crit, fun v hv hv_crit ↦ ?_⟩
    rw [hj₀_energy]
    exact gammaLevel_le_of_sphereDeriv_eq_zero hq10 hq6 ha hv hv_crit
  exact ⟨w j₀, lam₀, hlam₀_neg, hj₀_norm, hj₀_gs, hj₀_energy⟩

/-- **Lemma 4.7 (equality on `\mathcal{P}(a)`)**:
For `10 / 3 < q < 6` and `0 < a`, `pohozaevSet q a` is nonempty, `powerEnergy q '' pohozaevSet q a`
is bounded below, and `gammaLevel q a = sInf (powerEnergy q '' pohozaevSet q a)`. -/
theorem gammaLevel_eq_sInf_pohozaevSet {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a) :
    (pohozaevSet q a).Nonempty ∧
      BddBelow (powerEnergy q '' pohozaevSet q a) ∧
      gammaLevel q a = sInf (powerEnergy q '' pohozaevSet q a) := by
  obtain ⟨u, lam, _, hnorm, _, henergy⟩ :=
    exists_normalized_ground_state_supercritical hq10 hq6 ha
  have hu_poh : u ∈ pohozaevSet q a :=
    mem_pohozaevSet_of_isNormalizedSolution (by linarith) hq6 hnorm
  have hleast : IsLeast (powerEnergy q '' pohozaevSet q a) (gammaLevel q a) := by
    refine ⟨⟨u, hu_poh, henergy⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact gammaLevel_le_of_mem_pohozaevSet hq10 hq6 ha hv
  exact ⟨⟨u, hu_poh⟩, hleast.bddBelow, hleast.csInf_eq.symm⟩

/-- **Lemma 4.7 (critical-value infimum)**:
For `10 / 3 < q < 6` and `0 < a`, letting
`S = powerEnergy q '' {w ∈ sphere a | sphereDeriv (powerEnergy q) w = 0}`,
`S` is nonempty, bounded below, and `gammaLevel q a = sInf S`. -/
theorem gammaLevel_eq_sInf_critical {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a) :
    let S := powerEnergy q '' {w ∈ sphere a | sphereDeriv (powerEnergy q) w = 0}
    S.Nonempty ∧ BddBelow S ∧ gammaLevel q a = sInf S := by
  obtain ⟨u, _, _, _, hgs, henergy⟩ :=
    exists_normalized_ground_state_supercritical hq10 hq6 ha
  rcases hgs.sInf_eq with ⟨hS_ne, hS_bdd, hS_eq⟩
  exact ⟨hS_ne, hS_bdd, by rw [← henergy, hS_eq]⟩

/-- Concrete non-vacuity witness for **Theorem 1.3** at `q = 4 ∈ (10 / 3, 6)` and `a = 1 > 0`. -/
theorem supercritical_nonvacuity_witness :
    ∃ (u : PlanarKPEnergy) (lam : ℝ),
      u ≠ 0 ∧ lam < 0 ∧ 0 < powerEnergy 4 u ∧
      IsNormalizedSolution (powerNonlin 4) 1 u lam ∧
      IsNormalizedGroundState (powerNonlin 4) (powerEnergy 4) 1 u ∧
      powerEnergy 4 u = gammaLevel 4 1 := by
  obtain ⟨u, lam, hlam, hnorm, hgs, henergy⟩ :=
    exists_normalized_ground_state_supercritical (q := 4) (a := 1) (by norm_num) (by norm_num)
      one_pos
  have hu_ne : u ≠ 0 :=
    ne_zero_of_mem_sphere one_pos ((isNormalizedSolution_iff _ _ _ _).mp hnorm).1
  have hE_pos : 0 < powerEnergy 4 u := by
    rw [henergy]
    exact gammaLevel_pos (by norm_num) (by norm_num) one_pos
  exact ⟨u, lam, hu_ne, hlam, hE_pos, hnorm, hgs, henergy⟩

end Papers.arxiv_2506_04967
