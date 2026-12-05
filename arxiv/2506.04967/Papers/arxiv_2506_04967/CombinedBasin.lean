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

public import Papers.arxiv_2506_04967.CombinedDefs

import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.Pohozaev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Basin Geometry, Pohozaev Localization, and Subadditivity (`arXiv:2506.04967v1`, Section 5)

Formalizes **Lemmas 5.3--5.6** (lines 1121--1293) of Alves, Ding, and Ji (`arXiv:2506.04967v1`)
under standard Lean axioms for `f(t) = μ * |t| ^ (q - 2) * t + |t| ^ (p - 2) * t` with `0 < μ`
and `2 < q < 10 / 3 < p < 6`:

* **Lemma 5.3**: `localBasin_nonempty`, `localBasinBoundary_nonempty`,
  `bddBelow_combinedEnergy_localBasin`, `bddBelow_combinedEnergy_localBasinBoundary`, and
  `localMinLevel_lt_zero_and_pos_sInf_boundary`.
* **Lemma 5.4**: `hasDerivAt_combinedEnergy_kpScale`,
  `mem_combinedPohozaevSet_of_isNormalizedSolution`,
  `mem_combinedPohozaevSet_of_sphereDeriv_eq_zero`,
  `sphereDeriv_eq_zero_of_mem_localBasin_eq_localMinLevel`,
  `combinedEnergy_pos_of_mem_pohozaev_notMem_localBasin`,
  `localMinLevel_le_of_mem_combinedPohozaevSet`,
  `isNormalizedGroundState_of_mem_localBasin_eq_localMinLevel`, and
  `mem_localBasin_of_isNormalizedGroundState`.
* **Lemma 5.5**: `localMinLevel_mul_le` and `localMinLevel_subadd`.
* **Lemma 5.6**: `continuousOn_localMinLevel`.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_04967

open Filter MeasureTheory Metric Set PlanarKP TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Lemma 5.3: Local basin geometry and boundary positivity -/

private lemma kpScale_mem_localBasinBoundary {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    kpScale u ((3 / 2 : ℝ) * Real.log (combinedRhoZero μ q p / homoNorm u)) ∈
      localBasinBoundary μ q p a := by
  have hu_pos := homoNorm_pos_of_ne_zero (ne_zero_of_mem_sphere ha hu)
  rw [mem_localBasinBoundary_iff]
  refine ⟨kpScale_mem_sphere hu _, ?_⟩
  rw [homoNorm_kpScale,
    show (2 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.log (combinedRhoZero μ q p / homoNorm u)) =
      Real.log (combinedRhoZero μ q p / homoNorm u) by ring,
    Real.exp_log (div_pos (combinedRhoZero_pos hμ hq2 hq hp10) hu_pos),
    div_mul_cancel₀ _ hu_pos.ne']

private lemma eventually_kpScale_energy_lt_zero_atBot {μ q p : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6) {u : PlanarKPEnergy} (hu : u ≠ 0) :
    ∀ᶠ t in atBot, combinedEnergy μ q p (kpScale u t) < 0 := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hqp : q ≤ p := by linarith
  have hIq : 0 < (μ / q) * ∫ z : E₂, |u.val z| ^ q :=
    mul_pos (div_pos hμ hq0) (integral_abs_rpow_val_pos hu hq2.le (hqp.trans hp6.le))
  have hexp_lim : Tendsto (fun t : ℝ ↦
      (1 / 2 : ℝ) * homoNormSq u * Real.exp ((10 / 3 - q) * t)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith : 0 < 10 / 3 - q)))
        |>.const_mul ((1 / 2 : ℝ) * homoNormSq u)
  filter_upwards [(tendsto_order.1 hexp_lim).2 _ hIq] with t ht
  have hfac : combinedEnergy μ q p (kpScale u t) = Real.exp ((q - 2) * t) *
      ((1 / 2 : ℝ) * homoNormSq u * Real.exp ((10 / 3 - q) * t) -
        (μ / q) * (∫ z : E₂, |u.val z| ^ q) -
        (1 / p) * (∫ z : E₂, |u.val z| ^ p) * Real.exp ((p - q) * t)) := by
    rw [combinedEnergy_kpScale μ hq2.le hqp hp6.le u t,
      show Real.exp (4 / 3 * t) = Real.exp ((q - 2) * t) * Real.exp ((10 / 3 - q) * t) by
        rw [← Real.exp_add]; congr 1; ring,
      show Real.exp ((p - 2) * t) = Real.exp ((q - 2) * t) * Real.exp ((p - q) * t) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  rw [hfac]; refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
  have hIp : 0 ≤ (1 / p) * (∫ z : E₂, |u.val z| ^ p) * Real.exp ((p - q) * t) :=
    mul_nonneg (mul_nonneg (one_div_pos.mpr hp0).le
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) (Real.exp_pos _).le
  linarith

/-- Nonemptiness of `localBasin μ q p a` for `0 < a` in the mixed regime. -/
theorem localBasin_nonempty {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (ha : 0 < a) : (localBasin μ q p a).Nonempty := by
  obtain ⟨u, hu⟩ := sphere_nonempty ha
  have hlim : Tendsto (fun t : ℝ ↦ homoNorm (kpScale u t)) atBot (𝓝 0) := by
    simpa [Function.comp_def, homoNorm_kpScale, zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity : (0 : ℝ) < 2 / 3)))
        |>.mul_const (homoNorm u)
  obtain ⟨t, ht⟩ := ((tendsto_order.1 hlim).2 _ (combinedRhoZero_pos hμ hq2 hq hp10)).exists
  exact ⟨kpScale u t, mem_localBasin_iff.mpr ⟨kpScale_mem_sphere hu t, ht⟩⟩

/-- Nonemptiness of `localBasinBoundary μ q p a` for `0 < a` in the mixed regime. -/
theorem localBasinBoundary_nonempty {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (ha : 0 < a) : (localBasinBoundary μ q p a).Nonempty := by
  obtain ⟨u, hu⟩ := sphere_nonempty ha
  exact ⟨_, kpScale_mem_localBasinBoundary hμ hq2 hq hp10 ha hu⟩

/-- Lower boundedness of `combinedEnergy μ q p` on `localBasin μ q p a` (`2 < q ≤ p < 6`,
`0 ≤ a`). -/
theorem bddBelow_combinedEnergy_localBasin (μ : ℝ) {q p a : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (ha : 0 ≤ a) :
    BddBelow (combinedEnergy μ q p '' localBasin μ q p a) := by
  have hp0 : 0 < p := by linarith
  let ρm := max (combinedRhoZero μ q p) 0
  refine ⟨-|μ / q| * gnConst q * a ^ ((1 - gnBeta q) * q) * ρm ^ (q * gnBeta q) -
    (1 / p) * gnConst p * a ^ ((1 - gnBeta p) * p) * ρm ^ (p * gnBeta p), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨hv_sph, hv_ball⟩ := mem_localBasin_iff.mp hv
  have hv_le : homoNorm v ≤ ρm := hv_ball.le.trans (le_max_left _ _)
  have hq_gn := (gagliardo_nirenberg_of_mem_sphere ⟨hq.le, (hqp.trans_lt hp).le⟩ ha hv_sph).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (homoNorm_nonneg v) hv_le (mul_gnBeta_pos_of_two_lt hq).le)
      (mul_nonneg (gnConst_pos q).le (Real.rpow_nonneg ha _)))
  have hp_gn := (gagliardo_nirenberg_of_mem_sphere ⟨(hq.trans_le hqp).le, hp.le⟩ ha hv_sph).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (homoNorm_nonneg v) hv_le
        (mul_gnBeta_pos_of_two_lt (hq.trans_le hqp)).le)
      (mul_nonneg (gnConst_pos p).le (Real.rpow_nonneg ha _)))
  have h1 : (μ / q) * (∫ z : E₂, |v.val z| ^ q) ≤
      |μ / q| * (gnConst q * a ^ ((1 - gnBeta q) * q) * ρm ^ (q * gnBeta q)) :=
    (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_of_nonneg_left hq_gn (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hp_gn (one_div_pos.mpr hp0).le
  rw [combinedEnergy_def]; nlinarith [homoNormSq_nonneg v]

/-- Lower boundedness of `combinedEnergy μ q p` on `localBasinBoundary μ q p a`. -/
theorem bddBelow_combinedEnergy_localBasinBoundary {μ q p a : ℝ} (hμ : 0 ≤ μ) (hq2 : 2 < q)
    (hqp : q ≤ p) (hp6 : p < 6) (ha : 0 < a) :
    BddBelow (combinedEnergy μ q p '' localBasinBoundary μ q p a) := by
  refine ⟨combinedEnvelope μ q p a (combinedRhoZero μ q p) * (combinedRhoZero μ q p) ^ 2, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨hu_sph, hu_bd⟩ := mem_localBasinBoundary_iff.mp hu
  simpa [hu_bd] using combinedEnergy_ge_envelope hμ hq2 hqp hp6 ha hu_sph

/-- **Lemma 5.3** (`\label{Lem5-m(a)}`, `\eqref{eq-m<0}`, lines 1121--1146): for every
`a ∈ (0, combinedMassThreshold μ q p)`, `m(a) < 0 < inf_{u ∈ ∂V(a)} J_μ(u)` under standard Lean
axioms. -/
theorem localMinLevel_lt_zero_and_pos_sInf_boundary {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) :
    (localBasin μ q p a).Nonempty ∧ (localBasinBoundary μ q p a).Nonempty ∧
      BddBelow (combinedEnergy μ q p '' localBasin μ q p a) ∧
      BddBelow (combinedEnergy μ q p '' localBasinBoundary μ q p a) ∧
      localMinLevel μ q p a < 0 ∧
      0 < sInf (combinedEnergy μ q p '' localBasinBoundary μ q p a) := by
  have hqp : q ≤ p := by linarith
  have hne := localBasin_nonempty hμ hq2 hq hp10 ha.1
  have hne_bd := localBasinBoundary_nonempty hμ hq2 hq hp10 ha.1
  have hbdd := bddBelow_combinedEnergy_localBasin μ hq2 hqp hp6 ha.1.le
  have hbdd_bd := bddBelow_combinedEnergy_localBasinBoundary hμ.le hq2 hqp hp6 ha.1
  refine ⟨hne, hne_bd, hbdd, hbdd_bd, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := sphere_nonempty ha.1
    have hlim : Tendsto (fun t : ℝ ↦ homoNorm (kpScale u t)) atBot (𝓝 0) := by
      simpa [Function.comp_def, homoNorm_kpScale, zero_mul] using
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity : (0 : ℝ) < 2 / 3)))
          |>.mul_const (homoNorm u)
    obtain ⟨t₀, ht_ball, ht_neg⟩ := (((tendsto_order.1 hlim).2 _
      (combinedRhoZero_pos hμ hq2 hq hp10)).and
      (eventually_kpScale_energy_lt_zero_atBot hμ hq2 hq hp10 hp6
        (ne_zero_of_mem_sphere ha.1 hu))).exists
    rw [localMinLevel_def]
    exact lt_of_le_of_lt
      (csInf_le hbdd
        ⟨kpScale u t₀, mem_localBasin_iff.mpr ⟨kpScale_mem_sphere hu t₀, ht_ball⟩, rfl⟩)
      ht_neg
  · refine lt_of_lt_of_le (mul_pos (combinedEnvelope_pos_rhoZero hμ hq2 hq hp10 hp6 ha)
      (sq_pos_of_pos (combinedRhoZero_pos hμ hq2 hq hp10))) (le_csInf (hne_bd.image _) ?_)
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu_sph, hu_bd⟩ := mem_localBasinBoundary_iff.mp hu
    simpa [hu_bd] using combinedEnergy_ge_envelope hμ.le hq2 hqp hp6 ha.1 hu_sph

/-! ### Lemma 5.4: Pohozaev fiber geometry and ground-state localization -/

/-- Derivative formula `ψ_v'(t) = P_μ(v_t)` along the scaling fiber (`\eqref{Eq-psi_v}`). -/
theorem hasDerivAt_combinedEnergy_kpScale (μ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (u : PlanarKPEnergy) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ combinedEnergy μ q p (kpScale u s))
      (combinedPohozaev μ q p (kpScale u t)) t := by
  rw [combinedEnergy_eq_kpCombinedFunctional μ hq hqp hp, combinedPohozaev_def]
  exact (hasDerivAt_kpCombinedFunctional_kpScale μ 1 hq hqp hp u t).congr_deriv (by ring)

/-- Every normalized solution of `combinedNonlin μ q p` on `sphere a` (`2 < q ≤ p < 6`) belongs to
`combinedPohozaevSet μ q p a` (lines 1151--1158). -/
theorem mem_combinedPohozaevSet_of_isNormalizedSolution {μ q p a : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) {u : PlanarKPEnergy} {lam : ℝ}
    (hsol : IsNormalizedSolution (combinedNonlin μ q p) a u lam) :
    u ∈ combinedPohozaevSet μ q p a := by
  rcases (isNormalizedSolution_iff _ _ _ _).mp hsol with ⟨hu_sph, hsol_weak⟩
  rw [mem_combinedPohozaevSet_iff]
  refine ⟨hu_sph, ?_⟩
  have hq0 : q ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hF0 : kpCombinedPotential μ 1 q p 0 = 0 := by
    simp [kpCombinedPotential_def, Real.zero_rpow hq0, Real.zero_rpow hp0]
  have hweak := (isWeakSolution_iff_dx_antiderivDy (kpCombinedNonlin μ 1 q p) u lam).mp
    (combinedNonlin_eq_kpCombinedNonlin μ q p ▸ hsol_weak)
  have hpoh := pohozaev_identity_of_weak
    (continuous_kpCombinedNonlin (by linarith) (by linarith)) hq hqp hp
    (by positivity : 0 ≤ max |μ| |1|) (kpCombinedNonlin_abs_le μ 1 q p)
    (hasDerivAt_kpCombinedPotential (by linarith) (by linarith)) hF0 hweak
  have hself (r : ℝ) (hr : 2 < r) (t : ℝ) : |t| ^ (r - 2) * t * t = |t| ^ r := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [Real.zero_rpow (by linarith : r ≠ 0)]
    · rw [mul_assoc, ← sq, ← sq_abs, ← Real.rpow_natCast |t| 2, ← Real.rpow_add (abs_pos.mpr ht)]
      congr 1; push_cast; ring
  have hint_q := ((exists_integral_abs_rpow_le_of_two_le_le_six hq.le
    (hqp.trans hp.le)).choose_spec.2 u).1
  have hint_p := ((exists_integral_abs_rpow_le_of_two_le_le_six (hq.trans_le hqp).le
    hp.le).choose_spec.2 u).1
  have hpoint : (fun z : E₂ ↦ kpCombinedNonlin μ 1 q p (u.val z) * u.val z -
        2 * kpCombinedPotential μ 1 q p (u.val z)) =
      fun z : E₂ ↦ (μ * (q - 2) / q) * |u.val z| ^ q + ((p - 2) / p) * |u.val z| ^ p := by
    ext z; rw [kpCombinedNonlin_def, kpCombinedPotential_def]
    have hqz := hself q hq (u.val z); have hpz := hself p (hq.trans_le hqp) (u.val z)
    calc (μ * |u.val z| ^ (q - 2) * u.val z + 1 * |u.val z| ^ (p - 2) * u.val z) * u.val z -
            2 * (μ / q * |u.val z| ^ q + 1 / p * |u.val z| ^ p)
        = μ * (|u.val z| ^ (q - 2) * u.val z * u.val z) +
            (|u.val z| ^ (p - 2) * u.val z * u.val z) -
            2 * (μ / q * |u.val z| ^ q + 1 / p * |u.val z| ^ p) := by ring
      _ = (μ * (q - 2) / q) * |u.val z| ^ q + ((p - 2) / p) * |u.val z| ^ p := by
        rw [hqz, hpz]; field_simp [hq0, hp0]; ring
  rw [hpoint, integral_add (hint_q.const_mul _) (hint_p.const_mul _),
    integral_const_mul, integral_const_mul] at hpoh
  rw [combinedPohozaev_def]; linarith

/-- Every constrained critical point `u ∈ sphere a` (`0 < a`) of `combinedEnergy μ q p` belongs to
`combinedPohozaevSet μ q p a`. -/
theorem mem_combinedPohozaevSet_of_sphereDeriv_eq_zero {μ q p a : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a)
    (hcrit : sphereDeriv (combinedEnergy μ q p) u = 0) :
    u ∈ combinedPohozaevSet μ q p a := by
  obtain ⟨lam, hsol⟩ := (sphereDeriv_combinedEnergy_eq_zero_iff μ hq hqp hp ha hu).mp hcrit
  exact mem_combinedPohozaevSet_of_isNormalizedSolution hq hqp hp hsol

/-- Every local minimizer `u_a ∈ localBasin μ q p a` attaining `localMinLevel μ q p a` (`0 < a`)
satisfies `sphereDeriv (combinedEnergy μ q p) u_a = 0`. -/
theorem sphereDeriv_eq_zero_of_mem_localBasin_eq_localMinLevel {μ q p a : ℝ} (hq : 2 < q)
    (hqp : q ≤ p) (hp : p < 6) (ha : 0 < a) {u_a : PlanarKPEnergy}
    (hu_mem : u_a ∈ localBasin μ q p a)
    (hu_min : combinedEnergy μ q p u_a = localMinLevel μ q p a) :
    sphereDeriv (combinedEnergy μ q p) u_a = 0 := by
  ext h; rw [sphereDeriv_apply, zero_apply]
  have horth : ⟪u_a.val, h.1.val⟫_ℝ = 0 := mem_sphereTangent_iff.mp h.2
  have hua_norm : ‖u_a.val‖ = a :=
    norm_val_of_mem_sphere ha.le (mem_localBasin_iff.mp hu_mem).1
  let c : ℝ → ℝ := fun s ↦ a / Real.sqrt (a ^ 2 + s ^ 2 * ‖h.1.val‖ ^ 2)
  let γ : ℝ → PlanarKPEnergy := fun s ↦ c s • u_a + (c s * s) • h.1
  have hden_pos (s : ℝ) : 0 < a ^ 2 + s ^ 2 * ‖h.1.val‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (by positivity)
  have hnorm_add (s : ℝ) : ‖(u_a + s • h.1).val‖ ^ 2 = a ^ 2 + s ^ 2 * ‖h.1.val‖ ^ 2 := by
    rw [val_add, val_smul, norm_add_sq_real, hua_norm, inner_smul_right, horth, mul_zero,
      mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hγ_sph (s : ℝ) : γ s ∈ sphere a := by
    rw [show γ s = c s • (u_a + s • h.1) by dsimp [γ]; rw [smul_add, smul_smul],
      mem_sphere_iff_norm_val_sq, val_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hnorm_add s, div_pow, Real.sq_sqrt (hden_pos s).le, div_mul_cancel₀ _ (hden_pos s).ne']
  have hc0 : c 0 = 1 := by
    dsimp only [c]; rw [zero_pow two_ne_zero, zero_mul, add_zero, Real.sqrt_sq ha.le,
      div_self ha.ne']
  have hγ0 : γ 0 = u_a := by simp [γ, hc0]
  have hc_deriv : HasDerivAt c 0 0 := by
    have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖h.1.val‖ ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖h.1.val‖ ^ 2)
    have hd_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (a ^ 2 + s ^ 2 * ‖h.1.val‖ ^ 2)) 0 0 := by
      simpa using (hd_sq.const_add (a ^ 2)).sqrt (hden_pos 0).ne'
    simpa [c, div_eq_mul_inv] using
      (hd_sqrt.inv (Real.sqrt_pos.mpr (hden_pos 0)).ne').const_mul a
  have hγ_deriv : HasDerivAt γ h.1 0 := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ c s • u_a) 0 0 := by simpa using hc_deriv.smul_const u_a
    have hd2 : HasDerivAt (fun s : ℝ ↦ (c s * s) • h.1) h.1 0 := by
      simpa [hc0] using (hc_deriv.mul (hasDerivAt_id (0 : ℝ))).smul_const h.1
    exact (hd1.add hd2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) |>.congr_deriv (zero_add _)
  have hJ_diff : HasFDerivAt (combinedEnergy μ q p) (fderiv ℝ (combinedEnergy μ q p) u_a)
      (γ 0) := by
    rw [hγ0, combinedEnergy_eq_kpCombinedFunctional μ hq hqp hp]
    exact hasFDerivAt_kpCombinedFunctional μ 1 hq hqp hp u_a
  have hloc_min : IsLocalMin (fun s : ℝ ↦ combinedEnergy μ q p (γ s)) 0 := by
    have hcont := continuous_homoNorm.continuousAt.comp hγ_deriv.continuousAt
    filter_upwards [(tendsto_order.1 hcont.tendsto).2 _
      (by simpa [hγ0] using (mem_localBasin_iff.mp hu_mem).2)] with s hs
    rw [hγ0, hu_min, localMinLevel_def]
    exact csInf_le (bddBelow_combinedEnergy_localBasin μ hq hqp hp ha.le)
      ⟨γ s, mem_localBasin_iff.mpr ⟨hγ_sph s, hs⟩, rfl⟩
  exact hloc_min.hasDerivAt_eq_zero (hJ_diff.comp_hasDerivAt 0 hγ_deriv)

/-- Every `w ∈ combinedPohozaevSet μ q p a` (`a ∈ (0, a₀)`) outside `localBasin μ q p a` satisfies
`0 < combinedEnergy μ q p w`. -/
theorem combinedEnergy_pos_of_mem_pohozaev_notMem_localBasin {μ q p a : ℝ} (hμ : 0 < μ)
    (hq2 : 2 < q) (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) {w : PlanarKPEnergy}
    (hw : w ∈ combinedPohozaevSet μ q p a) (hnot : w ∉ localBasin μ q p a) :
    0 < combinedEnergy μ q p w := by
  have hqp : q ≤ p := by linarith
  have hw_sph : w ∈ sphere a := (mem_combinedPohozaevSet_iff.mp hw).1
  have hw_ne := ne_zero_of_mem_sphere ha.1 hw_sph
  have hρ0_pos := combinedRhoZero_pos hμ hq2 hq hp10
  have hbd_pos : 0 < combinedEnvelope μ q p a (combinedRhoZero μ q p) *
      (combinedRhoZero μ q p) ^ 2 :=
    mul_pos (combinedEnvelope_pos_rhoZero hμ hq2 hq hp10 hp6 ha) (sq_pos_of_pos hρ0_pos)
  rcases eq_or_lt_of_le (not_lt.mp fun hlt ↦ hnot (mem_localBasin_iff.mpr ⟨hw_sph, hlt⟩)) with
    h_eq | h_gt
  · exact lt_of_lt_of_le hbd_pos
      (by simpa [← h_eq] using combinedEnergy_ge_envelope hμ.le hq2 hqp hp6 ha.1 hw_sph)
  · by_contra! hle0
    let t_bd : ℝ := (3 / 2 : ℝ) * Real.log (combinedRhoZero μ q p / homoNorm w)
    have ht_bd_neg : t_bd < 0 := mul_neg_of_pos_of_neg (by positivity)
      (Real.log_neg (div_pos hρ0_pos (hρ0_pos.trans h_gt))
        ((div_lt_one (hρ0_pos.trans h_gt)).mpr h_gt))
    have hbd_mem := kpScale_mem_localBasinBoundary hμ hq2 hq hp10 ha.1 hw_sph
    obtain ⟨hbd_sph, hbd_homo⟩ := mem_localBasinBoundary_iff.mp hbd_mem
    have hψ_bd_pos : 0 < combinedEnergy μ q p (kpScale w t_bd) := lt_of_lt_of_le hbd_pos
      (by simpa [hbd_homo] using combinedEnergy_ge_envelope hμ.le hq2 hqp hp6 ha.1 hbd_sph)
    let ψ : ℝ → ℝ := fun t ↦ combinedEnergy μ q p (kpScale w t)
    have hψ_deriv (t : ℝ) := hasDerivAt_combinedEnergy_kpScale μ hq2 hqp hp6 w t
    have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt
    obtain ⟨t_neg, ht_neg_lt, hψ_neg⟩ := ((eventually_lt_atBot t_bd).and
      (eventually_kpScale_energy_lt_zero_atBot hμ hq2 hq hp10 hp6 hw_ne)).exists
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope ψ _ ht_neg_lt hψ_cont.continuousOn
      fun t _ ↦ hψ_deriv t
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope ψ _ ht_bd_neg hψ_cont.continuousOn
      fun t _ ↦ hψ_deriv t
    have hψ0 : ψ 0 ≤ 0 := by simpa [ψ] using hle0
    have hpoh_ξ₁ : 0 < combinedPohozaev μ q p (kpScale w ξ₁) := by
      rw [hξ₁_eq]; exact div_pos (by dsimp [ψ]; linarith) (by linarith)
    have hpoh_ξ₂ : combinedPohozaev μ q p (kpScale w ξ₂) < 0 := by
      rw [hξ₂_eq]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    let α : ℝ := 10 / 3 - q; let β : ℝ := p - q
    let A₀ : ℝ := (2 / 3 : ℝ) * homoNormSq w
    let B₀ : ℝ := (μ * (q - 2) / q) * ∫ z : E₂, |w.val z| ^ q
    let C₀ : ℝ := ((p - 2) / p) * ∫ z : E₂, |w.val z| ^ p
    let g : ℝ → ℝ := fun t ↦ A₀ * Real.exp (α * t) - B₀ - C₀ * Real.exp (β * t)
    have hg_rel (t : ℝ) : combinedPohozaev μ q p (kpScale w t) = Real.exp ((q - 2) * t) * g t := by
      rw [combinedPohozaev_def, homoNormSq_kpScale,
        integral_abs_rpow_kpScale hq2.le (hqp.trans hp6.le) w t,
        integral_abs_rpow_kpScale (hq2.trans_le hqp).le hp6.le w t]
      dsimp only [g, A₀, B₀, C₀, α, β]
      rw [show Real.exp (4 / 3 * t) = Real.exp ((q - 2) * t) * Real.exp ((10 / 3 - q) * t) by
          rw [← Real.exp_add]; congr 1; ring,
        show Real.exp ((p - 2) * t) = Real.exp ((q - 2) * t) * Real.exp ((p - q) * t) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    have hg_ξ₁ : 0 < g ξ₁ := pos_of_mul_pos_right (hg_rel ξ₁ ▸ hpoh_ξ₁) (Real.exp_pos _).le
    have hg_ξ₂ : g ξ₂ < 0 := neg_of_mul_neg_right (hg_rel ξ₂ ▸ hpoh_ξ₂) (Real.exp_pos _).le
    have hg_0 : g 0 = 0 := by
      have h0 := (mem_combinedPohozaevSet_iff.mp hw).2
      rw [← kpScale_zero w, hg_rel 0, mul_zero, Real.exp_zero, one_mul] at h0
      exact h0
    have hα : 0 < α := by dsimp [α]; linarith
    have hβ : 0 < β := by dsimp [β]; linarith
    have hβα : 0 < β - α := by dsimp [α, β]; linarith
    have hA₀ : 0 < A₀ := mul_pos (by positivity) (homoNormSq_pos_of_ne_zero hw_ne)
    have hC₀ : 0 < C₀ := mul_pos (div_pos (by linarith) (by linarith))
      (integral_abs_rpow_val_pos hw_ne (by linarith) hp6.le)
    let t_star : ℝ := Real.log ((α * A₀) / (β * C₀)) / (β - α)
    have hg_deriv (t : ℝ) :
        HasDerivAt g (Real.exp (α * t) * (α * A₀ - β * C₀ * Real.exp ((β - α) * t))) t := by
      have hd (c : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
        ((Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
      refine (((hd α).const_mul A₀).sub_const B₀ |>.sub ((hd β).const_mul C₀)).congr_deriv ?_
      rw [show Real.exp (β * t) = Real.exp (α * t) * Real.exp ((β - α) * t) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt
    have hstar_id : β * C₀ * Real.exp (Real.log ((α * A₀) / (β * C₀))) = α * A₀ := by
      rw [Real.exp_log (div_pos (mul_pos hα hA₀) (mul_pos hβ hC₀)),
        mul_div_cancel₀ _ (mul_pos hβ hC₀).ne']
    have hg_mono : StrictMonoOn g (Iic t_star) :=
      strictMonoOn_of_deriv_pos (convex_Iic t_star) hg_cont.continuousOn fun t ht ↦ by
        rw [interior_Iic] at ht; rw [(hg_deriv t).deriv]
        refine mul_pos (Real.exp_pos _) (sub_pos.mpr ?_)
        have hlt : (β - α) * t < Real.log ((α * A₀) / (β * C₀)) := by
          linarith [(lt_div_iff₀ hβα).mp ht]
        exact (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt) (mul_pos hβ hC₀)).trans_eq hstar_id
    have hg_anti : StrictAntiOn g (Ici t_star) :=
      strictAntiOn_of_deriv_neg (convex_Ici t_star) hg_cont.continuousOn fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hg_deriv t).deriv]
        refine mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr ?_)
        have hgt : Real.log ((α * A₀) / (β * C₀)) < (β - α) * t := by
          linarith [(div_lt_iff₀ hβα).mp ht]
        exact hstar_id.symm.trans_lt
          (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hgt) (mul_pos hβ hC₀))
    have hξ₁₂ : ξ₁ < ξ₂ := hξ₁_mem.2.trans hξ₂_mem.1
    rcases le_total ξ₂ t_star with hle | hge
    · exact absurd (hg_mono (hξ₁₂.le.trans hle) hle hξ₁₂) (by linarith)
    · exact absurd (hg_anti hge (hge.trans hξ₂_mem.2.le) hξ₂_mem.2) (by linarith)

/-- Every `w ∈ combinedPohozaevSet μ q p a` (`a ∈ (0, a₀)`) satisfies
`localMinLevel μ q p a ≤ combinedEnergy μ q p w`. -/
theorem localMinLevel_le_of_mem_combinedPohozaevSet {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) {w : PlanarKPEnergy}
    (hw : w ∈ combinedPohozaevSet μ q p a) :
    localMinLevel μ q p a ≤ combinedEnergy μ q p w := by
  by_cases hmem : w ∈ localBasin μ q p a
  · rw [localMinLevel_def]
    exact csInf_le (bddBelow_combinedEnergy_localBasin μ hq2 (by linarith) hp6 ha.1.le)
      ⟨w, hmem, rfl⟩
  · exact (localMinLevel_lt_zero_and_pos_sInf_boundary hμ hq2 hq hp10 hp6 ha).2.2.2.2.1.le.trans
      (combinedEnergy_pos_of_mem_pohozaev_notMem_localBasin hμ hq2 hq hp10 hp6 ha hw hmem).le

/-- Any minimizer `u_a ∈ localBasin μ q p a` attaining `localMinLevel μ q p a` (`a ∈ (0, a₀)`) is a
normalized ground state solution on `sphere a`. -/
theorem isNormalizedGroundState_of_mem_localBasin_eq_localMinLevel {μ q p a : ℝ} (hμ : 0 < μ)
    (hq2 : 2 < q) (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) {u_a : PlanarKPEnergy}
    (hu_mem : u_a ∈ localBasin μ q p a)
    (hu_min : combinedEnergy μ q p u_a = localMinLevel μ q p a) :
    IsNormalizedGroundState (combinedNonlin μ q p) (combinedEnergy μ q p) a u_a := by
  have hqp : q ≤ p := by linarith
  have hcrit := sphereDeriv_eq_zero_of_mem_localBasin_eq_localMinLevel hq2 hqp hp6 ha.1 hu_mem
    hu_min
  rw [isNormalizedGroundState_iff]
  refine ⟨(sphereDeriv_combinedEnergy_eq_zero_iff μ hq2 hqp hp6 ha.1
    (mem_localBasin_iff.mp hu_mem).1).mp hcrit, hcrit,
    fun w hw_sph hw_crit ↦ hu_min ▸ localMinLevel_le_of_mem_combinedPohozaevSet hμ hq2 hq hp10 hp6
      ha (mem_combinedPohozaevSet_of_sphereDeriv_eq_zero hq2 hqp hp6 ha.1 hw_sph hw_crit)⟩

/-- **Lemma 5.4** (`\label{Lem4-ground}`, lines 1147--1178): for any
`a ∈ (0, combinedMassThreshold μ q p)`, if `m(a)` is attained in `localBasin μ q p a`, then every
normalized ground state solution `w` on `sphere a` lies in `localBasin μ q p a` and attains `m(a)`
under standard Lean axioms. -/
theorem mem_localBasin_of_isNormalizedGroundState {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p))
    (hatt : ∃ u_a ∈ localBasin μ q p a, combinedEnergy μ q p u_a = localMinLevel μ q p a)
    {w : PlanarKPEnergy}
    (hw : IsNormalizedGroundState (combinedNonlin μ q p) (combinedEnergy μ q p) a w) :
    w ∈ localBasin μ q p a ∧ combinedEnergy μ q p w = localMinLevel μ q p a := by
  obtain ⟨u_a, hu_mem, hu_min⟩ := hatt
  have hqp : q ≤ p := by linarith
  have hu_crit := sphereDeriv_eq_zero_of_mem_localBasin_eq_localMinLevel hq2 hqp hp6 ha.1 hu_mem
    hu_min
  rcases (isNormalizedGroundState_iff _ _ _ _).mp hw with ⟨⟨lam, hw_sol⟩, _, hw_min⟩
  have hw_le : combinedEnergy μ q p w ≤ localMinLevel μ q p a :=
    (hw_min u_a (mem_localBasin_iff.mp hu_mem).1 hu_crit).trans_eq hu_min
  have hm_neg := (localMinLevel_lt_zero_and_pos_sInf_boundary hμ hq2 hq hp10 hp6 ha).2.2.2.2.1
  have hw_poh := mem_combinedPohozaevSet_of_isNormalizedSolution hq2 hqp hp6 hw_sol
  have hw_in : w ∈ localBasin μ q p a := by
    by_contra hnot
    have hpos := combinedEnergy_pos_of_mem_pohozaev_notMem_localBasin hμ hq2 hq hp10 hp6 ha
      hw_poh hnot
    linarith
  exact ⟨hw_in, le_antisymm hw_le
    (localMinLevel_le_of_mem_combinedPohozaevSet hμ hq2 hq hp10 hp6 ha hw_poh)⟩

/-! ### Lemma 5.5: Strict subadditivity of `localMinLevel` -/

private lemma integral_abs_rpow_smul {c : ℝ} (hc : 0 ≤ c) (r : ℝ) (u : PlanarKPEnergy) :
    (∫ z : E₂, |(c • u).val z| ^ r) = c ^ r * ∫ z : E₂, |u.val z| ^ r := by
  have hae : (fun z : E₂ ↦ |(c • u).val z| ^ r) =ᵐ[volume] fun z ↦ c ^ r * |u.val z| ^ r :=
    (Lp.coeFn_smul c u.val).mono fun z hz ↦ by
      dsimp only; rw [val_smul, hz, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
        Real.mul_rpow hc (abs_nonneg _)]
  rw [integral_congr_ae hae, integral_const_mul]

private lemma rescaled_mem_localBasin_and_energy_lt {μ q p a b θ : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) (hb : b ∈ Ioo 0 a) (hθ : θ ∈ Ioc 1 (a / b))
    {u : PlanarKPEnergy} (hu : u ∈ localBasin μ q p b) (hu_neg : combinedEnergy μ q p u < 0) :
    let v := θ • kpScale u (-Real.log θ)
    v ∈ localBasin μ q p (θ * b) ∧ combinedEnergy μ q p v < θ ^ 2 * combinedEnergy μ q p u := by
  intro v
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
  have hqp : q ≤ p := by linarith
  have hρ0_pos := combinedRhoZero_pos hμ hq2 hq hp10
  obtain ⟨hu_sph, hu_ball⟩ := mem_localBasin_iff.mp hu
  have hv_sph : v ∈ sphere (θ * b) := by
    rw [mem_sphere_iff_norm_val (mul_pos hθ0 hb.1).le, val_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hθ0, norm_kpScale_val, norm_val_of_mem_sphere hb.1.le hu_sph]
  have hu_norm_lt : homoNorm u < (b / a) * combinedRhoZero μ q p := by
    by_contra! hge
    have hnn := combinedEnvelope_nonneg_of_le hμ hq2 hq hp10 hp6 ha.1 hρ0_pos
      (combinedEnvelope_pos_rhoZero hμ hq2 hq hp10 hp6 ha).le hb.1 hb.2.le
      ⟨hge, hu_ball.le⟩
    nlinarith [combinedEnergy_ge_envelope hμ.le hq2 hqp hp6 hb.1 hu_sph, sq_nonneg (homoNorm u),
      hu_neg]
  have hv_homo : homoNorm v = θ ^ (1 / 3 : ℝ) * homoNorm u := by
    dsimp only [v]; rw [homoNorm_smul, abs_of_pos hθ0, homoNorm_kpScale, ← mul_assoc]; congr 1
    rw [Real.rpow_def_of_pos hθ0]; conv_lhs => lhs; rw [← Real.exp_log hθ0]
    rw [← Real.exp_add]; congr 1; ring
  have hv_ball : homoNorm v < combinedRhoZero μ q p := by
    have hθ_pow : θ ^ (1 / 3 : ℝ) < θ := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hθ.1 (by norm_num : (1 / 3 : ℝ) < 1)
    calc homoNorm v = θ ^ (1 / 3 : ℝ) * homoNorm u := hv_homo
      _ < θ * ((b / a) * combinedRhoZero μ q p) :=
          mul_lt_mul'' hθ_pow hu_norm_lt (Real.rpow_nonneg hθ0.le _) (homoNorm_nonneg u)
      _ ≤ (a / b) * ((b / a) * combinedRhoZero μ q p) :=
          mul_le_mul_of_nonneg_right hθ.2 (mul_nonneg (div_pos hb.1 ha.1).le hρ0_pos.le)
      _ = combinedRhoZero μ q p := by field_simp [ha.1.ne', hb.1.ne']
  refine ⟨mem_localBasin_iff.mpr ⟨hv_sph, hv_ball⟩, ?_⟩
  have hv_sq : homoNormSq v = θ ^ (2 / 3 : ℝ) * homoNormSq u := by
    dsimp only [v]; rw [homoNormSq_smul, homoNormSq_kpScale, ← mul_assoc]; congr 1
    rw [Real.rpow_def_of_pos hθ0]; conv_lhs => lhs; rw [← Real.exp_log hθ0]
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hv_rpow (r : ℝ) (hr2 : 2 ≤ r) (hr6 : r ≤ 6) :
      (∫ z : E₂, |v.val z| ^ r) = θ ^ 2 * ∫ z : E₂, |u.val z| ^ r := by
    dsimp only [v]; rw [integral_abs_rpow_smul hθ0.le, integral_abs_rpow_kpScale hr2 hr6,
      ← mul_assoc]; congr 1
    rw [Real.rpow_def_of_pos hθ0, ← Real.exp_add]
    conv_rhs => rw [← Real.exp_log hθ0, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hθ2 : θ ^ (2 / 3 : ℝ) < θ ^ 2 := by
    rw [← Real.rpow_natCast θ 2]; exact Real.rpow_lt_rpow_of_exponent_lt hθ.1 (by norm_num)
  have hu_pos := homoNormSq_pos_of_ne_zero (ne_zero_of_mem_sphere hb.1 hu_sph)
  have h_diff : θ ^ (2 / 3 : ℝ) * homoNormSq u < θ ^ 2 * homoNormSq u :=
    mul_lt_mul_of_pos_right hθ2 hu_pos
  rw [combinedEnergy_def, combinedEnergy_def, hv_sq,
    hv_rpow q hq2.le (hqp.trans hp6.le), hv_rpow p (hq2.le.trans hqp) hp6.le]
  linarith

/-- Super-quadratic scaling inequality `m(θ b) ≤ θ² m(b)` (`\eqref{Eq-mtha}`, lines 1186--1221),
with strict inequality when `m(b)` is attained in `localBasin μ q p b`. -/
theorem localMinLevel_mul_le {μ q p a b θ : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p))
    (hb : b ∈ Ioo 0 a) (hθ : θ ∈ Ioc 1 (a / b)) :
    localMinLevel μ q p (θ * b) ≤ θ ^ 2 * localMinLevel μ q p b ∧
      ((∃ u ∈ localBasin μ q p b, combinedEnergy μ q p u = localMinLevel μ q p b) →
        localMinLevel μ q p (θ * b) < θ ^ 2 * localMinLevel μ q p b) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
  have hbdd_θb := bddBelow_combinedEnergy_localBasin μ hq2 (by linarith) hp6
    (mul_pos hθ0 hb.1).le
  obtain ⟨hne_b, _, _, _, hm_b_neg, _⟩ :=
    localMinLevel_lt_zero_and_pos_sInf_boundary hμ hq2 hq hp10 hp6 ⟨hb.1, hb.2.trans ha.2⟩
  refine ⟨le_of_forall_pos_le_add fun δ hδ ↦ ?_, ?_⟩
  · let ε : ℝ := min (δ / θ ^ 2) (-localMinLevel μ q p b / 2)
    have hε : 0 < ε := lt_min (div_pos hδ (sq_pos_of_pos hθ0)) (by linarith)
    obtain ⟨_, ⟨u, hu_mem, rfl⟩, hu_lt⟩ := exists_lt_of_csInf_lt (hne_b.image _)
      (by rw [← localMinLevel_def]; exact lt_add_of_pos_right _ hε)
    have hu_neg : combinedEnergy μ q p u < 0 := by
      linarith [min_le_right (δ / θ ^ 2) (-localMinLevel μ q p b / 2)]
    obtain ⟨hv_mem, hv_lt⟩ :=
      rescaled_mem_localBasin_and_energy_lt hμ hq2 hq hp10 hp6 ha hb hθ hu_mem hu_neg
    have h1 : localMinLevel μ q p (θ * b) < θ ^ 2 * (localMinLevel μ q p b + ε) := by
      rw [localMinLevel_def]
      exact lt_of_le_of_lt (csInf_le hbdd_θb ⟨_, hv_mem, rfl⟩)
        (hv_lt.trans (mul_lt_mul_of_pos_left hu_lt (sq_pos_of_pos hθ0)))
    have h2 : θ ^ 2 * ε ≤ δ := (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg θ)).trans_eq
      (mul_div_cancel₀ δ (sq_pos_of_pos hθ0).ne')
    rw [mul_add] at h1; linarith
  · rintro ⟨u, hu_mem, hu_eq⟩
    obtain ⟨hv_mem, hv_lt⟩ :=
      rescaled_mem_localBasin_and_energy_lt hμ hq2 hq hp10 hp6 ha hb hθ hu_mem (hu_eq ▸ hm_b_neg)
    rw [localMinLevel_def]
    exact lt_of_le_of_lt (csInf_le hbdd_θb ⟨_, hv_mem, rfl⟩) (hu_eq ▸ hv_lt)

/-- **Lemma 5.5** (`\label{Lem4-subadd}`, lines 1180--1222): for every
`a ∈ (0, combinedMassThreshold μ q p)` and `b ∈ (0, a)`, `m(a) ≤ m(b) + m(√(a² - b²))`, with strict
inequality `<` if either `m(b)` or `m(√(a² - b²))` is attained in its respective local basin under
standard Lean axioms. -/
theorem localMinLevel_subadd {μ q p a b : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p))
    (hb : b ∈ Ioo 0 a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    localMinLevel μ q p a ≤ localMinLevel μ q p b + localMinLevel μ q p c ∧
      (((∃ u ∈ localBasin μ q p b, combinedEnergy μ q p u = localMinLevel μ q p b) ∨
          (∃ u ∈ localBasin μ q p c, combinedEnergy μ q p u = localMinLevel μ q p c)) →
        localMinLevel μ q p a < localMinLevel μ q p b + localMinLevel μ q p c) := by
  intro c
  have hdiff_pos : 0 < a ^ 2 - b ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith [hb.1, hb.2]) hb.2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hdiff_pos
  have hc_lt : c < a := (Real.sqrt_lt' ha.1).mpr (by nlinarith [hb.1])
  obtain ⟨hleb, hltb⟩ := localMinLevel_mul_le hμ hq2 hq hp10 hp6 ha hb
    ⟨(one_lt_div hb.1).mpr hb.2, le_rfl⟩
  obtain ⟨hlec, hltc⟩ := localMinLevel_mul_le hμ hq2 hq hp10 hp6 ha ⟨hc_pos, hc_lt⟩
    ⟨(one_lt_div hc_pos).mpr hc_lt, le_rfl⟩
  rw [div_mul_cancel₀ a hb.1.ne'] at hleb hltb
  rw [div_mul_cancel₀ a hc_pos.ne'] at hlec hltc
  have hcancel (x : ℝ) (hx : x ≠ 0) : (x / a) ^ 2 * (a / x) ^ 2 = 1 := by
    field_simp [hx, ha.1.ne']
  have hb_mul : (b / a) ^ 2 * localMinLevel μ q p a ≤ localMinLevel μ q p b := by
    simpa [← mul_assoc, hcancel b hb.1.ne'] using mul_le_mul_of_nonneg_left hleb (sq_nonneg (b / a))
  have hc_mul : (c / a) ^ 2 * localMinLevel μ q p a ≤ localMinLevel μ q p c := by
    simpa [← mul_assoc, hcancel c hc_pos.ne'] using
      mul_le_mul_of_nonneg_left hlec (sq_nonneg (c / a))
  have hsum_m : ((b / a) ^ 2 + (c / a) ^ 2) * localMinLevel μ q p a = localMinLevel μ q p a := by
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hdiff_pos.le, add_sub_cancel,
      div_self (sq_pos_of_pos ha.1).ne', one_mul]
  refine ⟨by linarith, ?_⟩
  rintro (hatt_b | hatt_c)
  · have hb_st : (b / a) ^ 2 * localMinLevel μ q p a < localMinLevel μ q p b := by
      simpa [← mul_assoc, hcancel b hb.1.ne'] using
        mul_lt_mul_of_pos_left (hltb hatt_b) (sq_pos_of_pos (div_pos hb.1 ha.1))
    linarith
  · have hc_st : (c / a) ^ 2 * localMinLevel μ q p a < localMinLevel μ q p c := by
      simpa [← mul_assoc, hcancel c hc_pos.ne'] using
        mul_lt_mul_of_pos_left (hltc hatt_c) (sq_pos_of_pos (div_pos hc_pos ha.1))
    linarith

/-! ### Lemma 5.6: Continuity of `localMinLevel` -/

/-- **Lemma 5.6** (`\label{Lem4-m(a)cont}`, lines 1223--1293): the map
`a ↦ localMinLevel μ q p a` is continuous on `(0, combinedMassThreshold μ q p)` under standard Lean
axioms. -/
theorem continuousOn_localMinLevel {μ q p : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (hp6 : p < 6) :
    ContinuousOn (localMinLevel μ q p) (Ioo 0 (combinedMassThreshold μ q p)) := by
  intro a ha
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_)
  have hqp : q ≤ p := by linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have ha0_pos := combinedMassThreshold_pos hμ hq2 hq hp10
  have hρ0_pos := combinedRhoZero_pos hμ hq2 hq hp10
  obtain ⟨hne_a, _, _, _, hm_a_neg, _⟩ :=
    localMinLevel_lt_zero_and_pos_sInf_boundary hμ hq2 hq hp10 hp6 ha
  obtain ⟨_, ⟨u, hu_mem, rfl⟩, hu_lt⟩ := exists_lt_of_csInf_lt (hne_a.image _)
    (by rw [← localMinLevel_def]; exact lt_add_of_pos_right _ (half_pos hε))
  have hJ_cont : Continuous (combinedEnergy μ q p) := by
    rw [combinedEnergy_eq_kpCombinedFunctional μ hq2 hqp hp6]
    exact (contDiff_kpCombinedFunctional μ 1 hq2 hqp hp6).continuous
  have hsmul_cont : Continuous (fun b : ℝ ↦ (b / a) • u) :=
    (continuous_id.div_const a).smul continuous_const
  have hup_ev : ∀ᶠ b in 𝓝 a, localMinLevel μ q p b < localMinLevel μ q p a + ε := by
    have h1 := (tendsto_order.1 ((continuous_homoNorm.comp hsmul_cont).tendsto a)).2 _
      (by simpa [div_self ha.1.ne'] using (mem_localBasin_iff.mp hu_mem).2)
    have h2 := (tendsto_order.1 ((hJ_cont.comp hsmul_cont).tendsto a)).2 _
      (by simp only [div_self ha.1.ne', one_smul]; linarith :
        combinedEnergy μ q p ((a / a) • u) < localMinLevel μ q p a + ε)
    filter_upwards [Ioo_mem_nhds ha.1 ha.2, h1, h2] with b hb hb_ball hb_E
    have hb_sph : (b / a) • u ∈ sphere b := by
      rw [mem_sphere_iff_norm_val hb.1.le, val_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hb.1 ha.1),
        norm_val_of_mem_sphere ha.1.le (mem_localBasin_iff.mp hu_mem).1,
        div_mul_cancel₀ _ ha.1.ne']
    rw [localMinLevel_def]
    exact lt_of_le_of_lt (csInf_le (bddBelow_combinedEnergy_localBasin μ hq2 hqp hp6 hb.1.le)
      ⟨_, mem_localBasin_iff.mpr ⟨hb_sph, hb_ball⟩, rfl⟩) hb_E
  have hpos_slice : 0 < combinedEnvelopeSlice μ q p a (combinedRhoZero μ q p) := by
    rw [combinedEnvelopeSlice_def]
    exact combinedEnvelope_pos_rhoZero hμ hq2 hq hp10 hp6 ha
  obtain ⟨δ₁, _, hδ₁_env⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_order.1 (hasDerivAt_combinedEnvelopeSlice hρ0_pos).continuousAt.tendsto).1 _
      hpos_slice)
  let Cq : ℝ := gnConst q * (combinedMassThreshold μ q p) ^ ((1 - gnBeta q) * q) *
    (combinedRhoZero μ q p) ^ (q * gnBeta q)
  let Cp : ℝ := gnConst p * (combinedMassThreshold μ q p) ^ ((1 - gnBeta p) * p) *
    (combinedRhoZero μ q p) ^ (p * gnBeta p)
  let errFn : ℝ → ℝ := fun b ↦
    (1 / 2 : ℝ) * |(a / b) ^ 2 - 1| * (combinedRhoZero μ q p) ^ 2 +
      (μ / q) * |(a / b) ^ q - 1| * Cq + (1 / p) * |(a / b) ^ p - 1| * Cp
  have hdiv : ContinuousAt (fun b : ℝ ↦ a / b) a :=
    continuousAt_const.div continuousAt_id ha.1.ne'
  have herr_tendsto : Tendsto errFn (𝓝 a) (𝓝 0) := by
    have hrpow (r : ℝ) : Tendsto (fun b : ℝ ↦ |(a / b) ^ r - 1|) (𝓝 a) (𝓝 0) := by
      simpa [div_self ha.1.ne'] using
        (((hdiv.rpow_const (p := r) (Or.inl (div_pos ha.1 ha.1).ne')).sub
          (continuousAt_const (y := (1 : ℝ)))).abs).tendsto
    have hsq : Tendsto (fun b : ℝ ↦ |(a / b) ^ 2 - 1|) (𝓝 a) (𝓝 0) := by
      simpa [Real.rpow_two] using hrpow 2
    simpa [errFn] using (((hsq.const_mul (1 / 2 : ℝ)).mul_const _).add
      (((hrpow q).const_mul (μ / q)).mul_const Cq)).add
      (((hrpow p).const_mul (1 / p)).mul_const Cp)
  have hratio_ev : ∀ᶠ b in 𝓝 a, a / b < 1 + δ₁ / (2 * combinedRhoZero μ q p) :=
    (tendsto_order.1 hdiv.tendsto).2 _
      (by rw [div_self ha.1.ne']; exact lt_add_of_pos_right 1 (by positivity))
  have hlo_ev : ∀ᶠ b in 𝓝 a, localMinLevel μ q p a - ε < localMinLevel μ q p b := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2, hratio_ev,
      (tendsto_order.1 herr_tendsto).2 _ (half_pos hε)] with b hb hrat herr
    have hlb_b : localMinLevel μ q p a - ε / 2 ≤ localMinLevel μ q p b := by
      rw [localMinLevel_def μ q p b]
      refine le_csInf ((localBasin_nonempty hμ hq2 hq hp10 hb.1).image _) ?_
      rintro _ ⟨ub, hub, rfl⟩
      obtain ⟨hub_sph, hub_lt⟩ := mem_localBasin_iff.mp hub
      let vb : PlanarKPEnergy := (a / b) • ub
      have hvb_sph : vb ∈ sphere a := by
        rw [mem_sphere_iff_norm_val ha.1.le, val_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos ha.1 hb.1), norm_val_of_mem_sphere hb.1.le hub_sph,
          div_mul_cancel₀ _ hb.1.ne']
      have hma_le_vb : localMinLevel μ q p a ≤ combinedEnergy μ q p vb := by
        by_cases hlt : homoNorm vb < combinedRhoZero μ q p
        · rw [localMinLevel_def]
          exact csInf_le (bddBelow_combinedEnergy_localBasin μ hq2 hqp hp6 ha.1.le)
            ⟨vb, mem_localBasin_iff.mpr ⟨hvb_sph, hlt⟩, rfl⟩
        · push Not at hlt
          have hv_ub : homoNorm vb < combinedRhoZero μ q p + δ₁ / 2 := by
            dsimp only [vb]; rw [homoNorm_smul, abs_of_pos (div_pos ha.1 hb.1)]
            exact (mul_lt_mul'' hrat hub_lt (div_pos ha.1 hb.1).le
              (homoNorm_nonneg ub)).trans_eq (by field_simp [hρ0_pos.ne'])
          have henv := hδ₁_env (show dist (homoNorm vb) (combinedRhoZero μ q p) < δ₁ by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlt)]; linarith)
          rw [combinedEnvelopeSlice_def] at henv
          exact hm_a_neg.le.trans (lt_of_lt_of_le
            (mul_pos henv (sq_pos_of_pos (hρ0_pos.trans_le hlt)))
            (combinedEnergy_ge_envelope hμ.le hq2 hqp hp6 ha.1 hvb_sph)).le
      have hexp_q : 0 ≤ (1 - gnBeta q) * q := by rw [one_sub_gnBeta_mul hq0.ne']; linarith
      have hexp_p : 0 ≤ (1 - gnBeta p) * p := by rw [one_sub_gnBeta_mul hp0.ne']; linarith
      have hIq_le : (∫ z : E₂, |ub.val z| ^ q) ≤ Cq :=
        (gagliardo_nirenberg_of_mem_sphere ⟨hq2.le, hqp.trans hp6.le⟩ hb.1.le hub_sph).trans
          (mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.1.le hb.2.le hexp_q)
              (gnConst_pos q).le)
            (Real.rpow_le_rpow (homoNorm_nonneg ub) hub_lt.le (mul_gnBeta_pos_of_two_lt hq2).le)
            (Real.rpow_nonneg (homoNorm_nonneg ub) _)
            (mul_nonneg (gnConst_pos q).le (Real.rpow_nonneg ha0_pos.le _)))
      have hIp_le : (∫ z : E₂, |ub.val z| ^ p) ≤ Cp :=
        (gagliardo_nirenberg_of_mem_sphere ⟨hq2.le.trans hqp, hp6.le⟩ hb.1.le hub_sph).trans
          (mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.1.le hb.2.le hexp_p)
              (gnConst_pos p).le)
            (Real.rpow_le_rpow (homoNorm_nonneg ub) hub_lt.le
              (mul_gnBeta_pos_of_two_lt (hq2.trans_le hqp)).le)
            (Real.rpow_nonneg (homoNorm_nonneg ub) _)
            (mul_nonneg (gnConst_pos p).le (Real.rpow_nonneg ha0_pos.le _)))
      have hdiff_le : combinedEnergy μ q p vb - combinedEnergy μ q p ub ≤ errFn b := by
        dsimp only [vb, errFn]
        rw [combinedEnergy_def, combinedEnergy_def, homoNormSq_smul,
          integral_abs_rpow_smul (div_pos ha.1 hb.1).le q,
          integral_abs_rpow_smul (div_pos ha.1 hb.1).le p]
        have hsq_ub : homoNormSq ub ≤ (combinedRhoZero μ q p) ^ 2 := by
          rw [← sq_homoNorm]; exact sq_le_sq' (by linarith [homoNorm_nonneg ub, hρ0_pos]) hub_lt.le
        have ht1 : (1 / 2 : ℝ) * (((a / b) ^ 2 - 1) * homoNormSq ub) ≤
            (1 / 2 : ℝ) * |(a / b) ^ 2 - 1| * (combinedRhoZero μ q p) ^ 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul (le_abs_self _) hsq_ub (homoNormSq_nonneg ub) (abs_nonneg _))
            (by positivity)
        have ht2 : -(μ / q) * (((a / b) ^ q - 1) * ∫ z : E₂, |ub.val z| ^ q) ≤
            (μ / q) * |(a / b) ^ q - 1| * Cq := by
          have hnn : 0 ≤ ∫ z : E₂, |ub.val z| ^ q :=
            integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
          have habs : -(((a / b) ^ q - 1) * ∫ z : E₂, |ub.val z| ^ q) ≤ |(a / b) ^ q - 1| * Cq :=
            (neg_le_abs _).trans <| by
              rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_mul_of_nonneg_left hIq_le (abs_nonneg _)
          linarith [mul_le_mul_of_nonneg_left habs (div_nonneg hμ.le hq0.le)]
        have ht3 : -(1 / p) * (((a / b) ^ p - 1) * ∫ z : E₂, |ub.val z| ^ p) ≤
            (1 / p) * |(a / b) ^ p - 1| * Cp := by
          have hnn : 0 ≤ ∫ z : E₂, |ub.val z| ^ p :=
            integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
          have habs : -(((a / b) ^ p - 1) * ∫ z : E₂, |ub.val z| ^ p) ≤ |(a / b) ^ p - 1| * Cp :=
            (neg_le_abs _).trans <| by
              rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_mul_of_nonneg_left hIp_le (abs_nonneg _)
          linarith [mul_le_mul_of_nonneg_left habs (one_div_pos.mpr hp0).le]
        linarith
      linarith
    linarith
  filter_upwards [hup_ev, hlo_ev] with b hup hlo
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2506_04967
