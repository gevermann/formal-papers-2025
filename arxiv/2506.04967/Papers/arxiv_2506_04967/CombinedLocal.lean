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

public import Papers.arxiv_2506_04967.CombinedBasin
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.FractionalCompactness
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.FractionalLions
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.ProfileSplitting
import PaperLib.MeasureTheory.Function.BrezisLieb

/-!
# Local Minimizer and Ground State for Combined Nonlinearities (`arXiv:2506.04967v1`, Section 5)

Formalizes the compactness of local minimizing sequences and existence of negative-energy
normalized ground state solutions in Section 5 (**Lemmas 5.7--5.8** and the first part of
**Theorem 1.5**) of Alves, Ding, and Ji (`arXiv:2506.04967v1`) under standard Lean axioms for
`f(t) = μ * |t| ^ (q - 2) * t + |t| ^ (p - 2) * t` with `0 < μ` and `2 < q < 10 / 3 < p < 6`:

* **Lemma 5.7**: `localBasin_minimizing_seq_compact`.
* **Lemma 5.8**: `localBasin_nonvanishing` and
  `localBasin_nonvanishing_forall`.
* **Theorem 1.5 (Part 1)**: `neg_of_isNormalizedSolution_combined` and
  `exists_local_ground_state_combined`.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_04967

open Filter MeasureTheory Metric Set PlanarKP TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Lemma 5.7: Compactness of local minimizing sequences -/

private lemma hilbert_weak_norm_sq_split {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : PlanarKPEnergy →L[ℝ] H)
    {u : ℕ → PlanarKPEnergy} {u₀ : PlanarKPEnergy}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (u n)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy u₀))) :
    Tendsto (fun n ↦ ‖T (u n - u₀)‖ ^ 2 + ‖T u₀‖ ^ 2 - ‖T (u n)‖ ^ 2) atTop (𝓝 0) := by
  let L : PlanarKPEnergy →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ H (T u₀) : H →L[ℝ] ℝ).comp T
  have hL := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) L
  have h0 : Tendsto (fun n ↦ 2 * (L u₀ - L (u n))) atTop (𝓝 0) := by
    simpa [sub_self] using ((tendsto_const_nhds (x := L u₀)).sub hL).const_mul 2
  refine h0.congr fun n ↦ ?_
  dsimp only [L, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  rw [map_sub, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm (T u₀)]; ring

/-- **Lemma 5.7** (`\label{5C2}`, lines 1295--1341): if `(u n)` is a minimizing sequence in
`localBasin μ q p a` (`a ∈ (0, a₀)`) for `localMinLevel μ q p a` converging weakly in
`PlanarKPEnergy` and pointwise a.e. on `ℝ²` to `u_a ≠ 0`, then `u_a ∈ localBasin μ q p a`,
`combinedEnergy μ q p u_a = localMinLevel μ q p a`, and `u n → u_a` strongly in `PlanarKPEnergy`
under standard Lean axioms. -/
theorem localBasin_minimizing_seq_compact {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) {u : ℕ → PlanarKPEnergy}
    (hu_mem : ∀ n, u n ∈ localBasin μ q p a)
    (hu_min : Tendsto (fun n ↦ combinedEnergy μ q p (u n)) atTop (𝓝 (localMinLevel μ q p a)))
    {u_a : PlanarKPEnergy}
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (u n)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy u_a)))
    (hu_ae : ∀ᵐ z ∂(volume : Measure E₂), Tendsto (fun n ↦ (u n).val z) atTop (𝓝 (u_a.val z)))
    (hu_ne : u_a ≠ 0) :
    u_a ∈ localBasin μ q p a ∧ combinedEnergy μ q p u_a = localMinLevel μ q p a ∧
      Tendsto u atTop (𝓝 u_a) := by
  have hqp : q ≤ p := by linarith
  have hρ0_pos := combinedRhoZero_pos hμ hq2 hq hp10
  have hu_lt (n : ℕ) : homoNorm (u n) < combinedRhoZero μ q p :=
    (mem_localBasin_iff.mp (hu_mem n)).2
  let w : ℕ → PlanarKPEnergy := fun n ↦ u n - u_a
  have hval_split : Tendsto (fun n ↦ ‖(w n).val‖ ^ 2) atTop (𝓝 (a ^ 2 - ‖u_a.val‖ ^ 2)) := by
    have h2 : Tendsto (fun n ↦ ‖(w n).val‖ ^ 2 + ‖u_a.val‖ ^ 2 - a ^ 2) atTop (𝓝 0) :=
      (hilbert_weak_norm_sq_split valCLM hu_weak).congr fun n ↦ by
        simp only [w, valCLM_apply,
          norm_val_of_mem_sphere ha.1.le (mem_localBasin_iff.mp (hu_mem n)).1]
    have h3 := h2.add_const (a ^ 2 - ‖u_a.val‖ ^ 2)
    rw [zero_add] at h3; exact h3.congr fun n ↦ by ring
  have hhomo_split :
      Tendsto (fun n ↦ homoNormSq (w n) + homoNormSq u_a - homoNormSq (u n)) atTop (𝓝 0) := by
    have hsum := (hilbert_weak_norm_sq_split dxCLM hu_weak).add
      (hilbert_weak_norm_sq_split antiderivDyCLM hu_weak)
    rw [add_zero] at hsum
    exact hsum.congr fun n ↦ by
      simp only [w, homoNormSq_def, dxCLM_apply, antiderivDyCLM_apply]; ring
  have hhomo_diff : Tendsto (fun n ↦ homoNormSq (u n) - homoNormSq (w n)) atTop
      (𝓝 (homoNormSq u_a)) := by
    have h1 := hhomo_split.neg.add_const (homoNormSq u_a)
    rw [neg_zero, zero_add] at h1; exact h1.congr fun n ↦ by ring
  have hu_bdd : ∀ n, ‖u n‖ ≤ Real.sqrt (a ^ 2 + (combinedRhoZero μ q p) ^ 2) := fun n ↦
    Real.le_sqrt_of_sq_le <| by
      rw [norm_sq_eq_val_sq_add_homoNorm_sq,
        norm_val_of_mem_sphere ha.1.le (mem_localBasin_iff.mp (hu_mem n)).1]
      exact add_le_add le_rfl (sq_le_sq' (by linarith [homoNorm_nonneg (u n), hρ0_pos])
        (hu_lt n).le)
  have hbl_rpow (r : ℝ) (hr2 : 2 < r) (hr6 : r < 6) :
      Tendsto (fun n ↦ (∫ z : E₂, |(u n).val z| ^ r) - ∫ z : E₂, |(w n).val z| ^ r) atTop
        (𝓝 (∫ z : E₂, |u_a.val z| ^ r)) := by
    obtain ⟨Cr, hCr_pos, hCr⟩ := exists_eLpNorm_val_le_of_two_le_le_six hr2.le hr6.le
    have hbl := MeasureTheory.tendsto_integral_norm_rpow_sub_ofReal (by linarith : 0 < r)
      (fun n ↦ (Lp.memLp (u n).val).aestronglyMeasurable)
      (memLp_val_of_two_le_le_six hr2.le hr6.le u_a) hu_ae
      ⟨ENNReal.ofReal (Cr * Real.sqrt (a ^ 2 + (combinedRhoZero μ q p) ^ 2)), ENNReal.ofReal_lt_top,
        .of_forall fun n ↦ (hCr (u n)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hu_bdd n) hCr_pos.le))⟩
    refine hbl.congr fun n ↦ ?_
    simp only [Real.norm_eq_abs]; congr 1
    exact integral_congr_ae ((Lp.coeFn_sub (u n).val u_a.val).mono fun z hz ↦ by
      dsimp only [w]; rw [val_sub, hz, Pi.sub_apply])
  have hE_split : Tendsto (fun n ↦ combinedEnergy μ q p (u n) - combinedEnergy μ q p (w n))
      atTop (𝓝 (combinedEnergy μ q p u_a)) := by
    have hcomb := (((hhomo_diff.const_mul (1 / 2 : ℝ)).sub
      ((hbl_rpow q hq2 (by linarith)).const_mul (μ / q)))).sub
      ((hbl_rpow p (by linarith) hp6).const_mul (1 / p))
    rw [← combinedEnergy_def] at hcomb
    exact hcomb.congr fun n ↦ by rw [combinedEnergy_def, combinedEnergy_def]; ring
  have hw_E_lim : Tendsto (fun n ↦ combinedEnergy μ q p (w n)) atTop
      (𝓝 (localMinLevel μ q p a - combinedEnergy μ q p u_a)) := by
    have h1 := hu_min.sub hE_split; exact h1.congr fun n ↦ by ring
  let a₁ : ℝ := ‖u_a.val‖
  have ha₁_pos : 0 < a₁ := norm_pos_iff.mpr fun h0 ↦ hu_ne (ext_val (by simpa using h0))
  have ha₁_sq_le : a₁ ^ 2 ≤ a ^ 2 := by
    linarith [ge_of_tendsto' hval_split fun n ↦ sq_nonneg ‖(w n).val‖]
  have ha₁_le : a₁ ≤ a := le_of_sq_le_sq ha₁_sq_le ha.1.le
  have hua_homo_le : homoNorm u_a ≤ combinedRhoZero μ q p := by
    rw [homoNorm_def]
    refine (Real.sqrt_le_left hρ0_pos.le).mpr (le_of_tendsto' hhomo_diff fun n ↦ ?_)
    have h1 : homoNormSq (u n) ≤ (combinedRhoZero μ q p) ^ 2 := by
      rw [← sq_homoNorm]
      exact sq_le_sq' (by linarith [homoNorm_nonneg (u n), hρ0_pos]) (hu_lt n).le
    linarith [homoNormSq_nonneg (w n)]
  have ha₁_eq : a₁ = a := by
    refine le_antisymm ha₁_le ?_
    by_contra! ha₁_lt
    have hc_pos : 0 < Real.sqrt (a ^ 2 - a₁ ^ 2) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq' (by linarith) ha₁_lt))
    have hc_lt_a : Real.sqrt (a ^ 2 - a₁ ^ 2) < a := (Real.sqrt_lt' ha.1).mpr (by nlinarith)
    have hwn_norm_lim : Tendsto (fun n ↦ ‖(w n).val‖) atTop (𝓝 (Real.sqrt (a ^ 2 - a₁ ^ 2))) :=
      ((Real.continuous_sqrt.tendsto _).comp hval_split).congr fun n ↦ by
        simp [Real.sqrt_sq (norm_nonneg _)]
    have hua_pos := homoNormSq_pos_of_ne_zero hu_ne
    have hwn_ball_ev : ∀ᶠ n in atTop, homoNorm (w n) < combinedRhoZero μ q p := by
      filter_upwards [(tendsto_order.1 hhomo_split).2 _ (half_pos hua_pos)] with n hn
      have hun_sq : homoNormSq (u n) < (combinedRhoZero μ q p) ^ 2 := by
        rw [← sq_homoNorm]; exact sq_lt_sq' (by linarith [homoNorm_nonneg (u n), hρ0_pos]) (hu_lt n)
      rw [homoNorm_def, ← Real.sqrt_sq hρ0_pos.le]
      exact Real.sqrt_lt_sqrt (homoNormSq_nonneg _) (by linarith)
    have hwn_in_ev := hwn_norm_lim.eventually (Ioo_mem_nhds hc_pos (hc_lt_a.trans ha.2))
    have hm_wn_lim : Tendsto (fun n ↦ localMinLevel μ q p ‖(w n).val‖) atTop
        (𝓝 (localMinLevel μ q p (Real.sqrt (a ^ 2 - a₁ ^ 2)))) :=
      ((continuousOn_localMinLevel hμ hq2 hq hp10 hp6) _ ⟨hc_pos, hc_lt_a.trans ha.2⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hwn_norm_lim, hwn_in_ev⟩)
    have hm_ge : localMinLevel μ q p (Real.sqrt (a ^ 2 - a₁ ^ 2)) ≤
        localMinLevel μ q p a - combinedEnergy μ q p u_a := by
      refine le_of_tendsto_of_tendsto hm_wn_lim hw_E_lim ?_
      filter_upwards [hwn_ball_ev, hwn_in_ev] with n hn_ball hn_in
      rw [localMinLevel_def]
      exact csInf_le (bddBelow_combinedEnergy_localBasin μ hq2 hqp hp6 hn_in.1.le)
        ⟨w n, mem_localBasin_iff.mpr ⟨by rw [mem_sphere_iff_norm_val_sq], hn_ball⟩, rfl⟩
    obtain ⟨hsub_le, hsub_lt⟩ := localMinLevel_subadd hμ hq2 hq hp10 hp6 ha ⟨ha₁_pos, ha₁_lt⟩
    have ha₁_in : a₁ ∈ Ioo 0 (combinedMassThreshold μ q p) := ⟨ha₁_pos, ha₁_lt.trans ha.2⟩
    have hua_sph : u_a ∈ sphere a₁ := by rw [mem_sphere_iff_norm_val_sq]
    rcases eq_or_lt_of_le hua_homo_le with hua_bd | hua_lt
    · have hua_E_pos : 0 < combinedEnergy μ q p u_a := lt_of_lt_of_le
        (mul_pos (combinedEnvelope_pos_rhoZero hμ hq2 hq hp10 hp6 ha₁_in) (sq_pos_of_pos hρ0_pos))
        (by simpa [hua_bd] using combinedEnergy_ge_envelope hμ.le hq2 hqp hp6 ha₁_pos hua_sph)
      linarith [(localMinLevel_lt_zero_and_pos_sInf_boundary hμ hq2 hq hp10 hp6 ha₁_in).2.2.2.2.1]
    · have hua_mem : u_a ∈ localBasin μ q p a₁ := mem_localBasin_iff.mpr ⟨hua_sph, hua_lt⟩
      have hm_a₁_le : localMinLevel μ q p a₁ ≤ combinedEnergy μ q p u_a := by
        rw [localMinLevel_def]
        exact csInf_le (bddBelow_combinedEnergy_localBasin μ hq2 hqp hp6 ha₁_pos.le)
          ⟨u_a, hua_mem, rfl⟩
      rcases eq_or_lt_of_le hm_a₁_le with hua_eq | hua_gt
      · linarith [hsub_lt (Or.inl ⟨u_a, hua_mem, hua_eq.symm⟩)]
      · linarith
  have hua_sph : u_a ∈ sphere a := (mem_sphere_iff_norm_val ha.1.le).mpr ha₁_eq
  have hwn_val_sq_zero : Tendsto (fun n ↦ ‖(w n).val‖ ^ 2) atTop (𝓝 0) := by
    simpa [a₁, ha₁_eq] using hval_split
  have hwn_val_zero : Tendsto (fun n ↦ ‖(w n).val‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hwn_val_sq_zero
  have hwn_homo_bdd : ∀ᶠ n in atTop, homoNorm (w n) ≤ combinedRhoZero μ q p + 1 := by
    filter_upwards [(tendsto_order.1 hhomo_split).2 _ one_pos] with n hn
    have hun_sq : homoNormSq (u n) ≤ (combinedRhoZero μ q p) ^ 2 := by
      rw [← sq_homoNorm]
      exact sq_le_sq' (by linarith [homoNorm_nonneg (u n), hρ0_pos]) (hu_lt n).le
    rw [homoNorm_def]; exact (Real.sqrt_le_left (by positivity)).mpr
      (by nlinarith [homoNormSq_nonneg u_a, hρ0_pos])
  have hwn_rpow_zero (r : ℝ) (hr2 : 2 < r) (hr6 : r < 6) :
      Tendsto (fun n ↦ ∫ z : E₂, |(w n).val z| ^ r) atTop (𝓝 0) := by
    have hr0 : 0 < r := by linarith
    have hexp_pos : 0 < (1 - gnBeta r) * r := by rw [one_sub_gnBeta_mul hr0.ne']; linarith
    have hpow_lim : Tendsto (fun n ↦ gnConst r * ‖(w n).val‖ ^ ((1 - gnBeta r) * r) *
        (combinedRhoZero μ q p + 1) ^ (r * gnBeta r)) atTop (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 _ (Or.inr hexp_pos.le)).tendsto.comp hwn_val_zero
      rw [Real.zero_rpow hexp_pos.ne'] at hc
      simpa [Function.comp_def] using
        (hc.const_mul (gnConst r)).mul_const ((combinedRhoZero μ q p + 1) ^ (r * gnBeta r))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim
      (.of_forall fun n ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
    filter_upwards [hwn_homo_bdd] with n hn
    exact (gagliardo_nirenberg_homoNorm ⟨hr2.le, hr6.le⟩ (w n)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (homoNorm_nonneg _) hn (mul_gnBeta_pos_of_two_lt hr2).le)
        (mul_nonneg (gnConst_pos r).le (Real.rpow_nonneg (norm_nonneg _) _)))
  have hwn_half_homo_lim : Tendsto (fun n ↦ (1 / 2 : ℝ) * homoNormSq (w n)) atTop
      (𝓝 (localMinLevel μ q p a - combinedEnergy μ q p u_a)) := by
    have h1 := (hw_E_lim.add ((hwn_rpow_zero q hq2 (by linarith)).const_mul (μ / q))).add
      ((hwn_rpow_zero p (by linarith) hp6).const_mul (1 / p))
    simp only [mul_zero, add_zero] at h1
    exact h1.congr fun n ↦ by rw [combinedEnergy_def]; ring
  have hua_E_le : combinedEnergy μ q p u_a ≤ localMinLevel μ q p a := by
    linarith [ge_of_tendsto' hwn_half_homo_lim
      fun n ↦ mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (homoNormSq_nonneg _)]
  have hm_a_neg := (localMinLevel_lt_zero_and_pos_sInf_boundary hμ hq2 hq hp10 hp6 ha).2.2.2.2.1
  have hua_homo_lt : homoNorm u_a < combinedRhoZero μ q p :=
    lt_of_le_of_ne hua_homo_le fun heq ↦ by
      have hpos : 0 < combinedEnergy μ q p u_a := lt_of_lt_of_le
        (mul_pos (combinedEnvelope_pos_rhoZero hμ hq2 hq hp10 hp6 ha) (sq_pos_of_pos hρ0_pos))
        (by simpa [heq] using combinedEnergy_ge_envelope hμ.le hq2 hqp hp6 ha.1 hua_sph)
      linarith
  have hua_in : u_a ∈ localBasin μ q p a := mem_localBasin_iff.mpr ⟨hua_sph, hua_homo_lt⟩
  have hua_E_eq : combinedEnergy μ q p u_a = localMinLevel μ q p a := le_antisymm hua_E_le <| by
    rw [localMinLevel_def]
    exact csInf_le (bddBelow_combinedEnergy_localBasin μ hq2 hqp hp6 ha.1.le) ⟨u_a, hua_in, rfl⟩
  have hwn_homo_zero : Tendsto (fun n ↦ homoNormSq (w n)) atTop (𝓝 0) := by
    rw [hua_E_eq, sub_self] at hwn_half_homo_lim; simpa using hwn_half_homo_lim.const_mul 2
  have hwn_norm_sq_zero : Tendsto (fun n ↦ ‖w n‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hwn_val_sq_zero.add hwn_homo_zero).congr fun n ↦
      (norm_sq_eq_val_add_homoNormSq (w n)).symm
  refine ⟨hua_in, hua_E_eq, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa [w, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hwn_norm_sq_zero

/-! ### Lemma 5.8: Non-vanishing of local minimizing sequences -/

private lemma exists_strictMono_of_forall_frequently {P : ℕ → ℕ → Prop}
    (hP : ∀ k : ℕ, ∃ᶠ n in atTop, P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  have h0 : ∃ n, P 0 n := (hP 0).exists
  have hstep (k m : ℕ) : ∃ n, m < n ∧ P (k + 1) n := by
    obtain ⟨n, hn_ge, hnP⟩ := Filter.frequently_atTop.mp (hP (k + 1)) (m + 1)
    exact ⟨n, Nat.lt_of_succ_le hn_ge, hnP⟩
  let φ : ℕ → ℕ := Nat.rec h0.choose fun k m ↦ (hstep k m).choose
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ (hstep k (φ k)).choose_spec.1, fun k ↦ ?_⟩
  cases k with
  | zero => exact h0.choose_spec
  | succ k => exact (hstep k (φ k)).choose_spec.2

private lemma exists_ball_integral_sq_pos_of_ne_zero {u : PlanarKPEnergy} (hu : u ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ z : E₂, 0 < ∫ x in ball z R, |u.val x| ^ (2 : ℝ) := by
  by_contra! hle
  have hex := exists_integral_abs_rpow_le_of_two_le_le_six le_rfl (by norm_num)
  have hint := (hex.choose_spec.2 u).1
  let center : ℤ × ℤ → E₂ := fun ij ↦
    WithLp.toLp 2 ![(ij.1 : ℝ) * (R / 2), (ij.2 : ℝ) * (R / 2)]
  have hcover : (univ : Set E₂) ⊆ ⋃ ij : ℤ × ℤ, ball (center ij) R := fun x _ ↦ by
    refine mem_iUnion.mpr ⟨(⌊x 0 / (R / 2)⌋, ⌊x 1 / (R / 2)⌋), ?_⟩
    rw [mem_ball, dist_eq_norm]
    have hR2 : 0 < R / 2 := half_pos hR
    have hx0_lo : (⌊x 0 / (R / 2)⌋ : ℝ) * (R / 2) ≤ x 0 :=
      (le_div_iff₀ hR2).mp (Int.floor_le _)
    have hx0_hi : x 0 < (⌊x 0 / (R / 2)⌋ : ℝ) * (R / 2) + R / 2 := by
      linarith [(div_lt_iff₀ hR2).mp (Int.lt_floor_add_one (x 0 / (R / 2)))]
    have hx1_lo : (⌊x 1 / (R / 2)⌋ : ℝ) * (R / 2) ≤ x 1 :=
      (le_div_iff₀ hR2).mp (Int.floor_le _)
    have hx1_hi : x 1 < (⌊x 1 / (R / 2)⌋ : ℝ) * (R / 2) + R / 2 := by
      linarith [(div_lt_iff₀ hR2).mp (Int.lt_floor_add_one (x 1 / (R / 2)))]
    refine lt_of_pow_lt_pow_left₀ 2 hR.le ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, center, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  have hae_each (ij : ℤ × ℤ) :
      ∀ᵐ x ∂(volume : Measure E₂), x ∈ ball (center ij) R → |u.val x| ^ (2 : ℝ) = 0 :=
    (ae_restrict_iff' measurableSet_ball).mp ((integral_eq_zero_iff_of_nonneg
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint.integrableOn).mp
      (le_antisymm (hle (center ij))
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)))
  have hae_zero : (fun x : E₂ ↦ |u.val x| ^ (2 : ℝ)) =ᵐ[volume] 0 :=
    (ae_all_iff.mpr hae_each).mono fun x hx ↦
      let ⟨ij, hij⟩ := mem_iUnion.mp (hcover (mem_univ x)); hx ij hij
  have hint0 : (∫ x : E₂, |u.val x| ^ (2 : ℝ)) = 0 := by rw [integral_congr_ae hae_zero]; simp
  exact (integral_abs_rpow_val_pos hu le_rfl (by norm_num)).ne' hint0

private lemma tendsto_integral_rpow_zero_of_eLpNorm {r : ℝ} (hr2 : 2 ≤ r) (hr6 : r ≤ 6)
    {w : ℕ → PlanarKPEnergy}
    (he : Tendsto (fun k ↦ eLpNorm (w k : E₂ → ℝ) (ENNReal.ofReal r) volume) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ z : E₂, |(w k).val z| ^ r) atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  have htoReal : Tendsto (fun k ↦
      (eLpNorm (w k : E₂ → ℝ) (ENNReal.ofReal r) volume).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  have hpow : Tendsto (fun k ↦
      ((eLpNorm (w k : E₂ → ℝ) (ENNReal.ofReal r) volume).toReal) ^ r) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hr0.ne'] using
      (Real.continuousAt_rpow_const 0 r (Or.inr hr0.le)).tendsto.comp htoReal
  refine hpow.congr fun k ↦ ?_
  have hm := memLp_val_of_two_le_le_six hr2 hr6 (w k)
  rw [hm.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.2 hr0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr0.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hr0.ne', Real.rpow_one]
  simp [Real.norm_eq_abs]

/-- **Lemma 5.8** (`\label{Lem5-vanish}`, lines 1345--1358): for any
`a ∈ (0, combinedMassThreshold μ q p)` and `R > 0`, if `u n ∈ ballZero (combinedRhoZero μ q p)`,
`‖(u n).val‖ → a`, and `combinedEnergy μ q p (u n) → localMinLevel μ q p a`, then there exist
`β₁ > 0` and centers `z : ℕ → E₂` such that `∀ᶠ n in atTop, β₁ ≤ ∫_{ball (z n) R} |u_n|²` under
standard Lean axioms. -/
theorem localBasin_nonvanishing {μ q p a R : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p))
    (hR : 0 < R) {u : ℕ → PlanarKPEnergy}
    (hu_ball : ∀ n, u n ∈ ballZero (combinedRhoZero μ q p))
    (hu_val : Tendsto (fun n ↦ ‖(u n).val‖) atTop (𝓝 a))
    (hu_E : Tendsto (fun n ↦ combinedEnergy μ q p (u n)) atTop (𝓝 (localMinLevel μ q p a))) :
    ∃ (β₁ : ℝ) (z : ℕ → E₂), 0 < β₁ ∧
      ∀ᶠ n in atTop, β₁ ≤ ∫ x in ball (z n) R, |(u n).val x| ^ (2 : ℝ) := by
  by_contra hnot
  have hfreq (k : ℕ) : ∃ᶠ n in atTop,
      ∀ z : E₂, ∫ x in ball z R, |(u n).val x| ^ (2 : ℝ) < 1 / ((k : ℝ) + 1) := by
    classical
    by_contra hnf; rw [Filter.not_frequently] at hnf; push Not at hnf
    let zk : ℕ → E₂ := fun n ↦
      if h : ∃ z : E₂, 1 / ((k : ℝ) + 1) ≤ ∫ x in ball z R, |(u n).val x| ^ (2 : ℝ)
      then h.choose else 0
    refine hnot ⟨1 / ((k : ℝ) + 1), zk, by positivity, hnf.mono fun n hn ↦ ?_⟩
    simp only [zk, hn, ↓reduceDIte]; exact hn.choose_spec
  obtain ⟨φ, hφ, hφ_small⟩ := exists_strictMono_of_forall_frequently hfreq
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.1 hu_val).2 (a + 1) (by linarith))
  let w : ℕ → PlanarKPEnergy := fun k ↦ u (φ (k + N₀))
  have hw_mono : StrictMono fun k ↦ φ (k + N₀) :=
    hφ.comp fun _ _ hij ↦ add_lt_add_of_lt_of_le hij le_rfl
  have hρ0_pos := combinedRhoZero_pos hμ hq2 hq hp10
  let B₀ : ℝ := Real.sqrt ((a + 1) ^ 2 + (combinedRhoZero μ q p) ^ 2)
  have hw_norm (k : ℕ) : ‖w k‖ ≤ B₀ := by
    have hv_lt : ‖(w k).val‖ < a + 1 := hN₀ _ ((Nat.le_add_left N₀ k).trans (hφ.id_le _))
    refine Real.le_sqrt_of_sq_le ?_; rw [norm_sq_eq_val_sq_add_homoNorm_sq]
    exact add_le_add (sq_le_sq' (by linarith [norm_nonneg (w k).val, ha.1]) hv_lt.le)
      (sq_le_sq' (by linarith [homoNorm_nonneg (w k), hρ0_pos])
        (mem_ballZero_iff.mp (hu_ball _)).le)
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_norm_lpSix_le
  let M : ℝ := max B₀ (C₆ * B₀)
  have hw_M (k : ℕ) : ‖w k‖ ≤ M := (hw_norm k).trans (le_max_left _ _)
  have hw_6 (k : ℕ) : eLpNorm (w k : E₂ → ℝ) 6 volume ≤ ENNReal.ofReal M :=
    (hC₆ (w k)).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (hw_norm k) hC₆_pos.le).trans (le_max_right _ _)))
  have hvan : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ z : E₂, ∫ x in ball z R, (w k x) ^ 2 ≤ ε := by
    intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk z ↦ ?_⟩
    rw [show (∫ x in ball z R, (w k x) ^ 2) = ∫ x in ball z R, |(w k).val x| ^ (2 : ℝ) from
      setIntegral_congr_fun measurableSet_ball fun x _ ↦ by rw [Real.rpow_two, sq_abs]]
    exact ((hφ_small (k + N₀) z).le.trans (by
      gcongr; exact_mod_cast hk.trans (Nat.le_add_right k N₀))).trans hN.le
  have hq_zero := tendsto_integral_rpow_zero_of_eLpNorm hq2.le (by linarith)
    (PaperLib.PlanarKP.tendsto_eLpNorm_val_zero_of_vanishing hw_M hw_6 hR hvan hq2 (by linarith))
  have hp_zero := tendsto_integral_rpow_zero_of_eLpNorm (by linarith) hp6.le
    (PaperLib.PlanarKP.tendsto_eLpNorm_val_zero_of_vanishing hw_M hw_6 hR hvan (by linarith) hp6)
  have hhalf_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) * homoNormSq (w k)) atTop
      (𝓝 (localMinLevel μ q p a)) := by
    have h1 := ((hu_E.comp hw_mono.tendsto_atTop).add (hq_zero.const_mul (μ / q))).add
      (hp_zero.const_mul (1 / p))
    simp only [mul_zero, add_zero] at h1
    exact h1.congr fun k ↦ by dsimp only [Function.comp_def, w]; rw [combinedEnergy_def]; ring
  linarith [ge_of_tendsto' hhalf_lim fun k ↦ mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
    (homoNormSq_nonneg _),
    (localMinLevel_lt_zero_and_pos_sInf_boundary hμ hq2 hq hp10 hp6 ha).2.2.2.2.1]

/-- Uniform-in-`n` form of **Lemma 5.8** (`\eqref{Eq-beta1}`, line 1348) when `∀ n, u n ≠ 0`. -/
theorem localBasin_nonvanishing_forall {μ q p a R : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) (hR : 0 < R) {u : ℕ → PlanarKPEnergy}
    (hu_ne : ∀ n, u n ≠ 0) (hu_ball : ∀ n, u n ∈ ballZero (combinedRhoZero μ q p))
    (hu_val : Tendsto (fun n ↦ ‖(u n).val‖) atTop (𝓝 a))
    (hu_E : Tendsto (fun n ↦ combinedEnergy μ q p (u n)) atTop (𝓝 (localMinLevel μ q p a))) :
    ∃ (β₁ : ℝ) (z : ℕ → E₂), 0 < β₁ ∧
      ∀ n, β₁ ≤ ∫ x in ball (z n) R, |(u n).val x| ^ (2 : ℝ) := by
  obtain ⟨β₀, z₀, hβ₀, hev⟩ :=
    localBasin_nonvanishing hμ hq2 hq hp10 hp6 ha hR hu_ball hu_val hu_E
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hind : ∀ M : ℕ, ∀ (β : ℝ) (z : ℕ → E₂), 0 < β →
      (∀ n ≥ M, β ≤ ∫ x in ball (z n) R, |(u n).val x| ^ (2 : ℝ)) →
      ∃ (β₁ : ℝ) (z₁ : ℕ → E₂), 0 < β₁ ∧
        ∀ n, β₁ ≤ ∫ x in ball (z₁ n) R, |(u n).val x| ^ (2 : ℝ) := by
    intro M; induction M with
    | zero => exact fun β z hβ hz ↦ ⟨β, z, hβ, fun n ↦ hz n (Nat.zero_le n)⟩
    | succ M ih =>
      intro β z hβ hz
      obtain ⟨zM, hzM⟩ := exists_ball_integral_sq_pos_of_ne_zero (hu_ne M) hR
      refine ih (min β (∫ x in ball zM R, |(u M).val x| ^ (2 : ℝ)))
        (Function.update z M zM) (lt_min hβ hzM) fun n hn ↦ ?_
      rcases eq_or_lt_of_le hn with rfl | hgt
      · simp [Function.update_self]
      · rw [Function.update_of_ne hgt.ne']
        exact (min_le_left _ _).trans (hz n (Nat.succ_le_of_lt hgt))
  exact hind N β₀ z₀ hβ₀ hN

/-! ### Theorem 1.5 (Part 1): Existence of negative-energy normalized ground state -/

/-- Every normalized solution `(u, lam)` of `combinedNonlin μ q p` on `sphere a` (`0 < a`,
`0 < μ`, `2 < q ≤ p < 6`) has strictly negative Lagrange multiplier `lam < 0` under standard Lean
axioms. -/
theorem neg_of_isNormalizedSolution_combined {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hqp : q ≤ p) (hp6 : p < 6) (ha : 0 < a) {u : PlanarKPEnergy} {lam : ℝ}
    (hsol : IsNormalizedSolution (combinedNonlin μ q p) a u lam) :
    lam < 0 := by
  have hpoh := (mem_combinedPohozaevSet_iff.mp
    (mem_combinedPohozaevSet_of_isNormalizedSolution hq2 hqp hp6 hsol)).2
  rcases (isNormalizedSolution_iff _ _ _ _).mp hsol with ⟨hu_sph, hweak⟩
  have hu_ne := ne_zero_of_mem_sphere ha hu_sph
  have hpair := (isWeakSolution_iff_inner _ _ _).mp hweak u
  rw [homoInner_self, real_inner_self_eq_norm_sq, norm_val_of_mem_sphere ha.le hu_sph,
    combinedNonlin_eq_kpCombinedNonlin, kpCombinedNonlin_self_integral_eq μ 1 hq2 hqp hp6 u,
    one_mul] at hpair
  rw [combinedPohozaev_def] at hpoh
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hrel : lam * a ^ 2 =
      (μ * (q - 6) / (2 * q)) * (∫ z : E₂, |u.val z| ^ q) +
        ((p - 6) / (2 * p)) * ∫ z : E₂, |u.val z| ^ p := by
    have h3poh : homoNormSq u =
        (3 / 2 : ℝ) * ((μ * (q - 2) / q) * (∫ z : E₂, |u.val z| ^ q) +
          ((p - 2) / p) * ∫ z : E₂, |u.val z| ^ p) := by linarith
    have hlam_eq : lam * a ^ 2 =
        homoNormSq u - μ * (∫ z : E₂, |u.val z| ^ q) - ∫ z : E₂, |u.val z| ^ p := by linarith
    rw [hlam_eq, h3poh]; field_simp [hq0.ne', hp0.ne']; ring
  have hneg1 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hμ (sub_neg.mpr (hqp.trans_lt hp6))) (by positivity : 0 < 2 * q))
    (integral_abs_rpow_val_pos hu_ne hq2.le (hqp.trans hp6.le))
  have hneg2 := mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (sub_neg.mpr hp6) (by positivity : 0 < 2 * p))
    (integral_abs_rpow_val_pos hu_ne (hq2.le.trans hqp) hp6.le)
  exact neg_of_mul_neg_left (hrel ▸ add_neg hneg1 hneg2) (sq_nonneg a)

/-- **Theorem 1.5 (Part 1)** (`\label{Th3}`, lines 309--311 & 1362--1370): for every `0 < μ`,
`2 < q < 10 / 3 < p < 6`, and `a ∈ (0, combinedMassThreshold μ q p)`, there exist
`u_a ∈ localBasin μ q p a` and `lam < 0` such that
`combinedEnergy μ q p u_a = localMinLevel μ q p a < 0`,
`IsNormalizedSolution (combinedNonlin μ q p) a u_a lam`, and
`IsNormalizedGroundState (combinedNonlin μ q p) (combinedEnergy μ q p) a u_a` under standard Lean
axioms. -/
theorem exists_local_ground_state_combined {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) :
    ∃ (u_a : PlanarKPEnergy) (lam : ℝ),
      u_a ∈ localBasin μ q p a ∧ lam < 0 ∧
      combinedEnergy μ q p u_a = localMinLevel μ q p a ∧
      combinedEnergy μ q p u_a < 0 ∧
      IsNormalizedSolution (combinedNonlin μ q p) a u_a lam ∧
      IsNormalizedGroundState (combinedNonlin μ q p) (combinedEnergy μ q p) a u_a := by
  have hqp : q ≤ p := by linarith
  have hρ0_pos := combinedRhoZero_pos hμ hq2 hq hp10
  obtain ⟨hne, _, hbdd, _, hm_neg, _⟩ :=
    localMinLevel_lt_zero_and_pos_sInf_boundary hμ hq2 hq hp10 hp6 ha
  have hex_min (n : ℕ) : ∃ u ∈ localBasin μ q p a,
      combinedEnergy μ q p u < localMinLevel μ q p a + 1 / ((n : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image _)
      (by rw [← localMinLevel_def]; exact lt_add_of_pos_right _ hpos)
    exact ⟨u, hu, hlt⟩
  let u : ℕ → PlanarKPEnergy := fun n ↦ (hex_min n).choose
  have hu_mem (n : ℕ) : u n ∈ localBasin μ q p a := (hex_min n).choose_spec.1
  have hu_E_lim : Tendsto (fun n ↦ combinedEnergy μ q p (u n)) atTop
      (𝓝 (localMinLevel μ q p a)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := localMinLevel μ q p a)).add
            tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ by rw [localMinLevel_def]; exact csInf_le hbdd ⟨u n, hu_mem n, rfl⟩)
      (fun n ↦ ((hex_min n).choose_spec.2).le)
  obtain ⟨β₁, z, hβ₁_pos, hz_lb⟩ := localBasin_nonvanishing_forall hμ hq2 hq hp10 hp6 ha one_pos
    (fun n ↦ ne_zero_of_mem_sphere ha.1 (mem_localBasin_iff.mp (hu_mem n)).1)
    (fun n ↦ mem_ballZero_iff.mpr (mem_localBasin_iff.mp (hu_mem n)).2)
    (tendsto_const_nhds.congr fun n ↦
      (norm_val_of_mem_sphere ha.1.le (mem_localBasin_iff.mp (hu_mem n)).1).symm) hu_E_lim
  let v : ℕ → PlanarKPEnergy := fun n ↦ translate (-z n) (u n)
  have hv_mem (n : ℕ) : v n ∈ localBasin μ q p a :=
    mem_localBasin_iff.mpr ⟨translate_mem_sphere (mem_localBasin_iff.mp (hu_mem n)).1 (-z n),
      by simpa [v, homoNorm_translate] using (mem_localBasin_iff.mp (hu_mem n)).2⟩
  have hv_E_lim : Tendsto (fun n ↦ combinedEnergy μ q p (v n)) atTop
      (𝓝 (localMinLevel μ q p a)) :=
    hu_E_lim.congr fun n ↦ (combinedEnergy_translate μ q p (-z n) (u n)).symm
  have hv_ball_lb (n : ℕ) : β₁ ≤ ∫ w in ball (0 : E₂) 1, |(v n).val w| ^ (2 : ℝ) := by
    have hae : (fun w : E₂ ↦ |(v n).val w| ^ (2 : ℝ)) =ᵐ[volume]
        fun w ↦ |(u n).val (w + z n)| ^ (2 : ℝ) :=
      (translate_val_ae (-z n) (u n)).mono fun w hw ↦ by
        dsimp only [v] at hw ⊢; rw [hw, sub_neg_eq_add]
    rw [setIntegral_congr_ae measurableSet_ball (hae.mono fun w hw _ ↦ hw)]
    have hpre : (fun w : E₂ ↦ w + z n) '' ball (0 : E₂) 1 = ball (z n) 1 := by
      ext w; simp [mem_ball, dist_eq_norm, add_comm]
    have hmp := (measurePreserving_add_right (volume : Measure E₂) (z n)).setIntegral_image_emb
      (MeasurableEquiv.addRight (z n)).measurableEmbedding
      (fun x : E₂ ↦ |(u n).val x| ^ (2 : ℝ)) (ball (0 : E₂) 1)
    rw [hpre] at hmp; exact (hz_lb n).trans_eq hmp
  let B₀ : ℝ := Real.sqrt (a ^ 2 + (combinedRhoZero μ q p) ^ 2)
  have hv_norm (n : ℕ) : ‖v n‖ ≤ B₀ := Real.le_sqrt_of_sq_le <| by
    rw [norm_sq_eq_val_sq_add_homoNorm_sq,
      norm_val_of_mem_sphere ha.1.le (mem_localBasin_iff.mp (hv_mem n)).1]
    exact add_le_add le_rfl (sq_le_sq' (by linarith [homoNorm_nonneg (v n), hρ0_pos])
      (mem_localBasin_iff.mp (hv_mem n)).2.le)
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_norm_lpSix_le
  obtain ⟨u_a, φ, hφ, hv_weak, hv_loc, hv_ae, _⟩ :=
    exists_subseq_tendsto_lp_restrict_of_mem_bounded
      (M₆ := ENNReal.ofReal (C₆ * B₀)) ENNReal.ofReal_ne_top v hv_norm
      (fun n ↦ (hC₆ (v n)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hv_norm n) hC₆_pos.le)))
  have hua_ne : u_a ≠ 0 := by
    intro rfl
    have hl2 := hv_loc (ball (0 : E₂) 1) measurableSet_ball isBounded_ball 2
      (by norm_num) (by norm_num)
    have htr := tendsto_integral_rpow_restrict_of_tendsto_eLpNorm (r := 2) le_rfl (by norm_num)
      (K := ball (0 : E₂) 1) (v := fun k ↦ v (φ k)) (w := 0)
      (by simpa [ENNReal.ofReal_ofNat] using hl2)
    have hsq_lim : Tendsto (fun k ↦ ∫ x in ball (0 : E₂) 1, |(v (φ k)).val x| ^ (2 : ℝ))
        atTop (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 2 (Or.inr zero_le_two)).tendsto.comp htr
      rw [Real.zero_rpow two_ne_zero] at hc
      refine hc.congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      rw [← Real.rpow_mul (setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        show (1 / 2 : ℝ) * 2 = 1 by ring, Real.rpow_one]
      refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E₂)] with x hx _
      rw [val_zero, hx, Pi.zero_apply, sub_zero]
    linarith [hβ₁_pos, ge_of_tendsto' hsq_lim fun k ↦ hv_ball_lb (φ k)]
  obtain ⟨hua_in, hua_E_eq, _⟩ := localBasin_minimizing_seq_compact hμ hq2 hq hp10 hp6 ha
    (fun k ↦ hv_mem (φ k)) (hv_E_lim.comp hφ.tendsto_atTop) hv_weak hv_ae hua_ne
  have hgs := isNormalizedGroundState_of_mem_localBasin_eq_localMinLevel hμ hq2 hq hp10 hp6 ha
    hua_in hua_E_eq
  obtain ⟨⟨lam, hsol⟩, _, _⟩ := (isNormalizedGroundState_iff _ _ _ _).mp hgs
  exact ⟨u_a, lam, hua_in, neg_of_isNormalizedSolution_combined hμ hq2 hqp hp6 ha.1 hsol,
    hua_E_eq, hua_E_eq ▸ hm_neg, hsol, hgs⟩

end Papers.arxiv_2506_04967
