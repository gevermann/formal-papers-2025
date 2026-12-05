module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.OperatorCalculus
public import Papers.arxiv_2501_08657.StabilityCounterexampleEstimates
public import Papers.arxiv_2501_08657.StabilityCounterexampleProfiles

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Counterexample to Stability Without Global Lower Semicontinuity

Disproves `Lemma \ref{stability}` of Galise–Ishii (`arXiv:2501.08657`) when the global
condition `LowerSemicontinuous v` is weakened to `LowerSemicontinuousOn v (halfSpacePos N)`,
using the conformal profile and estimates from
`Papers.«arxiv-2501.08657».StabilityCounterexampleProfiles` and
`Papers.«arxiv-2501.08657».StabilityCounterexampleEstimates`.

## Main declarations

* `Papers.«arxiv-2501.08657».erratum_stability_witness`: concrete two-dimensional witness tuple
  `(stabilityCeLimit, stabilityCeApprox, stabilityCeRhs)` satisfying all half-space hypotheses of
  `Lemma \ref{stability}` while failing `IsViscositySupersol`.
* `Papers.«arxiv-2501.08657».erratum_stability_eps_disproof`,
  `Papers.«arxiv-2501.08657».erratum_stability_disproof`,
  `Papers.«arxiv-2501.08657».erratum_stability_le_disproof`: formal disproofs of the continuous
  and sequential forms of `Lemma \ref{stability}` under `LowerSemicontinuousOn v (halfSpacePos N)`.

## Source correspondence

Disproves the literal hypothesis $v \in LSC(\mathbb{R}^N_+) \cap \mathcal{S}$ in
`arXiv:2501.08657` (`main.tex`): Appendix A (`Lemma \ref{stability}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Disproof of `Lemma \ref{stability}` without global lower semicontinuity -/

section StabilityDisproof

private lemma not_isViscositySupersol_stabilityCeLimit :
    ¬ IsViscositySupersol (.max 2) (1 / 4) (halfSpacePos 2) (fun _ y ↦ y ^ (2 : ℝ))
        stabilityCeLimit := by
  intro hvis
  let x₀ : EuclideanSpace ℝ (Fin 2) := eLast 2
  have hx₀ : x₀ ∈ halfSpacePos 2 := eLast_mem_halfSpacePos (by norm_num)
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hball : Metric.ball x₀ (1 / 2) ⊆ halfSpacePos 2 :=
    ball_subset_halfSpacePos (by rw [lastCoord_eLast (by norm_num)]; norm_num)
  have hineq := hvis.2.2 x₀ hx₀ (1 / 2) hr hball (fun _ ↦ 0) contDiffOn_const
    (stabilityCeLimit_eq_zero_of_mem hx₀).symm (fun x _ ↦ stabilityCeLimit_nonneg x)
  have hpatch : patchOnBall stabilityCeLimit (fun _ ↦ 0) x₀ (1 / 2) = stabilityCeLimit := by
    ext y
    by_cases hy : y ∈ Metric.ball x₀ (1 / 2)
    · rw [patchOnBall_of_mem _ _ hy, stabilityCeLimit_eq_zero_of_mem (hball hy)]
    · rw [patchOnBall_of_notMem _ _ hy]
  dsimp only at hineq
  rw [hpatch, stabilityCeLimit_eq_zero_of_mem hx₀, Real.zero_rpow (by norm_num), add_zero] at hineq
  have hquad : HasQuadDiffAt stabilityCeLimit x₀ (1 / 2) 0 := by
    refine ⟨hr, le_rfl, fun h hh ↦ ?_⟩
    have hp : x₀ + h ∈ Metric.ball x₀ (1 / 2) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hh
    have hm : x₀ - h ∈ Metric.ball x₀ (1 / 2) := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hh
    rw [stabilityCeLimit_eq_zero_of_mem (hball hp), stabilityCeLimit_eq_zero_of_mem (hball hm),
      stabilityCeLimit_eq_zero_of_mem hx₀]
    norm_num
  let ξ₀ : TauCeti.finiteOrthonormalFrame ℝ 2 2 :=
    TauCeti.finiteOrthonormalFrame.standard ℝ le_rfl
  have hframe_le := frameSumOp_le_truncFracOpMax (by norm_num) (by norm_num)
    memGrowthSpace_stabilityCeLimit hx₀ hquad ξ₀
  have hdir0 : dirFracOp (1 / 4) (frameVec ξ₀ 0) stabilityCeLimit x₀ = 0 := by
    have hzero : secondDiffIntegrand (1 / 4) (frameVec ξ₀ 0) stabilityCeLimit x₀ = 0 := by
      ext τ; simp only [Pi.zero_apply]
      by_cases hτ : τ = 0
      · subst hτ
        rw [secondDiffIntegrand_def, zero_smul, add_zero, sub_zero, two_mul, sub_self, zero_div]
      · have hx_p : (x₀ + τ • frameVec ξ₀ 0) 0 ≠ 0 := by
          simp [x₀, ξ₀, frameVec_def, eLast_def,
            TauCeti.finiteOrthonormalFrame.coe_standard, hτ]
        have hx_m : (x₀ - τ • frameVec ξ₀ 0) 0 ≠ 0 := by
          simp [x₀, ξ₀, frameVec_def, eLast_def,
            TauCeti.finiteOrthonormalFrame.coe_standard, hτ]
        have hv_p : stabilityCeLimit (x₀ + τ • frameVec ξ₀ 0) = 0 := by
          rw [stabilityCeLimit_apply]; split_ifs with h
          · exact absurd h hx_p
          · rfl
        have hv_m : stabilityCeLimit (x₀ - τ • frameVec ξ₀ 0) = 0 := by
          rw [stabilityCeLimit_apply]; split_ifs with h
          · exact absurd h hx_m
          · rfl
        rw [secondDiffIntegrand_def, hv_p, hv_m, stabilityCeLimit_eq_zero_of_mem hx₀]; norm_num
    rw [dirFracOp_def, hzero]; simp
  have hint1 := integrableOn_secondDiffIntegrand (by norm_num) (by norm_num)
    memGrowthSpace_stabilityCeLimit hx₀ hquad (norm_frameVec ξ₀ 1)
  have hdir1_pos : 0 < dirFracOp (1 / 4) (frameVec ξ₀ 1) stabilityCeLimit x₀ := by
    have hnonneg : ∀ᵐ τ ∂volume.restrict (Set.Ioi (0 : ℝ)),
        0 ≤ secondDiffIntegrand (1 / 4) (frameVec ξ₀ 1) stabilityCeLimit x₀ τ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      rw [secondDiffIntegrand_def, stabilityCeLimit_eq_zero_of_mem hx₀, mul_zero, sub_zero]
      exact div_nonneg (add_nonneg (stabilityCeLimit_nonneg _) (stabilityCeLimit_nonneg _))
        (Real.rpow_nonneg hτ.le _)
    have hsub : Set.Icc (11 / 4 : ℝ) (13 / 4) ⊆ Set.Ioi 0 :=
      fun _ hτ ↦ lt_of_lt_of_le (by norm_num) hτ.1
    have hmono := setIntegral_mono_set hint1 hnonneg hsub.eventuallySubset
    let c_pos : ℝ := Real.smoothTransition (15 / 16) / (4 : ℝ) ^ (3 / 2 : ℝ)
    have hc_pos : 0 < c_pos :=
      div_pos (Real.smoothTransition.pos_of_pos (by norm_num))
        (Real.rpow_pos_of_pos (by norm_num) _)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ c_pos) (Set.Icc (11 / 4) (13 / 4)) :=
      integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hle_icc : ∫ _ in Set.Icc (11 / 4 : ℝ) (13 / 4), c_pos ≤
        ∫ τ in Set.Icc (11 / 4 : ℝ) (13 / 4),
          secondDiffIntegrand (1 / 4) (frameVec ξ₀ 1) stabilityCeLimit x₀ τ := by
      refine setIntegral_mono_on hconst_int (hint1.mono_set hsub) measurableSet_Icc fun τ hτ ↦ ?_
      have he1_0 : (x₀ + τ • frameVec ξ₀ 1) 0 = 0 := by
        simp [x₀, ξ₀, frameVec_def, eLast_def, TauCeti.finiteOrthonormalFrame.coe_standard]
      have he1_1p : (x₀ + τ • frameVec ξ₀ 1) 1 = 1 + τ := by
        simp [x₀, ξ₀, frameVec_def, eLast_def, TauCeti.finiteOrthonormalFrame.coe_standard]
      have hm1_0 : (x₀ - τ • frameVec ξ₀ 1) 0 = 0 := by
        simp [x₀, ξ₀, frameVec_def, eLast_def, TauCeti.finiteOrthonormalFrame.coe_standard]
      have hm1_1m : (x₀ - τ • frameVec ξ₀ 1) 1 = 1 - τ := by
        simp [x₀, ξ₀, frameVec_def, eLast_def, TauCeti.finiteOrthonormalFrame.coe_standard]
      have hvp : stabilityCeLimit (x₀ + τ • frameVec ξ₀ 1) = 0 := by
        rw [stabilityCeLimit_apply, ite_eq_left_of_eq_true _ _ (eq_true he1_0), he1_1p]
        exact chi1D_eq_zero_of_ge_neg_one (by linarith [hτ.1])
      have hvm : stabilityCeLimit (x₀ - τ • frameVec ξ₀ 1) = chi1D (1 - τ) := by
        rw [stabilityCeLimit_apply, ite_eq_left_of_eq_true _ _ (eq_true hm1_0), hm1_1m]
      have hchi_ge : Real.smoothTransition (15 / 16) ≤ chi1D (1 - τ) := by
        rw [chi1D_apply]
        exact Real.smoothTransition.monotone (by nlinarith [hτ.1, hτ.2])
      rw [secondDiffIntegrand_def, hvp, hvm, stabilityCeLimit_eq_zero_of_mem hx₀, zero_add,
        mul_zero, sub_zero, show 1 + 2 * (1 / 4 : ℝ) = 3 / 2 by norm_num]
      exact div_le_div₀ (chi1D_nonneg _) hchi_ge
        (Real.rpow_pos_of_pos (by linarith [hτ.1]) _)
        (Real.rpow_le_rpow (by linarith [hτ.1]) (by linarith [hτ.2]) (by norm_num))
    have hconst_val : ∫ _ in Set.Icc (11 / 4 : ℝ) (13 / 4), c_pos = (1 / 2) * c_pos := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    rw [dirFracOp_def]
    exact mul_pos (fracConst_pos (by norm_num) (by norm_num)) (by linarith)
  have hsum_pos : 0 < frameSumOp (1 / 4) ξ₀ stabilityCeLimit x₀ := by
    rw [frameSumOp_def, Fin.sum_univ_two, hdir0, zero_add]; exact hdir1_pos
  rw [truncFracOp_max] at hineq; linarith

/-- Explicit two-dimensional counterexample witness `(stabilityCeLimit, stabilityCeApprox,
stabilityCeRhs)` for $\mathcal{I}^+_2$, $s = 1/4$, $q = 2$: satisfies all half-space
hypotheses of `Lemma \ref{stability}` while `stabilityCeLimit` fails to be a viscosity
supersolution. -/
theorem erratum_stability_witness :
    MemGrowthSpace (1 / 4) stabilityCeLimit ∧
    LowerSemicontinuousOn stabilityCeLimit (halfSpacePos 2) ∧
    (∀ x, 0 ≤ stabilityCeLimit x) ∧
    (∀ x ∈ halfSpacePos 2, stabilityCeLimit x = 0) ∧
    (∀ ε > 0, IsViscositySupersol (.max 2) (1 / 4) (halfSpacePos 2)
      (fun x y ↦ y ^ (2 : ℝ) - stabilityCeRhs ε x) (stabilityCeApprox ε)) ∧
    (∀ ε > 0, LowerSemicontinuous (stabilityCeApprox ε)) ∧
    (∀ ε > 0, ∀ x, stabilityCeLimit x < stabilityCeApprox ε x) ∧
    (∀ x, Tendsto (fun ε ↦ stabilityCeApprox ε x) (𝓝[>] 0) (𝓝 (stabilityCeLimit x))) ∧
    (∀ η > 0, ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ∀ x ∈ halfSpacePos 2,
      |stabilityCeRhs ε x| < η) ∧
    ¬ IsViscositySupersol (.max 2) (1 / 4) (halfSpacePos 2) (fun _ y ↦ y ^ (2 : ℝ))
      stabilityCeLimit :=
  ⟨memGrowthSpace_stabilityCeLimit,
    lowerSemicontinuousOn_stabilityCeLimit,
    stabilityCeLimit_nonneg,
    fun _ hx ↦ stabilityCeLimit_eq_zero_of_mem hx,
    fun _ hε ↦ stabilityCeApprox_isViscositySupersol hε,
    fun ε _ ↦ (contDiff_stabilityCeApprox ε).continuous.lowerSemicontinuous,
    fun _ hε x ↦ stabilityCeLimit_lt_stabilityCeApprox hε x,
    tendsto_stabilityCeApprox,
    stabilityCeRhs_tendsto_zero,
    not_isViscositySupersol_stabilityCeLimit⟩

/-- Formal disproof of the continuous-parameter stability lemma (`Lemma \ref{stability}`) when
global `LowerSemicontinuous v` is weakened to `LowerSemicontinuousOn v (halfSpacePos N)`. -/
theorem erratum_stability_eps_disproof :
    ¬ (∀ {N : ℕ}, 2 ≤ N → ∀ (op : TruncLapKind), 1 ≤ op.rank → op.rank ≤ N →
      ∀ {s q : ℝ}, 0 < s → s < 1 → 0 < q →
      ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ},
      MemGrowthSpace s v → LowerSemicontinuousOn v (halfSpacePos N) →
      ∀ {C : ℝ}, 0 < C → (∀ x, -C ≤ v x) →
      ∀ (vEps gEps : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ ε > 0, IsViscositySupersol op s (halfSpacePos N)
        (fun x y ↦ y ^ q - gEps ε x) (vEps ε)) →
      (∀ ε > 0, LowerSemicontinuous (vEps ε)) →
      (∀ ε > 0, ∀ x, v x < vEps ε x) →
      (∀ x, Tendsto (fun ε ↦ vEps ε x) (𝓝[>] 0) (𝓝 (v x))) →
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ halfSpacePos N →
        ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ∀ x ∈ K, |gEps ε x| < η) →
      IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) v) := by
  intro hstab
  have hvis := hstab le_rfl (.max 2) (by decide) (by decide) (s := 1 / 4) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (v := stabilityCeLimit)
    memGrowthSpace_stabilityCeLimit lowerSemicontinuousOn_stabilityCeLimit (C := 1) zero_lt_one
    (fun x ↦ by linarith [stabilityCeLimit_nonneg x])
    stabilityCeApprox stabilityCeRhs
    (fun ε hε ↦ stabilityCeApprox_isViscositySupersol hε)
    (fun ε _ ↦ (contDiff_stabilityCeApprox ε).continuous.lowerSemicontinuous)
    (fun ε hε x ↦ stabilityCeLimit_lt_stabilityCeApprox hε x)
    tendsto_stabilityCeApprox
    (fun K _ hK η hη ↦ by
      obtain ⟨δ, hδ, hbd⟩ := stabilityCeRhs_tendsto_zero η hη
      exact ⟨δ, hδ, fun ε hε x hx ↦ hbd ε hε x (hK hx)⟩)
  exact not_isViscositySupersol_stabilityCeLimit hvis

/-- Formal disproof of the sequential stability lemma (`Lemma \ref{stability}`) when global
`LowerSemicontinuous v` is weakened to `LowerSemicontinuousOn v (halfSpacePos N)`. -/
theorem erratum_stability_disproof :
    ¬ (∀ {N : ℕ}, 2 ≤ N → ∀ (op : TruncLapKind), 1 ≤ op.rank → op.rank ≤ N →
      ∀ {s q : ℝ}, 0 < s → s < 1 → 0 < q →
      ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ},
      MemGrowthSpace s v → LowerSemicontinuousOn v (halfSpacePos N) →
      ∀ {C : ℝ}, 0 < C → (∀ x, -C ≤ v x) →
      ∀ (vSeq gSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ n, IsViscositySupersol op s (halfSpacePos N)
        (fun x y ↦ y ^ q - gSeq n x) (vSeq n)) →
      (∀ n, LowerSemicontinuous (vSeq n)) →
      (∀ n x, v x < vSeq n x) →
      (∀ x, Tendsto (fun n ↦ vSeq n x) atTop (𝓝 (v x))) →
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ halfSpacePos N →
        ∀ η > 0, ∃ N₀, ∀ n ≥ N₀, ∀ x ∈ K, |gSeq n x| < η) →
      IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) v) := by
  intro hstab
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ by dsimp only [εSeq]; positivity
  have hε_lim : Tendsto εSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hε_pos)
  have hvis := hstab le_rfl (.max 2) (by decide) (by decide) (s := 1 / 4) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (v := stabilityCeLimit)
    memGrowthSpace_stabilityCeLimit lowerSemicontinuousOn_stabilityCeLimit (C := 1) zero_lt_one
    (fun x ↦ by linarith [stabilityCeLimit_nonneg x])
    (fun n ↦ stabilityCeApprox (εSeq n)) (fun n ↦ stabilityCeRhs (εSeq n))
    (fun n ↦ stabilityCeApprox_isViscositySupersol (hε_pos n))
    (fun n ↦ (contDiff_stabilityCeApprox (εSeq n)).continuous.lowerSemicontinuous)
    (fun n x ↦ stabilityCeLimit_lt_stabilityCeApprox (hε_pos n) x)
    (fun x ↦ (tendsto_stabilityCeApprox x).comp hε_lim)
    (fun K _ hK η hη ↦ by
      obtain ⟨δ, hδ, hbd⟩ := stabilityCeRhs_tendsto_zero η hη
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
      refine ⟨N₀, fun n hn x hx ↦ hbd (εSeq n) ⟨hε_pos n, ?_⟩ x (hK hx)⟩
      have h_gt : 1 / δ < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN₀ (by linarith [Nat.cast_le (α := ℝ).mpr hn])
      dsimp only [εSeq]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      exact (div_lt_iff₀ hδ).mp h_gt |> fun h ↦ by linarith)
  exact not_isViscositySupersol_stabilityCeLimit hvis

/-- Formal disproof of the sequential stability lemma with nonstrict monotonicity `v ≤ vSeq n`
when global `LowerSemicontinuous v` is weakened to `LowerSemicontinuousOn v (halfSpacePos N)`. -/
theorem erratum_stability_le_disproof :
    ¬ (∀ {N : ℕ}, 2 ≤ N → ∀ (op : TruncLapKind), 1 ≤ op.rank → op.rank ≤ N →
      ∀ {s q : ℝ}, 0 < s → s < 1 → 0 < q →
      ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ},
      MemGrowthSpace s v → LowerSemicontinuousOn v (halfSpacePos N) →
      ∀ {C : ℝ}, 0 < C → (∀ x, -C ≤ v x) →
      ∀ (vSeq gSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ n, IsViscositySupersol op s (halfSpacePos N)
        (fun x y ↦ y ^ q - gSeq n x) (vSeq n)) →
      (∀ n, LowerSemicontinuous (vSeq n)) →
      (∀ n x, v x ≤ vSeq n x) →
      (∀ x, Tendsto (fun n ↦ vSeq n x) atTop (𝓝 (v x))) →
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ halfSpacePos N →
        ∀ η > 0, ∃ N₀, ∀ n ≥ N₀, ∀ x ∈ K, |gSeq n x| < η) →
      IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) v) := by
  exact fun hstab ↦ erratum_stability_disproof fun {_N} hN op hk₀ hkN {_s _q} hs₀ hs₁ hq {_v}
    hvS hvLSC {_C} hC hbdd vSeq gSeq hvSeq_vis hvSeq_lsc hvSeq_gt hvSeq_lim hg_lim ↦
    hstab hN op hk₀ hkN hs₀ hs₁ hq hvS hvLSC hC hbdd vSeq gSeq hvSeq_vis hvSeq_lsc
      (fun n x ↦ (hvSeq_gt n x).le) hvSeq_lim hg_lim

end StabilityDisproof

end Papers.arxiv_2501_08657

end
