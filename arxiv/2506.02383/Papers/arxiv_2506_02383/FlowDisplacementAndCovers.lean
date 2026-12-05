module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02383.ChartFlowEstimates
public import TauCeti.Dynamics.Flow.ClosedOrbit

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity

/-!
# Flow Displacement Bounds, Closed Orbit Periods, and Regular Covers

Proves global exponential Gronwall bounds on flow distances, local linear upper and lower bounds
for flow displacements, uniform positive lower bounds on closed-orbit periods, and finite
Lipschitz model-ball covers of compact subsets of the regular locus.

## Main declarations

- `Papers.arxiv_2506_02383.exists_exp_dist_flowOfVecField_bound`: exponential Gronwall bound
  `dist (φ_s x) (φ_s y) ≤ C * exp (L * |s|) * dist x y` for all `x, y : M` and `s : ℝ`.
- `Papers.arxiv_2506_02383.exists_local_displacement_bounds_flowOfVecField`: local linear upper
  and lower bounds `c * |t| * ‖X z‖ ≤ dist z (φ_t z) ≤ C * |t| * ‖X z‖` for small `|t|`.
- `Papers.arxiv_2506_02383.exists_pos_le_closedOrbit_period`: uniform positive lower bound on
  periods of closed orbits of a $C^1$ vector field on a closed Riemannian manifold.
- `Papers.arxiv_2506_02383.exists_finite_model_ball_cover`: finite Lipschitz model-ball cover of
  any compact subset `K ⊆ M^*` inside `M^*` with positive lower bound on `‖X‖`.

## Source correspondence

Corresponds to `Rescaled_topological_entropy_arXiv1.tex`
(`arXiv:2506.02383v1`), Section 2.3 and the chart-cover construction in Lemma `\label{perseguido}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

section FlowDisplacementAndCovers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [CompactSpace M]

private lemma exists_forward_exp_dist_flowOfVecField_bound (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ (C L : ℝ), 1 ≤ C ∧ 0 ≤ L ∧
      ∀ (x y : M) (s : ℝ), 0 ≤ s →
        dist (flowOfVecField X hv s x) (flowOfVecField X hv s y) ≤
          C * Real.exp (L * s) * dist x y := by
  obtain ⟨τ₀, C₁, L₀, hτ₀, hC₁, hL₀, hdist_step, _⟩ :=
    exists_chart_step_flowOfVecField_bounds X hv
  let φ := flowOfVecField X hv
  set K_step := C₁ * Real.exp (L₀ * τ₀)
  have hK_step : 1 ≤ K_step := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C₁ * Real.exp (L₀ * τ₀) :=
          mul_le_mul hC₁ (Real.one_le_exp (mul_nonneg hL₀ hτ₀.le)) zero_le_one
            (zero_le_one.trans hC₁)
  have hK_pos : 0 < K_step := zero_lt_one.trans_le hK_step
  set L := Real.log K_step / τ₀
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg hK_step) hτ₀.le
  refine ⟨K_step, L, hK_step, hL, fun x y s hs ↦ ?_⟩
  set k := Nat.floor (s / τ₀)
  have hk_le : (k : ℝ) * τ₀ ≤ s := (le_div_iff₀ hτ₀).mp (Nat.floor_le (div_nonneg hs hτ₀.le))
  set r := s - (k : ℝ) * τ₀
  have hr0 : 0 ≤ r := sub_nonneg.mpr hk_le
  have hrτ : r ≤ τ₀ := by
    have hs_lt : s < ((k : ℝ) + 1) * τ₀ :=
      (div_lt_iff₀ hτ₀).mp (Nat.lt_floor_add_one (s / τ₀))
    dsimp only [r]; linarith
  have hs_decomp : (k : ℝ) * τ₀ + r = s := add_sub_cancel _ _
  have hsmall : ∀ a b : M, dist a b < τ₀ / K_step ^ (k + 1) →
      dist (φ s a) (φ s b) ≤ K_step ^ (k + 1) * dist a b := by
    intro a b hab
    have hind : ∀ (m : ℕ), m ≤ k + 1 →
        dist (φ ((m : ℝ) * τ₀) a) (φ ((m : ℝ) * τ₀) b) ≤ K_step ^ m * dist a b := by
      intro m
      induction m with
      | zero => intro _; simp [φ]
      | succ m ih =>
        intro hm
        have hm_le : m ≤ k + 1 := Nat.le_of_succ_le hm
        have hprev := ih hm_le
        have hlt_τ₀ : dist (φ ((m : ℝ) * τ₀) a) (φ ((m : ℝ) * τ₀) b) < τ₀ := by
          have hpow_le : K_step ^ m ≤ K_step ^ (k + 1) :=
            pow_le_pow_right₀ hK_step hm_le
          calc dist (φ ((m : ℝ) * τ₀) a) (φ ((m : ℝ) * τ₀) b)
              ≤ K_step ^ m * dist a b := hprev
            _ ≤ K_step ^ (k + 1) * dist a b := by gcongr
            _ < K_step ^ (k + 1) * (τ₀ / K_step ^ (k + 1)) := by
                gcongr
            _ = τ₀ := mul_div_cancel₀ _ (pow_pos hK_pos _).ne'
        have heq_m : ((m + 1 : ℕ) : ℝ) * τ₀ = τ₀ + (m : ℝ) * τ₀ := by push_cast; ring
        rw [heq_m, Flow.map_add, Flow.map_add]
        calc dist (φ τ₀ (φ ((m : ℝ) * τ₀) a)) (φ τ₀ (φ ((m : ℝ) * τ₀) b))
            ≤ C₁ * Real.exp (L₀ * τ₀) *
                dist (φ ((m : ℝ) * τ₀) a) (φ ((m : ℝ) * τ₀) b) :=
              hdist_step _ _ τ₀ hτ₀.le le_rfl hlt_τ₀
          _ = K_step * dist (φ ((m : ℝ) * τ₀) a) (φ ((m : ℝ) * τ₀) b) := rfl
          _ ≤ K_step * (K_step ^ m * dist a b) :=
              mul_le_mul_of_nonneg_left hprev hK_pos.le
          _ = K_step ^ (m + 1) * dist a b := by rw [pow_succ']; ring
    have hk_step := hind k (Nat.le_succ k)
    have hlt_τ₀ : dist (φ ((k : ℝ) * τ₀) a) (φ ((k : ℝ) * τ₀) b) < τ₀ := by
      have hpow_le : K_step ^ k ≤ K_step ^ (k + 1) := pow_le_pow_right₀ hK_step (Nat.le_succ k)
      calc dist (φ ((k : ℝ) * τ₀) a) (φ ((k : ℝ) * τ₀) b)
          ≤ K_step ^ k * dist a b := hk_step
        _ ≤ K_step ^ (k + 1) * dist a b := by gcongr
        _ < K_step ^ (k + 1) * (τ₀ / K_step ^ (k + 1)) := by gcongr
        _ = τ₀ := mul_div_cancel₀ _ (pow_pos hK_pos _).ne'
    have hfinal : dist (φ s a) (φ s b) ≤ K_step ^ (k + 1) * dist a b := by
      rw [← hs_decomp, add_comm, Flow.map_add, Flow.map_add]
      calc dist (φ r (φ ((k : ℝ) * τ₀) a)) (φ r (φ ((k : ℝ) * τ₀) b))
          ≤ C₁ * Real.exp (L₀ * r) * dist (φ ((k : ℝ) * τ₀) a) (φ ((k : ℝ) * τ₀) b) :=
            hdist_step _ _ r hr0 hrτ hlt_τ₀
        _ ≤ K_step * (K_step ^ k * dist a b) := by
            have h1 : C₁ * Real.exp (L₀ * r) ≤ K_step := by
              dsimp only [K_step]; gcongr
            exact mul_le_mul h1 hk_step dist_nonneg (zero_le_one.trans hK_step)
        _ = K_step ^ (k + 1) * dist a b := by rw [pow_succ']; ring
    exact hfinal
  have hglobal_pow : dist (φ s x) (φ s y) ≤ K_step ^ (k + 1) * dist x y := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨γ, hγ0, hγ1, hγ_sm, hγ_len⟩ :=
      TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt I
        (lt_add_of_pos_right (dist x y) (div_pos hε (pow_pos hK_pos (k + 1))))
    have hunif : UniformContinuousOn γ (Icc 0 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hγ_sm.continuousOn
    obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuousOn_iff.mp hunif
      (τ₀ / K_step ^ (k + 1)) (div_pos hτ₀ (pow_pos hK_pos (k + 1)))
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < m := (div_pos zero_lt_one hη).trans hm
      exact_mod_cast this
    have hm_real : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hinv_lt : (1 : ℝ) / m < η := (div_lt_iff₀' hm_real).mpr ((div_lt_iff₀ hη).mp hm)
    let pts : ℕ → ℝ := fun j ↦ (j : ℝ) / m
    have hpts_mem : ∀ j ≤ m, pts j ∈ Icc (0 : ℝ) 1 := by
      intro j hj
      refine ⟨div_nonneg (Nat.cast_nonneg j) hm_real.le, (div_le_one hm_real).mpr ?_⟩
      exact_mod_cast hj
    have hpts_mono : Monotone pts := fun a b hab ↦
      div_le_div_of_nonneg_right (by exact_mod_cast hab) hm_real.le
    have hlen_sum : ∀ j ≤ m,
        Manifold.pathELength I γ 0 (pts j) =
          ∑ l ∈ Finset.range j, Manifold.pathELength I γ (pts l) (pts (l + 1)) := by
      intro j
      induction j with
      | zero => intro _; simp [pts]
      | succ j ih =>
        intro hj
        have h0_le : (0 : ℝ) ≤ pts j := by simpa [pts] using hpts_mono (Nat.zero_le j)
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj),
          ← Manifold.pathELength_add h0_le (hpts_mono (Nat.le_succ j))]
    have htele : ∀ j : ℕ,
        dist (φ s (γ (pts 0))) (φ s (γ (pts j))) ≤
          ∑ l ∈ Finset.range j, dist (φ s (γ (pts l))) (φ s (γ (pts (l + 1)))) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ]
        exact (dist_triangle _ (φ s (γ (pts j))) _).trans (by gcongr)
    have hseg_bound : ∀ l ∈ Finset.range m,
        dist (φ s (γ (pts l))) (φ s (γ (pts (l + 1)))) ≤
          K_step ^ (k + 1) * (Manifold.pathELength I γ (pts l) (pts (l + 1))).toReal := by
      intro l hl
      have hl_lt : l < m := Finset.mem_range.mp hl
      have hsub_dist : dist (pts (l + 1)) (pts l) < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hpts_mono (Nat.le_succ l)))]
        have hdiff : pts (l + 1) - pts l = 1 / (m : ℝ) := by
          dsimp only [pts]; push_cast; ring
        rwa [hdiff]
      have hd_small : dist (γ (pts l)) (γ (pts (l + 1))) < τ₀ / K_step ^ (k + 1) := by
        rw [dist_comm]
        exact hη_dist _ (hpts_mem (l + 1) (Nat.succ_le_of_lt hl_lt))
          _ (hpts_mem l hl_lt.le) hsub_dist
      have hlen_l : Manifold.pathELength I γ (pts l) (pts (l + 1)) ≠ ⊤ := by
        have hle1 : Manifold.pathELength I γ (pts l) (pts (l + 1)) ≤
            Manifold.pathELength I γ 0 1 :=
          Manifold.pathELength_mono (hpts_mem l hl_lt.le).1
            (hpts_mem (l + 1) (Nat.succ_le_of_lt hl_lt)).2
        exact (hle1.trans_lt (hγ_len.trans_le le_top)).ne
      have hdist_len : dist (γ (pts l)) (γ (pts (l + 1))) ≤
          (Manifold.pathELength I γ (pts l) (pts (l + 1))).toReal :=
        TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength I
          (hγ_sm.mono (Icc_subset_Icc (hpts_mem l hl_lt.le).1
            (hpts_mem (l + 1) (Nat.succ_le_of_lt hl_lt)).2))
          rfl rfl (hpts_mono (Nat.le_succ l)) hlen_l
      exact (hsmall _ _ hd_small).trans
        (mul_le_mul_of_nonneg_left hdist_len (pow_nonneg hK_pos.le _))
    have hpts0 : pts 0 = 0 := by simp [pts]
    have hptsm : pts m = 1 := by dsimp only [pts]; exact div_self hm_real.ne'
    have htot_sum :
        (∑ l ∈ Finset.range m, (Manifold.pathELength I γ (pts l) (pts (l + 1))).toReal) =
          (Manifold.pathELength I γ 0 1).toReal := by
      have hfin_l : ∀ l ∈ Finset.range m,
          Manifold.pathELength I γ (pts l) (pts (l + 1)) ≠ ⊤ := by
        intro l hl
        have hl_lt : l < m := Finset.mem_range.mp hl
        have hle1 : Manifold.pathELength I γ (pts l) (pts (l + 1)) ≤
            Manifold.pathELength I γ 0 1 :=
          Manifold.pathELength_mono (hpts_mem l hl_lt.le).1
            (hpts_mem (l + 1) (Nat.succ_le_of_lt hl_lt)).2
        exact (hle1.trans_lt (hγ_len.trans_le le_top)).ne
      rw [← ENNReal.toReal_sum hfin_l, ← hlen_sum m le_rfl, hptsm]
    have hlen_real : (Manifold.pathELength I γ 0 1).toReal ≤
        dist x y + ε / K_step ^ (k + 1) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hγ_len.le
    calc dist (φ s x) (φ s y) = dist (φ s (γ (pts 0))) (φ s (γ (pts m))) := by
          rw [hpts0, hptsm, hγ0, hγ1]
      _ ≤ ∑ l ∈ Finset.range m, dist (φ s (γ (pts l))) (φ s (γ (pts (l + 1)))) := htele m
      _ ≤ ∑ l ∈ Finset.range m,
            K_step ^ (k + 1) * (Manifold.pathELength I γ (pts l) (pts (l + 1))).toReal :=
          Finset.sum_le_sum hseg_bound
      _ = K_step ^ (k + 1) *
            ∑ l ∈ Finset.range m, (Manifold.pathELength I γ (pts l) (pts (l + 1))).toReal := by
          rw [← Finset.mul_sum]
      _ = K_step ^ (k + 1) * (Manifold.pathELength I γ 0 1).toReal := by rw [htot_sum]
      _ ≤ K_step ^ (k + 1) * (dist x y + ε / K_step ^ (k + 1)) := by gcongr
      _ = K_step ^ (k + 1) * dist x y + ε := by
          rw [mul_add, mul_div_cancel₀ _ (pow_pos hK_pos _).ne']
  have hK_eq : K_step = Real.exp (Real.log K_step) := (Real.exp_log hK_pos).symm
  have hKpow : K_step ^ k = Real.exp ((k : ℝ) * Real.log K_step) := by
    conv_lhs => rw [hK_eq]
    rw [← Real.exp_nat_mul]
  have hpow : K_step ^ (k + 1) = K_step * Real.exp ((k : ℝ) * Real.log K_step) := by
    rw [pow_succ', hKpow]
  have hk_bound : (k : ℝ) * Real.log K_step ≤ L * s := by
    calc (k : ℝ) * Real.log K_step = ((k : ℝ) * τ₀) * L := by
          dsimp only [L]; field_simp
      _ ≤ s * L := by gcongr
      _ = L * s := by ring
  calc dist (φ s x) (φ s y) ≤ K_step ^ (k + 1) * dist x y := hglobal_pow
    _ = K_step * Real.exp ((k : ℝ) * Real.log K_step) * dist x y := by rw [hpow]
    _ ≤ K_step * Real.exp (L * s) * dist x y := by gcongr

/-- **Exponential Gronwall flow-distance bound**: for every $C^1$ vector field `X` on a closed
Riemannian manifold `M`, there exist constants `C ≥ 1` and `L ≥ 0` such that
`dist (φ_s x) (φ_s y) ≤ C * exp (L * |s|) * dist x y` for all `x, y : M` and `s : ℝ`. -/
theorem exists_exp_dist_flowOfVecField_bound (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ (C L : ℝ), 1 ≤ C ∧ 0 ≤ L ∧
      ∀ (x y : M) (s : ℝ),
        dist (flowOfVecField X hv s x) (flowOfVecField X hv s y) ≤
          C * Real.exp (L * |s|) * dist x y := by
  have hnegX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, (-X) y⟩ : TangentBundle I M)) :=
    hv.neg_section
  obtain ⟨C₁, L₁, hC₁, hL₁, hfwd⟩ := exists_forward_exp_dist_flowOfVecField_bound X hv
  obtain ⟨C₂, L₂, hC₂, hL₂, hbwd⟩ := exists_forward_exp_dist_flowOfVecField_bound (-X) hnegX
  set C := max C₁ C₂
  set L := max L₁ L₂
  refine ⟨C, L, hC₁.trans (le_max_left _ _), hL₁.trans (le_max_left _ _), fun x y s ↦ ?_⟩
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    calc dist (flowOfVecField X hv s x) (flowOfVecField X hv s y)
        ≤ C₁ * Real.exp (L₁ * s) * dist x y := hfwd x y s hs
      _ ≤ C * Real.exp (L * s) * dist x y := by
          gcongr
          · exact le_max_left C₁ C₂
          · exact le_max_left L₁ L₂
  · rw [abs_of_nonpos hs]
    have h1 := hbwd x y (-s) (neg_nonneg.mpr hs)
    rw [flowOfVecField_neg_eq X hv hnegX (-s) x, flowOfVecField_neg_eq X hv hnegX (-s) y,
      neg_neg] at h1
    calc dist (flowOfVecField X hv s x) (flowOfVecField X hv s y)
        ≤ C₂ * Real.exp (L₂ * (-s)) * dist x y := h1
      _ ≤ C * Real.exp (L * (-s)) * dist x y := by
          gcongr
          · exact le_max_right C₁ C₂
          · exact neg_nonneg.mpr hs
          · exact le_max_right L₁ L₂

/-- **Local flow displacement upper and lower bounds**: for every $C^1$ vector field `X` on a
closed Riemannian manifold `M`, there exist `τ₀ > 0`, `c_low > 0`, and `C_high > 0` such that
`c_low * |t| * ‖X z‖ ≤ dist z (φ_t z) ≤ C_high * |t| * ‖X z‖` for all `z : M` and `|t| ≤ τ₀`. -/
theorem exists_local_displacement_bounds_flowOfVecField (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ (τ₀ c_low C_high : ℝ), 0 < τ₀ ∧ 0 < c_low ∧ 0 < C_high ∧
      ∀ (z : M) (t : ℝ), |t| ≤ τ₀ →
        c_low * |t| * ‖X z‖ ≤ dist z (flowOfVecField X hv t z) ∧
          dist z (flowOfVecField X hv t z) ≤ C_high * |t| * ‖X z‖ := by
  obtain ⟨N, c, r, δ, Mup, Aup, Bup, L, hδ, hδ_le, hMup, hAup, hBup, hL, hcov, hsrc, hChartLip,
    hInvLip, hN1, hN2, _, _, hVecLip⟩ := exists_finite_atlas_constants X hv
  obtain ⟨C_cope, L_cope, hC_cope, hL_cope, hcope⟩ :=
    exists_exp_norm_flowOfVecField_bounds X hv
  let φ := flowOfVecField X hv
  have : IsManifold I (0 + 1 : ℕ) M := by simpa using ‹IsManifold I 1 M›
  set S := supNorm X + 1
  have hS : 0 < S := by
    have : 0 ≤ supNorm X := by
      rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
      · simp [supNorm_def]
      · exact (norm_nonneg (X x₀)).trans (norm_le_supNorm hv.continuous x₀)
    linarith
  set C_high := C_cope * Real.exp L_cope
  have hC_high : 0 < C_high := by positivity
  have hupper : ∀ (z : M) (t : ℝ), |t| ≤ 1 → dist z (φ t z) ≤ C_high * |t| * ‖X z‖ := by
    intro z t ht1
    have hcurve := isMIntegralCurve_flowOfVecField X hv z
    have hcmd : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun s ↦ φ s z) :=
      TauCeti.Manifold.contMDiff_succ_of_isMIntegralCurve 0 hcurve (hv.of_le zero_le_one)
    have hvel : ∀ u ∈ Icc (-|t|) |t|, ‖TauCeti.Manifold.curveVelocity I (fun s ↦ φ s z) u‖ ≤
        C_high * ‖X z‖ := by
      intro u hu
      rw [← TauCeti.Manifold.curveVelocityWithin_univ,
        TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
          (hcurve u).hasMFDerivWithinAt]
      · have hu_abs : |u| ≤ 1 := (abs_le.mpr hu).trans ht1
        calc ‖X (φ u z)‖ ≤ C_cope * Real.exp (L_cope * |u|) * ‖X z‖ := (hcope z u).2
          _ ≤ C_cope * Real.exp (L_cope * 1) * ‖X z‖ := by gcongr
          _ = C_high * ‖X z‖ := by dsimp only [C_high]; ring_nf
      · exact uniqueDiffWithinAt_univ
    let Chigh_nn : ℝ≥0 := ⟨C_high * ‖X z‖, by positivity⟩
    have hlip : LipschitzOnWith Chigh_nn (fun s ↦ φ s z) (Icc (-|t|) |t|) :=
      TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
        ordConnected_Icc (fun u _ ↦ hcmd u) hvel
    have h0mem : (0 : ℝ) ∈ Icc (-|t|) |t| := ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
    have htmem : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
    calc dist z (φ t z) = dist (φ 0 z) (φ t z) := by rw [Flow.map_zero_apply]
      _ ≤ (Chigh_nn : ℝ) * dist (0 : ℝ) t := hlip.dist_le_mul 0 h0mem t htmem
      _ = C_high * |t| * ‖X z‖ := by
          rw [Real.dist_eq, zero_sub, abs_neg]
          change (C_high * ‖X z‖) * |t| = C_high * |t| * ‖X z‖
          ring
  set K_err := L * Mup * C_high * Bup + 1
  have hK_err : 0 < K_err := by positivity
  set τ₀ := min 1 (min (δ / (2 * S)) (1 / (2 * K_err)))
  have hτ₀ : 0 < τ₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hfwd_low : ∀ (z : M) (t : ℝ), 0 ≤ t → t ≤ τ₀ →
      (1 / (2 * Mup * Bup)) * t * ‖X z‖ ≤ dist z (φ t z) := by
    intro z t ht0 htτ
    obtain ⟨i, hzi⟩ := hcov z
    have hri : 0 < r i := hδ.trans_le (hδ_le i)
    have hδi := hδ_le i
    set ψ := extChartAt I (c i)
    set w := localCoordVecField (c i) X
    set T := trivializationAt E (fun x : M ↦ TangentSpace I x) (c i)
    have hstay : ∀ u ∈ Icc (0 : ℝ) t, φ u z ∈ Metric.ball (c i) (2 * r i) := by
      intro u hu
      rw [Metric.mem_ball] at hzi ⊢
      have hcurve := isMIntegralCurve_flowOfVecField X hv z
      have hcmd : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun s ↦ φ s z) :=
        TauCeti.Manifold.contMDiff_succ_of_isMIntegralCurve 0 hcurve (hv.of_le zero_le_one)
      let Snn : ℝ≥0 := ⟨S, hS.le⟩
      have hlip : LipschitzOnWith Snn (fun s ↦ φ s z) univ :=
        TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
          ordConnected_univ (fun s _ ↦ hcmd s)
          (fun s _ ↦ by
            rw [← TauCeti.Manifold.curveVelocityWithin_univ,
              TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
                (hcurve s).hasMFDerivWithinAt]
            · have hle := norm_le_supNorm hv.continuous (φ s z)
              change ‖X (φ s z)‖ ≤ S
              dsimp only [S]
              linarith
            · exact uniqueDiffWithinAt_univ)
      have hflow_u : dist z (φ u z) ≤ S * u := by
        calc dist z (φ u z) = dist (φ 0 z) (φ u z) := by rw [Flow.map_zero_apply]
          _ ≤ (Snn : ℝ) * dist (0 : ℝ) u := hlip.dist_le_mul 0 (mem_univ 0) u (mem_univ u)
          _ = S * u := by
              rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hu.1]
              rfl
      have hdisp : dist z (φ u z) ≤ δ / 2 := by
        calc dist z (φ u z) ≤ S * u := hflow_u
          _ ≤ S * τ₀ := by gcongr; exact hu.2.trans htτ
          _ ≤ S * (δ / (2 * S)) := by
              gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
          _ = δ / 2 := by field_simp
      calc dist (φ u z) (c i) ≤ dist (φ u z) z + dist z (c i) := dist_triangle _ _ _
        _ = dist z (φ u z) + dist z (c i) := by rw [dist_comm]
        _ < δ / 2 + r i := add_lt_add_of_le_of_lt hdisp hzi
        _ ≤ 2 * r i := by linarith
    have hz2δ : z ∈ Metric.ball (c i) (2 * r i) := Metric.ball_subset_ball (by linarith) hzi
    have hft2δ : φ t z ∈ Metric.ball (c i) (2 * r i) := hstay t ⟨ht0, le_rfl⟩
    obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector'' ℝ (w (ψ z))
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓ_apply
    let g : ℝ → ℝ := fun u ↦ ℓ (ψ (φ u z))
    have hcurve := isMIntegralCurve_flowOfVecField X hv z
    have hg_deriv : ∀ u ∈ Icc (0 : ℝ) t, HasDerivAt g (ℓ (w (ψ (φ u z)))) u := by
      intro u hu
      have hd := hasDerivAt_extChartAt_of_isMIntegralCurveAt (hcurve u) (hsrc i (hstay u hu))
      exact ℓ.hasFDerivAt.comp_hasDerivAt u hd
    have hg_deriv_le : ∀ u ∈ interior (Icc (0 : ℝ) t),
        (1 / 2 : ℝ) * ‖w (ψ z)‖ ≤ deriv g u := by
      intro u hu
      have huIcc : u ∈ Icc (0 : ℝ) t := interior_subset hu
      rw [(hg_deriv u huIcc).deriv]
      have hu1 : |u| ≤ 1 := by
        rw [abs_of_nonneg huIcc.1]
        exact (huIcc.2.trans htτ).trans (min_le_left _ _)
      have hdiff_w : ‖w (ψ (φ u z)) - w (ψ z)‖ ≤ (1 / 2 : ℝ) * ‖w (ψ z)‖ := by
        calc ‖w (ψ (φ u z)) - w (ψ z)‖
            ≤ L * ‖ψ (φ u z) - ψ z‖ := hVecLip i z (φ u z) hz2δ (hstay u huIcc)
          _ ≤ L * (Mup * dist z (φ u z)) := by
              gcongr; exact hChartLip i z (φ u z) hz2δ (hstay u huIcc)
          _ ≤ L * (Mup * (C_high * |u| * ‖X z‖)) := by
              gcongr; exact hupper z u hu1
          _ ≤ L * (Mup * (C_high * τ₀ * (Bup * ‖T.continuousLinearMapAt ℝ z (X z)‖))) := by
              rw [abs_of_nonneg huIcc.1]
              have huτ : u ≤ τ₀ := huIcc.2.trans htτ
              have hX : ‖X z‖ ≤ Bup * ‖T.continuousLinearMapAt ℝ z (X z)‖ := hN2 i z hz2δ (X z)
              gcongr
          _ = (L * Mup * C_high * Bup) * τ₀ * ‖w (ψ z)‖ := by
              rw [trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply (c i) X
                (hsrc i hz2δ)]
              ring
          _ ≤ K_err * (1 / (2 * K_err)) * ‖w (ψ z)‖ := by
              have hK1 : L * Mup * C_high * Bup ≤ K_err := by dsimp only [K_err]; linarith
              have hτ_le : τ₀ ≤ 1 / (2 * K_err) :=
                (min_le_right _ _).trans (min_le_right _ _)
              gcongr
          _ = (1 / 2 : ℝ) * ‖w (ψ z)‖ := by field_simp
      have hℓ_diff : ℓ (w (ψ z)) - ℓ (w (ψ (φ u z))) ≤ (1 / 2 : ℝ) * ‖w (ψ z)‖ := by
        rw [← map_sub]
        calc ℓ (w (ψ z) - w (ψ (φ u z)))
            ≤ ‖ℓ (w (ψ z) - w (ψ (φ u z)))‖ := Real.le_norm_self _
          _ ≤ ‖ℓ‖ * ‖w (ψ z) - w (ψ (φ u z))‖ := ℓ.le_opNorm _
          _ ≤ 1 * ‖w (ψ (φ u z)) - w (ψ z)‖ := by
              rw [norm_sub_rev]
              exact mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)
          _ ≤ (1 / 2 : ℝ) * ‖w (ψ z)‖ := by linarith
      linarith
    have hmvt : ((1 / 2 : ℝ) * ‖w (ψ z)‖) * (t - 0) ≤ g t - g 0 := by
      have hconv := (convex_Icc (0 : ℝ) t).mul_sub_le_image_sub_of_le_deriv
        (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        hg_deriv_le (0 : ℝ) ⟨le_rfl, ht0⟩ t ⟨ht0, le_rfl⟩ ht0
      simpa using hconv
    have hchart_disp : (1 / (2 * Bup)) * t * ‖X z‖ ≤ ‖ψ (φ t z) - ψ z‖ := by
      have hℓ_sub : g t - g 0 ≤ ‖ψ (φ t z) - ψ z‖ := by
        dsimp only [g]
        rw [Flow.map_zero_apply, ← map_sub]
        calc ℓ (ψ (φ t z) - ψ z)
            ≤ ‖ℓ (ψ (φ t z) - ψ z)‖ := Real.le_norm_self _
          _ ≤ ‖ℓ‖ * ‖ψ (φ t z) - ψ z‖ := ℓ.le_opNorm _
          _ ≤ 1 * ‖ψ (φ t z) - ψ z‖ := mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)
          _ = ‖ψ (φ t z) - ψ z‖ := one_mul _
      have hXw : ‖X z‖ ≤ Bup * ‖w (ψ z)‖ := by
        have h := hN2 i z hz2δ (X z)
        rwa [trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply (c i) X
          (hsrc i hz2δ)] at h
      have hBup_pos : 0 < Bup := zero_lt_one.trans_le hBup
      have hstep1 : (1 / 2 : ℝ) * ‖w (ψ z)‖ * t ≤ ‖ψ (φ t z) - ψ z‖ := by linarith
      calc (1 / (2 * Bup)) * t * ‖X z‖
          ≤ (1 / (2 * Bup)) * t * (Bup * ‖w (ψ z)‖) := by gcongr
        _ = (1 / 2 : ℝ) * ‖w (ψ z)‖ * t := by field_simp
        _ ≤ ‖ψ (φ t z) - ψ z‖ := hstep1
    have hMup_pos : 0 < Mup := zero_lt_one.trans_le hMup
    have hchart := hChartLip i z (φ t z) hz2δ hft2δ
    calc (1 / (2 * Mup * Bup)) * t * ‖X z‖
        = Mup⁻¹ * ((1 / (2 * Bup)) * t * ‖X z‖) := by field_simp
      _ ≤ Mup⁻¹ * ‖ψ (φ t z) - ψ z‖ := by gcongr
      _ ≤ Mup⁻¹ * (Mup * dist z (φ t z)) := by gcongr
      _ = dist z (φ t z) := by field_simp
  set c_low := (1 / (2 * Mup * Bup)) * (C_cope⁻¹ * Real.exp (-L_cope))
  have hc_low : 0 < c_low := by
    have : 0 < Mup := zero_lt_one.trans_le hMup
    have : 0 < Bup := zero_lt_one.trans_le hBup
    have : 0 < C_cope := zero_lt_one.trans_le hC_cope
    positivity
  refine ⟨τ₀, c_low, C_high, hτ₀, hc_low, hC_high, fun z t ht ↦ ⟨?_, ?_⟩⟩
  · rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]
      have hc_le : c_low ≤ 1 / (2 * Mup * Bup) := by
        dsimp only [c_low]
        have h1 : C_cope⁻¹ * Real.exp (-L_cope) ≤ 1 := by
          calc C_cope⁻¹ * Real.exp (-L_cope) ≤ 1 * 1 :=
                mul_le_mul (inv_le_one_of_one_le₀ hC_cope)
                  (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le zero_le_one
            _ = 1 := one_mul 1
        exact mul_le_of_le_one_right (by positivity) h1
      calc c_low * t * ‖X z‖ ≤ (1 / (2 * Mup * Bup)) * t * ‖X z‖ := by gcongr
        _ ≤ dist z (φ t z) := hfwd_low z t ht0 (by rwa [abs_of_nonneg ht0] at ht)
    · rw [abs_of_nonpos ht0]
      have ht_neg : 0 ≤ -t := neg_nonneg.mpr ht0
      have ht_neg_le : -t ≤ τ₀ := by rwa [abs_of_nonpos ht0] at ht
      have ht_neg_1 : -t ≤ 1 := ht_neg_le.trans (min_le_left _ _)
      have hback := hfwd_low (φ t z) (-t) ht_neg ht_neg_le
      rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply, dist_comm] at hback
      have hX_low : C_cope⁻¹ * Real.exp (-L_cope) * ‖X z‖ ≤ ‖X (φ t z)‖ := by
        calc C_cope⁻¹ * Real.exp (-L_cope) * ‖X z‖
            ≤ C_cope⁻¹ * Real.exp (-L_cope * |t|) * ‖X z‖ := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
                (norm_nonneg _)
              rw [abs_of_nonpos ht0]
              nlinarith
          _ ≤ ‖X (φ t z)‖ := (hcope z t).1
      calc c_low * (-t) * ‖X z‖
          = (1 / (2 * Mup * Bup)) * (-t) * (C_cope⁻¹ * Real.exp (-L_cope) * ‖X z‖) := by
            dsimp only [c_low]; ring
        _ ≤ (1 / (2 * Mup * Bup)) * (-t) * ‖X (φ t z)‖ := by gcongr
        _ ≤ dist z (φ t z) := hback
  · exact hupper z t (ht.trans (min_le_left _ _))

/-- **Uniform positive lower bound on periods of closed orbits**: every closed orbit of a $C^1$
vector field `X` on a closed Riemannian manifold `M` has period bounded away from `0`. -/
theorem exists_pos_le_closedOrbit_period (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ P₀ > 0, ∀ γ : Flow.ClosedOrbit (flowOfVecField X hv), P₀ ≤ γ.period := by
  obtain ⟨τ₀, c_low, _, hτ₀, hc_low, _, hdisp⟩ :=
    exists_local_displacement_bounds_flowOfVecField X hv
  refine ⟨τ₀, hτ₀, fun γ ↦ ?_⟩
  induction γ using Flow.ClosedOrbit.ind with
  | h p =>
    rw [Flow.ClosedOrbit.period_mk]
    by_contra hlt
    push Not at hlt
    have habs : |p.period| ≤ τ₀ := by
      rw [abs_of_pos p.period_pos]; exact hlt.le
    have hlow := (hdisp p.point p.period habs).1
    rw [p.apply_period, dist_self] at hlow
    have hXne : X p.point ≠ 0 := by
      intro h0
      obtain ⟨t, ht⟩ := p.exists_apply_ne
      exact ht (((flowOfVecField_eq_self_iff X hv p.point).mpr h0) t)
    have hpos : 0 < c_low * |p.period| * ‖X p.point‖ := by
      have : 0 < |p.period| := abs_pos.mpr p.period_pos.ne'
      have : 0 < ‖X p.point‖ := norm_pos_iff.mpr hXne
      positivity
    linarith

omit [CompleteSpace E] in
/-- **Finite Lipschitz model-ball cover of compact subsets of `M^*`** (Lemma `perseguido`,
lines 517–528): for any compact subset `K ⊆ regSet X`, there exist finitely many maps
`f : Fin n → E → M` and constants `A > 0`, `ρ > 0` such that `K ⊆ ⋃ i, f i '' Metric.ball 0 1`,
`⋃ i, f i '' Metric.ball 0 2 ⊆ regSet X`, each `f i` is `A`-Lipschitz on `Metric.ball 0 2`, and
`ρ ≤ ‖X x‖` on `⋃ i, f i '' Metric.ball 0 2`. -/
theorem exists_finite_model_ball_cover (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hKreg : K ⊆ regSet X) :
    ∃ (n : ℕ) (f : Fin n → E → M) (A ρ : ℝ),
      0 < A ∧ 0 < ρ ∧
      K ⊆ ⋃ i, f i '' Metric.ball (0 : E) 1 ∧
      (⋃ i, f i '' Metric.ball (0 : E) 2) ⊆ regSet X ∧
      (∀ (i : Fin n) (u v : E), u ∈ Metric.ball (0 : E) 2 → v ∈ Metric.ball (0 : E) 2 →
        dist (f i u) (f i v) ≤ A * ‖u - v‖) ∧
      (∀ x ∈ ⋃ i, f i '' Metric.ball (0 : E) 2, ρ ≤ ‖X x‖) := by
  have hopen_reg : IsOpen (regSet X) := isOpen_regSet hv.continuous
  have hpt : ∀ x ∈ K, ∃ (g : E → M) (Ax : ℝ), 0 < Ax ∧
      g '' Metric.closedBall (0 : E) 2 ⊆ regSet X ∧
      ContinuousOn g (Metric.closedBall (0 : E) 2) ∧
      (∀ u ∈ Metric.ball (0 : E) 2, ∀ v ∈ Metric.ball (0 : E) 2,
        dist (g u) (g v) ≤ Ax * ‖u - v‖) ∧
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ g '' Metric.ball (0 : E) 1 := by
    intro x hxK
    have hreg_nhds : regSet X ∈ 𝓝 x := hopen_reg.mem_nhds (hKreg hxK)
    set φ := extChartAt I x
    obtain ⟨r_inv, hr_inv, C_inv, hLip_inv⟩ :=
      TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt
        ((contMDiffOn_extChartAt_symm (I := I) x _ (mem_extChartAt_target x)).contMDiffAt
          (extChartAt_target_mem_nhds_of_boundaryless x))
    have hpre_reg : φ.symm ⁻¹' regSet X ∈ 𝓝 (φ x) := by
      refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
      rw [φ.left_inv (mem_extChartAt_source x)]
      exact hreg_nhds
    obtain ⟨r₀, hr₀, hball_good⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (extChartAt_target_mem_nhds_of_boundaryless x)
        (Filter.inter_mem (Metric.ball_mem_nhds (φ x) hr_inv) hpre_reg))
    let g : E → M := fun u ↦ φ.symm (φ x + (r₀ / 3) • u)
    have hmap2_cl : ∀ u ∈ Metric.closedBall (0 : E) 2,
        φ x + (r₀ / 3) • u ∈ Metric.ball (φ x) r₀ := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      calc (r₀ / 3) * ‖u‖ ≤ (r₀ / 3) * 2 := by gcongr
        _ < r₀ := by linarith
    have hmap2 : ∀ u ∈ Metric.ball (0 : E) 2, φ x + (r₀ / 3) • u ∈ Metric.ball (φ x) r₀ :=
      fun u hu ↦ hmap2_cl u (Metric.ball_subset_closedBall hu)
    refine ⟨g, (C_inv : ℝ) * (r₀ / 3) + 1, by positivity, ?_, ?_, ?_,
      φ.source ∩ φ ⁻¹' Metric.ball (φ x) (r₀ / 3), ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact (hball_good (hmap2_cl u hu)).2.2
    · refine (continuousOn_extChartAt_symm x).comp
        (continuous_const.add (continuous_const.smul continuous_id)).continuousOn ?_
      intro u hu
      exact (hball_good (hmap2_cl u hu)).1
    · intro u hu v hv
      have hu' := (hball_good (hmap2 u hu)).2.1
      have hv' := (hball_good (hmap2 v hv)).2.1
      have hlip := hLip_inv.dist_le_mul _ hu' _ hv'
      dsimp only [g]
      have hsub : (φ x + (r₀ / 3) • u) - (φ x + (r₀ / 3) • v) = (r₀ / 3) • (u - v) := by
        rw [add_sub_add_left_eq_sub, ← smul_sub]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity)] at hlip
      calc dist (φ.symm (φ x + (r₀ / 3) • u)) (φ.symm (φ x + (r₀ / 3) • v))
          ≤ (C_inv : ℝ) * ((r₀ / 3) * ‖u - v‖) := hlip
        _ ≤ ((C_inv : ℝ) * (r₀ / 3) + 1) * ‖u - v‖ := by
            nlinarith [norm_nonneg (u - v)]
    · exact isOpen_extChartAt_preimage' x Metric.isOpen_ball
    · exact ⟨mem_extChartAt_source x, Metric.mem_ball_self (by positivity)⟩
    · rintro y ⟨hy_src, hy_ball⟩
      let u : E := (3 / r₀) • (φ y - φ x)
      refine ⟨u, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hy_ball
        calc (3 / r₀) * ‖φ y - φ x‖ < (3 / r₀) * (r₀ / 3) := by gcongr
          _ = 1 := by field_simp
      · dsimp only [g, u]
        have hcancel : (r₀ / 3) * (3 / r₀) = 1 := by field_simp
        rw [smul_smul, hcancel, one_smul, add_sub_cancel]
        exact φ.left_inv hy_src
  choose g_x A_x hAx_pos hgx_reg hgx_cont hgx_lip U_x hUx_open hx_Ux hUx_sub using
    fun p : K ↦ hpt p.1 p.2
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover'
    (fun (x : M) (hx : x ∈ K) ↦ U_x ⟨x, hx⟩)
    (fun (x : M) (hx : x ∈ K) ↦ (hUx_open ⟨x, hx⟩).mem_nhds (hx_Ux ⟨x, hx⟩))
  by_cases ht_empty : t.Nonempty
  · have hcard_pos : 0 < t.card := Finset.card_pos.mpr ht_empty
    let i₀ : Fin t.card := ⟨0, hcard_pos⟩
    have : Nonempty M := ⟨((t.equivFin.symm i₀).1 : M)⟩
    have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold M I
    set f : Fin t.card → E → M := fun i ↦ g_x ((t.equivFin.symm i).1)
    set A := t.sup' ht_empty A_x
    have hA : 0 < A := by
      obtain ⟨p₀, hp₀⟩ := ht_empty
      exact (hAx_pos p₀).trans_le (Finset.le_sup' A_x hp₀)
    let B_cl : Set M := ⋃ i : Fin t.card, f i '' Metric.closedBall (0 : E) 2
    have hB_comp : IsCompact B_cl :=
      isCompact_iUnion fun i ↦ (isCompact_closedBall (0 : E) 2).image_of_continuousOn (hgx_cont _)
    have hB_nonempty : B_cl.Nonempty :=
      ⟨f i₀ 0, mem_iUnion.mpr ⟨i₀, mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_two)⟩⟩
    have hB_reg : B_cl ⊆ regSet X :=
      iUnion_subset fun i ↦ hgx_reg _
    obtain ⟨z₀, hz₀B, hz₀min⟩ := hB_comp.exists_isMinOn hB_nonempty
      (continuous_norm_vecField hv.continuous).continuousOn
    set ρ := ‖X z₀‖
    have hρ : 0 < ρ := norm_pos_iff.mpr ((mem_regSet_iff (X := X)).mp (hB_reg hz₀B))
    have hball_sub_cl : (⋃ i, f i '' Metric.ball (0 : E) 2) ⊆ B_cl :=
      iUnion_mono fun i ↦ image_mono Metric.ball_subset_closedBall
    refine ⟨t.card, f, A, ρ, hA, hρ, ?_, hball_sub_cl.trans hB_reg, ?_, ?_⟩
    · intro x hxK
      obtain ⟨p, hp_mem, hx_Up⟩ := mem_iUnion₂.mp (ht hxK)
      refine mem_iUnion.mpr ⟨t.equivFin ⟨p, hp_mem⟩, ?_⟩
      simpa [f] using hUx_sub p hx_Up
    · intro i u v hu hv
      exact (hgx_lip _ u hu v hv).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' A_x (t.equivFin.symm i).2) (norm_nonneg _))
    · intro x hx
      exact hz₀min (hball_sub_cl hx)
  · rw [Finset.not_nonempty_iff_eq_empty] at ht_empty
    subst ht_empty
    refine ⟨0, Fin.elim0, 1, 1, zero_lt_one, zero_lt_one, ?_, by simp,
      fun i ↦ Fin.elim0 i, by simp⟩
    intro x hx
    have := ht hx
    simp at this

end FlowDisplacementAndCovers

end

end Papers.arxiv_2506_02383
