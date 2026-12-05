module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17484.PhaseDiagram3pBase

/-!
# Yin's Three-Parameter Phase Diagram: Asymptotics and Boundary Curves

This module formalizes under standard Lean axioms the asymptotic approach of Yin's phase surface
to the hyperplane `β₁ + β₂ + β₃ = 0` (`tendsto_sum_phaseSurface3p_zero`) and the complete boundary
curve identifications (`paramCurveC3_nonneg_iff`, `curveC3_subset_phaseSurface3p`,
`curveC3_eq_peakOne`, `curveC1_subset_phaseSurface3p`, `curveC2_subset_phaseSurface3p`) for
Theorem 2.1 of `arXiv:2507.17484v1`.
-/

public section

noncomputable section

open Filter Set

open scoped Topology

namespace Papers.arxiv_2507_17484

/-- Approach to the plane `β₁ + β₂ + β₃ = 0` and divergence `β₁ → -∞` along `S` as
`β₂ → ∞` and `β₃ → ∞`. -/
theorem tendsto_sum_phaseSurface3p_zero {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hq5 : q ≤ 5 * p - 1) :
    Tendsto (fun y : ℝ × ℝ ↦ phaseSurfaceFun3p p q y.1 y.2 + y.1 + y.2)
      (atTop ×ˢ atTop) (𝓝 0) ∧
    Tendsto (fun y : ℝ × ℝ ↦ phaseSurfaceFun3p p q y.1 y.2) (atTop ×ˢ atTop) atBot := by
  obtain ⟨hp_pos, hq_pos, hp1_pos, hq1_pos⟩ := pos_params_3p hp hpq
  have hp_real : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq_real : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
  have hent_lim : Tendsto (fun u : ℝ ↦ -((1 / 2 : ℝ) * binaryNegEntropy u)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (continuous_binaryNegEntropy.continuousAt (x := 0)).tendsto
    rw [binaryNegEntropy_zero] at h1
    simpa using (h1.const_mul (-(1 / 2 : ℝ))).mono_left nhdsWithin_le_nhds
  have h_sum_lim : ∀ ε > 0, ∀ᶠ y : ℝ × ℝ in atTop ×ˢ atTop,
      |phaseSurfaceFun3p p q y.1 y.2 + y.1 + y.2| < ε := by
    intro ε hε
    obtain ⟨δ_ent, hδ_ent_pos, hδ_ent⟩ :=
      (Metric.nhdsWithin_basis_ball (x := (0 : ℝ)) (s := Set.Ioi 0)).eventually_iff.1
        (hent_lim.eventually (Metric.ball_mem_nhds 0 (div_pos hε (by norm_num : (0 : ℝ) < 4))))
    let C₁ : ℝ := (q : ℝ) / (2 * p * (p - 1 : ℝ)) + 1 / (2 * ((q : ℝ) - 1))
    have hC₁_pos : 0 < C₁ := by positivity
    let r₁ : ℝ := min (1 / 2) (min (δ_ent / 2) (ε / (4 * C₁)))
    have hr₁_pos : 0 < r₁ :=
      lt_min (by norm_num) (lt_min (half_pos hδ_ent_pos) (div_pos hε (by positivity)))
    have hr₁_le_half : r₁ ≤ 1 / 2 := min_le_left _ _
    let B₁ : ℝ := (q : ℝ) / (2 * p * (p - 1 : ℝ) * r₁ ^ (p - 1)) + 1
    let uq : ℝ := ((q : ℝ) - 1) / q
    have huq_mem : uq ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos (by linarith) hq_pos).le, (div_lt_one hq_pos).2 (by linarith) |>.le⟩
    let B₂ : ℝ := (q : ℝ) / (2 * q * (q - 1) * uq ^ (q - 1)) + 1
    let u₂_min : ℝ := max (3 / 4 : ℝ) (max (1 - 1 / (4 * q)) (1 - δ_ent / 2))
    have hu₂_lt1 : u₂_min < 1 := by
      refine max_lt (by norm_num) (max_lt ?_ (by linarith))
      have : (0 : ℝ) < 1 / (4 * q) := by positivity
      linarith
    let B₃ : ℝ := 1 / (2 * p * (p - 1) * (1 / 2 : ℝ) ^ (p - 1) * (1 - u₂_min)) + 1
    let T : ℝ := max (max B₁ B₂) (max B₃ (max (Real.log 2 + 1) (max ε (64 / ε + 16))))
    refine Filter.mem_prod_iff.2 ⟨Set.Ici T, Filter.Ici_mem_atTop T,
      Set.Ici T, Filter.Ici_mem_atTop T, ?_⟩
    rintro ⟨β₂, β₃⟩ ⟨hβ₂_T, hβ₃_T⟩
    have hB₁_le : B₁ ≤ β₂ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ₂_T)
    have hB₂_le : B₂ ≤ β₃ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ₃_T)
    have hB₃_le : B₃ ≤ β₂ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ₂_T)
    have hT_big : max (Real.log 2 + 1) (max ε (64 / ε + 16)) ≤ β₂ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ₂_T)
    have hβ₂_pos : 0 < β₂ := by
      linarith [le_trans (le_max_left _ _) hT_big, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hβ₃_pos : 0 < β₃ := by
      have h1 : 1 ≤ B₂ := by
        dsimp [B₂]
        have : 0 < (q : ℝ) / (2 * q * (q - 1) * uq ^ (q - 1)) := by positivity
        linarith only [this]
      linarith only [h1, hB₂_le]
    have hW_uq : 1 < genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) uq := by
      rw [genW_def, curvCoeff3p_def]
      have hq_eq : uq ^ (q - 2) * uq = uq ^ (q - 1) := by
        rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
      have hp_eq : uq ^ (p - 2) * uq = uq ^ (p - 1) := by
        rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
      have hrew : uq * (1 - uq) * (2 * (β₃ * q * (q - 1) * uq ^ (q - 2) +
          β₂ * p * (p - 1) * uq ^ (p - 2))) =
          2 * β₃ * q * (q - 1) * uq ^ (q - 1) * (1 - uq) +
          2 * β₂ * p * (p - 1) * uq ^ (p - 1) * (1 - uq) := by
        calc _ = 2 * β₃ * q * (q - 1) * (uq ^ (q - 2) * uq) * (1 - uq) +
              2 * β₂ * p * (p - 1) * (uq ^ (p - 2) * uq) * (1 - uq) := by ring
          _ = _ := by rw [hq_eq, hp_eq]
      rw [hrew]
      have h1u : 1 - uq = 1 / q := by dsimp [uq]; field_simp [hq_pos.ne']; ring
      have hterm3 : 1 < 2 * β₃ * q * (q - 1) * uq ^ (q - 1) * (1 - uq) := by
        rw [h1u]
        have hd_pos : 0 < 2 * q * (q - 1) * uq ^ (q - 1) := by positivity
        have hlt : q / (2 * q * (q - 1) * uq ^ (q - 1)) < β₃ := by
          dsimp [B₂] at hB₂_le; linarith only [hB₂_le]
        rw [div_lt_iff₀ hd_pos] at hlt
        have hrew3 : 2 * β₃ * q * (q - 1) * uq ^ (q - 1) * (1 / (q : ℝ)) =
            2 * (q - 1) * uq ^ (q - 1) * β₃ := by field_simp [hq_pos.ne']
        have hrew_lt : (q : ℝ) < (q : ℝ) * (2 * (q - 1) * uq ^ (q - 1) * β₃) := by
          linarith only [hlt, show β₃ * (2 * (q : ℝ) * (q - 1) * uq ^ (q - 1)) =
            (q : ℝ) * (2 * (q - 1) * uq ^ (q - 1) * β₃) by ring]
        rw [hrew3]
        nlinarith only [hq_pos, hrew_lt]
      have hterm2 : 0 ≤ 2 * β₂ * p * (p - 1) * uq ^ (p - 1) * (1 - uq) := by
        have : 0 ≤ 1 - uq := (sub_pos.2 ((div_lt_one hq_pos).2 (by linarith))).le
        positivity
      linarith only [hterm3, hterm2]
    have hbddW : BddAbove (genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) '' Set.Icc 0 1) := by
      have hcont : ContinuousOn (genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x)) (Set.Icc 0 1) := by
        have : genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) =
            fun t ↦ t * (1 - t) * (2 * curvCoeff3p p q β₂ β₃ t) := by ext t; rw [genW_def]
        rw [this]; simp_rw [curvCoeff3p_def]; fun_prop
      exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    have hpeak_gt : 1 < peakCurv3p p q β₂ β₃ := by
      rw [peakCurv3p_def]
      exact hW_uq.trans_le (le_csSup hbddW (mem_image_of_mem _ huq_mem))
    obtain ⟨u_m, hum, hsup, hlt_off, h_ge_up, h_le_uq⟩ :=
      peakCurv3p_eq_of_ne_zero hp hpq hq5 hβ₂_pos.le hβ₃_pos.le (Or.inl hβ₂_pos.ne')
    obtain ⟨u_m', hum', hW_mono, hW_anti, _⟩ :=
      unimodal_3p_genW hp hpq hq5 hβ₂_pos.le hβ₃_pos.le (Or.inl hβ₂_pos.ne')
    have hm_eq : u_m' = u_m := by
      by_contra hne_m
      have h1 := hlt_off u_m' ⟨hum'.1.le, hum'.2.le⟩ hne_m
      have h2 : genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) u_m ≤
          genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) u_m' := by
        rcases lt_or_gt_of_ne hne_m with hlt | hgt
        · exact (hW_anti ⟨le_rfl, hum'.2.le⟩ ⟨hlt.le, hum.2.le⟩ hlt).le
        · exact (hW_mono ⟨hum.1.le, hgt.le⟩ ⟨hum'.1.le, le_rfl⟩ hgt).le
      rw [← hsup] at h2
      linarith only [h1, h2]
    subst u_m'
    let g := fun u : ℝ ↦ 2 * β₃ * u ^ q + 2 * β₂ * u ^ p
    let g'' := fun u : ℝ ↦ 2 * curvCoeff3p p q β₂ β₃ u
    have hg := hasDerivAt_3p_g hp (hp.trans hpq.le) β₂ β₃
    have hg' := hasDerivAt_3p_g' hp (hp.trans hpq.le) β₂ β₃
    have hg''_cont : Continuous g'' := by
      dsimp [g'']; simp_rw [curvCoeff3p_def]; fun_prop
    have hWm : 1 < genW g'' u_m := by rwa [← hsup]
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁_eq, hu₂_eq, cStar, _,
        ⟨uL, huL, uR, huR, hmL, hmR⟩, _, _⟩ :=
      existsUnique_coexistence_of_unimodal hg hg' hg''_cont hum hWm hW_mono hW_anti
    have hmem_c : (cStar / 2, β₂, β₃) ∈ phaseSurface3p p q := by
      rw [phaseSurface3p_def, Set.mem_sdiff, mem_replicaSymmetricDomain3p_iff]
      refine ⟨⟨hβ₂_pos.le, hβ₃_pos.le⟩, fun hreg ↦ ?_⟩
      rw [regSet3p_iff_mem_and_lt] at hreg
      have hu₁_ioo : u₁ ∈ Set.Ioo 0 1 := ⟨hu₁.1, hu₁.2.trans hum.2⟩
      have hu₂_ioo : u₂ ∈ Set.Ioo 0 1 := ⟨hum.1.trans hu₂.1, hu₂.2⟩
      have hL := hreg.1 uL ⟨huL.1.le, (huL.2.trans hu₁_ioo.2).le⟩ (by
        rw [scalarObj3p_eq_genObj]; simpa [mul_div_cancel₀] using hmL)
      have hR := hreg.1 uR ⟨(hu₂_ioo.1.trans huR.1).le, huR.2.le⟩ (by
        rw [scalarObj3p_eq_genObj]; simpa [mul_div_cancel₀] using hmR)
      linarith only [huL.2, hu₁.2, hu₂.1, huR.1, hL, hR]
    set β₁ := phaseSurfaceFun3p p q β₂ β₃
    have hβ₁_eq : β₁ = cStar / 2 := (eq_phaseSurfaceFun3p_of_mem hp hpq hq5 hmem_c).2.symm
    have hmL' : IsMaxOn (scalarObj3p p q β₁ β₂ β₃) (Set.Icc 0 1) uL := by
      rw [scalarObj3p_eq_genObj, hβ₁_eq]
      simpa [mul_div_cancel₀] using hmL
    have hmR' : IsMaxOn (scalarObj3p p q β₁ β₂ β₃) (Set.Icc 0 1) uR := by
      rw [scalarObj3p_eq_genObj, hβ₁_eq]
      simpa [mul_div_cancel₀] using hmR
    have huL_ioo : uL ∈ Set.Ioo (0 : ℝ) 1 := ⟨huL.1, huL.2.trans (hu₁.2.trans hum.2)⟩
    have huR_ioo : uR ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hum.1.trans hu₂.1).trans huR.1, huR.2⟩
    have hFL_eq_FR : scalarObj3p p q β₁ β₂ β₃ uL = scalarObj3p p q β₁ β₂ β₃ uR :=
      le_antisymm (hmR' ⟨huL_ioo.1.le, huL_ioo.2.le⟩) (hmL' ⟨huR_ioo.1.le, huR_ioo.2.le⟩)
    have hW₁_eq : 2 * (1 - u₁) * (β₃ * q * (q - 1) * u₁ ^ (q - 1) +
        β₂ * p * (p - 1) * u₁ ^ (p - 1)) = 1 := by
      have h0 := hu₁_eq
      rw [genW_def] at h0
      rw [curvCoeff3p_def] at h0
      have hqpow : u₁ ^ (q - 2) * u₁ = u₁ ^ (q - 1) := by
        rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
      have hppow : u₁ ^ (p - 2) * u₁ = u₁ ^ (p - 1) := by
        rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
      calc 2 * (1 - u₁) * (β₃ * q * (q - 1) * u₁ ^ (q - 1) + β₂ * p * (p - 1) * u₁ ^ (p - 1))
          = u₁ * (1 - u₁) * (2 * (β₃ * q * (q - 1) * u₁ ^ (q - 2) +
              β₂ * p * (p - 1) * u₁ ^ (p - 2))) := by
            rw [← hqpow, ← hppow]; ring
        _ = 1 := h0
    have h1u₁_ge : 1 / (q : ℝ) ≤ 1 - u₁ := by
      have h1 : 1 - uq = 1 / (q : ℝ) := by dsimp [uq]; field_simp [hq_pos.ne']; ring
      have hlt : u₁ < uq := hu₁.2.trans_le h_le_uq
      linarith
    have hβ₂_u₁ : β₂ * u₁ ^ (p - 1) ≤ (q : ℝ) / (2 * p * (p - 1)) := by
      have h1 : 2 * (1 / (q : ℝ)) * (β₂ * p * (p - 1) * u₁ ^ (p - 1)) ≤ 1 := by
        have ht3 : 0 ≤ β₃ * q * (q - 1) * u₁ ^ (q - 1) := by
          have := hu₁.1.le; positivity
        have ht2 : 0 ≤ β₂ * p * (p - 1) * u₁ ^ (p - 1) := by
          have := hu₁.1.le; positivity
        have hstep : 2 * (1 / (q : ℝ)) *
            (β₃ * q * (q - 1) * u₁ ^ (q - 1) + β₂ * p * (p - 1) * u₁ ^ (p - 1)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1u₁_ge (by norm_num : (0 : ℝ) ≤ 2))
            (add_nonneg ht3 ht2)
          linarith only [this, hW₁_eq]
        rw [mul_add] at hstep
        have ht3' : 0 ≤ 2 * (1 / (q : ℝ)) * (β₃ * q * (q - 1) * u₁ ^ (q - 1)) := by positivity
        linarith only [hstep, ht3']
      have h1' : (2 * (β₂ * p * (p - 1) * u₁ ^ (p - 1))) / (q : ℝ) ≤ 1 := by
        linarith only [h1, show 2 * (1 / (q : ℝ)) * (β₂ * p * (p - 1) * u₁ ^ (p - 1)) =
          (2 * (β₂ * p * (p - 1) * u₁ ^ (p - 1))) / (q : ℝ) by ring]
      rw [div_le_one hq_pos] at h1'
      rw [le_div_iff₀ (by positivity)]
      linarith only [h1']
    have hβ₃_u₁ : β₃ * u₁ ^ (q - 1) ≤ 1 / (2 * ((q : ℝ) - 1)) := by
      have h1 : 2 * (1 / (q : ℝ)) * (β₃ * q * (q - 1) * u₁ ^ (q - 1)) ≤ 1 := by
        have ht2 : 0 ≤ β₂ * p * (p - 1) * u₁ ^ (p - 1) := by
          have := hu₁.1.le; positivity
        have ht3 : 0 ≤ β₃ * q * (q - 1) * u₁ ^ (q - 1) := by
          have := hu₁.1.le; positivity
        have hstep : 2 * (1 / (q : ℝ)) *
            (β₃ * q * (q - 1) * u₁ ^ (q - 1) + β₂ * p * (p - 1) * u₁ ^ (p - 1)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1u₁_ge (by norm_num : (0 : ℝ) ≤ 2))
            (add_nonneg ht3 ht2)
          linarith only [this, hW₁_eq]
        rw [mul_add] at hstep
        have ht2' : 0 ≤ 2 * (1 / (q : ℝ)) * (β₂ * p * (p - 1) * u₁ ^ (p - 1)) := by positivity
        linarith only [hstep, ht2']
      have h2 : 2 * ((q : ℝ) - 1) * (β₃ * u₁ ^ (q - 1)) ≤ 1 := by
        have hq0 : (q : ℝ) ≠ 0 := hq_pos.ne'
        have hrew : 2 * (1 / (q : ℝ)) * (β₃ * q * (q - 1) * u₁ ^ (q - 1)) =
            2 * ((q : ℝ) - 1) * (β₃ * u₁ ^ (q - 1)) := by field_simp [hq0]
        linarith only [h1, hrew]
      rw [le_div_iff₀ (by linarith only [hq1_pos])]
      linarith only [h2]
    have hu₁_lt_r₁ : u₁ < r₁ := by
      by_contra! hr₁_le
      have hpow : r₁ ^ (p - 1) ≤ u₁ ^ (p - 1) := pow_le_pow_left₀ hr₁_pos.le hr₁_le _
      have h1 : β₂ * r₁ ^ (p - 1) ≤ (q : ℝ) / (2 * p * (p - 1)) :=
        (mul_le_mul_of_nonneg_left hpow hβ₂_pos.le).trans hβ₂_u₁
      have hlt : (q : ℝ) / (2 * p * (p - 1)) < β₂ * r₁ ^ (p - 1) := by
        have hd_pos : 0 < 2 * p * (p - 1 : ℝ) * r₁ ^ (p - 1) := by positivity
        have hB : (q : ℝ) / (2 * p * (p - 1 : ℝ) * r₁ ^ (p - 1)) < β₂ := by
          dsimp [B₁] at hB₁_le; linarith only [hB₁_le]
        rw [div_lt_iff₀ hd_pos] at hB
        rw [div_lt_iff₀ (by positivity)]
        linarith only [hB]
      linarith only [h1, hlt]
    have huL_lt_r₁ : uL < r₁ := huL.2.trans hu₁_lt_r₁
    have hpolyL_le : β₃ * uL ^ q + β₂ * uL ^ p < ε / 4 := by
      have hp_eq : uL ^ p = uL ^ (p - 1) * uL := by
        rw [← pow_succ, show p - 1 + 1 = p by omega]
      have hq_eq : uL ^ q = uL ^ (q - 1) * uL := by
        rw [← pow_succ, show q - 1 + 1 = q by omega]
      have hp_pow : uL ^ (p - 1) ≤ u₁ ^ (p - 1) := pow_le_pow_left₀ huL.1.le huL.2.le _
      have hq_pow : uL ^ (q - 1) ≤ u₁ ^ (q - 1) := pow_le_pow_left₀ huL.1.le huL.2.le _
      have h2 : β₂ * uL ^ p ≤ ((q : ℝ) / (2 * p * (p - 1))) * uL := by
        rw [hp_eq, ← mul_assoc]
        have : β₂ * uL ^ (p - 1) ≤ (q : ℝ) / (2 * p * (p - 1)) :=
          (mul_le_mul_of_nonneg_left hp_pow hβ₂_pos.le).trans hβ₂_u₁
        exact mul_le_mul_of_nonneg_right this huL.1.le
      have h3 : β₃ * uL ^ q ≤ (1 / (2 * ((q : ℝ) - 1))) * uL := by
        rw [hq_eq, ← mul_assoc]
        have : β₃ * uL ^ (q - 1) ≤ 1 / (2 * ((q : ℝ) - 1)) :=
          (mul_le_mul_of_nonneg_left hq_pow hβ₃_pos.le).trans hβ₃_u₁
        exact mul_le_mul_of_nonneg_right this huL.1.le
      have hr₁_le : r₁ ≤ ε / (4 * C₁) := (min_le_right _ _).trans (min_le_right _ _)
      have hC₁u : C₁ * uL < ε / 4 := by
        have hlt1 : C₁ * uL < C₁ * r₁ := mul_lt_mul_of_pos_left huL_lt_r₁ hC₁_pos
        have hle2 : C₁ * r₁ ≤ C₁ * (ε / (4 * C₁)) := mul_le_mul_of_nonneg_left hr₁_le hC₁_pos.le
        have hrew : C₁ * (ε / (4 * C₁)) = ε / 4 := by field_simp [hC₁_pos.ne']
        linarith only [hlt1, hle2, hrew]
      dsimp [C₁] at hC₁u
      linarith only [h2, h3, hC₁u]
    have hentL_lt : -(1 / 2) * binaryNegEntropy uL < ε / 4 := by
      have huL_mem : uL ∈ Set.Ioo (0 : ℝ) δ_ent :=
        ⟨huL.1, huL_lt_r₁.trans_le
          ((min_le_right _ _).trans (min_le_left _ _) |>.trans (by linarith only [hδ_ent_pos]))⟩
      have hdist := hδ_ent
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos huL_mem.1]; exact huL_mem.2,
          huL_mem.1⟩
      rw [Real.dist_eq, sub_zero] at hdist
      have hrew_ent : -(1 / 2) * binaryNegEntropy uL =
          -((1 / 2 : ℝ) * binaryNegEntropy uL) := by ring
      linarith only [hdist, le_abs_self (-((1 / 2 : ℝ) * binaryNegEntropy uL)), hrew_ent]
    have hβ₁_nonpos : β₁ ≤ 0 := by
      by_contra! hpos_β₁
      have hF1_le : β₁ + β₂ + β₃ ≤ scalarObj3p p q β₁ β₂ β₃ uL := by
        have h1 : scalarObj3p p q β₁ β₂ β₃ 1 ≤ scalarObj3p p q β₁ β₂ β₃ uL :=
          hmL' ⟨zero_le_one, le_rfl⟩
        rw [scalarObj3p_def, one_pow, one_pow, mul_one, mul_one, mul_one,
          binaryNegEntropy_one, mul_zero, sub_zero] at h1
        linarith only [h1]
      rw [scalarObj3p_def] at hF1_le
      have huL_half : uL ≤ 1 / 2 := huL_lt_r₁.le.trans hr₁_le_half
      have hhalf : β₁ * uL ≤ β₁ * (1 / 2) := mul_le_mul_of_nonneg_left huL_half hpos_β₁.le
      have hε_le : ε ≤ β₂ :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT_big)
      linarith only [hF1_le, hhalf, hε_le, hpolyL_le, hentL_lt, hpos_β₁, hβ₃_pos, hε]
    have hsum_upper : β₁ + β₂ + β₃ < ε / 2 := by
      have hF1_le : β₁ + β₂ + β₃ ≤ scalarObj3p p q β₁ β₂ β₃ uL := by
        have h1 : scalarObj3p p q β₁ β₂ β₃ 1 ≤ scalarObj3p p q β₁ β₂ β₃ uL :=
          hmL' ⟨zero_le_one, le_rfl⟩
        rw [scalarObj3p_def, one_pow, one_pow, mul_one, mul_one, mul_one,
          binaryNegEntropy_one, mul_zero, sub_zero] at h1
        linarith only [h1]
      rw [scalarObj3p_def] at hF1_le
      have hβ₁uL : β₁ * uL ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ₁_nonpos huL.1.le
      linarith only [hF1_le, hβ₁uL, hpolyL_le, hentL_lt, hε]
    have hW₂_eq : 2 * (1 - u₂) * (β₃ * q * (q - 1) * u₂ ^ (q - 1) +
        β₂ * p * (p - 1) * u₂ ^ (p - 1)) = 1 := by
      have h0 := hu₂_eq
      rw [genW_def] at h0
      rw [curvCoeff3p_def] at h0
      have hqpow : u₂ ^ (q - 2) * u₂ = u₂ ^ (q - 1) := by
        rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
      have hppow : u₂ ^ (p - 2) * u₂ = u₂ ^ (p - 1) := by
        rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
      calc 2 * (1 - u₂) * (β₃ * q * (q - 1) * u₂ ^ (q - 1) + β₂ * p * (p - 1) * u₂ ^ (p - 1))
          = u₂ * (1 - u₂) * (2 * (β₃ * q * (q - 1) * u₂ ^ (q - 2) +
              β₂ * p * (p - 1) * u₂ ^ (p - 2))) := by
            rw [← hqpow, ← hppow]; ring
        _ = 1 := h0
    have hu₂_ioo : u₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hum.1.trans hu₂.1, hu₂.2⟩
    have hu₂_ge_half : (1 / 2 : ℝ) ≤ u₂ := by
      have h1 : (1 / 2 : ℝ) ≤ ((p : ℝ) - 1) / p := by
        rw [le_div_iff₀ hp_pos]; linarith only [hp_real]
      linarith only [h1, h_ge_up, hu₂.1]
    have hu₂_ge_min : u₂_min < u₂ := by
      by_contra! hle
      have h1u : 1 - u₂_min ≤ 1 - u₂ := by linarith only [hle]
      have hpow : (1 / 2 : ℝ) ^ (p - 1) ≤ u₂ ^ (p - 1) :=
        pow_le_pow_left₀ (by norm_num) hu₂_ge_half _
      have hterm2 : 2 * β₂ * p * (p - 1) * (1 / 2 : ℝ) ^ (p - 1) * (1 - u₂_min) ≤
          2 * (1 - u₂) * (β₂ * p * (p - 1) * u₂ ^ (p - 1)) := by
        have hpos1 : 0 ≤ 2 * β₂ * p * (p - 1) := by positivity
        have h1u_pos : 0 < 1 - u₂_min := sub_pos.2 hu₂_lt1
        calc 2 * β₂ * p * (p - 1) * (1 / 2 : ℝ) ^ (p - 1) * (1 - u₂_min)
            = (2 * β₂ * p * (p - 1) * (1 / 2 : ℝ) ^ (p - 1)) * (1 - u₂_min) := rfl
          _ ≤ (2 * β₂ * p * (p - 1) * u₂ ^ (p - 1)) * (1 - u₂) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow hpos1) h1u h1u_pos.le
                (mul_nonneg hpos1 (pow_nonneg hu₂_ioo.1.le _))
          _ = 2 * (1 - u₂) * (β₂ * p * (p - 1) * u₂ ^ (p - 1)) := by ring
      have hterm3 : 0 ≤ 2 * (1 - u₂) * (β₃ * q * (q - 1) * u₂ ^ (q - 1)) := by
        have := hu₂_ioo.1.le; have := sub_pos.2 hu₂_ioo.2; positivity
      have hlt_B₃ : 1 < 2 * β₂ * p * (p - 1) * (1 / 2 : ℝ) ^ (p - 1) * (1 - u₂_min) := by
        have h1u_pos : 0 < 1 - u₂_min := sub_pos.2 hu₂_lt1
        have hd_pos : 0 < 2 * p * (p - 1 : ℝ) * (1 / 2 : ℝ) ^ (p - 1) * (1 - u₂_min) := by
          positivity
        have hB : 1 / (2 * p * (p - 1 : ℝ) * (1 / 2 : ℝ) ^ (p - 1) * (1 - u₂_min)) < β₂ := by
          dsimp [B₃] at hB₃_le; linarith only [hB₃_le]
        rw [div_lt_iff₀ hd_pos] at hB
        linarith only [hB]
      have hW₂_exp : 2 * (1 - u₂) * (β₃ * q * (q - 1) * u₂ ^ (q - 1)) +
          2 * (1 - u₂) * (β₂ * p * (p - 1) * u₂ ^ (p - 1)) = 1 := by linarith only [hW₂_eq]
      linarith only [hterm2, hterm3, hlt_B₃, hW₂_exp]
    have huR_gt_min : u₂_min < uR := hu₂_ge_min.trans huR.1
    have hFR_nonneg : 0 ≤ scalarObj3p p q β₁ β₂ β₃ uR := by
      rw [← hFL_eq_FR]
      have h1 : scalarObj3p p q β₁ β₂ β₃ 0 ≤ scalarObj3p p q β₁ β₂ β₃ uL :=
        hmL' ⟨le_rfl, zero_le_one⟩
      rwa [scalarObj3p_def, zero_pow (by omega), zero_pow (by omega), mul_zero, mul_zero,
        mul_zero, add_zero, add_zero, binaryNegEntropy_zero, mul_zero, sub_zero] at h1
    have hsum_lower_coarse : -Real.log 2 ≤ β₁ + β₂ + β₃ := by
      have hF_le : scalarObj3p p q β₁ β₂ β₃ uR ≤
          (β₁ + β₂ + β₃) * uR + Real.log 2 / 2 := by
        rw [scalarObj3p_def]
        have huq_le : uR ^ q ≤ uR := by
          have : uR ^ (q - 1 + 1) = uR ^ (q - 1) * uR := pow_succ uR (q - 1)
          rw [show q - 1 + 1 = q by omega] at this
          rw [this]
          exact mul_le_of_le_one_left huR_ioo.1.le (pow_le_one₀ huR_ioo.1.le huR_ioo.2.le)
        have hup_le : uR ^ p ≤ uR := by
          have : uR ^ (p - 1 + 1) = uR ^ (p - 1) * uR := pow_succ uR (p - 1)
          rw [show p - 1 + 1 = p by omega] at this
          rw [this]
          exact mul_le_of_le_one_left huR_ioo.1.le (pow_le_one₀ huR_ioo.1.le huR_ioo.2.le)
        have hent_le : -(1 / 2 : ℝ) * binaryNegEntropy uR ≤ Real.log 2 / 2 := by
          linarith [neg_log_two_le_binaryNegEntropy uR]
        nlinarith only [huq_le, hup_le, hent_le, hβ₂_pos, hβ₃_pos]
      have hneg : β₁ + β₂ + β₃ ≤ 0 → (β₁ + β₂ + β₃) * uR ≤ (β₁ + β₂ + β₃) * (1 / 2) := by
        intro hle
        have huR_half : (1 / 2 : ℝ) ≤ uR :=
          le_trans (le_trans (by norm_num) (le_max_left _ _)) huR_gt_min.le
        exact mul_le_mul_of_nonpos_left huR_half hle
      rcases le_or_gt (β₁ + β₂ + β₃) 0 with hle | hgt
      · have := hneg hle; linarith only [hFR_nonneg, hF_le, this]
      · linarith only [hgt, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have h1uR_exp : 1 - uR ≤ Real.exp (-(β₂ + β₃ - 2 * Real.log 2)) := by
      have huR_logit : Real.log (uR / (1 - uR)) -
          2 * β₃ * q * uR ^ (q - 1) - 2 * β₂ * p * uR ^ (p - 1) = 2 * β₁ := by
        have := (mem_Ioo_and_genPsi_eq_of_isMaxOn hg ⟨huR_ioo.1.le, huR_ioo.2.le⟩
          (by rw [← scalarObj3p_eq_genObj]; exact hmR')).2
        rw [genPsi_def] at this; linarith only [this]
      have huR_fp : uR = Real.exp (2 * β₃ * q * uR ^ (q - 1) +
          2 * β₂ * p * uR ^ (p - 1) + 2 * β₁) /
          (1 + Real.exp (2 * β₃ * q * uR ^ (q - 1) +
            2 * β₂ * p * uR ^ (p - 1) + 2 * β₁)) :=
        ((logit_eq_iff huR_ioo).1 (by linarith only [huR_logit])).symm
      let X := 2 * β₃ * q * uR ^ (q - 1) + 2 * β₂ * p * uR ^ (p - 1) + 2 * β₁
      have huR_1 : 1 - uR = 1 / (1 + Real.exp X) := by
        rw [huR_fp]; dsimp only [X]; have : 0 < 1 + Real.exp
          (2 * β₃ * q * uR ^ (q - 1) + 2 * β₂ * p * uR ^ (p - 1) + 2 * β₁) := by positivity
        field_simp; ring
      have hX_lb : β₂ + β₃ - 2 * Real.log 2 ≤ X := by
        have h1u_bound : 1 - uR ≤ 1 / (4 * (q : ℝ)) := by
          have : 1 - 1 / (4 * (q : ℝ)) ≤ u₂_min :=
            (le_max_left (1 - 1 / (4 * (q : ℝ))) (1 - δ_ent / 2)).trans (le_max_right (3 / 4 : ℝ) _)
          linarith only [huR_gt_min, this]
        have huR_q : (3 / 4 : ℝ) ≤ uR ^ (q - 1) := by
          have hbern : 1 - ((q - 1 : ℕ) : ℝ) * (1 - uR) ≤ (1 - (1 - uR)) ^ (q - 1) := by
            have hx0 : 0 ≤ 1 - uR := sub_nonneg.2 huR_ioo.2.le
            have hx1 : 1 - uR ≤ 1 := by linarith only [huR_ioo.1]
            induction (q - 1) with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, Nat.cast_add, Nat.cast_one]
              have hk : 0 ≤ (k : ℝ) * (1 - uR) ^ 2 := by positivity
              calc 1 - ((k : ℝ) + 1) * (1 - uR)
                  ≤ 1 - ((k : ℝ) + 1) * (1 - uR) + (k : ℝ) * (1 - uR) ^ 2 := by linarith only [hk]
                _ = (1 - (k : ℝ) * (1 - uR)) * (1 - (1 - uR)) := by ring
                _ ≤ (1 - (1 - uR)) ^ k * (1 - (1 - uR)) :=
                    mul_le_mul_of_nonneg_right ih (by linarith only [hx1])
          rw [sub_sub_cancel] at hbern
          have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.sub_le q 1)
          have hprod : ((q - 1 : ℕ) : ℝ) * (1 - uR) ≤ (q : ℝ) * (1 / (4 * (q : ℝ))) :=
            mul_le_mul hq1_le h1u_bound (sub_pos.2 huR_ioo.2).le (by positivity)
          have hq_simp : (q : ℝ) * (1 / (4 * (q : ℝ))) = 1 / 4 := by field_simp [hq_pos.ne']
          linarith only [hbern, hprod, hq_simp]
        have huR_p : (3 / 4 : ℝ) ≤ uR ^ (p - 1) := by
          have hqp : p - 1 ≤ q - 1 := by omega
          have hpow : uR ^ (q - 1) ≤ uR ^ (p - 1) :=
            pow_le_pow_of_le_one huR_ioo.1.le huR_ioo.2.le hqp
          linarith only [huR_q, hpow]
        have h2β₁ : -2 * (β₂ + β₃) - 2 * Real.log 2 ≤ 2 * β₁ := by linarith only [hsum_lower_coarse]
        have hq_coef : 3 ≤ 2 * (q : ℝ) * uR ^ (q - 1) := by nlinarith only [hq_real, huR_q]
        have hp_coef : 3 ≤ 2 * (p : ℝ) * uR ^ (p - 1) := by nlinarith only [hp_real, huR_p]
        dsimp [X]
        nlinarith only [hq_coef, hp_coef, h2β₁, hβ₂_pos, hβ₃_pos]
      have hdiv : 1 / (1 + Real.exp X) ≤ Real.exp (-X) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos X) (by linarith only [Real.exp_pos X])
      have hexp_le : Real.exp (-X) ≤ Real.exp (-(β₂ + β₃ - 2 * Real.log 2)) :=
        Real.exp_le_exp.2 (by linarith only [hX_lb])
      linarith only [huR_1, hdiv, hexp_le]
    have hrem_R : -(β₁) * (1 - uR) < ε / 4 := by
      have hneg_β₁ : -(β₁) ≤ β₂ + β₃ + Real.log 2 := by linarith only [hsum_lower_coarse]
      have h1u_nonneg : 0 ≤ 1 - uR := (sub_pos.2 huR_ioo.2).le
      have hexp_bound : Real.exp (-(β₂ + β₃ - 2 * Real.log 2)) ≤
          4 * (2 / (β₂ + β₃) ^ 2) := by
        have hadd : Real.exp (-(β₂ + β₃ - 2 * Real.log 2)) =
            Real.exp (2 * Real.log 2) * Real.exp (-(β₂ + β₃)) := by
          rw [← Real.exp_add]; ring_nf
        have h4 : Real.exp (2 * Real.log 2) = 4 := by
          calc Real.exp (2 * Real.log 2)
              = Real.exp (Real.log 2 + Real.log 2) := by ring_nf
            _ = Real.exp (Real.log 2) * Real.exp (Real.log 2) := Real.exp_add _ _
            _ = 2 * 2 := by rw [Real.exp_log (by norm_num)]
            _ = 4 := by norm_num
        have hsq : (β₂ + β₃) ^ 2 / 2 ≤ Real.exp (β₂ + β₃) := by
          have := Real.sum_le_exp_of_nonneg (by linarith only [hβ₂_pos, hβ₃_pos] : 0 ≤ β₂ + β₃) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith only [this, hβ₂_pos, hβ₃_pos]
        have hexp_neg : Real.exp (-(β₂ + β₃)) ≤ 2 / (β₂ + β₃) ^ 2 := by
          rw [Real.exp_neg, ← one_div]
          rw [le_div_iff₀ (by positivity)]
          have hpos : 0 < Real.exp (β₂ + β₃) := Real.exp_pos _
          calc (1 / Real.exp (β₂ + β₃)) * (β₂ + β₃) ^ 2
              = (β₂ + β₃) ^ 2 / Real.exp (β₂ + β₃) := by ring
            _ ≤ 2 := by rw [div_le_iff₀ hpos]; linarith only [hsq]
        rw [hadd, h4]
        linarith only [mul_le_mul_of_nonneg_left hexp_neg (by norm_num : (0 : ℝ) ≤ 4)]
      have hS_big : 64 / ε + 16 ≤ β₂ :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT_big)
      have hS : 64 / ε < β₂ + β₃ := by linarith only [hS_big, hβ₃_pos]
      have hprod : (β₂ + β₃ + Real.log 2) * (4 * (2 / (β₂ + β₃) ^ 2)) < ε / 4 := by
        have hlog2_le : Real.log 2 ≤ 1 := by
          linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hS_pos : 0 < β₂ + β₃ := by positivity
        have hS_ge1 : 1 ≤ β₂ + β₃ := by
          have : 0 < 64 / ε := by positivity
          linarith only [hS_big, hβ₃_pos, this]
        have hnum : (β₂ + β₃ + Real.log 2) ≤ 2 * (β₂ + β₃) := by linarith only [hlog2_le, hS_ge1]
        have h1 : (β₂ + β₃ + Real.log 2) * (4 * (2 / (β₂ + β₃) ^ 2)) ≤ 16 / (β₂ + β₃) := by
          calc (β₂ + β₃ + Real.log 2) * (4 * (2 / (β₂ + β₃) ^ 2))
              ≤ (2 * (β₂ + β₃)) * (4 * (2 / (β₂ + β₃) ^ 2)) :=
                mul_le_mul_of_nonneg_right hnum (by positivity)
            _ = 16 / (β₂ + β₃) := by field_simp [hS_pos.ne']; ring
        have h2 : 16 / (β₂ + β₃) < ε / 4 := by
          rw [div_lt_iff₀ hS_pos]
          have : 64 < (β₂ + β₃) * ε := by
            have := (div_lt_iff₀ hε).1 hS
            linarith only [this]
          linarith only [this]
        linarith only [h1, h2]
      have hmul1 : -(β₁) * (1 - uR) ≤ (β₂ + β₃ + Real.log 2) * (1 - uR) :=
        mul_le_mul_of_nonneg_right hneg_β₁ h1u_nonneg
      have hmul2 : (β₂ + β₃ + Real.log 2) * (1 - uR) ≤
          (β₂ + β₃ + Real.log 2) * (4 * (2 / (β₂ + β₃) ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1uR_exp.trans hexp_bound)
          (by linarith only [hβ₂_pos, hβ₃_pos, Real.log_pos (by norm_num : (1 : ℝ) < 2)])
      linarith only [hmul1, hmul2, hprod]
    have hentR_lt : -(1 / 2) * binaryNegEntropy uR < ε / 4 := by
      have h1u_mem : 1 - uR ∈ Set.Ioo (0 : ℝ) δ_ent :=
        ⟨sub_pos.2 huR_ioo.2, by
          linarith [huR_gt_min, le_max_right (1 - 1 / (4 * (q : ℝ))) (1 - δ_ent / 2),
            le_max_right (3 / 4 : ℝ) (max (1 - 1 / (4 * (q : ℝ))) (1 - δ_ent / 2))]⟩
      have hdist := hδ_ent
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h1u_mem.1]; exact h1u_mem.2,
          h1u_mem.1⟩
      rw [Real.dist_eq, sub_zero, binaryNegEntropy_one_sub] at hdist
      have hrew_ent : -(1 / 2) * binaryNegEntropy uR =
          -((1 / 2 : ℝ) * binaryNegEntropy uR) := by ring
      linarith only [hdist, le_abs_self (-((1 / 2 : ℝ) * binaryNegEntropy uR)), hrew_ent]
    have hsum_lower : -(ε / 2) < β₁ + β₂ + β₃ := by
      have hFR_le : scalarObj3p p q β₁ β₂ β₃ uR ≤
          (β₁ + β₂ + β₃) + (-β₁) * (1 - uR) - (1 / 2) * binaryNegEntropy uR := by
        rw [scalarObj3p_def]
        have hq_le : uR ^ q ≤ 1 := pow_le_one₀ huR_ioo.1.le huR_ioo.2.le
        have hp_le : uR ^ p ≤ 1 := pow_le_one₀ huR_ioo.1.le huR_ioo.2.le
        nlinarith only [hq_le, hp_le, hβ₂_pos, hβ₃_pos]
      linarith only [hFR_nonneg, hFR_le, hrem_R, hentR_lt, hε]
    have hhalf : ε / 2 < ε := half_lt_self hε
    dsimp only [β₁] at hsum_lower hsum_upper
    change |phaseSurfaceFun3p p q β₂ β₃ + β₂ + β₃| < ε
    exact abs_lt.2 ⟨by linarith only [hsum_lower, hhalf], by linarith only [hsum_upper, hhalf]⟩
  refine ⟨Metric.tendsto_nhds.2 fun ε hε ↦ (h_sum_lim ε hε).mono fun y hy ↦ by
    simpa [Real.dist_eq] using hy, ?_⟩
  rw [tendsto_atBot]
  intro b
  have h1 : ∀ᶠ y : ℝ × ℝ in atTop ×ˢ atTop, |phaseSurfaceFun3p p q y.1 y.2 + y.1 + y.2| < 1 :=
    h_sum_lim 1 zero_lt_one
  have h2 : ∀ᶠ y : ℝ × ℝ in atTop ×ˢ atTop, 1 - b ≤ y.1 ∧ 0 ≤ y.2 :=
    Filter.mem_prod_iff.2 ⟨Set.Ici (1 - b), Filter.Ici_mem_atTop _,
      Set.Ici 0, Filter.Ici_mem_atTop _, fun _ h ↦ h⟩
  filter_upwards [h1, h2] with y hy1 ⟨hy2, hy3⟩
  linarith [(abs_lt.1 hy1).2]

/-- Exact characterization of the nonnegativity interval of `paramCurveC3 p q` for
`2 ≤ p < q ≤ 5 * p - 1`. -/
theorem paramCurveC3_nonneg_iff {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ (paramCurveC3 p q u).2.1 ∧ 0 ≤ (paramCurveC3 p q u).2.2 ↔
      u ∈ Set.Icc (((p : ℝ) - 1) / p) (((q : ℝ) - 1) / q) := by
  obtain ⟨hp_pos, hq_pos, hp1_pos, hq1_pos⟩ := pos_params_3p hp hpq
  have hpq_neg : (p : ℝ) - q < 0 := by
    have : (p : ℝ) < q := by exact_mod_cast hpq
    linarith
  have hden2_neg :
      2 * (p : ℝ) * (p - 1 : ℝ) * ((p : ℝ) - q) * u ^ (p - 1) * (1 - u) ^ 2 < 0 := by
    have h1 : 0 < 2 * (p : ℝ) * (p - 1 : ℝ) * u ^ (p - 1) * (1 - u) ^ 2 := by
      have := hu.1; have := sub_pos.2 hu.2; positivity
    have : 2 * (p : ℝ) * (p - 1 : ℝ) * ((p : ℝ) - q) * u ^ (p - 1) * (1 - u) ^ 2 =
        ((p : ℝ) - q) * (2 * (p : ℝ) * (p - 1 : ℝ) * u ^ (p - 1) * (1 - u) ^ 2) := by ring
    rw [this]; exact mul_neg_of_neg_of_pos hpq_neg h1
  have hden3_pos :
      0 < 2 * (q : ℝ) * (q - 1 : ℝ) * ((q : ℝ) - p) * u ^ (q - 1) * (1 - u) ^ 2 := by
    have hqp_pos : (0 : ℝ) < (q : ℝ) - p := by linarith
    have := hu.1; have := sub_pos.2 hu.2; positivity
  rw [paramCurveC3_def]
  dsimp only
  rw [div_nonneg_iff, div_nonneg_iff]
  constructor
  · rintro ⟨⟨_, h2⟩ | ⟨h1, _⟩, ⟨h3, _⟩ | ⟨_, h4⟩⟩
    · linarith
    · linarith
    · refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hp_pos]; linarith
      · rw [le_div_iff₀ hq_pos]; linarith
    · linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨Or.inr ⟨?_, hden2_neg.le⟩, Or.inl ⟨?_, hden3_pos.le⟩⟩
    · have := (le_div_iff₀ hq_pos).1 hhi; linarith
    · have := (div_le_iff₀ hp_pos).1 hlo; linarith

private theorem paramCurveC3_peak_eq_one {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hq5 : q ≤ 5 * p - 1) {u : ℝ}
    (hu : u ∈ Set.Icc (((p : ℝ) - 1) / p) (((q : ℝ) - 1) / q)) :
    peakCurv3p p q (paramCurveC3 p q u).2.1 (paramCurveC3 p q u).2.2 = 1 ∧
      paramCurveC3 p q u ∈ phaseSurface3p p q ∧
      phaseSurfaceFun3p p q (paramCurveC3 p q u).2.1 (paramCurveC3 p q u).2.2 =
        (paramCurveC3 p q u).1 := by
  obtain ⟨hp_pos, hq_pos, hp1_pos, hq1_pos⟩ := pos_params_3p hp hpq
  have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(div_pos hp1_pos hp_pos).trans_le hu.1, hu.2.trans_lt ((div_lt_one hq_pos).2 (by linarith))⟩
  have hu_ne : u ≠ 0 := hu_ioo.1.ne'
  have h1u_ne : 1 - u ≠ 0 := (sub_pos.2 hu_ioo.2).ne'
  have hpq_ne : (p : ℝ) - q ≠ 0 := by
    have : (p : ℝ) < q := by exact_mod_cast hpq
    linarith
  have hqp_ne : (q : ℝ) - p ≠ 0 := by
    have : (p : ℝ) < q := by exact_mod_cast hpq
    linarith
  have hnonneg := (paramCurveC3_nonneg_iff hp hpq hu_ioo).2 hu
  let β₁ := (paramCurveC3 p q u).1
  let β₂ := (paramCurveC3 p q u).2.1
  let β₃ := (paramCurveC3 p q u).2.2
  have hW_u : genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) u = 1 := by
    rw [genW_def, curvCoeff3p_def]
    dsimp [β₂, β₃]; rw [paramCurveC3_def]; dsimp only
    have hq_eq : u ^ (q - 2) * u = u ^ (q - 1) := by
      rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
    have hp_eq : u ^ (p - 2) * u = u ^ (p - 1) := by
      rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
    have hpowq : u ^ (q - 1) ≠ 0 := pow_ne_zero _ hu_ne
    have hpowp : u ^ (p - 1) ≠ 0 := pow_ne_zero _ hu_ne
    calc u * (1 - u) * (2 * (
        ((p : ℝ) * u - (p - 1 : ℝ)) /
          (2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * u ^ (q - 1) * (1 - u) ^ 2) *
          q * (q - 1) * u ^ (q - 2) +
        ((q : ℝ) * u - (q - 1 : ℝ)) /
          (2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * u ^ (p - 1) * (1 - u) ^ 2) *
          p * (p - 1) * u ^ (p - 2)))
        = (1 - u) * (2 * (
            ((p : ℝ) * u - (p - 1 : ℝ)) /
              (2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * u ^ (q - 1) * (1 - u) ^ 2) *
              q * (q - 1) * (u ^ (q - 2) * u) +
            ((q : ℝ) * u - (q - 1 : ℝ)) /
              (2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * u ^ (p - 1) * (1 - u) ^ 2) *
              p * (p - 1) * (u ^ (p - 2) * u))) := by ring
      _ = (1 - u) * (2 * (
            ((p : ℝ) * u - (p - 1 : ℝ)) /
              (2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * u ^ (q - 1) * (1 - u) ^ 2) *
              q * (q - 1) * u ^ (q - 1) +
            ((q : ℝ) * u - (q - 1 : ℝ)) /
              (2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * u ^ (p - 1) * (1 - u) ^ 2) *
              p * (p - 1) * u ^ (p - 1))) := by rw [hq_eq, hp_eq]
      _ = 1 := by
          field_simp [hp_pos.ne', hq_pos.ne', hp1_pos.ne', hq1_pos.ne', hpq_ne, hqp_ne, hpowp,
            hpowq, h1u_ne]
          ring
  have hW'_u :
      2 * β₃ * q * (q - 1) * u ^ (q - 2) * ((q - 1 : ℝ) - q * u) +
        2 * β₂ * p * (p - 1) * u ^ (p - 2) * ((p - 1 : ℝ) - p * u) = 0 := by
    dsimp [β₂, β₃]; rw [paramCurveC3_def]; dsimp only
    have hq_eq : u ^ (q - 2) * u = u ^ (q - 1) := by
      rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
    have hp_eq : u ^ (p - 2) * u = u ^ (p - 1) := by
      rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
    have hpowq : u ^ (q - 1) ≠ 0 := pow_ne_zero _ hu_ne
    have hpowp : u ^ (p - 1) ≠ 0 := pow_ne_zero _ hu_ne
    have : u * (2 * (((p : ℝ) * u - (p - 1 : ℝ)) /
          (2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * u ^ (q - 1) * (1 - u) ^ 2) *
          q * (q - 1) * u ^ (q - 2) * ((q - 1 : ℝ) - q * u)) +
        2 * (((q : ℝ) * u - (q - 1 : ℝ)) /
          (2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * u ^ (p - 1) * (1 - u) ^ 2) *
          p * (p - 1) * u ^ (p - 2) * ((p - 1 : ℝ) - p * u))) = 0 := by
      calc _ = 2 * (((p : ℝ) * u - (p - 1 : ℝ)) /
              (2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * u ^ (q - 1) * (1 - u) ^ 2) *
              q * (q - 1) * (u ^ (q - 2) * u) * ((q - 1 : ℝ) - q * u)) +
            2 * (((q : ℝ) * u - (q - 1 : ℝ)) /
              (2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * u ^ (p - 1) * (1 - u) ^ 2) *
              p * (p - 1) * (u ^ (p - 2) * u) * ((p - 1 : ℝ) - p * u)) := by ring
        _ = 2 * (((p : ℝ) * u - (p - 1 : ℝ)) /
              (2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * u ^ (q - 1) * (1 - u) ^ 2) *
              q * (q - 1) * u ^ (q - 1) * ((q - 1 : ℝ) - q * u)) +
            2 * (((q : ℝ) * u - (q - 1 : ℝ)) /
              (2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * u ^ (p - 1) * (1 - u) ^ 2) *
              p * (p - 1) * u ^ (p - 1) * ((p - 1 : ℝ) - p * u)) := by rw [hq_eq, hp_eq]
        _ = 0 := by
            field_simp [hp_pos.ne', hq_pos.ne', hp1_pos.ne', hq1_pos.ne', hpq_ne, hqp_ne, hpowp,
              hpowq, h1u_ne]
            ring
    rcases mul_eq_zero.1 this with hu0 | h0
    · exact absurd hu0 hu_ne
    · linarith
  have hpsi_u :
      genPsi (fun x ↦ 2 * β₃ * q * x ^ (q - 1) + 2 * β₂ * p * x ^ (p - 1)) u = 2 * β₁ := by
    rw [genPsi_def]
    dsimp [β₁, β₂, β₃]; rw [paramCurveC3_def]; dsimp only
    have hpowq : u ^ (q - 1) ≠ 0 := pow_ne_zero _ hu_ne
    have hpowp : u ^ (p - 1) ≠ 0 := pow_ne_zero _ hu_ne
    field_simp [hp_pos.ne', hq_pos.ne', hp1_pos.ne', hq1_pos.ne', hpq_ne, hqp_ne, hpowp,
      hpowq, h1u_ne]
    ring
  have hne : β₂ ≠ 0 ∨ β₃ ≠ 0 := by
    rcases eq_or_lt_of_le hu.2 with huq | hlt_q
    · right
      intro h3
      dsimp [β₃] at h3; rw [paramCurveC3_def] at h3; dsimp only at h3
      have hden3 : 2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * u ^ (q - 1) * (1 - u) ^ 2 ≠ 0 := by
        have := hu_ioo.1; have := sub_pos.2 hu_ioo.2
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by norm_num) hq_pos.ne') hq1_pos.ne') hqp_ne) (pow_ne_zero _ hu_ne))
          (pow_ne_zero 2 h1u_ne)
      rw [div_eq_zero_iff] at h3
      rcases h3 with hnum | hden
      · have hup : (p : ℝ) * u = (p : ℝ) - 1 := by linarith
        have hu_lt : ((p : ℝ) - 1) / p < ((q : ℝ) - 1) / q := by
          have : (p : ℝ) < q := by exact_mod_cast hpq
          rw [div_lt_div_iff₀ hp_pos hq_pos]; nlinarith
        have : u = ((p : ℝ) - 1) / p := by rw [eq_div_iff hp_pos.ne']; linarith
        linarith
      · exact hden3 hden
    · left
      intro h2
      dsimp [β₂] at h2; rw [paramCurveC3_def] at h2; dsimp only at h2
      have hden2 : 2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * u ^ (p - 1) * (1 - u) ^ 2 ≠ 0 := by
        have := hu_ioo.1; have := sub_pos.2 hu_ioo.2
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by norm_num) hp_pos.ne') hp1_pos.ne') hpq_ne) (pow_ne_zero _ hu_ne))
          (pow_ne_zero 2 h1u_ne)
      rw [div_eq_zero_iff] at h2
      rcases h2 with hnum | hden
      · have := (lt_div_iff₀ hq_pos).1 hlt_q; linarith
      · exact hden2 hden
  obtain ⟨u_m, hum, hsup, hlt_off, _⟩ :=
    peakCurv3p_eq_of_ne_zero hp hpq hq5 hnonneg.1 hnonneg.2 hne
  obtain ⟨u_m', hum', hW_mono, hW_anti, hpos_left, hneg_right, _⟩ :=
    unimodal_3p_genW hp hpq hq5 hnonneg.1 hnonneg.2 hne
  have hm_eq : u_m' = u_m := by
    by_contra hne_m
    have h1 := hlt_off u_m' ⟨hum'.1.le, hum'.2.le⟩ hne_m
    have h2 : genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) u_m ≤
        genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) u_m' := by
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · exact (hW_anti ⟨le_rfl, hum'.2.le⟩ ⟨hlt.le, hum.2.le⟩ hlt).le
      · exact (hW_mono ⟨hum.1.le, hgt.le⟩ ⟨hum'.1.le, le_rfl⟩ hgt).le
    rw [← hsup] at h2
    linarith
  subst u_m'
  have hu_eq_um : u = u_m := by
    let W := genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x)
    have hW_deriv : HasDerivAt W 0 u := by
      simpa [W, hW'_u] using hasDerivAt_W3p hp (hp.trans hpq.le) β₂ β₃ u
    rcases lt_trichotomy u u_m with hlt | rfl | hgt
    · have := hpos_left u ⟨hu_ioo.1, hlt⟩
      rw [hW_deriv.deriv] at this
      exact absurd this (lt_irrefl _)
    · rfl
    · have := hneg_right u ⟨hgt, hu_ioo.2⟩
      rw [hW_deriv.deriv] at this
      exact absurd this (lt_irrefl _)
  have hpeak1 : peakCurv3p p q β₂ β₃ = 1 := by rw [hsup, ← hu_eq_um, hW_u]
  let g := fun x : ℝ ↦ 2 * β₃ * x ^ q + 2 * β₂ * x ^ p
  let g' := fun x : ℝ ↦ 2 * β₃ * q * x ^ (q - 1) + 2 * β₂ * p * x ^ (p - 1)
  have hg := hasDerivAt_3p_g hp (hp.trans hpq.le) β₂ β₃
  have hg' := hasDerivAt_3p_g' hp (hp.trans hpq.le) β₂ β₃
  have hW_lt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ u_m →
      genW (fun t ↦ 2 * curvCoeff3p p q β₂ β₃ t) x < 1 := fun x hx hnex ↦ by
    rw [← hpeak1]; exact hlt_off x ⟨hx.1.le, hx.2.le⟩ hnex
  have h_uniq := strictConcaveOn_and_uniq_of_genW_lt_one_off_pt hg hg' u_m hW_lt (2 * β₁)
  have h_u_max : IsMaxOn (scalarObj3p p q β₁ β₂ β₃) (Set.Icc 0 1) u := by
    obtain ⟨ux, hux, hmx, _⟩ := exists_isMaxOn_scalarObj3p p q β₁ β₂ β₃
    rw [scalarObj3p_eq_genObj] at hmx
    obtain ⟨hux_ioo, hpsix⟩ := mem_Ioo_and_genPsi_eq_of_isMaxOn hg ⟨hux.1.le, hux.2.le⟩ hmx
    have hpsi_mono : StrictMonoOn (genPsi g') (Set.Ioo 0 1) := by
      refine strictMonoOn_Ioo_of_deriv_pos_off_pt u_m
        (continuousOn_genPsi (Differentiable.continuous fun t ↦ (hg' t).differentiableAt))
        fun t ht hnet ↦ ?_
      rw [(hasDerivAt_genPsi hg' ht).deriv]
      exact div_pos (sub_pos.2 (hW_lt t ht hnet)) (mul_pos ht.1 (sub_pos.2 ht.2))
    have hux_eq : ux = u := hpsi_mono.injOn hux_ioo hu_ioo (hpsix.trans hpsi_u.symm)
    rw [scalarObj3p_eq_genObj]; rwa [← hux_eq]
  have h_star_eq : uStar3p p q β₁ β₂ β₃ = u :=
    h_uniq.2 (uStar3p p q β₁ β₂ β₃)
      ⟨(uStar3p_mem_Ioo p q β₁ β₂ β₃).1.le, (uStar3p_mem_Ioo p q β₁ β₂ β₃).2.le⟩
      u ⟨hu_ioo.1.le, hu_ioo.2.le⟩
      (by rw [← scalarObj3p_eq_genObj]; exact isMaxOn_uStar3p p q β₁ β₂ β₃)
      (by rw [← scalarObj3p_eq_genObj]; exact h_u_max)
  have hmem_S : paramCurveC3 p q u ∈ phaseSurface3p p q := by
    rw [phaseSurface3p_def, Set.mem_sdiff, ← Prod.mk.eta (p := paramCurveC3 p q u),
      mem_replicaSymmetricDomain3p_iff]
    refine ⟨hnonneg, fun hreg ↦ ?_⟩
    rw [regSet3p_iff_mem_and_lt] at hreg
    have hnd := hreg.2
    rw [show uStar3p p q (paramCurveC3 p q u).1 (paramCurveC3 p q u).2.1 (paramCurveC3 p q u).2.2 =
      u from h_star_eq, hW_u] at hnd
    exact lt_irrefl _ hnd
  exact ⟨hpeak1, hmem_S, (eq_phaseSurfaceFun3p_of_mem hp hpq hq5 hmem_S).2.symm⟩

/-- Boundary inclusions `curveC1`, `curveC2`, and `curveC3 ⊆ phaseSurface3p p q` for
`2 ≤ p < q ≤ 5 * p - 1`. -/
theorem curveC1_subset_phaseSurface3p (p q : ℕ) :
    curveC1 p q ⊆ phaseSurface3p p q := by
  rw [curveC1_def]
  exact Set.inter_subset_left

theorem curveC2_subset_phaseSurface3p (p q : ℕ) :
    curveC2 p q ⊆ phaseSurface3p p q := by
  rw [curveC2_def]
  exact Set.inter_subset_left

theorem curveC3_subset_phaseSurface3p {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hq5 : q ≤ 5 * p - 1) :
    curveC3 p q ⊆ phaseSurface3p p q := by
  rw [curveC3_def]
  rintro x ⟨u, hu, rfl⟩
  exact (paramCurveC3_peak_eq_one hp hpq hq5 hu).2.1

/-- Complete identification of `curveC3 p q` with the boundary
`{x ∈ phaseSurface3p p q | peakCurv3p = 1}` for `2 ≤ p < q ≤ 5 * p - 1`. -/
theorem curveC3_eq_peakOne {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq5 : q ≤ 5 * p - 1) :
    curveC3 p q = {x ∈ phaseSurface3p p q | peakCurv3p p q x.2.1 x.2.2 = 1} := by
  ext ⟨β₁, β₂, β₃⟩
  constructor
  · rw [curveC3_def]
    rintro ⟨u, hu, heq⟩
    have h := paramCurveC3_peak_eq_one hp hpq hq5 hu
    rw [← heq]
    exact ⟨h.2.1, h.1⟩
  · rintro ⟨hmem, hpeak⟩
    have hne : β₂ ≠ 0 ∨ β₃ ≠ 0 := by
      by_contra h0; push Not at h0
      rw [h0.1, h0.2, peakCurv3p_zero_zero] at hpeak; linarith
    have hmem' := hmem
    rw [phaseSurface3p_def, Set.mem_sdiff, mem_replicaSymmetricDomain3p_iff] at hmem'
    obtain ⟨u_m, hum, hsup, hlt_off, h_ge_up, h_le_uq⟩ :=
      peakCurv3p_eq_of_ne_zero hp hpq hq5 hmem'.1.1 hmem'.1.2 hne
    have hW_max : IsMaxOn (genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x)) (Set.Icc 0 1) u_m := by
      intro t ht
      by_cases htu : t = u_m
      · rw [htu]; exact le_rfl
      · rw [← hsup]
        exact (hlt_off t ht htu).le
    have hW_deriv0 : deriv (genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x)) u_m = 0 :=
      (hW_max.isLocalMax (Icc_mem_nhds hum.1 hum.2)).deriv_eq_zero
    have hlin1 : 2 * β₃ * q * (q - 1) * u_m ^ (q - 2) * ((q - 1 : ℝ) - q * u_m) +
        2 * β₂ * p * (p - 1) * u_m ^ (p - 2) * ((p - 1 : ℝ) - p * u_m) = 0 := by
      have hd := (hasDerivAt_W3p hp (hp.trans hpq.le) β₂ β₃ u_m).deriv
      linarith
    have hlin2 : u_m * (1 - u_m) *
        (2 * (β₃ * q * (q - 1) * u_m ^ (q - 2) + β₂ * p * (p - 1) * u_m ^ (p - 2))) = 1 := by
      have hw := hsup.symm.trans hpeak
      rw [genW_def, curvCoeff3p_def] at hw
      exact hw
    obtain ⟨hp_pos, hq_pos, hp1_pos, hq1_pos⟩ := pos_params_3p hp hpq
    have hu_ne : u_m ≠ 0 := hum.1.ne'
    have h1u_ne : 1 - u_m ≠ 0 := (sub_pos.2 hum.2).ne'
    have hpq_ne : (p : ℝ) - q ≠ 0 := by
      have : (p : ℝ) < q := by exact_mod_cast hpq
      linarith
    have hqp_ne : (q : ℝ) - p ≠ 0 := by
      have : (p : ℝ) < q := by exact_mod_cast hpq
      linarith
    have hq_eq : u_m ^ (q - 2) * u_m = u_m ^ (q - 1) := by
      rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
    have hp_eq : u_m ^ (p - 2) * u_m = u_m ^ (p - 1) := by
      rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
    have hpowq : u_m ^ (q - 1) ≠ 0 := pow_ne_zero _ hu_ne
    have hpowp : u_m ^ (p - 1) ≠ 0 := pow_ne_zero _ hu_ne
    have hβ₂_eq :
        β₂ = ((q : ℝ) * u_m - (q - 1 : ℝ)) /
          (2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * u_m ^ (p - 1) * (1 - u_m) ^ 2) := by
      have hcomb : ((q - 1 : ℝ) - q * u_m) *
            (u_m * (1 - u_m) * (2 * (β₃ * q * (q - 1) * u_m ^ (q - 2) +
              β₂ * p * (p - 1) * u_m ^ (p - 2)))) -
          u_m * (1 - u_m) *
            (2 * β₃ * q * (q - 1) * u_m ^ (q - 2) * ((q - 1 : ℝ) - q * u_m) +
              2 * β₂ * p * (p - 1) * u_m ^ (p - 2) * ((p - 1 : ℝ) - p * u_m)) =
          ((q - 1 : ℝ) - q * u_m) * 1 - u_m * (1 - u_m) * 0 := by
        rw [hlin2, hlin1]
      have hsimp : 2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * u_m ^ (p - 1) * (1 - u_m) ^ 2 * β₂ =
          (q : ℝ) * u_m - (q - 1 : ℝ) := by
        have hring :
            -(2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * (u_m ^ (p - 2) * u_m) *
                (1 - u_m) ^ 2 * β₂) =
              ((q - 1 : ℝ) - q * u_m) *
                (u_m * (1 - u_m) * (2 * (β₃ * q * (q - 1) * u_m ^ (q - 2) +
                  β₂ * p * (p - 1) * u_m ^ (p - 2)))) -
              u_m * (1 - u_m) *
                (2 * β₃ * q * (q - 1) * u_m ^ (q - 2) * ((q - 1 : ℝ) - q * u_m) +
                  2 * β₂ * p * (p - 1) * u_m ^ (p - 2) * ((p - 1 : ℝ) - p * u_m)) := by ring
        rw [hp_eq] at hring
        linarith
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) hp_pos.ne') hp1_pos.ne') hpq_ne) hpowp)
        (pow_ne_zero 2 h1u_ne))]
      linarith
    have hβ₃_eq :
        β₃ = ((p : ℝ) * u_m - (p - 1 : ℝ)) /
          (2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * u_m ^ (q - 1) * (1 - u_m) ^ 2) := by
      have hcomb : ((p - 1 : ℝ) - p * u_m) *
            (u_m * (1 - u_m) * (2 * (β₃ * q * (q - 1) * u_m ^ (q - 2) +
              β₂ * p * (p - 1) * u_m ^ (p - 2)))) -
          u_m * (1 - u_m) *
            (2 * β₃ * q * (q - 1) * u_m ^ (q - 2) * ((q - 1 : ℝ) - q * u_m) +
              2 * β₂ * p * (p - 1) * u_m ^ (p - 2) * ((p - 1 : ℝ) - p * u_m)) =
          ((p - 1 : ℝ) - p * u_m) * 1 - u_m * (1 - u_m) * 0 := by
        rw [hlin2, hlin1]
      have hsimp : 2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * u_m ^ (q - 1) * (1 - u_m) ^ 2 * β₃ =
          (p : ℝ) * u_m - (p - 1 : ℝ) := by
        have hring :
            -(2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * (u_m ^ (q - 2) * u_m) *
                (1 - u_m) ^ 2 * β₃) =
              ((p - 1 : ℝ) - p * u_m) *
                (u_m * (1 - u_m) * (2 * (β₃ * q * (q - 1) * u_m ^ (q - 2) +
                  β₂ * p * (p - 1) * u_m ^ (p - 2)))) -
              u_m * (1 - u_m) *
                (2 * β₃ * q * (q - 1) * u_m ^ (q - 2) * ((q - 1 : ℝ) - q * u_m) +
                  2 * β₂ * p * (p - 1) * u_m ^ (p - 2) * ((p - 1 : ℝ) - p * u_m)) := by ring
        rw [hq_eq] at hring
        linarith
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) hq_pos.ne') hq1_pos.ne') hqp_ne) hpowq)
        (pow_ne_zero 2 h1u_ne))]
      linarith
    have h23_eq : ((paramCurveC3 p q u_m).2.1, (paramCurveC3 p q u_m).2.2) = (β₂, β₃) := by
      rw [paramCurveC3_def]; exact Prod.ext hβ₂_eq.symm hβ₃_eq.symm
    have hmem_c3 : paramCurveC3 p q u_m ∈ phaseSurface3p p q :=
      (paramCurveC3_peak_eq_one hp hpq hq5 ⟨h_ge_up, h_le_uq⟩).2.1
    have hmem_c3' : (paramCurveC3 p q u_m).1 = phaseSurfaceFun3p p q β₂ β₃ := by
      have h := (eq_phaseSurfaceFun3p_of_mem hp hpq hq5 hmem_c3).2
      rw [congrArg Prod.fst h23_eq, congrArg Prod.snd h23_eq] at h
      exact h
    have hβ₁_eq : (paramCurveC3 p q u_m).1 = β₁ :=
      hmem_c3'.trans (eq_phaseSurfaceFun3p_of_mem hp hpq hq5 hmem).2.symm
    rw [curveC3_def]
    refine ⟨u_m, ⟨h_ge_up, h_le_uq⟩, ?_⟩
    exact Prod.ext hβ₁_eq (Prod.ext (congrArg Prod.fst h23_eq) (congrArg Prod.snd h23_eq))

end Papers.arxiv_2507_17484
end
