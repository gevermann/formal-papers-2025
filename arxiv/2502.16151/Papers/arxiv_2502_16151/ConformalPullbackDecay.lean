module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.ConformalChartBounds
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic

/-!
# Pullback Asymptotic Decay and `L²` Integrability on `Space3`

Formalization of the smooth pullback decay and `L²` integrability propositions in Section 3.3
(`SciPostversion2__1_.tex:325-350`) of Borsboom and Posthuma (`arXiv:2502.16151v4`):

* `radialCompactify_pullback_oneForm_decay_and_integrable`: spherical decay
  `O(r⁻², 1, |sin θ|)` for smooth `1`-forms on `D³`, sharpened to `O(r⁻², r⁻¹, |sin θ| r⁻¹)`
  with global `L²` integrability when vanishing on `∂D³ = S²`.
* `radialCompactify_pullback_twoForm_decay_and_integrable`: unconditional spherical decay
  `O(r⁻², |sin θ| r⁻², |sin θ|)` and global `L²` integrability for smooth `2`-forms on `D³`.
-/

public section

noncomputable section

open Bundle ExteriorCalculus Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-! ### Pullback Asymptotic Decay and `L²` Integrability on `Space3`
(`SciPostversion2__1_.tex:325-350`) -/

section ConformalAnalysis

/-- **Pullback decay & `L²` integrability of smooth `1`-forms
(`SciPostversion2__1_.tex:325-342`)**:
1. Pulling back any smooth `1`-form `α̂` on `CompactSpace3 = D³` along `radialCompactify` gives
   `α_r = O(r⁻²)`, `α_θ = O(1)`, and `α_φ = O(|sin θ|)`.
2. If `α̂` vanishes on `∂D³ = S²` (i.e. `compactBoundary3Incl^* α̂ = 0`), then `α_θ = O(r⁻¹)` and
   `α_φ = O(|sin θ| r⁻¹)`, and `g_Σ(α, α)` is globally `Integrable` on `Space3`. -/
theorem radialCompactify_pullback_oneForm_decay_and_integrable
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ)
    (αhat : SmoothForm (𝓡∂ 3) CompactSpace3 (AdjointLieFiber IG G) 1) :
    let α := SmoothForm.mpullback radialCompactify contMDiff_radialCompactify αhat
    (∃ C ≥ (0 : ℝ), ∀ (r θ φ : ℝ), 1 ≤ r →
      ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r]‖ ≤ C * r ^ (-2 : ℝ) ∧
      ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r t φ) θ]‖ ≤ C ∧
      ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤ C * |Real.sin θ|) ∧
    ((∀ (q : CompactBoundary3) (v : TangentSpace (𝓡 2) q),
        αhat.1 (compactBoundary3Incl q) ![mfderiv (𝓡 2) (𝓡∂ 3) compactBoundary3Incl q v] = 0) →
      (∃ C ≥ (0 : ℝ), ∀ (r θ φ : ℝ), 1 ≤ r →
        ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r]‖ ≤ C * r ^ (-2 : ℝ) ∧
        ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r t φ) θ]‖ ≤ C * r ^ (-1 : ℝ) ∧
        ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤
          C * |Real.sin θ| * r ^ (-1 : ℝ)) ∧
      Integrable (fun x : Space3 ↦ ymPointwiseInner κ 1 (α.1 x) (α.1 x))) := by
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ Space3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro α
  obtain ⟨M, hM, δ, hδ, hcov⟩ := compactSpace3_chart_form_bounds αhat
  have h_uncond : ∀ (r θ φ : ℝ), 1 ≤ r →
      ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r]‖ ≤
        (M ^ 2 * 2 / Real.pi) * r ^ (-2 : ℝ) ∧
      ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r t φ) θ]‖ ≤ M ^ 2 ∧
      ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤ M ^ 2 * |Real.sin θ| := by
    intro r θ φ hr1
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hpb (w : Space3) :
        ‖α.1 (sphPoint r θ φ) ![w]‖ ≤ M ^ 2 *
          ‖fderiv ℝ (fun z : Space3 ↦ (radialCompactify z : Space3)) (sphPoint r θ φ) w‖ := by
      have h := radialCompactify_pullback_norm_le αhat hM hδ hcov (sphPoint r θ φ) ![w]
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at h
      exact h
    obtain ⟨hnr, hnθ, hnφ⟩ := radialCompactify_sph_norms hr θ φ
    refine ⟨(hpb _).trans ?_, (hpb _).trans ?_, (hpb _).trans ?_⟩
    · calc _ ≤ M ^ 2 * ((2 / Real.pi) * r ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hnr (sq_nonneg M)
        _ = (M ^ 2 * 2 / Real.pi) * r ^ (-2 : ℝ) := by ring
    · exact (mul_le_mul_of_nonneg_left hnθ (sq_nonneg M)).trans_eq (mul_one _)
    · exact mul_le_mul_of_nonneg_left hnφ (sq_nonneg M)
  refine ⟨⟨max (M ^ 2 * 2 / Real.pi) (M ^ 2), le_trans (sq_nonneg M) (le_max_right _ _),
      fun r θ φ hr1 ↦ ?_⟩, fun hvan ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h_uncond r θ φ hr1
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _)),
      h2.trans (le_max_right _ _),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
  · have hdecay : ∃ C ≥ (0 : ℝ), ∀ (r θ φ : ℝ), 1 ≤ r →
        ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r]‖ ≤ C * r ^ (-2 : ℝ) ∧
        ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r t φ) θ]‖ ≤ C * r ^ (-1 : ℝ) ∧
        ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤
          C * |Real.sin θ| * r ^ (-1 : ℝ) := by
      let R0 : ℝ := max 1 (4 / (Real.pi * δ))
      let C1 : ℝ := max (max (M ^ 2 * 2 / Real.pi) (M ^ 2 * R0)) (4 * M ^ 2 / Real.pi)
      refine ⟨C1, le_trans (by positivity : 0 ≤ 4 * M ^ 2 / Real.pi) (le_max_right _ _),
        fun r θ φ hr1 ↦ ?_⟩
      have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      obtain ⟨hrb, hθb, hφb⟩ := h_uncond r θ φ hr1
      have hrb' : ‖α.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r]‖ ≤
          C1 * r ^ (-2 : ℝ) :=
        hrb.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
          (Real.rpow_nonneg hr.le _))
      by_cases hrR0 : R0 ≤ r
      · set x := sphPoint r θ φ
        let q : CompactBoundary3 := ⟨sphRadialVec θ φ, by
          rw [mem_sphere_zero_iff_norm]; exact (orthonormal_sphFrame θ φ).1 0⟩
        let qb : CompactSpace3 := compactBoundary3Incl q
        have hdist_yq : ‖(radialCompactify x : Space3) - qb‖ ≤ 2 / (Real.pi * r) := by
          rw [compactBoundary3Incl_coe, radialCompactify_sphPoint hr θ φ,
            show (2 * Real.arctan r / Real.pi) • sphRadialVec θ φ - sphRadialVec θ φ =
              -((1 - 2 * Real.arctan r / Real.pi) • sphRadialVec θ φ) by module,
            norm_neg, norm_smul, Real.norm_of_nonneg (one_sub_two_arctan_div_pi_le hr).1,
            show ‖sphRadialVec θ φ‖ = 1 from (orthonormal_sphFrame θ φ).1 0, mul_one]
          exact (one_sub_two_arctan_div_pi_le hr).2
        have hdist_lt : ‖(radialCompactify x : Space3) - qb‖ < δ := by
          have h2le : 2 / (Real.pi * r) ≤ δ / 2 := by
            rw [div_le_div_iff₀ (mul_pos Real.pi_pos hr) zero_lt_two]
            have h1 := (div_le_iff₀ (mul_pos Real.pi_pos hδ)).mp ((le_max_right 1 _).trans hrR0)
            linarith
          exact hdist_yq.trans_lt (h2le.trans_lt (half_lt_self hδ))
        have hdist_le_δ : ‖(radialCompactify x : Space3) - qb‖ ≤ δ := hdist_lt.le
        obtain ⟨e, hbd, hlip, φe, hinv, hinv_lip⟩ := hcov qb
        have hq0 : ‖(qb : Space3) - qb‖ ≤ δ := by simp [hδ.le]
        have hev : ∀ᶠ z in nhds x, extChartAt (𝓡∂ 3) e (radialCompactify z) =
            EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2
              (φe (radialCompactify z)) := by
          have hcont : Continuous (fun z : Space3 ↦ ‖(radialCompactify z : Space3) - qb‖) :=
            (contDiff_radialCompactify_coe.continuous.sub continuous_const).norm
          filter_upwards [IsOpen.mem_nhds (isOpen_lt hcont continuous_const) hdist_lt] with z hz
          exact (hinv (radialCompactify z) (le_of_lt hz)).2.1
        have h_ang_bound (u : Space3) (hu_norm : ‖u‖ = 1) (hu_orth : ⟪sphRadialVec θ φ, u⟫_ℝ = 0)
            (s : ℝ) :
            ‖(RoughForm.inChartAt αhat.1 e (extChartAt (𝓡∂ 3) e (radialCompactify x)))
                ![fderiv ℝ (fun w : Space3 ↦
                    EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φe w))
                  (radialCompactify x) (s • u)]‖ ≤
                (4 * M ^ 2 / Real.pi) * |s| * r ^ (-1 : ℝ) := by
          let invφ : Space3 → Space3 := fun w ↦
            EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φe w)
          have hzero :
              (RoughForm.inChartAt αhat.1 e (extChartAt (𝓡∂ 3) e qb)) ![fderiv ℝ invφ qb u] =
                0 := by
            let vq : TangentSpace (𝓡 2) q := (TauCeti.sphereTangentEquiv q).symm
              ⟨u, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
                rw [real_inner_comm]; exact hu_orth)⟩
            have hvq_eq : mfderiv (𝓡 2) 𝓘(ℝ, Space3) Subtype.val q vq = u := by
              rw [← TauCeti.coe_sphereTangentEquiv_apply q vq, show vq = _ from rfl,
                (TauCeti.sphereTangentEquiv q).apply_symm_apply]
            have hincl_smooth : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ compactBoundary3Incl :=
              TauCeti.contMDiff_iff_comp_subtypeVal_closedBall.mpr
                ((funext compactBoundary3Incl_coe : Subtype.val ∘ compactBoundary3Incl =
                  Subtype.val) ▸ contMDiff_coe_sphere (n := 2))
            have hv := hvan q vq
            rw [TauCeti.RoughForm.apply_eq_inChartAt_mvfderiv αhat.1 (hbd qb hq0).1] at hv
            have hev_qb : extChartAt (𝓡∂ 3) e =ᶠ[nhds qb] (fun z : CompactSpace3 ↦ invφ z) := by
              have hcont : Continuous (fun z : CompactSpace3 ↦ ‖(z : Space3) - qb‖) :=
                (continuous_subtype_val.sub continuous_const).norm
              filter_upwards [IsOpen.mem_nhds (isOpen_lt hcont continuous_const)
                (by simpa using hδ)] with z hz
              exact (hinv z (le_of_lt hz)).2.1
            have hsub_md : MDifferentiable (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val :=
              (TauCeti.contMDiff_subtypeVal_closedBall (k := 1)).mdifferentiable one_ne_zero
            have hmvf : mvfderiv (𝓡∂ 3) (extChartAt (𝓡∂ 3) e) qb
                (mfderiv (𝓡 2) (𝓡∂ 3) compactBoundary3Incl q vq) = fderiv ℝ invφ qb u := by
              rw [Filter.EventuallyEq.mvfderiv_eq hev_qb]
              have hinv_d : DifferentiableAt ℝ invφ qb :=
                ((EuclideanGeometry.contDiffAt_inversion (n := 1)
                  (hinv qb hq0).1).differentiableAt one_ne_zero).comp _
                  φe.toContinuousLinearEquiv.differentiableAt
              have hc2 := mvfderiv_comp q (hinv_d.mdifferentiableAt.comp qb (hsub_md qb))
                (hincl_smooth.mdifferentiable (by simp) q)
              have hfn : ((fun z : CompactSpace3 ↦ invφ z) ∘ compactBoundary3Incl) =
                  invφ ∘ (Subtype.val : CompactBoundary3 → Space3) :=
                funext fun z ↦ congrArg invφ (compactBoundary3Incl_coe z)
              have hinv_dq : DifferentiableAt ℝ invφ (q : Space3) := by
                rwa [← compactBoundary3Incl_coe q]
              have hc3 := mvfderiv_comp q hinv_dq.mdifferentiableAt
                (((contMDiff_coe_sphere (n := 2)).mdifferentiable one_ne_zero q))
              have h1 : mvfderiv (𝓡∂ 3) (fun z : CompactSpace3 ↦ invφ z) qb
                  (mfderiv (𝓡 2) (𝓡∂ 3) compactBoundary3Incl q vq) =
                  mvfderiv (𝓡 2) (invφ ∘ Subtype.val) q vq := by
                rw [← hfn]; exact DFunLike.congr_fun hc2.symm vq
              rw [h1, hc3, ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, hvq_eq]
              change fderiv ℝ invφ (q : Space3) u = fderiv ℝ invφ qb u
              rw [compactBoundary3Incl_coe]
            rw [show (fun i ↦ mvfderiv (𝓡∂ 3) (extChartAt (𝓡∂ 3) e) qb
                (![mfderiv (𝓡 2) (𝓡∂ 3) compactBoundary3Incl q vq] i)) =
                ![fderiv ℝ invφ qb u] from funext fun i ↦ by fin_cases i; exact hmvf] at hv
            exact hv
          let ωy := RoughForm.inChartAt αhat.1 e (extChartAt (𝓡∂ 3) e (radialCompactify x))
          let ωq := RoughForm.inChartAt αhat.1 e (extChartAt (𝓡∂ 3) e qb)
          let Dy := fderiv ℝ invφ (radialCompactify x)
          let Dq := fderiv ℝ invφ qb
          have hsplit : ωy ![Dy (s • u)] = s • ((ωy - ωq) ![Dy u] + ωq ![(Dy - Dq) u]) := by
            have hsub : ωq ![Dy u - Dq u] = ωq ![Dy u] - ωq ![Dq u] := by
              have h1 : (![Dy u - Dq u] : Fin 1 → Space3) =
                  Function.update ![Dy u] 0 (Dy u - Dq u) := by ext i; fin_cases i; rfl
              have h2 : Function.update ![Dy u] 0 (Dy u) = ![Dy u] := by ext i; fin_cases i; rfl
              have h3 : Function.update ![Dy u] 0 (Dq u) = ![Dq u] := by ext i; fin_cases i; rfl
              rw [h1, ωq.map_update_sub, h2, h3]
            rw [map_smul, alt1_smul, ContinuousAlternatingMap.sub_apply, sub_apply, hsub,
              hzero, sub_zero, sub_add_cancel]
          rw [hsplit, norm_smul, Real.norm_eq_abs]
          have ht1 : ‖(ωy - ωq) ![Dy u]‖ ≤ M ^ 2 * ‖(radialCompactify x : Space3) - qb‖ := by
            have h1 := (ωy - ωq).le_opNorm ![Dy u]
            simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at h1
            have h2 : ‖Dy u‖ ≤ M := by
              refine (Dy.le_opNorm u).trans ?_
              rw [hu_norm, mul_one]; exact (hinv (radialCompactify x) hdist_le_δ).2.2
            calc _ ≤ ‖ωy - ωq‖ * ‖Dy u‖ := h1
              _ ≤ (M * ‖(radialCompactify x : Space3) - qb‖) * M :=
                  mul_le_mul (hlip (radialCompactify x) qb hdist_le_δ hq0) h2 (norm_nonneg _)
                    (by positivity)
              _ = M ^ 2 * ‖(radialCompactify x : Space3) - qb‖ := by ring
          have ht2 : ‖ωq ![(Dy - Dq) u]‖ ≤ M ^ 2 * ‖(radialCompactify x : Space3) - qb‖ := by
            have h1 := ωq.le_opNorm ![(Dy - Dq) u]
            simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at h1
            have h2 : ‖(Dy - Dq) u‖ ≤ M * ‖(radialCompactify x : Space3) - qb‖ := by
              refine ((Dy - Dq).le_opNorm u).trans ?_
              rw [hu_norm, mul_one]; exact hinv_lip (radialCompactify x) qb hdist_le_δ hq0
            calc _ ≤ ‖ωq‖ * ‖(Dy - Dq) u‖ := h1
              _ ≤ M * (M * ‖(radialCompactify x : Space3) - qb‖) :=
                  mul_le_mul (hbd qb hq0).2 h2 (norm_nonneg _) hM
              _ = M ^ 2 * ‖(radialCompactify x : Space3) - qb‖ := by ring
          have hsum : ‖(ωy - ωq) ![Dy u] + ωq ![(Dy - Dq) u]‖ ≤
              (4 * M ^ 2 / Real.pi) * r ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]
            calc _ ≤ ‖(ωy - ωq) ![Dy u]‖ + ‖ωq ![(Dy - Dq) u]‖ := norm_add_le _ _
              _ ≤ 2 * M ^ 2 * ‖(radialCompactify x : Space3) - qb‖ := by linarith
              _ ≤ 2 * M ^ 2 * (2 / (Real.pi * r)) :=
                  mul_le_mul_of_nonneg_left hdist_yq (by positivity)
              _ = (4 * M ^ 2 / Real.pi) * r⁻¹ := by ring
          calc |s| * ‖(ωy - ωq) ![Dy u] + ωq ![(Dy - Dq) u]‖
              ≤ |s| * ((4 * M ^ 2 / Real.pi) * r ^ (-1 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsum (abs_nonneg s)
            _ = (4 * M ^ 2 / Real.pi) * |s| * r ^ (-1 : ℝ) := by ring
        obtain ⟨_, hdθ, hdφ⟩ := fderiv_radialCompactify_sph hr θ φ
        have hfac_le : |2 * Real.arctan r / Real.pi| ≤ 1 := by
          rw [abs_of_nonneg (by positivity), div_le_one Real.pi_pos]
          linarith [Real.arctan_lt_pi_div_two r]
        refine ⟨hrb', ?_, ?_⟩
        · have hpb_θ := pullback_inChart_apply αhat e φe x (hbd _ hdist_le_δ).1 hev
            (hinv _ hdist_le_δ).1 (fun _ ↦ (deriv (fun t ↦ sphPoint r t φ) θ :
              TangentSpace 𝓘(ℝ, Space3) x))
          have heq_θ : α.1 x ![deriv (fun t ↦ sphPoint r t φ) θ] =
              (RoughForm.inChartAt αhat.1 e (extChartAt (𝓡∂ 3) e (radialCompactify x)))
                ![fderiv ℝ (fun z : Space3 ↦
                    EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φe z))
                  (radialCompactify x)
                  (fderiv ℝ (fun z : Space3 ↦ (radialCompactify z : Space3)) x
                    (deriv (fun t ↦ sphPoint r t φ) θ))] := by
            refine (congrArg (α.1 x) (funext fun i ↦ by fin_cases i; rfl)).trans
              (hpb_θ.trans (congrArg
                (RoughForm.inChartAt αhat.1 e (extChartAt (𝓡∂ 3) e (radialCompactify x)))
                (funext fun i ↦ by fin_cases i; rfl)))
          rw [heq_θ, hdθ]
          refine (h_ang_bound (sphThetaVec θ φ) ((orthonormal_sphFrame θ φ).1 1)
            ((orthonormal_sphFrame θ φ).2 (by decide : (0 : Fin 3) ≠ 1))
            (2 * Real.arctan r / Real.pi)).trans ?_
          calc (4 * M ^ 2 / Real.pi) * |2 * Real.arctan r / Real.pi| * r ^ (-1 : ℝ)
              ≤ (4 * M ^ 2 / Real.pi) * 1 * r ^ (-1 : ℝ) := by gcongr
            _ ≤ C1 * r ^ (-1 : ℝ) := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)
        · have hpb_φ := pullback_inChart_apply αhat e φe x (hbd _ hdist_le_δ).1 hev
            (hinv _ hdist_le_δ).1 (fun _ ↦ (deriv (fun t ↦ sphPoint r θ t) φ :
              TangentSpace 𝓘(ℝ, Space3) x))
          have heq_φ : α.1 x ![deriv (fun t ↦ sphPoint r θ t) φ] =
              (RoughForm.inChartAt αhat.1 e (extChartAt (𝓡∂ 3) e (radialCompactify x)))
                ![fderiv ℝ (fun z : Space3 ↦
                    EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φe z))
                  (radialCompactify x)
                  (fderiv ℝ (fun z : Space3 ↦ (radialCompactify z : Space3)) x
                    (deriv (fun t ↦ sphPoint r θ t) φ))] := by
            refine (congrArg (α.1 x) (funext fun i ↦ by fin_cases i; rfl)).trans
              (hpb_φ.trans (congrArg
                (RoughForm.inChartAt αhat.1 e (extChartAt (𝓡∂ 3) e (radialCompactify x)))
                (funext fun i ↦ by fin_cases i; rfl)))
          rw [heq_φ, hdφ]
          refine (h_ang_bound (sphPhiVec φ) ((orthonormal_sphFrame θ φ).1 2)
            ((orthonormal_sphFrame θ φ).2 (by decide : (0 : Fin 3) ≠ 2))
            ((2 * Real.arctan r / Real.pi) * Real.sin θ)).trans ?_
          rw [abs_mul]
          calc (4 * M ^ 2 / Real.pi) * (|2 * Real.arctan r / Real.pi| * |Real.sin θ|) *
                  r ^ (-1 : ℝ)
              ≤ (4 * M ^ 2 / Real.pi) * (1 * |Real.sin θ|) * r ^ (-1 : ℝ) := by gcongr
            _ ≤ C1 * |Real.sin θ| * r ^ (-1 : ℝ) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
                  (Real.rpow_nonneg hr.le _)
      · push Not at hrR0
        have hr_inv : 1 ≤ R0 * r ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hr]; exact hrR0.le
        have hC_ge : M ^ 2 * R0 ≤ C1 := le_trans (le_max_right _ _) (le_max_left _ _)
        refine ⟨hrb', ?_, ?_⟩
        · calc _ ≤ M ^ 2 := hθb
            _ ≤ M ^ 2 * (R0 * r ^ (-1 : ℝ)) := le_mul_of_one_le_right (sq_nonneg M) hr_inv
            _ = (M ^ 2 * R0) * r ^ (-1 : ℝ) := by ring
            _ ≤ C1 * r ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hr.le _)
        · calc _ ≤ M ^ 2 * |Real.sin θ| := hφb
            _ ≤ (M ^ 2 * |Real.sin θ|) * (R0 * r ^ (-1 : ℝ)) :=
                le_mul_of_one_le_right (mul_nonneg (sq_nonneg M) (abs_nonneg _)) hr_inv
            _ = (M ^ 2 * R0) * |Real.sin θ| * r ^ (-1 : ℝ) := by ring
            _ ≤ C1 * |Real.sin θ| * r ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC_ge (abs_nonneg _)) (Real.rpow_nonneg hr.le _)
    refine ⟨hdecay, ?_⟩
    obtain ⟨C, hC, hdec⟩ := hdecay
    let α0 : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G := α.1
    have hcont_α : Continuous α0 :=
      (TauCeti.isSmoothForm_modelSpace_iff.mp α.isSmoothForm).continuous
    have hcont_inner : Continuous (fun x : Space3 ↦ ymPointwiseInner κ 1 (α0 x) (α0 x)) := by
      simp_rw [ymPointwiseInner_one_eq_sum κ (EuclideanSpace.basisFun (Fin 3) ℝ)]
      have hev (i : Fin 3) :
          Continuous (fun x : Space3 ↦ α0 x ![EuclideanSpace.basisFun (Fin 3) ℝ i]) :=
        (ContinuousAlternatingMap.apply ℝ Space3 (AdjointLieFiber IG G)
          ![EuclideanSpace.basisFun (Fin 3) ℝ i]).continuous.comp hcont_α
      have hterm (i : Fin 3) : Continuous (fun x : Space3 ↦
          κ (α0 x ![EuclideanSpace.basisFun (Fin 3) ℝ i])
            (α0 x ![EuclideanSpace.basisFun (Fin 3) ℝ i])) :=
        κ.isBoundedBilinearMap.continuous.comp ((hev i).prodMk (hev i))
      fun_prop
    have hball : IntegrableOn (fun x : Space3 ↦ ymPointwiseInner κ 1 (α.1 x) (α.1 x))
        (Metric.closedBall (0 : Space3) 1) volume :=
      hcont_inner.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) 1)
    have htail : IntegrableOn (fun x : Space3 ↦ ymPointwiseInner κ 1 (α.1 x) (α.1 x))
        {x : Space3 | 1 ≤ ‖x‖} volume := by
      refine integrableOn_ymPointwiseInner_one_of_spherical_decay hκ α0
        hcont_inner.aestronglyMeasurable (C := C) (ε := 1 / 2) (by norm_num)
        fun r θ φ hr1 _ ↦ ?_
      obtain ⟨h1, h2, h3⟩ := hdec r θ φ hr1
      have he1 : (-(3 / 2 : ℝ) - 1 / 2) = (-2 : ℝ) := by norm_num
      have he2 : (-(1 / 2 : ℝ) - 1 / 2) = (-1 : ℝ) := by norm_num
      rw [he1, he2]; exact ⟨h1, h2, h3⟩
    have hunion : Metric.closedBall (0 : Space3) 1 ∪ {x : Space3 | 1 ≤ ‖x‖} = univ := by
      ext x; simp only [mem_union, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq,
        mem_univ, iff_true]; exact le_total ‖x‖ 1
    rw [← integrableOn_univ, ← hunion]; exact hball.union htail

/-- **Pullback decay & automatic `L²` integrability of smooth `2`-forms
(`SciPostversion2__1_.tex:346-350`)**:
pulling back ANY smooth `2`-form `F̂` on `CompactSpace3 = D³` along `radialCompactify` satisfies
`F_{rθ} = O(r⁻²)`, `F_{rφ} = O(|sin θ| r⁻²)`, and `F_{θφ} = O(|sin θ|)` with no boundary
vanishing assumption, and `g_Σ(F, F)` is automatically globally `Integrable` on `Space3`. -/
theorem radialCompactify_pullback_twoForm_decay_and_integrable
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ)
    (Fhat : SmoothForm (𝓡∂ 3) CompactSpace3 (AdjointLieFiber IG G) 2) :
    let F := SmoothForm.mpullback radialCompactify contMDiff_radialCompactify Fhat
    (∃ C ≥ (0 : ℝ), ∀ (r θ φ : ℝ), 1 ≤ r →
      ‖F.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r,
          deriv (fun t ↦ sphPoint r t φ) θ]‖ ≤ C * r ^ (-2 : ℝ) ∧
      ‖F.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r,
          deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤ C * |Real.sin θ| * r ^ (-2 : ℝ) ∧
      ‖F.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r t φ) θ,
          deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤ C * |Real.sin θ|) ∧
    Integrable (fun x : Space3 ↦ ymPointwiseInner κ 2 (F.1 x) (F.1 x)) := by
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  intro F
  obtain ⟨M, hM, δ, hδ, hcov⟩ := compactSpace3_chart_form_bounds Fhat
  have hdecay : ∃ C ≥ (0 : ℝ), ∀ (r θ φ : ℝ), 1 ≤ r →
      ‖F.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r,
          deriv (fun t ↦ sphPoint r t φ) θ]‖ ≤ C * r ^ (-2 : ℝ) ∧
      ‖F.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r,
          deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤ C * |Real.sin θ| * r ^ (-2 : ℝ) ∧
      ‖F.1 (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r t φ) θ,
          deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤ C * |Real.sin θ| := by
    let C : ℝ := max (M ^ 3 * 2 / Real.pi) (M ^ 3)
    refine ⟨C, le_trans (by positivity : 0 ≤ M ^ 3) (le_max_right _ _), fun r θ φ hr1 ↦ ?_⟩
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hpb (w₁ w₂ : Space3) : ‖F.1 (sphPoint r θ φ) ![w₁, w₂]‖ ≤
        M ^ 3 * ‖fderiv ℝ (fun z : Space3 ↦ (radialCompactify z : Space3)) (sphPoint r θ φ) w₁‖ *
          ‖fderiv ℝ (fun z : Space3 ↦ (radialCompactify z : Space3)) (sphPoint r θ φ) w₂‖ := by
      have h := radialCompactify_pullback_norm_le Fhat hM hδ hcov (sphPoint r θ φ) ![w₁, w₂]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc] at h
      exact h
    obtain ⟨hnr, hnθ, hnφ⟩ := radialCompactify_sph_norms hr θ φ
    refine ⟨(hpb _ _).trans ?_, (hpb _ _).trans ?_, (hpb _ _).trans ?_⟩
    · calc _ ≤ M ^ 3 * ((2 / Real.pi) * r ^ (-2 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnr (by positivity))
              (norm_nonneg _) |>.trans (mul_le_mul_of_nonneg_left hnθ (by positivity))
        _ = (M ^ 3 * 2 / Real.pi) * r ^ (-2 : ℝ) := by ring
        _ ≤ C * r ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)
    · calc _ ≤ M ^ 3 * ((2 / Real.pi) * r ^ (-2 : ℝ)) * |Real.sin θ| :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnr (by positivity)) hnφ (norm_nonneg _)
              (by positivity)
        _ = (M ^ 3 * 2 / Real.pi) * |Real.sin θ| * r ^ (-2 : ℝ) := by ring
        _ ≤ C * |Real.sin θ| * r ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
              (Real.rpow_nonneg hr.le _)
    · calc _ ≤ M ^ 3 * 1 * |Real.sin θ| :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnθ (by positivity)) hnφ (norm_nonneg _)
              (by positivity)
        _ = M ^ 3 * |Real.sin θ| := by ring
        _ ≤ C * |Real.sin θ| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  refine ⟨hdecay, ?_⟩
  obtain ⟨C, hC, hdec⟩ := hdecay
  let F0 : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G := F.1
  have hcont_F : Continuous F0 := (TauCeti.isSmoothForm_modelSpace_iff.mp F.isSmoothForm).continuous
  have hcont_inner : Continuous (fun x : Space3 ↦ ymPointwiseInner κ 2 (F0 x) (F0 x)) := by
    simp_rw [ymPointwiseInner_two_eq_half_sum κ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    have hev (i j : Fin 3) : Continuous (fun x : Space3 ↦
        F0 x ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j]) :=
      (ContinuousAlternatingMap.apply ℝ Space3 (AdjointLieFiber IG G)
        ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j]).continuous.comp
          hcont_F
    have hterm (i j : Fin 3) : Continuous (fun x : Space3 ↦
        κ (F0 x ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j])
          (F0 x ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j])) :=
      κ.isBoundedBilinearMap.continuous.comp ((hev i j).prodMk (hev i j))
    fun_prop
  have hball : IntegrableOn (fun x : Space3 ↦ ymPointwiseInner κ 2 (F.1 x) (F.1 x))
      (Metric.closedBall (0 : Space3) 1) volume :=
    hcont_inner.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) 1)
  have htail : IntegrableOn (fun x : Space3 ↦ ymPointwiseInner κ 2 (F.1 x) (F.1 x))
      {x : Space3 | 1 ≤ ‖x‖} volume := by
    refine integrableOn_ymPointwiseInner_two_of_spherical_decay hκ F0
      hcont_inner.aestronglyMeasurable (C := C) (ε := 1 / 2) (by norm_num)
      fun r θ φ hr1 _ ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hdec r θ φ hr1
    have hr_le : r ^ (-2 : ℝ) ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have he2 : (-(1 / 2 : ℝ) - 1 / 2) = (-1 : ℝ) := by norm_num
    have he0 : ((1 / 2 : ℝ) - 1 / 2) = (0 : ℝ) := by norm_num
    rw [he2, he0, Real.rpow_zero, mul_one]
    exact ⟨h1.trans (mul_le_mul_of_nonneg_left hr_le hC),
      h2.trans (mul_le_mul_of_nonneg_left hr_le (by positivity)), h3⟩
  have hunion : Metric.closedBall (0 : Space3) 1 ∪ {x : Space3 | 1 ≤ ‖x‖} = univ := by
    ext x; simp only [mem_union, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq,
      mem_univ, iff_true]; exact le_total ‖x‖ 1
  rw [← integrableOn_univ, ← hunion]; exact hball.union htail

end ConformalAnalysis

end Papers.arxiv_2502_16151
