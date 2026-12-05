module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216 (v2), https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.FormalLinearization
public import Papers.arxiv_2507_13216.ArmouldEstimates
public import Papers.arxiv_2507_13216.AnalyticBridge
public import Papers.arxiv_2507_13216.GeometricArmould
public import Mathlib.Analysis.RCLike.Sqrt
import Papers.arxiv_2507_13216.CoarmouldPolys
import Mathlib.Analysis.Complex.SqrtDeriv
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Holomorphic Linearization and Convergence Radius Lower Bounds

This module formalizes §4.1–§4.2 of Fauvet–Menous–Sauzin (`arXiv:2507.13216v2`): convergence of
the formal linearizing diffeomorphisms for non-resonant analytic germs (`thm:holomorphic`), the
scaling automorphism (`lem:autoholo`), the explicit majorant composition inverse (`lem:holinv`,
`eq:lowkappa`), and the explicit convergence radius lower bound (`thm:bounds`). Joint
non-vacuity witnesses on `ν = 2` (`joint_nonvacuity_witness`) are provided in
`Papers.arxiv_2507_13216.BoundsWitness`.

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2026_08_04.tex`.

- §4.1: `treeExpansion_X_isMajorant_formalCoordInv`,
  `formalLinearDiff_isMajorant`, `formalLinearVF_isMajorant`, `thm_holomorphic_diff`,
  `thm_holomorphic_vf`.
- §4.2: `scaleCoordAuto`, `lem_autoholo`, `lem_autoholo_iff`.
- §4.2: `kappa`, `kappaStar`, `eq_lowkappa`,
  `phiNonlin`, `phiCoordAuto`, `psi1`, `psiNu`, `lem_holinv`.
- §4.2 (`\label{thm:bounds}`, `L4210–4245`): `maxNormPolydisc`, `thm_bounds_diff_of_bound`,
  `thm_bounds_vf_of_bound`, `thm_bounds_diff`, `thm_bounds_vf`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2507_13216

public section

open Filter Metric Set Topology
open scoped MvPowerSeries.WithPiTopology NNReal

/-! ### Private analytic and majorant helpers -/

private lemma exists_polydisc_differentiableOn_of_analyticAt {κ : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {k : (Fin κ → ℂ) → E} (hk : AnalyticAt ℂ k 0) :
    ∃ r > 0, DifferentiableOn ℂ k (polydisc κ r) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hk.eventually_analyticAt
  exact ⟨ε, hε, fun z hz ↦
    (hball z ((polydisc_eq_ball hε) ▸ hz)).differentiableAt.differentiableWithinAt⟩

private lemma analyticAt_zero_of_differentiableOn_polydisc {ν : ℕ} {f : (Fin ν → ℂ) → ℂ}
    {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (polydisc ν r)) : AnalyticAt ℂ f 0 :=
  ((isConvergentOn_seriesOfFun hf).analyticOnNhd_evalSeries 0 (zero_mem_polydisc hr)).congr
    (eventuallyEq_iff_exists_mem.mpr ⟨polydisc ν r,
      (isOpen_polydisc ν r).mem_nhds (zero_mem_polydisc hr),
      fun _ hz ↦ evalSeries_seriesOfFun hf hz⟩)

private lemma summable_half_pow_degree (μ : ℕ) :
    Summable (fun d : Fin μ →₀ ℕ ↦ (1 / 2 : ℝ) ^ d.degree) := by
  let φ : FormalSeries μ := fun _ ↦ (1 : ℂ)
  refine (summable_norm_evalSeries_of_bound (φ := φ) (C := 1) one_pos
    (fun m ↦ by rw [show MvPowerSeries.coeff m φ = (1 : ℂ) from rfl]; simp)
    (mem_polydisc_iff.mpr fun _ ↦ by norm_num : (fun _ : Fin μ ↦ (1 / 2 : ℂ)) ∈ polydisc μ 1)).congr
    fun d ↦ ?_
  rw [show (MvPowerSeries.coeff d φ : ℂ) = 1 from rfl, one_mul, norm_prod]
  simp only [norm_pow, norm_div, norm_one, Complex.norm_ofNat, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum]

private lemma analyticAt_coord {ν : ℕ} (i : Fin ν) (x : Fin ν → ℂ) :
    AnalyticAt ℂ (fun z : Fin ν → ℂ ↦ z i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ν ↦ ℂ) i).analyticAt x

private lemma analyticAt_monomial {ν : ℕ} (c : ℂ) (d : Fin ν →₀ ℕ) (z : Fin ν → ℂ) :
    AnalyticAt ℂ (fun w : Fin ν → ℂ ↦ c * ∏ i : Fin ν, w i ^ d i) z :=
  analyticAt_const.mul
    (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ (analyticAt_coord i z).pow (d i))

private lemma seriesOfFun_monomial {ν : ℕ} (c : ℂ) (d : Fin ν →₀ ℕ) :
    seriesOfFun (fun z : Fin ν → ℂ ↦ c * ∏ i : Fin ν, z i ^ d i) =
      MvPowerSeries.monomial d c := by
  classical
  rw [show (fun z : Fin ν → ℂ ↦ c * ∏ i : Fin ν, z i ^ d i) =
      evalSeries (MvPowerSeries.monomial d c) from
    funext fun z ↦ (evalSeries_monomial d c z).symm]
  exact seriesOfFun_evalSeries_of_bound (C := ‖c‖) one_pos fun m ↦ by
    rw [MvPowerSeries.coeff_monomial, one_pow, mul_one]; split_ifs <;> simp

private lemma norm_taylor_tail_bound {μ : ℕ} {h : (Fin μ → ℂ) → ℂ} {N : ℕ}
    (hh_an : AnalyticAt ℂ h 0)
    (hh0 : ∀ d : Fin μ →₀ ℕ, d.degree ≤ N → MvPowerSeries.coeff d (seriesOfFun h) = 0) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R / 4 →
      ∀ w : Fin μ → ℂ, (∀ i, ‖w i‖ ≤ ρ) → ‖h w‖ ≤ C * ρ ^ (N + 1) := by
  obtain ⟨r₁, hr₁, hdiff₁⟩ := exists_polydisc_differentiableOn_of_analyticAt hh_an
  let R : ℝ := r₁ / 2; have hR0 : 0 < R := half_pos hr₁
  have hR_sub : closedPolydisc μ R ⊆ polydisc μ r₁ :=
    closedPolydisc_subset_polydisc (half_lt_self hr₁)
  have hdiffR := hdiff₁.mono ((polydisc_subset_closedPolydisc μ R).trans hR_sub)
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_of_continuousOn_closedPolydisc (hdiff₁.continuousOn.mono hR_sub)
  refine ⟨R, M₁ * (2 / R) ^ (N + 1) * ∑' d : Fin μ →₀ ℕ, (1 / 2 : ℝ) ^ d.degree,
    hR0, by positivity, fun ρ hρ0 hρR w hw ↦ ?_⟩
  have hw_poly : w ∈ polydisc μ R := mem_polydisc_iff.mpr fun i ↦ (hw i).trans_lt (by linarith)
  have hterm_le : ∀ d : Fin μ →₀ ℕ,
      ‖MvPowerSeries.coeff d (seriesOfFun h) * ∏ i : Fin μ, w i ^ d i‖ ≤
        (M₁ * (2 * ρ / R) ^ (N + 1)) * (1 / 2 : ℝ) ^ d.degree := fun d ↦ by
    by_cases hd : d.degree ≤ N
    · rw [hh0 d hd, zero_mul, norm_zero]; positivity
    · have hprod : ‖∏ i : Fin μ, w i ^ d i‖ ≤ ρ ^ d.degree := by
        calc ‖∏ i : Fin μ, w i ^ d i‖ = ∏ i, ‖w i‖ ^ d i := by simp [norm_prod]
          _ ≤ ∏ i, ρ ^ d i := by gcongr with i; exact hw i
          _ = ρ ^ d.degree := by rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
      have hpow1 : (2 * ρ / R) ^ d.degree ≤ (2 * ρ / R) ^ (N + 1) :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one hR0).mpr (by linarith))
          (Nat.lt_of_not_ge hd)
      calc ‖MvPowerSeries.coeff d (seriesOfFun h) * ∏ i : Fin μ, w i ^ d i‖
          ≤ (M₁ / R ^ d.degree) * ρ ^ d.degree := by
            rw [norm_mul]; exact mul_le_mul (cauchy_bound_closedPolydisc hR0 hdiffR hM₁ d)
              hprod (norm_nonneg _) (div_nonneg hM₁0 (pow_nonneg hR0.le _))
        _ = M₁ * (2 * ρ / R) ^ d.degree * (1 / 2 : ℝ) ^ d.degree := by
            rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow, mul_assoc, ← mul_pow]; congr 3; ring
        _ ≤ (M₁ * (2 * ρ / R) ^ (N + 1)) * (1 / 2 : ℝ) ^ d.degree := by gcongr
  rw [← (hasSum_seriesOfFun hdiffR hw_poly).tsum_eq]
  refine (norm_tsum_le_tsum_norm (summable_norm_seriesOfFun hdiffR hw_poly)).trans
    (((summable_norm_seriesOfFun hdiffR hw_poly).tsum_le_tsum hterm_le
      ((summable_half_pow_degree μ).mul_left _)).trans_eq ?_)
  rw [tsum_mul_left, show 2 * ρ / R = (2 / R) * ρ from by ring, mul_pow]; ring

/-! ### Majorant and geometric armould bridge (§4.1) -/

/-- Majorant transfer for tree expansions on coordinates (`thm:holomorphic`). -/
theorem treeExpansion_X_isMajorant_formalCoordInv {ν : ℕ} {a b : NonlinPart ν}
    (hab : ∀ (i : Fin ν) (n : NIndex ν),
      ‖a.aCoeff i n‖ ≤ (b.aCoeff i n).re ∧ (b.aCoeff i n).im = 0)
    {B : ℝ} (hB : 0 < B) {A : NForest ν → ℂ}
    (hA : ∀ F : NForest ν, NForest.NonVanishingForest F → ‖A F‖ ≤ B ^ F.absWeight) :
    ∀ i : Fin ν,
      treeExpansion a A (MvPowerSeries.X i) ≺
        MvPowerSeries.formalCoordInv (geomInverseCoordAuto b 1 (B : ℂ)) i := by
  intro i; classical
  have hformal : MvPowerSeries.formalCoordInv (geomInverseCoordAuto b 1 (B : ℂ)) i =
      treeExpansion b (geomArmould 1 (B : ℂ)) (MvPowerSeries.X i) := by
    let w : MvPowerSeries.CoordAuto (Fin ν) ℂ :=
      ⟨MvPowerSeries.formalCoordInv (geomInverseCoordAuto b 1 (B : ℂ)),
        (geomInverseCoordAuto b 1 (B : ℂ)).isFormalCoordAuto.formalCoordInv⟩
    have hcongr := LinearMap.congr_fun
      (prop_geomexpansion b (A := (1 : ℂ)) (Complex.ofReal_ne_zero.mpr hB.ne'))
      (MvPowerSeries.X i)
    rw [AlgHom.toLinearMap_apply, compAlgHom_apply,
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero w.constantCoeff_apply)]
      at hcongr
    exact hcongr.symm
  rw [hformal, isMajorant_iff]; intro e
  rw [coeff_treeExpansion_eq_sum_nonVanishing a A (MvPowerSeries.X i) e,
    coeff_treeExpansion_eq_sum_nonVanishing b (geomArmould 1 (B : ℂ)) (MvPowerSeries.X i) e,
    Complex.im_sum, Complex.re_sum]
  have hterm : ∀ F ∈ @Finset.filter (NForest ν) NForest.NonVanishingForest (Classical.decPred _)
      (NForest.finite_nForest_absWeight_le e.degree).toFinset,
      (geomArmould (1 : ℂ) (B : ℂ) F *
          MvPowerSeries.coeff e (NForest.coarmould b F (MvPowerSeries.X i))).im = 0 ∧
        ‖A F * MvPowerSeries.coeff e (NForest.coarmould a F (MvPowerSeries.X i))‖ ≤
          (geomArmould (1 : ℂ) (B : ℂ) F *
            MvPowerSeries.coeff e (NForest.coarmould b F (MvPowerSeries.X i))).re := fun F hF ↦ by
    have hco := coarmould_coeff_norm_le_of_majorant hab F i e
    rw [show geomArmould (1 : ℂ) (B : ℂ) F = ((B ^ F.absWeight : ℝ) : ℂ) by
      simp [geomArmould_apply]]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      hco.2, zero_mul, mul_zero, add_zero, sub_zero]
    exact ⟨trivial, (norm_mul _ _).trans_le (mul_le_mul (hA F (Finset.mem_filter.mp hF).2)
      hco.1 (norm_nonneg _) (pow_nonneg hB.le _))⟩
  exact ⟨Finset.sum_eq_zero fun F hF ↦ (hterm F hF).1,
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun F hF ↦ (hterm F hF).2)⟩

/-- Majorant bound for the formal diffeomorphism linearizing map `formalLinearDiff a q`
(`thm:holomorphic`). -/
theorem formalLinearDiff_isMajorant {ν : ℕ} {a b : NonlinPart ν}
    (hab : ∀ (i : Fin ν) (n : NIndex ν),
      ‖a.aCoeff i n‖ ≤ (b.aCoeff i n).re ∧ (b.aCoeff i n).im = 0)
    {q : Fin ν → ℂ} (hbr : IsBrunoDiff q) (i : Fin ν) :
    formalLinearDiff a q i ≺
      MvPowerSeries.formalCoordInv
        (geomInverseCoordAuto b 1 (Real.exp (brunoGamma + brunoSeriesDiff q) : ℂ)) i := by
  rw [formalLinearDiff_apply]
  exact treeExpansion_X_isMajorant_formalCoordInv hab (Real.exp_pos _)
    (fun F hF ↦ thm_estimq hbr hF) i

/-- Majorant bound for the formal vector-field linearizing map `formalLinearVF a lam`
(`thm:holomorphic`). -/
theorem formalLinearVF_isMajorant {ν : ℕ} {a b : NonlinPart ν}
    (hab : ∀ (i : Fin ν) (n : NIndex ν),
      ‖a.aCoeff i n‖ ≤ (b.aCoeff i n).re ∧ (b.aCoeff i n).im = 0)
    {lam : Fin ν → ℂ} (hbr : IsBrunoVF lam) (i : Fin ν) :
    formalLinearVF a lam i ≺
      MvPowerSeries.formalCoordInv
        (geomInverseCoordAuto b 1 (Real.exp (brunoGamma + brunoSeriesVF lam) : ℂ)) i := by
  rw [formalLinearVF_apply]
  exact treeExpansion_X_isMajorant_formalCoordInv hab (Real.exp_pos _)
    (fun F hF ↦ thm_estimvf hbr hF) i

/-- Convergence of the formal inverse of `g_i(z) = z_i - B⁻¹ b_i(B z)` on a small polydisc
when `b` is convergent (`thm:holomorphic`). -/
theorem isConvergentOn_formalCoordInv_geomInverseCoordAuto {ν : ℕ} (b : NonlinPart ν)
    {r₀ B : ℝ} (hr₀ : 0 < r₀) (hB : 0 < B) (hb : ∀ i : Fin ν, IsConvergentOn (b i) r₀) :
    ∃ r > 0, ∀ i : Fin ν,
      IsConvergentOn (MvPowerSeries.formalCoordInv (geomInverseCoordAuto b 1 (B : ℂ)) i) r := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · exact ⟨1, one_pos, fun i ↦ i.elim0⟩
  · let : Nonempty (Fin ν) := ⟨⟨0, hν⟩⟩
    let scaleB : (Fin ν → ℂ) →L[ℂ] (Fin ν → ℂ) := (B : ℂ) • ContinuousLinearMap.id ℂ (Fin ν → ℂ)
    let gFun : (Fin ν → ℂ) → (Fin ν → ℂ) := fun z i ↦ z i - (B : ℂ)⁻¹ * evalSeries (b i) (scaleB z)
    have hmaps : ∀ z ∈ polydisc ν (r₀ / B), scaleB z ∈ polydisc ν r₀ := fun z hz ↦
      mem_polydisc_iff.mpr fun j ↦ by
        simpa [scaleB, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le] using
          (mul_lt_mul_of_pos_left (mem_polydisc_iff.mp hz j) hB).trans_eq
            (mul_div_cancel₀ r₀ hB.ne')
    have hg_comp_an : ∀ i : Fin ν, AnalyticAt ℂ (fun z ↦ gFun z i) 0 := fun i ↦
      analyticAt_zero_of_differentiableOn_polydisc (div_pos hr₀ hB)
        ((differentiable_apply i).differentiableOn.fun_sub
          (((hb i).differentiableOn_evalSeries.comp
            scaleB.differentiable.differentiableOn hmaps).const_mul (B : ℂ)⁻¹))
    have hg_an : AnalyticAt ℂ gFun 0 := AnalyticAt.pi hg_comp_an
    have hg0 : gFun 0 = 0 := by ext i; simp [gFun, b.constantCoeff_eq_zero i]
    have hfderiv_g : fderiv ℂ gFun 0 = ContinuousLinearMap.id ℂ (Fin ν → ℂ) := by
      have hpi : HasFDerivAt gFun (ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ν ↦ ℂ) i) 0 := by
        rw [hasFDerivAt_pi]; intro i
        have hev : fderiv ℂ (evalSeries (b i)) 0 = 0 := by
          ext v; conv_lhs => rw [show v = ∑ j : Fin ν, v j • Pi.single j (1 : ℂ) from by
            ext k; simp [Pi.single_apply]]
          simp only [map_sum, map_smul, zero_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [← coeff_single_seriesOfFun, (hb i).seriesOfFun_evalSeries hr₀,
            b.coeff_eq_zero_of_degree_le_one i (by simp), smul_zero]
        have hd : HasFDerivAt (evalSeries (b i)) (0 : (Fin ν → ℂ) →L[ℂ] ℂ) (scaleB 0) := by
          rw [map_zero, ← hev]
          exact ((hb i).analyticOnNhd_evalSeries 0
            (zero_mem_polydisc hr₀)).differentiableAt.hasFDerivAt
        have hsub := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ν ↦ ℂ) i).hasFDerivAt
          |>.fun_sub ((hd.comp 0 scaleB.hasFDerivAt).const_mul (B : ℂ)⁻¹)
        rwa [show ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ν ↦ ℂ) i -
          (B : ℂ)⁻¹ • ((0 : (Fin ν → ℂ) →L[ℂ] ℂ).comp scaleB) =
          ContinuousLinearMap.proj i by ext v; simp] at hsub
      rw [show (ContinuousLinearMap.pi fun i : Fin ν ↦
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ν ↦ ℂ) i) =
          ContinuousLinearMap.id ℂ (Fin ν → ℂ) by ext v i; simp] at hpi
      exact hpi.fderiv
    have hstrict : HasStrictFDerivAt gFun
        ((ContinuousLinearEquiv.refl ℂ (Fin ν → ℂ) : (Fin ν → ℂ) →L[ℂ] (Fin ν → ℂ))) 0 := by
      simpa [hfderiv_g] using hg_an.hasStrictFDerivAt
    let wFun := hstrict.localInverse gFun (.refl ℂ (Fin ν → ℂ)) 0
    have hw_an : AnalyticAt ℂ wFun 0 := by
      simpa [wFun, hg0] using hstrict.analyticAt_localInverse hg_an
    have hw0 : wFun 0 = 0 := by simpa [wFun, hg0] using hstrict.localInverse_apply_image
    have hright : ∀ᶠ y in 𝓝 (0 : Fin ν → ℂ), gFun (wFun y) = y := by
      simpa [wFun, hg0] using hstrict.eventually_right_inverse
    choose ri hri0 hri_diff using fun i ↦ exists_polydisc_differentiableOn_of_analyticAt
      ((analyticAt_coord i (wFun 0)).comp hw_an)
    have hg_ser : ∀ i : Fin ν,
        seriesOfFun (fun z ↦ gFun z i) = geomInverseCoordAuto b 1 (B : ℂ) i := fun i ↦ by
      have hev_an := (hb i).analyticOnNhd_evalSeries 0 (zero_mem_polydisc hr₀)
      have hcomp_an : AnalyticAt ℂ (fun z ↦ evalSeries (b i) (scaleB z)) 0 :=
        hev_an.comp_of_eq (scaleB.analyticAt 0) (map_zero scaleB)
      rw [show (fun z ↦ gFun z i) =
          (fun z : Fin ν → ℂ ↦ z i) - (B : ℂ)⁻¹ • (fun z ↦ evalSeries (b i) (scaleB z)) from rfl,
        seriesOfFun_sub (analyticAt_coord i 0) (hcomp_an.const_smul (c := (B : ℂ)⁻¹)),
        seriesOfFun_X, seriesOfFun_smul (B : ℂ)⁻¹ hcomp_an,
        show (fun z ↦ evalSeries (b i) (scaleB z)) = evalSeries (b i) ∘ scaleB from rfl,
        seriesOfFun_comp hev_an (scaleB.analyticAt 0) (map_zero scaleB),
        (hb i).seriesOfFun_evalSeries hr₀, geomInverseCoordAuto_apply, one_div]
      congr 3; funext j
      rw [show (fun z ↦ scaleB z j) = (B : ℂ) • (fun z : Fin ν → ℂ ↦ z j) by ext z; simp [scaleB],
        seriesOfFun_smul (B : ℂ) (analyticAt_coord j 0), seriesOfFun_X, diagLinearFamily_apply,
        MvPowerSeries.smul_eq_C_mul]
    let ψ : Fin ν → FormalSeries ν := fun i ↦ seriesOfFun (fun z ↦ wFun z i)
    have hψ_eq : ψ = MvPowerSeries.formalCoordInv (geomInverseCoordAuto b 1 (B : ℂ)) :=
      MvPowerSeries.eq_formalCoordInv_of_substComp_right
        (geomInverseCoordAuto b 1 (B : ℂ)).constantCoeff_apply (fun i ↦ by simp [ψ, hw0]) <|
        funext fun i ↦ by
          rw [MvPowerSeries.substComp_apply, ← hg_ser i,
            ← seriesOfFun_comp (hg_comp_an i) hw_an hw0,
            seriesOfFun_congr_nhds (show ((fun z ↦ gFun z i) ∘ wFun) =ᶠ[𝓝 0] (fun z ↦ z i) from
              hright.mono fun z hz ↦ congr_fun hz i), seriesOfFun_X]
    exact ⟨Finset.univ.inf' Finset.univ_nonempty ri,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hri0 i, fun i ↦ by
        rw [show MvPowerSeries.formalCoordInv (geomInverseCoordAuto b 1 (B : ℂ)) i = ψ i from
          congr_fun hψ_eq.symm i]
        exact isConvergentOn_seriesOfFun
          ((hri_diff i).mono (polydisc_mono (Finset.inf'_le ri (Finset.mem_univ i))))⟩

/-! ### Holomorphic linearization (`thm:holomorphic`, §4.1) -/

private lemma holomorphicTaylorCoeff_single {ν : ℕ} (h : (Fin ν → ℂ) → ℂ) (z : Fin ν → ℂ)
    (j : Fin ν) :
    Complex.holomorphicTaylorCoeff h z (Finsupp.single j 1) = fderiv ℂ h z (Pi.single j 1) := by
  classical
  have hsum1 : (∑ k : Fin ν, (Finsupp.single j 1 : Fin ν →₀ ℕ) k) = 1 := by
    rw [← Finsupp.degree_eq_sum]; simp
  have hfilt : (Finset.univ.filter fun a : Fin (∑ k, (Finsupp.single j 1) k) → Fin ν ↦
      ∀ k, Fintype.card {l // a l = k} = (Finsupp.single j 1 : Fin ν →₀ ℕ) k) = {fun _ ↦ j} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ha ↦ funext fun l ↦ by_contra fun hne ↦
        absurd (by rw [ha (a l), Finsupp.single_eq_of_ne hne] : Fintype.card {l' // a l' = a l} = 0)
          (Fintype.card_pos_iff.mpr ⟨⟨l, rfl⟩⟩).ne',
      fun h k ↦ by
        subst h; by_cases hkj : k = j
        · subst hkj; simp [Finsupp.single_eq_same, hsum1]
        · simp [Finsupp.single_eq_of_ne hkj, Ne.symm hkj]⟩
  rw [Complex.holomorphicTaylorCoeff_def, hfilt, Finset.sum_singleton, hsum1, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, iteratedFDeriv_one_apply]

private lemma fderiv_monomial_single {ν : ℕ} (c : ℂ) (d : Fin ν →₀ ℕ) (z : Fin ν → ℂ)
    (j : Fin ν) :
    fderiv ℂ (fun w : Fin ν → ℂ ↦ c * ∏ i : Fin ν, w i ^ d i) z (Pi.single j 1) =
      if 1 ≤ d j then
        c * (d j : ℂ) * ∏ i : Fin ν, z i ^ ((d - Finsupp.single j 1 : Fin ν →₀ ℕ) i)
      else 0 := by
  classical
  let F : (Fin ν → ℂ) → ℂ := fun w ↦ c * ∏ i : Fin ν, w i ^ d i
  let γ : ℂ → Fin ν → ℂ := fun t ↦ z + t • Pi.single j 1
  have hcomp : HasDerivAt (F ∘ γ) (fderiv ℂ F z (Pi.single j 1)) 0 :=
    (show HasFDerivAt F (fderiv ℂ F z) (γ 0) by
      simpa [γ] using (analyticAt_monomial c d z).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
      (by simpa [γ] using ((hasDerivAt_id (0 : ℂ)).smul_const
        (Pi.single j 1 : Fin ν → ℂ)).const_add z)
  have hfun_eq : F ∘ γ =
      fun t ↦ (c * ∏ i ∈ Finset.univ.erase j, z i ^ d i) * (z j + t) ^ d j := funext fun t ↦ by
    dsimp only [Function.comp_def, F]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ γ t i ^ d i) (Finset.mem_univ j),
      Finset.prod_congr (g := fun i ↦ z i ^ d i) rfl fun i hi ↦ by
        simp [γ, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]]
    simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]; ring
  by_cases hdj : 1 ≤ d j
  · simp only [hdj, ↓reduceIte]
    have heq := (hfun_eq ▸ hcomp).unique ((((hasDerivAt_id (0 : ℂ)).const_add (z j)).pow (d j))
      |>.const_mul (c * ∏ i ∈ Finset.univ.erase j, z i ^ d i))
    simp only [id_eq, add_zero, mul_one] at heq
    have hprod_sub : (∏ i : Fin ν, z i ^ ((d - Finsupp.single j 1 : Fin ν →₀ ℕ) i)) =
        z j ^ (d j - 1) * ∏ i ∈ Finset.univ.erase j, z i ^ d i := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      exact congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun i hi ↦ by
        simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hi).1])
    rw [heq, hprod_sub]; ring
  · simp only [hdj, ↓reduceIte]
    exact hcomp.unique (by rw [hfun_eq]; simp [show d j = 0 by omega, hasDerivAt_const])

/-- Compatibility of `seriesOfFun` with the `j`-th partial derivative (`thm:holomorphic`). -/
theorem seriesOfFun_fderiv_single {ν : ℕ} {f : (Fin ν → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (j : Fin ν) :
    seriesOfFun (fun z ↦ fderiv ℂ f z (Pi.single j 1)) =
      MvPowerSeries.pderiv j (seriesOfFun f) := by
  classical
  ext m; set N : ℕ := m.degree
  let S : Finset (Fin ν →₀ ℕ) :=
    ((Fintype.piFinset fun _ : Fin ν ↦ Finset.range (N + 2)).image
      Finsupp.equivFunOnFinite.symm).filter fun d ↦ d.degree ≤ N + 1
  have hS_iff : ∀ d : Fin ν →₀ ℕ, d ∈ S ↔ d.degree ≤ N + 1 := fun d ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range,
      and_iff_right_iff_imp]
    intro hd; refine ⟨fun i ↦ d i, fun i ↦ ?_, by ext i; simp⟩
    have hle := Finset.single_le_sum (f := fun k ↦ d k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    rw [← Finsupp.degree_eq_sum] at hle; exact Nat.lt_succ_of_le (hle.trans hd)
  let φ : FormalSeries ν := seriesOfFun f
  let pFun : (Fin ν → ℂ) → ℂ :=
    fun w ↦ ∑ d ∈ S, MvPowerSeries.coeff d φ * ∏ i : Fin ν, w i ^ d i
  have hp_an_at : ∀ z : Fin ν → ℂ, AnalyticAt ℂ pFun z := fun z ↦
    Finset.analyticAt_fun_sum S fun d _ ↦ analyticAt_monomial _ d z
  have hp_series :
      seriesOfFun pFun = ∑ d ∈ S, MvPowerSeries.monomial d (MvPowerSeries.coeff d φ) := by
    rw [seriesOfFun_finset_sum S fun d _ ↦ analyticAt_monomial _ d 0]
    exact Finset.sum_congr rfl fun d _ ↦ seriesOfFun_monomial (MvPowerSeries.coeff d φ) d
  have hp_deriv :
      seriesOfFun (fun z ↦ fderiv ℂ pFun z (Pi.single j 1)) =
        MvPowerSeries.pderiv j (seriesOfFun pFun) := by
    have hfun : (fun z ↦ fderiv ℂ pFun z (Pi.single j 1)) = fun z ↦ ∑ d ∈ S,
        if 1 ≤ d j then (MvPowerSeries.coeff d φ * (d j : ℂ)) *
          ∏ i : Fin ν, z i ^ ((d - Finsupp.single j 1 : Fin ν →₀ ℕ) i) else 0 := by
      ext z
      rw [show fderiv ℂ pFun z = ∑ d ∈ S,
          fderiv ℂ (fun w ↦ MvPowerSeries.coeff d φ * ∏ i : Fin ν, w i ^ d i) z from
        fderiv_fun_sum fun d _ ↦ (analyticAt_monomial _ d z).differentiableAt, sum_apply]
      exact Finset.sum_congr rfl fun d _ ↦ fderiv_monomial_single _ _ _ _
    rw [hfun, seriesOfFun_finset_sum S fun d _ ↦ by
      by_cases hdj : 1 ≤ d j
      · simpa only [hdj, ↓reduceIte] using analyticAt_monomial _ (d - Finsupp.single j 1) 0
      · simpa only [hdj, ↓reduceIte] using analyticAt_const, hp_series, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; ext e
    by_cases hdj : 1 ≤ d j
    · simp only [hdj, ↓reduceIte, seriesOfFun_monomial, MvPowerSeries.coeff_monomial,
        MvPowerSeries.coeff_pderiv]
      by_cases he : e = d - Finsupp.single j 1
      · subst he
        have hadd : (d - Finsupp.single j 1) + Finsupp.single j 1 = d := by
          ext i; by_cases hij : i = j <;> simp [hij]; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hadd h),
          show (((d - Finsupp.single j 1 : Fin ν →₀ ℕ) j : ℂ) + 1) = (d j : ℂ) by
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
            exact_mod_cast Nat.sub_add_cancel hdj, mul_comm]
      · have hne : e + Finsupp.single j 1 ≠ d := fun h ↦ he (by rw [← h]; ext i; simp)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    · simp only [hdj, ↓reduceIte, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_monomial]
      have hne : e + Finsupp.single j 1 ≠ d := fun h ↦ by
        have := congrArg (fun g : Fin ν →₀ ℕ ↦ g j) h
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
      rw [show (fun _ : Fin ν → ℂ ↦ (0 : ℂ)) = 0 from rfl, seriesOfFun_zero, map_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
  let h : (Fin ν → ℂ) → ℂ := f - pFun
  have hh_an : AnalyticAt ℂ h 0 := hf.sub (hp_an_at 0)
  have hh_coeff0 : ∀ d : Fin ν →₀ ℕ, d.degree ≤ N + 1 →
      MvPowerSeries.coeff d (seriesOfFun h) = 0 := fun d hd ↦ by
    rw [show h = f - pFun from rfl, seriesOfFun_sub hf (hp_an_at 0), map_sub, hp_series, map_sum,
      Finset.sum_eq_single d (fun d' _ hd' ↦ by simp [MvPowerSeries.coeff_monomial, hd'.symm])
        (fun hnot ↦ absurd ((hS_iff d).mpr hd) hnot)]
    simp [φ]
  let evalAt : ((Fin ν → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1)
  have hh_df0 : MvPowerSeries.coeff m (seriesOfFun (fun z ↦ fderiv ℂ h z (Pi.single j 1))) = 0 := by
    obtain ⟨R, C, hR0, _, hh_bd⟩ := norm_taylor_tail_bound hh_an hh_coeff0
    obtain ⟨r₁, hr₁, hdiff₁⟩ := exists_polydisc_differentiableOn_of_analyticAt hh_an
    obtain ⟨r₂, hr₂, hdiff₂⟩ := exists_polydisc_differentiableOn_of_analyticAt
      (show AnalyticAt ℂ (fun z ↦ fderiv ℂ h z (Pi.single j 1)) 0 from
        (evalAt.analyticAt _).comp hh_an.fderiv)
    by_contra hne
    set c : ℝ := ‖MvPowerSeries.coeff m (seriesOfFun (fun z ↦ fderiv ℂ h z (Pi.single j 1)))‖
    have hc : 0 < c := norm_pos_iff.mpr hne
    let K : ℝ := C * (2 : ℝ) ^ (N + 2); have hK0 : 0 ≤ K := by positivity
    let ε₀ : ℝ := min (min (r₁ / 3) r₂) (R / 8)
    have hε₀ : 0 < ε₀ := lt_min (lt_min (by positivity) hr₂) (by positivity)
    let ε : ℝ := min (ε₀ / 2) (c / (2 * (K + 1)))
    have hε0 : 0 < ε := lt_min (half_pos hε₀) (by positivity)
    have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
    have h2ε_le : 2 * ε ≤ R / 4 := by
      have : ε ≤ R / 8 := hε_lt.le.trans (min_le_right _ _); linarith
    have h3ε_lt : 3 * ε ≤ r₁ := by
      have : ε ≤ r₁ / 3 := hε_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
    have hbd_df : ∀ z ∈ closedPolydisc ν ε,
        ‖fderiv ℂ h z (Pi.single j 1)‖ ≤ K * ε ^ (N + 1) := fun z hz ↦ by
      rw [← holomorphicTaylorCoeff_single h z j]
      have htri : ∀ ζ ∈ univ.pi (fun i : Fin ν ↦ closedBall (z i) ε), ∀ i, ‖ζ i‖ ≤ 2 * ε :=
        fun ζ hζ i ↦ by
          have hzi := mem_closedPolydisc_iff.mp hz i
          have hζi := mem_closedBall_iff_norm.mp (hζ i trivial)
          have : ‖ζ i‖ ≤ ‖ζ i - z i‖ + ‖z i‖ := by
            simpa [sub_add_cancel] using norm_add_le (ζ i - z i) (z i)
          linarith
      have hnorm_ht := Complex.norm_holomorphicTaylorCoeff_le (isOpen_polydisc ν r₁) hdiff₁
        (fun _ ↦ hε0)
        (fun ζ hζ ↦ mem_polydisc_iff.mpr fun i ↦ (htri ζ hζ i).trans_lt (by linarith))
        (fun ζ hζ ↦ hh_bd (2 * ε) (by positivity) h2ε_le ζ fun i ↦
          htri ζ (Set.pi_mono (fun _ _ ↦ sphere_subset_closedBall) hζ) i)
        (Finsupp.single j 1)
      rw [show (∏ i : Fin ν, ε⁻¹ ^ (Finsupp.single j 1 : Fin ν →₀ ℕ) i) = ε⁻¹ by
        rw [Finset.prod_eq_single j (fun i _ hij ↦ by simp [Finsupp.single_eq_of_ne hij])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp] at hnorm_ht
      refine hnorm_ht.trans_eq ?_
      rw [show N + 2 = (N + 1) + 1 by ring, pow_succ, mul_pow]
      dsimp [K]; field_simp [hε0.ne']; ring
    have hcb := cauchy_bound_closedPolydisc hε0
      (hdiff₂.mono (polydisc_mono (hε_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _)))))
      hbd_df m
    rw [mul_div_assoc, show ε ^ (N + 1) / ε ^ m.degree = ε from by
      dsimp [N]; rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ hε0.ne')]] at hcb
    have hlt : K * ε < c := (mul_le_mul_of_nonneg_left (min_le_right _ _) hK0).trans_lt <| by
      rw [show K * (c / (2 * (K + 1))) = (K / (2 * (K + 1))) * c from by ring]
      exact (mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hc).trans_eq
        (one_mul c)
    linarith
  have hdiff_nhds : (fun z ↦ fderiv ℂ h z (Pi.single j 1)) =ᶠ[𝓝 0]
      ((fun z ↦ fderiv ℂ f z (Pi.single j 1)) - fun z ↦ fderiv ℂ pFun z (Pi.single j 1)) := by
    filter_upwards [hf.eventually_analyticAt] with z hz
    change fderiv ℂ (fun w ↦ f w - pFun w) z (Pi.single j 1) =
      fderiv ℂ f z (Pi.single j 1) - fderiv ℂ pFun z (Pi.single j 1)
    rw [fderiv_fun_sub hz.differentiableAt (hp_an_at z).differentiableAt, sub_apply]
  rw [seriesOfFun_congr_nhds hdiff_nhds,
    seriesOfFun_sub (show AnalyticAt ℂ (fun z ↦ fderiv ℂ f z (Pi.single j 1)) 0 from
      (evalAt.analyticAt _).comp hf.fderiv)
      (show AnalyticAt ℂ (fun z ↦ fderiv ℂ pFun z (Pi.single j 1)) 0 from
        (evalAt.analyticAt _).comp (hp_an_at 0).fderiv),
    map_sub, hp_deriv, sub_eq_zero] at hh_df0
  rw [hh_df0, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, hp_series, map_sum,
    Finset.sum_eq_single (m + Finsupp.single j 1)
      (fun d _ hd ↦ by simp [MvPowerSeries.coeff_monomial, hd.symm])
      (fun hnot ↦ absurd ((hS_iff _).mpr (by simp [N])) hnot)]
  simp [φ]

private lemma exists_polydisc_maps_into {ν : ℕ} {f : (Fin ν → ℂ) → (Fin ν → ℂ)}
    {r b : ℝ} (hr0 : 0 < r) (hb : 0 < b) (hf_an : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) :
    ∃ r' > 0, r' ≤ r ∧ ∀ z ∈ polydisc ν r', f z ∈ polydisc ν b := by
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf_an.continuousAt.eventually_mem
      (by rw [hf0]; exact (isOpen_polydisc ν b).mem_nhds (zero_mem_polydisc hb)))
  refine ⟨min r (ε₁ / 2), lt_min hr0 (half_pos hε₁), min_le_left _ _, fun z hz ↦ hball₁ z ?_⟩
  rw [polydisc_eq_ball (lt_min hr0 (half_pos hε₁))] at hz
  exact Metric.ball_subset_ball ((min_le_right _ _).trans (half_lt_self hε₁).le) hz

/-- Holomorphic linearization theorem for non-resonant diffeomorphisms (`thm:holomorphic` (i)). -/
theorem thm_holomorphic_diff {ν : ℕ} (a : NonlinPart ν) {q : Fin ν → ℂ}
    (hbr : IsBrunoDiff q) (ha : ∃ b > 0, ∀ i : Fin ν, IsConvergentOn (a i) b) :
    ∃ r > 0, (∀ i : Fin ν, IsConvergentOn (formalLinearDiff a q i) r) ∧
      ∃ b > 0, (∀ i : Fin ν, IsConvergentOn (a i) b) ∧
        ∃ r' > 0, r' ≤ r ∧
          (∀ z ∈ polydisc ν r',
            (fun i ↦ evalSeries (formalLinearDiff a q i) z) ∈ polydisc ν b) ∧
          ∀ z ∈ polydisc ν r', ∀ i : Fin ν,
            q i * (evalSeries (formalLinearDiff a q i) z +
              evalSeries (a i) (fun j ↦ evalSeries (formalLinearDiff a q j) z)) =
            evalSeries (formalLinearDiff a q i) (fun j ↦ q j * z j) := by
  obtain ⟨b, hb, ha⟩ := ha
  obtain ⟨r, hr0, hr_conv⟩ := isConvergentOn_formalCoordInv_geomInverseCoordAuto
    a.majorantSeries hb (Real.exp_pos _) fun i ↦ (ha i).majorantSeries hb i
  have hconv : ∀ i : Fin ν, IsConvergentOn (formalLinearDiff a q i) r := fun i ↦
    (hr_conv i).of_isMajorant hr0 (formalLinearDiff_isMajorant (fun i n ↦ by simp) hbr i)
  let hFun : (Fin ν → ℂ) → (Fin ν → ℂ) := fun z i ↦ evalSeries (formalLinearDiff a q i) z
  have hh_an : AnalyticAt ℂ hFun 0 :=
    AnalyticAt.pi fun i ↦ (hconv i).analyticOnNhd_evalSeries 0 (zero_mem_polydisc hr0)
  have hh0 : hFun 0 = 0 := by
    ext i; rw [show hFun 0 i = evalSeries (formalLinearDiff a q i) 0 from rfl, evalSeries_zero,
      (formalLinearDiff a q).constantCoeff_apply i]; rfl
  have hlin_an : AnalyticAt ℂ (fun (z : Fin ν → ℂ) j ↦ q j * z j) 0 :=
    AnalyticAt.pi fun j ↦ analyticAt_const.mul (analyticAt_coord j 0)
  obtain ⟨r₁, hr₁0, hr₁_le, hh_m₁⟩ := exists_polydisc_maps_into hr0 hb hh_an hh0
  obtain ⟨r₂, hr₂0, _, hq_m₂⟩ := exists_polydisc_maps_into hr0 hr0 hlin_an (by ext; simp)
  let r' : ℝ := min r₁ r₂; have hr'_le : r' ≤ r := (min_le_left _ _).trans hr₁_le
  have hh_maps : ∀ z ∈ polydisc ν r', hFun z ∈ polydisc ν b :=
    fun z hz ↦ hh_m₁ z (polydisc_mono (min_le_left _ _) hz)
  refine ⟨r, hr0, hconv, b, hb, ha, r', lt_min hr₁0 hr₂0, hr'_le, hh_maps, fun z hz i ↦ ?_⟩
  have hnr : IsNonResonantDiff q := (isBrunoDiff_def q ▸ hbr).1
  have hq0 : ∀ j, q j ≠ 0 := (isNonResonantDiff_iff.mp hnr).1
  have hlhs_diff : DifferentiableOn ℂ
      (fun w ↦ q i * (hFun w i + evalSeries (a i) (hFun w))) (polydisc ν r') :=
    DifferentiableOn.const_mul
      (((hconv i).differentiableOn_evalSeries.mono (polydisc_mono hr'_le)).add
        ((ha i).differentiableOn_evalSeries.comp
          (differentiableOn_pi.mpr fun j ↦
            (hconv j).differentiableOn_evalSeries.mono (polydisc_mono hr'_le)) hh_maps)) (q i)
  have hrhs_diff : DifferentiableOn ℂ (fun w ↦ hFun (fun j ↦ q j * w j) i) (polydisc ν r') :=
    ((hconv i).differentiableOn_evalSeries).comp
      (differentiable_pi.mpr fun j ↦ (differentiable_apply j).const_mul (q j)).differentiableOn
      fun w hw ↦ hq_m₂ w (polydisc_mono (min_le_right _ _) hw)
  have hhi_an := (hconv i).analyticOnNhd_evalSeries 0 (zero_mem_polydisc hr0)
  have hai_an := (ha i).analyticOnNhd_evalSeries 0 (zero_mem_polydisc hb)
  have hser_lhs : seriesOfFun (fun w ↦ q i * (hFun w i + evalSeries (a i) (hFun w))) =
      q i • (formalLinearDiff a q i +
        compAlgHom (formalLinearDiff a q) (formalLinearDiff a q).constantCoeff_apply (a i)) := by
    rw [show (fun w ↦ q i * (hFun w i + evalSeries (a i) (hFun w))) =
        q i • (evalSeries (formalLinearDiff a q i) + evalSeries (a i) ∘ hFun) from rfl,
      seriesOfFun_smul (q i) (hhi_an.add (hai_an.comp_of_eq hh_an hh0)),
      seriesOfFun_add hhi_an (hai_an.comp_of_eq hh_an hh0), (hconv i).seriesOfFun_evalSeries hr0,
      seriesOfFun_comp hai_an hh_an hh0, (ha i).seriesOfFun_evalSeries hb,
      show (fun j ↦ seriesOfFun (fun w ↦ hFun w j)) = ⇑(formalLinearDiff a q) from
        funext fun j ↦ (hconv j).seriesOfFun_evalSeries hr0, compAlgHom_apply]
  have hser_rhs : seriesOfFun (fun w ↦ hFun (fun j ↦ q j * w j) i) =
      diagCompOp hq0 (formalLinearDiff a q i) := by
    rw [show (fun w ↦ hFun (fun j ↦ q j * w j) i) =
        evalSeries (formalLinearDiff a q i) ∘ (fun (w : Fin ν → ℂ) j ↦ q j * w j) from rfl,
      seriesOfFun_comp hhi_an hlin_an (by ext j; simp), (hconv i).seriesOfFun_evalSeries hr0,
      show (fun j ↦ seriesOfFun fun w : Fin ν → ℂ ↦ q j * w j) = diagLinearFamily q from
        funext fun j ↦ seriesOfFun_diagLinearFamily q j, diagCompOp_apply]
  have hconj : diagCompOp hq0 (formalLinearDiff a q i) =
      q i • (formalLinearDiff a q i +
        compAlgHom (formalLinearDiff a q) (formalLinearDiff a q).constantCoeff_apply (a i)) := by
    have hfm := DFunLike.congr_fun (thmformaldiffeonu a hnr) i
    have hs1 := MvPowerSeries.hasSubst_of_constantCoeff_zero
      (a.toCoordAuto * formalLinearDiff a q).constantCoeff_apply
    have hs2 := MvPowerSeries.hasSubst_of_constantCoeff_zero
      (formalLinearDiff a q).constantCoeff_apply
    rw [mul_assoc, MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.substComp_apply,
      diagCoordAuto_apply, MvPowerSeries.subst_mul hs1, MvPowerSeries.subst_C,
      MvPowerSeries.subst_X hs1, ← MvPowerSeries.smul_eq_C_mul, MvPowerSeries.CoordAuto.coe_mul,
      MvPowerSeries.substComp_apply, NonlinPart.toCoordAuto_apply, MvPowerSeries.subst_add hs2,
      MvPowerSeries.subst_X hs2, ← compAlgHom_apply _ (formalLinearDiff a q).constantCoeff_apply,
      MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.substComp_apply,
      show (⇑(diagCoordAuto hq0) : Fin ν → FormalSeries ν) = diagLinearFamily q from
        funext fun j ↦ by rw [diagCoordAuto_apply, diagLinearFamily_apply],
      ← diagCompOp_apply hq0] at hfm
    exact hfm.symm
  change q i * (hFun z i + evalSeries (a i) (hFun z)) = hFun (fun j ↦ q j * z j) i
  rw [← evalSeries_seriesOfFun hlhs_diff hz, ← evalSeries_seriesOfFun hrhs_diff hz,
    hser_lhs, hser_rhs, hconj]

/-- Holomorphic linearization theorem for non-resonant vector fields (`thm:holomorphic` (ii)). -/
theorem thm_holomorphic_vf {ν : ℕ} (a : NonlinPart ν) {lam : Fin ν → ℂ}
    (hbr : IsBrunoVF lam) (ha : ∃ b > 0, ∀ i : Fin ν, IsConvergentOn (a i) b) :
    ∃ r > 0, (∀ i : Fin ν, IsConvergentOn (formalLinearVF a lam i) r) ∧
      ∃ r' > 0, r' ≤ r ∧
        ∀ z ∈ polydisc ν r', ∀ i : Fin ν,
          (∑ j : Fin ν,
            lam j * z j * fderiv ℂ (fun w ↦ evalSeries (formalLinearVF a lam i) w) z
              (Pi.single j 1)) =
          lam i * evalSeries (formalLinearVF a lam i) z +
            evalSeries (a i) (fun j ↦ evalSeries (formalLinearVF a lam j) z) := by
  obtain ⟨b, hb, ha⟩ := ha
  obtain ⟨r, hr0, hr_conv⟩ := isConvergentOn_formalCoordInv_geomInverseCoordAuto
    a.majorantSeries hb (Real.exp_pos _) fun i ↦ (ha i).majorantSeries hb i
  have hconv : ∀ i : Fin ν, IsConvergentOn (formalLinearVF a lam i) r := fun i ↦
    (hr_conv i).of_isMajorant hr0 (formalLinearVF_isMajorant (fun i n ↦ by simp) hbr i)
  let hFun : (Fin ν → ℂ) → (Fin ν → ℂ) := fun z i ↦ evalSeries (formalLinearVF a lam i) z
  have hh_an : AnalyticAt ℂ hFun 0 :=
    AnalyticAt.pi fun i ↦ (hconv i).analyticOnNhd_evalSeries 0 (zero_mem_polydisc hr0)
  have hh0 : hFun 0 = 0 := by
    ext i; rw [show hFun 0 i = evalSeries (formalLinearVF a lam i) 0 from rfl, evalSeries_zero,
      (formalLinearVF a lam).constantCoeff_apply i]; rfl
  obtain ⟨r', hr'0, hr'_le, hh_maps⟩ := exists_polydisc_maps_into hr0 hb hh_an hh0
  refine ⟨r, hr0, hconv, r', hr'0, hr'_le, fun z hz i ↦ ?_⟩
  have hhi_anOn := (hconv i).analyticOnNhd_evalSeries
  have hfderiv_anOn : ∀ j : Fin ν,
      AnalyticOnNhd ℂ (fun w ↦ fderiv ℂ (fun u ↦ hFun u i) w (Pi.single j 1)) (polydisc ν r) :=
    fun j w hw ↦ ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1) :
      ((Fin ν → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ).analyticAt _).comp (hhi_anOn w hw).fderiv
  have hlhs_diff : DifferentiableOn ℂ
      (fun w ↦ ∑ j : Fin ν, lam j * w j * fderiv ℂ (fun u ↦ hFun u i) w (Pi.single j 1))
      (polydisc ν r') := DifferentiableOn.fun_sum fun j _ ↦
    ((differentiable_apply j).const_mul (lam j)).differentiableOn.mul
      ((hfderiv_anOn j).differentiableOn.mono (polydisc_mono hr'_le))
  have hrhs_diff : DifferentiableOn ℂ
      (fun w ↦ lam i * hFun w i + evalSeries (a i) (hFun w)) (polydisc ν r') :=
    (((hconv i).differentiableOn_evalSeries.mono (polydisc_mono hr'_le)).const_mul (lam i)).add
      ((ha i).differentiableOn_evalSeries.comp
        (differentiableOn_pi.mpr fun j ↦
          (hconv j).differentiableOn_evalSeries.mono (polydisc_mono hr'_le)) hh_maps)
  have hhi_an := hhi_anOn 0 (zero_mem_polydisc hr0)
  have hser_lhs : seriesOfFun
      (fun w ↦ ∑ j : Fin ν, lam j * w j * fderiv ℂ (fun u ↦ hFun u i) w (Pi.single j 1)) =
      linearDiagDeriv lam (formalLinearVF a lam i) := by
    rw [seriesOfFun_finset_sum Finset.univ
        (F := fun j w ↦ lam j * w j * fderiv ℂ (fun u ↦ hFun u i) w (Pi.single j 1))
        (fun j _ ↦ ((analyticAt_coord j 0).const_smul (c := lam j)).mul
          (hfderiv_anOn j 0 (zero_mem_polydisc hr0))), linearDiagDeriv_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (fun w ↦ lam j * w j * fderiv ℂ (fun u ↦ hFun u i) w (Pi.single j 1)) =
        (lam j • fun w : Fin ν → ℂ ↦ w j) *
          (fun w ↦ fderiv ℂ (fun u ↦ hFun u i) w (Pi.single j 1)) from rfl,
      seriesOfFun_mul ((analyticAt_coord j 0).const_smul (c := lam j))
        (hfderiv_anOn j 0 (zero_mem_polydisc hr0)),
      seriesOfFun_smul (lam j) (analyticAt_coord j 0), seriesOfFun_X,
      MvPowerSeries.smul_eq_C_mul, seriesOfFun_fderiv_single hhi_an j,
      (hconv i).seriesOfFun_evalSeries hr0]
  have hser_rhs : seriesOfFun (fun w ↦ lam i * hFun w i + evalSeries (a i) (hFun w)) =
      compAlgHom (formalLinearVF a lam) (formalLinearVF a lam).constantCoeff_apply
        (diagLinearFamily lam i + a i) := by
    have hai_an := (ha i).analyticOnNhd_evalSeries 0 (zero_mem_polydisc hb)
    rw [show (fun w ↦ lam i * hFun w i + evalSeries (a i) (hFun w)) =
        (lam i • evalSeries (formalLinearVF a lam i)) + evalSeries (a i) ∘ hFun from rfl,
      seriesOfFun_add (hhi_an.const_smul (c := lam i)) (hai_an.comp_of_eq hh_an hh0),
      seriesOfFun_smul (lam i) hhi_an, (hconv i).seriesOfFun_evalSeries hr0,
      seriesOfFun_comp hai_an hh_an hh0, (ha i).seriesOfFun_evalSeries hb,
      show (fun j ↦ seriesOfFun (fun w ↦ hFun w j)) = ⇑(formalLinearVF a lam) from
        funext fun j ↦ (hconv j).seriesOfFun_evalSeries hr0,
      map_add, diagLinearFamily_apply, ← MvPowerSeries.smul_eq_C_mul, map_smul, compAlgHom_apply,
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (formalLinearVF a lam).constantCoeff_apply), compAlgHom_apply]
  change (∑ j : Fin ν, lam j * z j * fderiv ℂ (fun w ↦ hFun w i) z (Pi.single j 1)) =
    lam i * hFun z i + evalSeries (a i) (hFun z)
  rw [← evalSeries_seriesOfFun hlhs_diff hz, ← evalSeries_seriesOfFun hrhs_diff hz,
    hser_lhs, hser_rhs, thmformalfieldnu a (isBrunoVF_def lam ▸ hbr).1 i]

/-! ### Scaling automorphism (`lem:autoholo`, §4.2) -/

private lemma coeff_subst_diag_const {ν : ℕ} (B : ℂ) (f : FormalSeries ν) (e : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (diagLinearFamily (fun _ ↦ B)) f) =
      B ^ e.degree * MvPowerSeries.coeff e f := by
  classical
  have ha : MvPowerSeries.HasSubst (diagLinearFamily (fun _ : Fin ν ↦ B)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by simp [diagLinearFamily_apply]
  have hprod : ∀ d : Fin ν →₀ ℕ, (d.prod fun s k ↦ (diagLinearFamily (fun _ ↦ B) s) ^ k) =
      MvPowerSeries.C (B ^ d.degree) * MvPowerSeries.monomial d (1 : ℂ) := fun d ↦ by
    have hmon : ∀ s : Finset (Fin ν), (∏ i ∈ s, (MvPowerSeries.X i : FormalSeries ν) ^ d i) =
        MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i (d i)) (1 : ℂ) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, MvPowerSeries.X_pow_eq, ih,
          MvPowerSeries.monomial_mul_monomial, mul_one, Finset.sum_insert ha]
    rw [Finsupp.prod]; simp_rw [diagLinearFamily_apply, mul_pow, ← map_pow]
    rw [Finset.prod_mul_distrib]; congr 1
    · rw [← map_prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]; congr 2
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi
    · rw [Finset.prod_subset (Finset.subset_univ d.support) fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi], hmon Finset.univ, Finsupp.univ_sum_single]
  rw [MvPowerSeries.coeff_subst ha]
  simp_rw [hprod, MvPowerSeries.coeff_C_mul, smul_eq_mul, MvPowerSeries.coeff_monomial]
  rw [finsum_eq_single _ e fun d hd ↦ by simp [hd.symm], ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  ring

/-- Scaling conjugation automorphism `(r_m v)(z) = m⁻¹ v(m z)` on formal coordinate
automorphisms (`lem:autoholo`). -/
noncomputable def scaleCoordAuto {ν : ℕ} (m : ℂ) (hm : m ≠ 0) :
    MvPowerSeries.CoordAuto (Fin ν) ℂ ≃* MvPowerSeries.CoordAuto (Fin ν) ℂ :=
  let d := diagCoordAuto (q := fun _ : Fin ν ↦ m) fun _ ↦ hm
  { toFun := fun v ↦ d⁻¹ * v * d, invFun := fun v ↦ d * v * d⁻¹,
    left_inv := fun v ↦ by dsimp only; simp [mul_assoc],
    right_inv := fun v ↦ by dsimp only; simp [mul_assoc],
    map_mul' := fun u v ↦ by simp [mul_assoc] }

@[simp]
theorem scaleCoordAuto_apply {ν : ℕ} (m : ℂ) (hm : m ≠ 0)
    (v : MvPowerSeries.CoordAuto (Fin ν) ℂ) (i : Fin ν) :
    scaleCoordAuto m hm v i =
      m⁻¹ • MvPowerSeries.subst (diagLinearFamily (fun _ ↦ m)) (v i) := by
  let d := diagCoordAuto (q := fun _ : Fin ν ↦ m) fun _ ↦ hm
  have hinv : d⁻¹ = diagCoordAuto (q := fun _ : Fin ν ↦ m⁻¹) fun _ ↦ inv_ne_zero hm := by
    symm; refine eq_inv_of_mul_eq_one_left (G := MvPowerSeries.CoordAuto (Fin ν) ℂ) ?_
    rw [MvPowerSeries.CoordAuto.coe_ext_iff]; intro j
    have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero d.constantCoeff_apply
    rw [MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.substComp_apply, diagCoordAuto_apply,
      MvPowerSeries.subst_mul hs, MvPowerSeries.subst_C, MvPowerSeries.subst_X hs,
      diagCoordAuto_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hm, map_one, one_mul,
      MvPowerSeries.CoordAuto.coe_one]
  change (d⁻¹ * v * d) i = _; rw [hinv]
  have hs1 := MvPowerSeries.hasSubst_of_constantCoeff_zero (v * d).constantCoeff_apply
  rw [mul_assoc, MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.substComp_apply,
    diagCoordAuto_apply, MvPowerSeries.subst_mul hs1, MvPowerSeries.subst_C,
    MvPowerSeries.subst_X hs1, ← MvPowerSeries.smul_eq_C_mul, MvPowerSeries.CoordAuto.coe_mul,
    MvPowerSeries.substComp_apply]
  congr 2; funext j; rw [diagCoordAuto_apply, diagLinearFamily_apply]

/-- `scaleCoordAuto m hm` preserves the tangent-to-identity subgroup `jacobianHom.ker`
(`lem:autoholo`). -/
theorem scaleCoordAuto_mem_ker {ν : ℕ} (m : ℂ) (hm : m ≠ 0)
    {v : MvPowerSeries.CoordAuto (Fin ν) ℂ}
    (hv : v ∈ MvPowerSeries.CoordAuto.jacobianHom.ker) :
    scaleCoordAuto m hm v ∈ MvPowerSeries.CoordAuto.jacobianHom.ker := by
  rw [MonoidHom.mem_ker] at hv ⊢
  let d := diagCoordAuto (q := fun _ : Fin ν ↦ m) fun _ ↦ hm
  change MvPowerSeries.CoordAuto.jacobianHom (d⁻¹ * v * d) = 1
  rw [map_mul, map_mul, map_inv, hv, mul_one, inv_mul_cancel]

/-- Scaling automorphism preserves holomorphic convergence with rescaled radius `b / m`
(`lem:autoholo`). -/
theorem lem_autoholo {ν : ℕ} {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    {v : MvPowerSeries.CoordAuto (Fin ν) ℂ} (hv : ∀ i : Fin ν, IsConvergentOn (v i) b) :
    ∀ i : Fin ν, IsConvergentOn
      ((scaleCoordAuto (m : ℂ) (Complex.ofReal_ne_zero.mpr hm.ne') v) i) (b / m) := fun i ↦ by
  rw [scaleCoordAuto_apply, isConvergentOn_iff_summable (div_pos hb hm)]; intro z hz
  have hmz : (fun j ↦ (m : ℂ) * z j) ∈ polydisc ν b := mem_polydisc_iff.mpr fun j ↦ by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le] using
      (mul_lt_mul_of_pos_left (mem_polydisc_iff.mp hz j) hm).trans_eq (mul_div_cancel₀ b hm.ne')
  refine (((isConvergentOn_iff_summable hb).mp (hv i) _ hmz).mul_left (m : ℂ)⁻¹).congr fun e ↦ ?_
  have hprod : (∏ j : Fin ν, ((m : ℂ) * z j) ^ e j) =
      (m : ℂ) ^ e.degree * ∏ j : Fin ν, z j ^ e j := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [MvPowerSeries.coeff_smul, coeff_subst_diag_const, hprod]; ring

/-- Equivalence characterization of convergence under `scaleCoordAuto` (`lem:autoholo`). -/
theorem lem_autoholo_iff {ν : ℕ} {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    (v : MvPowerSeries.CoordAuto (Fin ν) ℂ) :
    (∀ i : Fin ν, IsConvergentOn (v i) b) ↔ ∀ i : Fin ν, IsConvergentOn
      ((scaleCoordAuto (m : ℂ) (Complex.ofReal_ne_zero.mpr hm.ne') v) i) (b / m) := by
  refine ⟨lem_autoholo hm hb, fun h i ↦ ?_⟩
  have h1 := lem_autoholo (inv_pos.mpr hm) (div_pos hb hm) h i
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hinv_eq : scaleCoordAuto ((m⁻¹ : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hm).ne') (scaleCoordAuto (m : ℂ) hm0 v) = v := by
    rw [MvPowerSeries.CoordAuto.coe_ext_iff]; intro j; ext e
    rw [scaleCoordAuto_apply, MvPowerSeries.coeff_smul, coeff_subst_diag_const,
      scaleCoordAuto_apply, MvPowerSeries.coeff_smul, coeff_subst_diag_const]
    push_cast; rw [inv_inv, inv_pow]; field_simp [hm0]
  rwa [hinv_eq, div_inv_eq_mul, div_mul_cancel₀ b hm.ne'] at h1

/-! ### Explicit majorant inverse (`lem:holinv`, §4.2) -/

/-- Explicit radius root `κ_β = 1 + 2β - 2√(β(1 + β))` (`lem:holinv`). -/
noncomputable def kappa (β : ℝ) : ℝ := 1 + 2 * β - 2 * Real.sqrt (β * (1 + β))
/-- Conjugate root `κ_β^* = 1 + 2β + 2√(β(1 + β))` (`lem:holinv`). -/
noncomputable def kappaStar (β : ℝ) : ℝ := 1 + 2 * β + 2 * Real.sqrt (β * (1 + β))
theorem kappa_def (β : ℝ) : kappa β = 1 + 2 * β - 2 * Real.sqrt (β * (1 + β)) := by rw [kappa]
theorem kappaStar_def (β : ℝ) :
    kappaStar β = 1 + 2 * β + 2 * Real.sqrt (β * (1 + β)) := by rw [kappaStar]
theorem kappa_mul_kappaStar {β : ℝ} (hβ : 0 ≤ β) : kappa β * kappaStar β = 1 := by
  rw [kappa_def, kappaStar_def]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ β * (1 + β))]
theorem kappa_add_kappaStar (β : ℝ) : kappa β + kappaStar β = 2 * (1 + 2 * β) := by
  rw [kappa_def, kappaStar_def]; ring
theorem kappaStar_gt_one {β : ℝ} (hβ : 0 < β) : 1 < kappaStar β := by
  rw [kappaStar_def]; linarith [Real.sqrt_pos.mpr (by positivity : 0 < β * (1 + β))]
theorem kappa_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < kappa β := by
  have hks : 0 < kappaStar β := by rw [kappaStar_def]; linarith [Real.sqrt_nonneg (β * (1 + β))]
  nlinarith [kappa_mul_kappaStar hβ]
theorem kappa_lt_one {β : ℝ} (hβ : 0 < β) : kappa β < 1 := by
  nlinarith [kappa_mul_kappaStar hβ.le, kappaStar_gt_one hβ, kappa_pos hβ.le]

/-- Explicit lower and upper bounds `(4β + 2)⁻¹ < κ_β < (4β + 1)⁻¹` for `β > 0` (`eq:lowkappa`). -/
theorem eq_lowkappa {β : ℝ} (hβ : 0 < β) :
    (4 * β + 2)⁻¹ < kappa β ∧ kappa β < (4 * β + 1)⁻¹ := by
  have hsq : Real.sqrt (β * (1 + β)) ^ 2 = β * (1 + β) := Real.sq_sqrt (by positivity)
  have hlt1 : kappaStar β < 4 * β + 2 := by
    rw [kappaStar_def]; nlinarith [hsq, Real.sqrt_nonneg (β * (1 + β))]
  have hlt2 : 4 * β + 1 < kappaStar β := by
    rw [kappaStar_def]; nlinarith [hsq, Real.sqrt_nonneg (β * (1 + β))]
  rw [eq_inv_of_mul_eq_one_left (kappa_mul_kappaStar hβ.le)]
  exact ⟨inv_strictAnti₀ (by linarith [kappaStar_gt_one hβ]) hlt1,
    inv_strictAnti₀ (by positivity) hlt2⟩

/-- Linear sum of coordinate indeterminates `Z = z_1 + ⋯ + z_ν`. -/
noncomputable def sumVarsSeries (ν : ℕ) : FormalSeries ν := ∑ j : Fin ν, MvPowerSeries.X j
theorem sumVarsSeries_def (ν : ℕ) : sumVarsSeries ν = ∑ j : Fin ν, MvPowerSeries.X j := by
  rw [sumVarsSeries]

private lemma coeff_pow_sumVarsSeries (ν n : ℕ) (m : Fin ν →₀ ℕ) :
    (MvPowerSeries.coeff m ((sumVarsSeries ν) ^ n)).im = 0 ∧
      0 ≤ (MvPowerSeries.coeff m ((sumVarsSeries ν) ^ n)).re ∧
      (m.degree ≠ n → MvPowerSeries.coeff m ((sumVarsSeries ν) ^ n) = 0) ∧
      (m.degree = n → 1 ≤ (MvPowerSeries.coeff m ((sumVarsSeries ν) ^ n)).re) := by
  classical
  induction n generalizing m with
  | zero =>
    rw [pow_zero]; by_cases hm : m = 0
    · subst hm; simp
    · simp [MvPowerSeries.coeff_one, hm, (Finsupp.degree_eq_zero_iff m).not.mpr hm]
  | succ n ih =>
    have hcoeff_succ : MvPowerSeries.coeff m ((sumVarsSeries ν) ^ (n + 1)) =
        ∑ j : Fin ν, if Finsupp.single j 1 ≤ m then
          MvPowerSeries.coeff (m - Finsupp.single j 1) ((sumVarsSeries ν) ^ n) else 0 := by
      rw [pow_succ, sumVarsSeries_def, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]; split_ifs <;> simp
    have hdeg_sub : ∀ {j : Fin ν}, Finsupp.single j 1 ≤ m →
        (m - Finsupp.single j 1).degree + 1 = m.degree := fun {j} hj ↦ by
      simpa only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, ← Finsupp.degree_eq_sum,
        Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using
        congrArg (fun f : Fin ν →₀ ℕ ↦ ∑ k : Fin ν, f k) (tsub_add_cancel_of_le hj)
    rw [hcoeff_succ]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> [exact (ih _).1; simp]
    · rw [Complex.re_sum]
      exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact (ih _).2.1; simp]
    · intro hne; exact Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hj
        · exact (ih _).2.2.1 (by have := hdeg_sub hj; omega)
        · rfl
    · intro hdeg
      obtain ⟨j₀, hj₀⟩ := Finsupp.ne_iff.mp (show m ≠ 0 from fun h0 ↦ by subst h0; simp at hdeg)
      have hj₀_le : Finsupp.single j₀ 1 ≤ m := fun k ↦ by
        by_cases hkj : k = j₀
        · subst hkj; simp only [Finsupp.single_eq_same]
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hj₀; omega
        · simp [Finsupp.single_eq_of_ne hkj]
      have hds := hdeg_sub hj₀_le; rw [Complex.re_sum]
      refine ((ih (m - Finsupp.single j₀ 1)).2.2.2 (by omega)).trans ?_
      simpa only [hj₀_le, ↓reduceIte] using Finset.single_le_sum
        (f := fun j : Fin ν ↦ (if Finsupp.single j 1 ≤ m then
          MvPowerSeries.coeff (m - Finsupp.single j 1) ((sumVarsSeries ν) ^ n) else 0).re)
        (fun j _ ↦ by split_ifs <;> [exact (ih _).2.1; simp]) (Finset.mem_univ j₀)

/-- Formal geometric tail series `∑_{k ≥ 2} Z^k = Z^2 + Z^3 + ⋯`. -/
noncomputable def geomTailSeries (ν : ℕ) : FormalSeries ν :=
  ∑' k : ℕ, (sumVarsSeries ν) ^ (k + 2)
theorem geomTailSeries_def (ν : ℕ) :
    geomTailSeries ν = ∑' k : ℕ, (sumVarsSeries ν) ^ (k + 2) := by rw [geomTailSeries]

private lemma summable_pow_sumVarsSeries (ν : ℕ) :
    Summable fun k : ℕ ↦ (sumVarsSeries ν) ^ (k + 2) := by
  rw [MvPowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro m
  refine summable_of_hasFiniteSupport ((Set.finite_lt_nat (m.degree + 1)).subset fun k hk ↦ ?_)
  rw [Set.mem_ofPred_eq] at hk; by_contra hlt
  simp only [Set.mem_ofPred_eq, not_lt] at hlt
  exact hk ((coeff_pow_sumVarsSeries ν (k + 2) m).2.2.1 (by omega))

theorem coeff_geomTailSeries (ν : ℕ) (m : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff m (geomTailSeries ν) =
      ∑ k ∈ Finset.range (m.degree + 1), MvPowerSeries.coeff m ((sumVarsSeries ν) ^ (k + 2)) := by
  rw [geomTailSeries_def, ← ((MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp
    (summable_pow_sumVarsSeries ν).hasSum) m).tsum_eq]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk; exact (coeff_pow_sumVarsSeries ν (k + 2) m).2.2.1 (by omega)

theorem coeff_geomTailSeries_of_lt {ν : ℕ} {m : Fin ν →₀ ℕ} (hm : m.degree < 2) :
    MvPowerSeries.coeff m (geomTailSeries ν) = 0 := by
  rw [coeff_geomTailSeries]
  exact Finset.sum_eq_zero fun k _ ↦ (coeff_pow_sumVarsSeries ν (k + 2) m).2.2.1 (by omega)

theorem coeff_geomTailSeries_ge_two {ν : ℕ} {m : Fin ν →₀ ℕ} (hm : 2 ≤ m.degree) :
    (MvPowerSeries.coeff m (geomTailSeries ν)).im = 0 ∧
      1 ≤ (MvPowerSeries.coeff m (geomTailSeries ν)).re := by
  rw [coeff_geomTailSeries]
  refine ⟨by rw [Complex.im_sum]; exact Finset.sum_eq_zero fun k _ ↦
      (coeff_pow_sumVarsSeries ν (k + 2) m).1, ?_⟩
  rw [Complex.re_sum]
  exact ((coeff_pow_sumVarsSeries ν ((m.degree - 2) + 2) m).2.2.2 (by omega)).trans
    (Finset.single_le_sum (f := fun k ↦ (MvPowerSeries.coeff m ((sumVarsSeries ν) ^ (k + 2))).re)
      (fun k _ ↦ (coeff_pow_sumVarsSeries ν (k + 2) m).2.1) (by rw [Finset.mem_range]; omega))

/-- Majorant nonlinearity `-α ∑_{k ≥ 2} Z^k` (`lem:holinv`). -/
noncomputable def phiNonlin (ν : ℕ) (α : ℝ) : NonlinPart ν where
  toFun _ := -((α : ℂ) • geomTailSeries ν)
  order_ge_two _ := MvPowerSeries.nat_le_order fun m hm ↦ by
    rw [map_neg, map_smul, coeff_geomTailSeries_of_lt hm, smul_zero, neg_zero]
@[simp] theorem phiNonlin_apply (ν : ℕ) (α : ℝ) (i : Fin ν) :
    phiNonlin ν α i = -((α : ℂ) • geomTailSeries ν) := by rw [phiNonlin]

/-- Explicit tangent-to-identity formal diffeomorphism `φ_{α, ν}(z)_i = z_i - α ∑_{k ≥ 2} Z^k`
(`lem:holinv`). -/
noncomputable def phiCoordAuto (ν : ℕ) (α : ℝ) : MvPowerSeries.CoordAuto (Fin ν) ℂ :=
  (phiNonlin ν α).toCoordAuto
@[simp] theorem phiCoordAuto_apply (ν : ℕ) (α : ℝ) (i : Fin ν) :
    phiCoordAuto ν α i = MvPowerSeries.X i - (α : ℂ) • geomTailSeries ν := by
  simp [phiCoordAuto, NonlinPart.toCoordAuto_apply, sub_eq_add_neg]

/-- Analytic map `φ_{α, ν}(z)_i = z_i - α Z^2 / (1 - Z)` on `{z | ‖∑ j, z j‖ < 1}`. -/
noncomputable def phiSeriesFun (ν : ℕ) (α : ℝ) (z : Fin ν → ℂ) (i : Fin ν) : ℂ :=
  z i - (α : ℂ) * (∑ j : Fin ν, z j) ^ 2 / (1 - ∑ j : Fin ν, z j)
theorem phiSeriesFun_def (ν : ℕ) (α : ℝ) (z : Fin ν → ℂ) (i : Fin ν) :
    phiSeriesFun ν α z i =
      z i - (α : ℂ) * (∑ j : Fin ν, z j) ^ 2 / (1 - ∑ j : Fin ν, z j) := by rw [phiSeriesFun]

theorem differentiableOn_phiSeriesFun (ν : ℕ) (α : ℝ) (i : Fin ν) :
    DifferentiableOn ℂ (fun z : Fin ν → ℂ ↦ phiSeriesFun ν α z i)
      {z : Fin ν → ℂ | ‖∑ j : Fin ν, z j‖ < 1} := by
  simp_rw [phiSeriesFun_def, div_eq_mul_inv]
  have hZ : Differentiable ℂ (fun z : Fin ν → ℂ ↦ ∑ j : Fin ν, z j) :=
    Differentiable.fun_sum fun j _ ↦ differentiable_apply j
  exact (differentiable_apply i).differentiableOn.fun_sub
    (((hZ.pow 2).const_mul _).differentiableOn.fun_mul
      (((differentiable_const 1).sub hZ).differentiableOn.fun_inv fun z hz h0 ↦ by
        simp [(sub_eq_zero.mp h0).symm] at hz))

theorem seriesOfFun_phiSeriesFun (ν : ℕ) (α : ℝ) (i : Fin ν) :
    seriesOfFun (fun z ↦ phiSeriesFun ν α z i) = phiCoordAuto ν α i := by
  let ZFun : (Fin ν → ℂ) → ℂ := fun z ↦ ∑ j : Fin ν, z j
  let qFun : (Fin ν → ℂ) → ℂ := fun z ↦ ZFun z ^ 2 / (1 - ZFun z)
  have hZ_an : AnalyticAt ℂ ZFun 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ analyticAt_coord j 0
  have hZ_ser : seriesOfFun ZFun = sumVarsSeries ν := by
    rw [show ZFun = fun z ↦ ∑ j : Fin ν, z j from rfl,
      seriesOfFun_finset_sum Finset.univ fun j _ ↦ analyticAt_coord j 0]; simp [sumVarsSeries_def]
  have hq_an : AnalyticAt ℂ qFun 0 :=
    (hZ_an.pow 2).div ((analyticAt_const).sub hZ_an) (by simp [ZFun])
  have hq_ser : seriesOfFun qFun = geomTailSeries ν := by
    ext m; set N : ℕ := m.degree
    have hZ_diff : Differentiable ℂ ZFun :=
      Differentiable.fun_sum fun j _ ↦ differentiable_apply j
    have hU_mem : {z : Fin ν → ℂ | ‖ZFun z‖ < 1} ∈ 𝓝 (0 : Fin ν → ℂ) :=
      (isOpen_lt hZ_diff.continuous.norm continuous_const).mem_nhds (by simp [ZFun])
    let poly : (Fin ν → ℂ) → ℂ := fun z ↦ ∑ k ∈ Finset.range (N + 1), ZFun z ^ (k + 2)
    let tail : (Fin ν → ℂ) → ℂ := fun z ↦ ZFun z ^ (N + 3) * (1 - ZFun z)⁻¹
    have heq_nhds : qFun =ᶠ[𝓝 (0 : Fin ν → ℂ)] poly + tail := by
      filter_upwards [hU_mem] with z hz
      have hne : 1 - ZFun z ≠ 0 := fun h0 ↦ by simp [(sub_eq_zero.mp h0).symm] at hz
      have hsum_id : (1 - ZFun z) * poly z = ZFun z ^ 2 - ZFun z ^ (N + 3) := by
        rw [show poly z = ZFun z ^ 2 * ∑ k ∈ Finset.range (N + 1), ZFun z ^ k by
            dsimp only [poly]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
          show (1 - ZFun z) * (ZFun z ^ 2 * ∑ k ∈ Finset.range (N + 1), ZFun z ^ k) =
            ZFun z ^ 2 * ((1 - ZFun z) * ∑ k ∈ Finset.range (N + 1), ZFun z ^ k) from by ring]
        linear_combination -ZFun z ^ 2 * mul_geom_sum (ZFun z) (N + 1)
      dsimp only [qFun, tail, Pi.add_apply]; field_simp [hne]; linear_combination -hsum_id
    have hpoly_an : AnalyticAt ℂ poly 0 :=
      Finset.analyticAt_fun_sum (Finset.range (N + 1)) fun k _ ↦ hZ_an.pow (k + 2)
    have hinv_an : AnalyticAt ℂ (fun z ↦ (1 - ZFun z)⁻¹) 0 :=
      ((analyticAt_const).sub hZ_an).inv (by simp [ZFun])
    have htail_an : AnalyticAt ℂ tail 0 := (hZ_an.pow (N + 3)).mul hinv_an
    have htail_ord : ((N + 3 : ℕ) : ℕ∞) ≤ (seriesOfFun tail).order := by
      rw [show tail = (fun z ↦ ZFun z ^ (N + 3)) * (fun z ↦ (1 - ZFun z)⁻¹) from rfl,
        seriesOfFun_mul (show AnalyticAt ℂ (fun z ↦ ZFun z ^ (N + 3)) 0 from hZ_an.pow (N + 3))
          hinv_an, seriesOfFun_pow hZ_an (N + 3), hZ_ser]
      have h1 : (1 : ℕ∞) ≤ (sumVarsSeries ν).order :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by simp [sumVarsSeries_def, map_sum])
      have hpow : ((N + 3 : ℕ) : ℕ∞) ≤ ((sumVarsSeries ν) ^ (N + 3)).order := by
        simpa using (nsmul_le_nsmul_right h1 (N + 3)).trans (MvPowerSeries.le_order_pow (N + 3))
      exact le_trans (hpow.trans le_self_add) MvPowerSeries.le_order_mul
    rw [seriesOfFun_congr_nhds heq_nhds, seriesOfFun_add hpoly_an htail_an, map_add,
      MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) htail_ord),
      add_zero, seriesOfFun_finset_sum (Finset.range (N + 1)) (F := fun k z ↦ ZFun z ^ (k + 2))
        (fun k _ ↦ hZ_an.pow (k + 2)), map_sum]
    simp_rw [fun k ↦ seriesOfFun_pow hZ_an (k + 2), hZ_ser]; exact (coeff_geomTailSeries ν m).symm
  rw [show (fun z ↦ phiSeriesFun ν α z i) = (fun z ↦ z i) - ((α : ℂ) • qFun) from by
      ext z; simp [phiSeriesFun_def, qFun, ZFun, mul_div_assoc],
    seriesOfFun_sub (analyticAt_coord i 0) (hq_an.const_smul (c := (α : ℂ))),
    seriesOfFun_X, seriesOfFun_smul (α : ℂ) hq_an, hq_ser, phiCoordAuto_apply]

/-- Scalar inverse branch `ψ_{β, 1}(z) = (1 + z - √(1 - 2(1+2β)z + z^2)) / (2(1+β))`
(`lem:holinv`). -/
noncomputable def psi1 (β : ℝ) (z : ℂ) : ℂ :=
  (1 + z - Complex.sqrt (1 - 2 * (1 + 2 * (β : ℂ)) * z + z ^ 2)) / (2 * (1 + (β : ℂ)))
theorem psi1_def (β : ℝ) (z : ℂ) :
    psi1 β z =
      (1 + z - Complex.sqrt (1 - 2 * (1 + 2 * (β : ℂ)) * z + z ^ 2)) / (2 * (1 + (β : ℂ))) := by
  rw [psi1]

/-- Multivariate inverse `ψ_{α, ν}(z)_i = z_i + ν⁻¹ (ψ_{αν, 1}(Z) - Z)` (`lem:holinv`). -/
noncomputable def psiNu (ν : ℕ) (α : ℝ) (z : Fin ν → ℂ) (i : Fin ν) : ℂ :=
  z i + (ν : ℂ)⁻¹ * (psi1 (α * ν) (∑ j : Fin ν, z j) - ∑ j : Fin ν, z j)
theorem psiNu_def (ν : ℕ) (α : ℝ) (z : Fin ν → ℂ) (i : Fin ν) :
    psiNu ν α z i =
      z i + (ν : ℂ)⁻¹ * (psi1 (α * ν) (∑ j : Fin ν, z j) - ∑ j : Fin ν, z j) := by rw [psiNu]

private lemma complex_sq_sqrt (w : ℂ) : (Complex.sqrt w) ^ 2 = w := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [sqrt_eq_exp hw, sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]

private lemma psi1_zero (β : ℝ) : psi1 β 0 = 0 := by simp [psi1_def]

private lemma psi1_quadratic {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    (1 + (β : ℂ)) * (psi1 β z) ^ 2 - (1 + z) * psi1 β z + z = 0 := by
  have h1β : (1 + (β : ℂ)) ≠ 0 := by norm_cast; positivity
  have hsq := complex_sq_sqrt (1 - 2 * (1 + 2 * (β : ℂ)) * z + z ^ 2)
  rw [psi1_def]; set S := Complex.sqrt (1 - 2 * (1 + 2 * (β : ℂ)) * z + z ^ 2)
  field_simp [h1β]; linear_combination hsq

private lemma one_sub_psi1_ne_zero {β : ℝ} (hβ : 0 < β) (z : ℂ) : 1 - psi1 β z ≠ 0 := fun h0 ↦ by
  have hq := psi1_quadratic hβ z
  rw [(sub_eq_zero.mp h0).symm, one_pow, mul_one, mul_one] at hq
  exact hβ.ne' (Complex.ofReal_eq_zero.mp (by linear_combination hq))

theorem differentiableOn_psi1 {β : ℝ} (hβ : 0 < β) :
    DifferentiableOn ℂ (psi1 β) (Metric.ball 0 (kappa β)) := by
  intro z hz; rw [Metric.mem_ball, dist_zero_right] at hz
  have hk0 : 0 < kappa β := kappa_pos hβ.le
  have hk_lt : kappa β < kappaStar β := (kappa_lt_one hβ).trans (kappaStar_gt_one hβ)
  have hks0 : 0 < kappaStar β := hk0.trans hk_lt
  have hfac : 1 - 2 * (1 + 2 * (β : ℂ)) * z + z ^ 2 =
      (1 - z / (kappa β : ℂ)) * (1 - z / (kappaStar β : ℂ)) := by
    have hmul : (kappa β : ℂ) * (kappaStar β : ℂ) = 1 := by exact_mod_cast kappa_mul_kappaStar hβ.le
    have hadd : (kappa β : ℂ) + (kappaStar β : ℂ) = 2 * (1 + 2 * (β : ℂ)) := by
      exact_mod_cast kappa_add_kappaStar β
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hmul,
      inv_eq_of_mul_eq_one_left hmul]; linear_combination z * hadd - z ^ 2 * hmul
  have hslit : 1 - 2 * (1 + 2 * (β : ℂ)) * z + z ^ 2 ∈ Complex.slitPlane :=
    hfac ▸ TauCeti.mul_mem_slitPlane_of_re_pos
      (TauCeti.re_pos_of_norm_sub_one_lt_one <| by
        simpa [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hk0.le, div_lt_one hk0]
          using hz)
      (TauCeti.re_pos_of_norm_sub_one_lt_one <| by
        simpa [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hks0.le, div_lt_one hks0]
          using hz.trans hk_lt)
  have hsqrt : DifferentiableAt ℂ
      (Complex.sqrt ∘ fun w : ℂ ↦ 1 - 2 * (1 + 2 * (β : ℂ)) * w + w ^ 2) z :=
    (Complex.differentiableAt_sqrt hslit).comp z
      (((differentiableAt_const 1).sub ((differentiableAt_id).const_mul _)).add
        ((differentiableAt_id).pow 2))
  rw [show psi1 β = fun w ↦ (1 + w - Complex.sqrt (1 - 2 * (1 + 2 * (β : ℂ)) * w + w ^ 2)) /
      (2 * (1 + (β : ℂ))) from funext (psi1_def β)]
  exact (((differentiableAt_const 1).add differentiableAt_id).sub hsqrt).div_const _
    |>.differentiableWithinAt

theorem differentiableOn_psiNu {ν : ℕ} (α : ℝ) (hα : 0 < α) (hν : 1 ≤ ν) (i : Fin ν) :
    DifferentiableOn ℂ (fun z : Fin ν → ℂ ↦ psiNu ν α z i)
      {z : Fin ν → ℂ | ‖∑ j : Fin ν, z j‖ < kappa (α * ν)} := by
  simp_rw [psiNu_def]
  have hZ : Differentiable ℂ (fun z : Fin ν → ℂ ↦ ∑ j : Fin ν, z j) :=
    Differentiable.fun_sum fun j _ ↦ differentiable_apply j
  exact (differentiable_apply i).differentiableOn.add
    ((((differentiableOn_psi1 (mul_pos hα (Nat.cast_pos.mpr hν))).comp hZ.differentiableOn
      fun z hz ↦ by simpa [Metric.mem_ball, dist_zero_right] using hz).sub
        hZ.differentiableOn).const_mul _)

/-- Explicit holomorphic inverse theorem (`lem:holinv`): for `ν ≥ 1` and `α > 0`, `ψ_{α, ν}` is
the composition inverse of `φ_{α, ν}` and is holomorphic on `polydisc ν (ν⁻¹ * κ_{αν})`. -/
theorem lem_holinv {ν : ℕ} (hν : 1 ≤ ν) {α : ℝ} (hα : 0 < α) :
    (∀ i : Fin ν,
      seriesOfFun (fun z ↦ psiNu ν α z i) = MvPowerSeries.formalCoordInv (phiCoordAuto ν α) i) ∧
    (∀ i : Fin ν,
      DifferentiableOn ℂ (fun z ↦ psiNu ν α z i) (polydisc ν ((ν : ℝ)⁻¹ * kappa (α * ν)))) ∧
    (∀ i : Fin ν,
      IsConvergentOn (MvPowerSeries.formalCoordInv (phiCoordAuto ν α) i)
        ((ν : ℝ)⁻¹ * kappa (α * ν))) := by
  have hβ : 0 < α * ν := mul_pos hα (Nat.cast_pos.mpr hν)
  have hν0 : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_bd : ∀ {r : ℝ}, ∀ z ∈ polydisc ν ((ν : ℝ)⁻¹ * r), ‖∑ j : Fin ν, z j‖ < r := by
    intro r z hz; rw [mem_polydisc_iff] at hz
    calc ‖∑ j : Fin ν, z j‖ ≤ ∑ j : Fin ν, ‖z j‖ := norm_sum_le _ _
      _ < ∑ _j : Fin ν, ((ν : ℝ)⁻¹ * r) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hν⟩, Finset.mem_univ _⟩ fun j _ ↦ hz j
      _ = r := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [show (ν : ℝ) ≠ 0 by positivity]
  have hdiff : ∀ i : Fin ν,
      DifferentiableOn ℂ (fun z ↦ psiNu ν α z i) (polydisc ν ((ν : ℝ)⁻¹ * kappa (α * ν))) :=
    fun i ↦ (differentiableOn_psiNu α hα hν i).mono fun z hz ↦ hsum_bd z hz
  have hpsi_an : AnalyticAt ℂ (fun (z : Fin ν → ℂ) j ↦ psiNu ν α z j) 0 :=
    AnalyticAt.pi fun j ↦ analyticAt_zero_of_differentiableOn_polydisc
      (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hν)) (kappa_pos hβ.le)) (hdiff j)
  have hpsi0 : (fun j : Fin ν ↦ psiNu ν α 0 j) = 0 := by ext j; simp [psiNu_def, psi1_zero]
  have hright_inv : ∀ (z : Fin ν → ℂ) (i : Fin ν),
      phiSeriesFun ν α (fun j ↦ psiNu ν α z j) i = z i := fun z i ↦ by
    set Z := ∑ j : Fin ν, z j; set W := psi1 (α * ν) Z
    have hW1 : 1 - W ≠ 0 := one_sub_psi1_ne_zero hβ Z
    have hq := psi1_quadratic hβ Z; simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at hq
    have hrel : W - (α * ν : ℂ) * W ^ 2 / (1 - W) = Z := by field_simp [hW1]; linear_combination -hq
    have hsum_psi : (∑ j : Fin ν, psiNu ν α z j) = W := by
      simp only [psiNu_def, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hν0, one_mul]; ring
    rw [phiSeriesFun_def, hsum_psi, psiNu_def]
    calc z i + (ν : ℂ)⁻¹ * (W - Z) - (α : ℂ) * W ^ 2 / (1 - W)
        = z i + (ν : ℂ)⁻¹ * ((W - (α * ν : ℂ) * W ^ 2 / (1 - W)) - Z) := by
            field_simp [hν0]; ring
      _ = z i := by rw [hrel, sub_self, mul_zero, add_zero]
  let ψ : Fin ν → FormalSeries ν := fun i ↦ seriesOfFun (fun z ↦ psiNu ν α z i)
  have hψ_eq : ψ = MvPowerSeries.formalCoordInv (phiCoordAuto ν α) :=
    MvPowerSeries.eq_formalCoordInv_of_substComp_right
      (phiCoordAuto ν α).constantCoeff_apply (fun i ↦ by simpa [ψ] using congr_fun hpsi0 i) <|
      funext fun i ↦ by
        have hphi_an := analyticAt_zero_of_differentiableOn_polydisc
          (show 0 < (ν : ℝ)⁻¹ * 1 by positivity)
          ((differentiableOn_phiSeriesFun ν α i).mono fun z hz ↦ hsum_bd z hz)
        rw [MvPowerSeries.substComp_apply, ← seriesOfFun_phiSeriesFun ν α i,
          ← seriesOfFun_comp hphi_an hpsi_an hpsi0,
          show (fun z ↦ phiSeriesFun ν α z i) ∘ (fun z j ↦ psiNu ν α z j) = fun z ↦ z i from
            funext fun z ↦ hright_inv z i, seriesOfFun_X]
  refine ⟨fun i ↦ congr_fun hψ_eq i, hdiff, fun i ↦ ?_⟩
  rw [← congr_fun hψ_eq i]; exact isConvergentOn_seriesOfFun (hdiff i)

/-! ### Explicit convergence radius lower bounds (`thm:bounds`, §4.2) -/

/-- Normalized supremum modulus `M = b⁻¹ sup {‖f_i(z)‖ | z ∈ polydisc ν b, i : Fin ν}`
(`thm:bounds`). -/
noncomputable def maxNormPolydisc {ν : ℕ} {f : Fin ν → (Fin ν → ℂ) → ℂ} {b : ℝ}
    (_hb : 0 < b) (_hν : 1 ≤ ν)
    (_hbdd : BddAbove (⋃ i : Fin ν, (fun z ↦ ‖f i z‖) '' polydisc ν b)) : ℝ :=
  b⁻¹ * sSup (⋃ i : Fin ν, (fun z ↦ ‖f i z‖) '' polydisc ν b)

theorem maxNormPolydisc_def {ν : ℕ} {f : Fin ν → (Fin ν → ℂ) → ℂ} {b : ℝ}
    (hb : 0 < b) (hν : 1 ≤ ν)
    (hbdd : BddAbove (⋃ i : Fin ν, (fun z ↦ ‖f i z‖) '' polydisc ν b)) :
    maxNormPolydisc hb hν hbdd =
      b⁻¹ * sSup (⋃ i : Fin ν, (fun z ↦ ‖f i z‖) '' polydisc ν b) := by
  rw [maxNormPolydisc]

theorem norm_le_maxNormPolydisc_mul {ν : ℕ} {f : Fin ν → (Fin ν → ℂ) → ℂ} {b : ℝ}
    (hb : 0 < b) (hν : 1 ≤ ν)
    (hbdd : BddAbove (⋃ i : Fin ν, (fun z ↦ ‖f i z‖) '' polydisc ν b))
    (i : Fin ν) {z : Fin ν → ℂ} (hz : z ∈ polydisc ν b) :
    ‖f i z‖ ≤ maxNormPolydisc hb hν hbdd * b := by
  rw [maxNormPolydisc_def, mul_comm b⁻¹, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
  exact le_csSup hbdd (Set.mem_iUnion.mpr ⟨i, z, hz, rfl⟩)

theorem maxNormPolydisc_nonneg {ν : ℕ} {f : Fin ν → (Fin ν → ℂ) → ℂ} {b : ℝ}
    (hb : 0 < b) (hν : 1 ≤ ν)
    (hbdd : BddAbove (⋃ i : Fin ν, (fun z ↦ ‖f i z‖) '' polydisc ν b)) :
    0 ≤ maxNormPolydisc hb hν hbdd :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (norm_le_maxNormPolydisc_mul hb hν hbdd ⟨0, hν⟩ (zero_mem_polydisc hb))) hb

private noncomputable def majNonlin (ν : ℕ) (M b : ℝ) : NonlinPart ν where
  toFun _ := ((M * b : ℝ) : ℂ) •
    MvPowerSeries.subst (diagLinearFamily (fun _ ↦ (b⁻¹ : ℂ))) (geomTailSeries ν)
  order_ge_two _ := MvPowerSeries.nat_le_order fun m hm ↦ by
    rw [MvPowerSeries.coeff_smul, coeff_subst_diag_const, coeff_geomTailSeries_of_lt hm,
      mul_zero, mul_zero]

private lemma isMajorant_majNonlin {ν : ℕ} {a : NonlinPart ν} {f : Fin ν → (Fin ν → ℂ) → ℂ}
    {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    (hdiff : ∀ i, DifferentiableOn ℂ (f i) (polydisc ν b)) (hser : ∀ i, seriesOfFun (f i) = a i)
    (hbd : ∀ i, ∀ z ∈ polydisc ν b, ‖f i z‖ ≤ M * b) (i : Fin ν) (n : NIndex ν) :
    ‖a.aCoeff i n‖ ≤ ((majNonlin ν M b).aCoeff i n).re ∧ ((majNonlin ν M b).aCoeff i n).im = 0 := by
  by_cases hn : n.isShiftNonneg i
  · have hdeg : (n.shiftNat i).degree = n.absWeight + 1 := Int.natCast_inj.mp (by
      rw [← vecSum_natToIntVec, Nat.cast_add, Nat.cast_one, NIndex.natCast_absWeight,
        ← vecSum_basisVec i]
      simp [vecSum_def, NIndex.shiftNat_apply_of_nonneg hn, Finset.sum_add_distrib])
    have hgt := coeff_geomTailSeries_ge_two (NIndex.two_le_degree_shiftNat hn)
    have hcoeff : (majNonlin ν M b).aCoeff i n = ((M / b ^ n.absWeight : ℝ) : ℂ) *
        MvPowerSeries.coeff (n.shiftNat i) (geomTailSeries ν) := by
      rw [NonlinPart.aCoeff_def, dite_eq_left hn, majNonlin, NonlinPart.coe_mk,
        MvPowerSeries.coeff_smul, coeff_subst_diag_const, hdeg, ← mul_assoc]
      congr 1; push_cast; rw [pow_succ, inv_pow]; field_simp [hb.ne']
    rw [hcoeff, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      hgt.1, mul_zero, zero_mul, sub_zero, add_zero]
    exact ⟨(norm_aCoeff_le_of_bound hb hM hdiff hser hbd i n).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hgt.2
        (div_nonneg hM (pow_nonneg hb.le _))), mul_zero _⟩
  · simp [NonlinPart.aCoeff_eq_zero_of_not_nonneg _ _ _ hn]

private lemma geomInverseCoordAuto_majNonlin_eq {ν : ℕ} (M : ℝ) {b B : ℝ}
    (hb : 0 < b) (hB : 0 < B) :
    geomInverseCoordAuto (majNonlin ν M b) 1 (B : ℂ) =
      scaleCoordAuto ((B / b : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (div_pos hB hb).ne')
        (phiCoordAuto ν M) := by
  classical
  rw [MvPowerSeries.CoordAuto.coe_ext_iff]; intro i; ext e
  rw [geomInverseCoordAuto_apply, scaleCoordAuto_apply, phiCoordAuto_apply]
  simp only [majNonlin, NonlinPart.coe_mk, map_sub, MvPowerSeries.coeff_smul,
    coeff_subst_diag_const, one_div]
  have hX : ((B / b : ℝ) : ℂ)⁻¹ * (((B / b : ℝ) : ℂ) ^ e.degree *
      MvPowerSeries.coeff e (MvPowerSeries.X i)) = MvPowerSeries.coeff e (MvPowerSeries.X i) := by
    rw [MvPowerSeries.coeff_X]; split_ifs with he
    · subst he; simp; field_simp [hb.ne', hB.ne']
    · simp
  have hG : (B : ℂ)⁻¹ * ((B : ℂ) ^ e.degree * (((M * b : ℝ) : ℂ) * (b⁻¹ : ℂ) ^ e.degree)) =
      ((B / b : ℝ) : ℂ)⁻¹ * ((B / b : ℝ) : ℂ) ^ e.degree * (M : ℂ) := by
    push_cast; rw [div_pow, inv_pow]; field_simp [hb.ne', hB.ne']
  rw [mul_sub, mul_sub, hX]; linear_combination -hG * MvPowerSeries.coeff e (geomTailSeries ν)

private lemma isConvergentOn_treeExpansion_of_bound {ν : ℕ} (hν : 1 ≤ ν) (a : NonlinPart ν)
    (f : Fin ν → (Fin ν → ℂ) → ℂ) {b M Bexp : ℝ} (hb : 0 < b) (hM : 0 < M)
    (hdiff : ∀ i, DifferentiableOn ℂ (f i) (polydisc ν b)) (hser : ∀ i, seriesOfFun (f i) = a i)
    (hbd : ∀ i, ∀ z ∈ polydisc ν b, ‖f i z‖ ≤ M * b) {A : NForest ν → ℂ}
    (hA : ∀ F : NForest ν, NForest.NonVanishingForest F → ‖A F‖ ≤ (Real.exp Bexp) ^ F.absWeight) :
    ∃ b' > 0, b * Real.exp (-Bexp) / ((ν : ℝ) * (4 * M * ν + 2)) < b' ∧
      (∀ i : Fin ν, IsConvergentOn (treeExpansion a A (MvPowerSeries.X i)) b') ∧
      ∀ i : Fin ν, DifferentiableOn ℂ (evalSeries (treeExpansion a A (MvPowerSeries.X i)))
        (polydisc ν b') := by
  let B : ℝ := Real.exp Bexp; have hB : 0 < B := Real.exp_pos Bexp
  have hν0 : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  let r : ℝ := (b / B) * ((ν : ℝ)⁻¹ * kappa (M * ν))
  have hr0 : 0 < r :=
    mul_pos (div_pos hb hB) (mul_pos (inv_pos.mpr hν0) (kappa_pos (mul_pos hM hν0).le))
  have hlt : b * Real.exp (-Bexp) / ((ν : ℝ) * (4 * M * ν + 2)) < r := by
    rw [show b * Real.exp (-Bexp) / ((ν : ℝ) * (4 * M * ν + 2)) =
        (b / B) * ((ν : ℝ)⁻¹ * (4 * (M * ν) + 2)⁻¹) by
      dsimp only [B]; rw [Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring]
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left (eq_lowkappa (mul_pos hM hν0)).1 (inv_pos.mpr hν0)) (div_pos hb hB)
  have hconv : ∀ i : Fin ν, IsConvergentOn (treeExpansion a A (MvPowerSeries.X i)) r := fun i ↦ by
    have hscaled := lem_autoholo (div_pos hB hb) (mul_pos (inv_pos.mpr hν0)
      (kappa_pos (mul_pos hM hν0).le)) (v := (phiCoordAuto ν M)⁻¹)
      (fun j ↦ by rw [MvPowerSeries.CoordAuto.coe_inv]; exact (lem_holinv hν hM).2.2 j) i
    rw [map_inv, ← geomInverseCoordAuto_majNonlin_eq M hb hB, MvPowerSeries.CoordAuto.coe_inv,
      show ((ν : ℝ)⁻¹ * kappa (M * ν)) / (B / b) = r by dsimp only [r]; field_simp [hb.ne', hB.ne']]
      at hscaled
    exact hscaled.of_isMajorant hr0 (treeExpansion_X_isMajorant_formalCoordInv
      (isMajorant_majNonlin hb hM.le hdiff hser hbd) hB hA i)
  exact ⟨r, hr0, hlt, hconv, fun i ↦ (hconv i).differentiableOn_evalSeries⟩

private lemma nonlinPart_eq_zero_of_bound_zero {ν : ℕ} {a : NonlinPart ν}
    {f : Fin ν → (Fin ν → ℂ) → ℂ} {b : ℝ} (hb : 0 < b) (hser : ∀ i, seriesOfFun (f i) = a i)
    (hbd : ∀ i, ∀ z ∈ polydisc ν b, ‖f i z‖ ≤ 0 * b) (i : Fin ν) : a i = 0 := by
  rw [← hser i, seriesOfFun_congr_polydisc hb (g := 0) fun z hz ↦
    norm_le_zero_iff.mp (by simpa using hbd i z hz), seriesOfFun_zero]

private lemma isConvergentOn_of_eq_one {ν : ℕ} {v : MvPowerSeries.CoordAuto (Fin ν) ℂ}
    (hv : (1 : MvPowerSeries.CoordAuto (Fin ν) ℂ) = v) {b c : ℝ} (hb : 0 < b) :
    ∃ b' > 0, b * Real.exp c / ((ν : ℝ) * (4 * 0 * ν + 2)) < b' ∧
      (∀ i : Fin ν, IsConvergentOn (v i) b') ∧
      ∀ i : Fin ν, DifferentiableOn ℂ (evalSeries (v i)) (polydisc ν b') := by
  let b' : ℝ := b * Real.exp c / ((ν : ℝ) * 2) + 1
  have hconv : ∀ i : Fin ν, IsConvergentOn (v i) b' := fun i ↦ by
    rw [← hv, MvPowerSeries.CoordAuto.coe_one, ← seriesOfFun_X]
    exact isConvergentOn_seriesOfFun (differentiable_apply i).differentiableOn
  exact ⟨b', by positivity, by dsimp only [b']; ring_nf; linarith, hconv,
    fun i ↦ (hconv i).differentiableOn_evalSeries⟩

/-- Explicit convergence radius lower bound for diffeomorphism linearization under an explicit
bound `M ≥ 0` (`thm:bounds`). -/
theorem thm_bounds_diff_of_bound {ν : ℕ} (hν : 1 ≤ ν) (a : NonlinPart ν)
    (f : Fin ν → (Fin ν → ℂ) → ℂ) {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    (hdiff : ∀ i : Fin ν, DifferentiableOn ℂ (f i) (polydisc ν b))
    (hser : ∀ i : Fin ν, seriesOfFun (f i) = a i)
    (hbd : ∀ i : Fin ν, ∀ z ∈ polydisc ν b, ‖f i z‖ ≤ M * b)
    {q : Fin ν → ℂ} (hbr : IsBrunoDiff q) :
    ∃ b' > 0, b * Real.exp (-brunoGamma - brunoSeriesDiff q) / ((ν : ℝ) * (4 * M * ν + 2)) < b' ∧
      (∀ i : Fin ν, IsConvergentOn (formalLinearDiff a q i) b') ∧
      ∀ i : Fin ν, DifferentiableOn ℂ (evalSeries (formalLinearDiff a q i)) (polydisc ν b') := by
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · exact isConvergentOn_of_eq_one (thmformaldiffeonu_unique a (isBrunoDiff_def q ▸ hbr).1
      (Subgroup.one_mem _) (by
        have ha1 : a.toCoordAuto = 1 := by
          rw [MvPowerSeries.CoordAuto.coe_ext_iff]; intro i
          simp [nonlinPart_eq_zero_of_bound_zero hb hser hbd i]
        rw [ha1, mul_one, mul_one, one_mul])) hb
  · simpa only [formalLinearDiff_apply, neg_add, ← sub_eq_add_neg] using
      isConvergentOn_treeExpansion_of_bound hν a f hb hMpos hdiff hser hbd
        (Bexp := brunoGamma + brunoSeriesDiff q) (A := NForest.armouldDiff q)
        (fun F hF ↦ thm_estimq hbr hF)

/-- Explicit convergence radius lower bound for vector-field linearization under an explicit
bound `M ≥ 0` (`thm:bounds`). -/
theorem thm_bounds_vf_of_bound {ν : ℕ} (hν : 1 ≤ ν) (a : NonlinPart ν)
    (f : Fin ν → (Fin ν → ℂ) → ℂ) {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    (hdiff : ∀ i : Fin ν, DifferentiableOn ℂ (f i) (polydisc ν b))
    (hser : ∀ i : Fin ν, seriesOfFun (f i) = a i)
    (hbd : ∀ i : Fin ν, ∀ z ∈ polydisc ν b, ‖f i z‖ ≤ M * b)
    {lam : Fin ν → ℂ} (hbr : IsBrunoVF lam) :
    ∃ b' > 0, b * Real.exp (-brunoGamma - brunoSeriesVF lam) / ((ν : ℝ) * (4 * M * ν + 2)) < b' ∧
      (∀ i : Fin ν, IsConvergentOn (formalLinearVF a lam i) b') ∧
      ∀ i : Fin ν, DifferentiableOn ℂ (evalSeries (formalLinearVF a lam i)) (polydisc ν b') := by
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · exact isConvergentOn_of_eq_one (thmformalfieldnu_unique a (isBrunoVF_def lam ▸ hbr).1
      (Subgroup.one_mem _) fun i ↦ by
        rw [compAlgHom_apply, MvPowerSeries.CoordAuto.coe_one,
          nonlinPart_eq_zero_of_bound_zero hb hser hbd i, add_zero, linearDiagDeriv_apply,
          diagLinearFamily_apply,
          MvPowerSeries.subst_mul (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp),
          MvPowerSeries.subst_C,
          MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp),
          Finset.sum_eq_single i
            (fun j _ hji ↦ by simp [MvPowerSeries.pderiv_X, Pi.single_eq_of_ne (Ne.symm hji)])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp) hb
  · simpa only [formalLinearVF_apply, neg_add, ← sub_eq_add_neg] using
      isConvergentOn_treeExpansion_of_bound hν a f hb hMpos hdiff hser hbd
        (Bexp := brunoGamma + brunoSeriesVF lam) (A := NForest.armouldVF lam)
        (fun F hF ↦ thm_estimvf hbr hF)

/-- Explicit convergence radius lower bound for non-resonant Bruno diffeomorphisms
(`thm:bounds`). -/
theorem thm_bounds_diff {ν : ℕ} (hν : 1 ≤ ν) (a : NonlinPart ν)
    (f : Fin ν → (Fin ν → ℂ) → ℂ) {b : ℝ} (hb : 0 < b)
    (hdiff : ∀ i : Fin ν, DifferentiableOn ℂ (f i) (polydisc ν b))
    (hbdd : BddAbove (⋃ i : Fin ν, (fun z ↦ ‖f i z‖) '' polydisc ν b))
    (hser : ∀ i : Fin ν, seriesOfFun (f i) = a i)
    {q : Fin ν → ℂ} (hbr : IsBrunoDiff q) :
    let M := maxNormPolydisc hb hν hbdd
    let b' := b * Real.exp (-brunoGamma - brunoSeriesDiff q) / ((ν : ℝ) * (4 * M * ν + 2))
    0 < b' ∧ (∀ i : Fin ν, IsConvergentOn (formalLinearDiff a q i) b') ∧
      ∀ i : Fin ν, DifferentiableOn ℂ (evalSeries (formalLinearDiff a q i)) (polydisc ν b') := by
  dsimp only
  have hM : 0 ≤ maxNormPolydisc hb hν hbdd := maxNormPolydisc_nonneg hb hν hbdd
  have hν0 : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  obtain ⟨r, _, hlt, hconv, hdiff_r⟩ := thm_bounds_diff_of_bound hν a f hb hM hdiff hser
    (fun i _ hz ↦ norm_le_maxNormPolydisc_mul hb hν hbdd i hz) hbr
  have hb'_pos : 0 < b * Real.exp (-brunoGamma - brunoSeriesDiff q) /
      ((ν : ℝ) * (4 * maxNormPolydisc hb hν hbdd * ν + 2)) :=
    div_pos (mul_pos hb (Real.exp_pos _)) (mul_pos hν0 (by positivity))
  exact ⟨hb'_pos, fun i ↦ (hconv i).mono hlt.le,
    fun i ↦ (hdiff_r i).mono (polydisc_mono hlt.le)⟩

/-- Explicit convergence radius lower bound for non-resonant Bruno vector fields (`thm:bounds`). -/
theorem thm_bounds_vf {ν : ℕ} (hν : 1 ≤ ν) (a : NonlinPart ν)
    (f : Fin ν → (Fin ν → ℂ) → ℂ) {b : ℝ} (hb : 0 < b)
    (hdiff : ∀ i : Fin ν, DifferentiableOn ℂ (f i) (polydisc ν b))
    (hbdd : BddAbove (⋃ i : Fin ν, (fun z ↦ ‖f i z‖) '' polydisc ν b))
    (hser : ∀ i : Fin ν, seriesOfFun (f i) = a i)
    {lam : Fin ν → ℂ} (hbr : IsBrunoVF lam) :
    let M := maxNormPolydisc hb hν hbdd
    let b' := b * Real.exp (-brunoGamma - brunoSeriesVF lam) / ((ν : ℝ) * (4 * M * ν + 2))
    0 < b' ∧ (∀ i : Fin ν, IsConvergentOn (formalLinearVF a lam i) b') ∧
      ∀ i : Fin ν, DifferentiableOn ℂ (evalSeries (formalLinearVF a lam i)) (polydisc ν b') := by
  dsimp only
  have hM : 0 ≤ maxNormPolydisc hb hν hbdd := maxNormPolydisc_nonneg hb hν hbdd
  have hν0 : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  obtain ⟨r, _, hlt, hconv, hdiff_r⟩ := thm_bounds_vf_of_bound hν a f hb hM hdiff hser
    (fun i _ hz ↦ norm_le_maxNormPolydisc_mul hb hν hbdd i hz) hbr
  have hb'_pos : 0 < b * Real.exp (-brunoGamma - brunoSeriesVF lam) /
      ((ν : ℝ) * (4 * maxNormPolydisc hb hν hbdd * ν + 2)) :=
    div_pos (mul_pos hb (Real.exp_pos _)) (mul_pos hν0 (by positivity))
  exact ⟨hb'_pos, fun i ↦ (hconv i).mono hlt.le,
    fun i ↦ (hdiff_r i).mono (polydisc_mono hlt.le)⟩

end

end Papers.arxiv_2507_13216
