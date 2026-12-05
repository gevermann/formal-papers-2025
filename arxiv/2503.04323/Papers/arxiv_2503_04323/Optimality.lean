module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Alessandro Bondi, Nathan
   De Carvalho, Eyal Neuman, Sturmius Tuschmann, "Fredholm Approach to Nonlinear Propagator
   Models", arXiv:2503.04323 (v1), https://arxiv.org/abs/2503.04323. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2503_04323.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concave Variational Optimality, First-Order Fredholm Characterization, and Coercivity

Gâteaux gradient optimization, Gâteaux derivative of `𝒥(u)`, soft-penalty symmetry/PSD, monotone
solvability, and coercivity (`arXiv:2503.04323v1`: `\label{T:mainnonlinear}`,
`\label{eq:nonlinearfredholm}`, `\label{def:strongly_concave}`, `\label{eq:FOC}`,
`\label{thm:concave}`, `\label{thm:FOC}`, `\label{Gat_diff_J}`, `\label{eq:expression_H_phi_rho}`,
`\label{thm:conc_conditions}`, `\label{lemma:coercive}`, `\label{eq:estimate_on_J_for_coercivity}`,
`\label{eq:estimate_on_h}`, `\label{eq:interm_coercivity_regularize}`). Source discrepancies:
None. -/

public section
namespace Papers.arxiv_2503_04323
open Bornology ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology
section HilbertGateaux
private theorem isNormCoercive_neg_iff_tendsto_cobounded_atBot {E : Type*}
    [SeminormedAddCommGroup E] {𝒯 : E → ℝ} :
    TauCeti.IsNormCoercive (fun u ↦ ((-𝒯 u : ℝ) : EReal)) ↔ Tendsto 𝒯 (cobounded E) atBot := by
  rw [TauCeti.isNormCoercive_iff, tendsto_atBot]
  refine ⟨fun h b ↦ ?_, fun h t ↦ isBounded_def.mpr ?_⟩
  · filter_upwards [isBounded_def.mp (h (-b))] with u hu
    linarith [not_le.mp fun hle : -𝒯 u ≤ -b ↦ hu (EReal.coe_le_coe_iff.mpr hle)]
  · filter_upwards [h (-t - 1)] with u hu
    change ¬ ((-𝒯 u : ℝ) : EReal) ≤ (t : EReal); rw [EReal.coe_le_coe_iff]; linarith
private theorem lowerSemicontinuous_of_convexOn_univ_gateauxDifferentiableAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : ∀ u : E, GateauxDifferentiableAt ℝ f u) : LowerSemicontinuous f := by
  have hsub := (convex_univ.convexOn_iff_forall_hasGateauxDerivWithinAt_le
    (fun z _ ↦ hasGateauxDerivWithinAt_univ.mpr (hdiff z).hasGateauxDerivAt)).mp hconv
  intro x a ha; let g : E → ℝ := fun y ↦ f x + gateauxDeriv ℝ f x (y - x)
  have hgx : g x = f x := by simp [g]
  filter_upwards [(by fun_prop : Continuous g).continuousAt.eventually
    (Ioi_mem_nhds (hgx.symm ▸ ha))] with y hy
  exact lt_of_lt_of_le hy (hsub x (mem_univ x) y (mem_univ y))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Hilbert-space Gâteaux gradient `∇𝒯(u)` via `InnerProductSpace.toDual ℝ H` (`\label{eq:FOC}`). -/
noncomputable def gateauxGrad (𝒯 : H → ℝ) (u : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (gateauxDeriv ℝ 𝒯 u)
/-- Definitional unfolding of `gateauxGrad`. -/
theorem gateauxGrad_def (𝒯 : H → ℝ) (u : H) :
    gateauxGrad 𝒯 u = (InnerProductSpace.toDual ℝ H).symm (gateauxDeriv ℝ 𝒯 u) := by rfl
/-- Riesz inner product with `gateauxGrad 𝒯 u` equals `gateauxDeriv ℝ 𝒯 u v`. -/
@[simp] theorem inner_gateauxGrad (𝒯 : H → ℝ) (u v : H) :
    ⟪gateauxGrad 𝒯 u, v⟫_ℝ = gateauxDeriv ℝ 𝒯 u v := InnerProductSpace.toDual_symm_apply
/-- Riesz identification of `gateauxGrad 𝒯 u` from directional derivatives `⟪g, v⟫_ℝ`. -/
theorem HasGateauxDerivAt.gateauxGrad_eq {𝒯 : H → ℝ} {g u : H}
    (h : ∀ v : H, HasLineDerivAt ℝ 𝒯 ⟪g, v⟫_ℝ u v) : gateauxGrad 𝒯 u = g := by
  have hd : HasGateauxDerivAt 𝒯 (InnerProductSpace.toDual ℝ H g) u := fun v ↦ by
    simpa only [InnerProductSpace.toDual_apply_apply] using h v
  rw [gateauxGrad_def, hd.gateauxDeriv, LinearIsometryEquiv.symm_apply_apply]
/-- `gateauxGrad 𝒯 u` vanishes if and only if `gateauxDeriv ℝ 𝒯 u` vanishes (`\label{eq:FOC}`). -/
theorem gateauxGrad_eq_zero_iff (𝒯 : H → ℝ) (u : H) :
    gateauxGrad 𝒯 u = 0 ↔ gateauxDeriv ℝ 𝒯 u = 0 := LinearIsometryEquiv.map_eq_zero_iff _
/-- First-order optimality for concave Gâteaux-differentiable maps (`\label{thm:concave}`). -/
theorem isMaxOn_univ_iff_gateauxGrad_eq_zero {𝒯 : H → ℝ} (hconc : ConcaveOn ℝ Set.univ 𝒯)
    (hdiff : ∀ u : H, GateauxDifferentiableAt ℝ 𝒯 u) (u_hat : H) :
    IsMaxOn 𝒯 Set.univ u_hat ↔ gateauxGrad 𝒯 u_hat = 0 := by
  rw [gateauxGrad_eq_zero_iff]; refine ⟨fun hm ↦
    (hm.isLocalMax univ_mem).hasGateauxDerivAt_eq_zero (hdiff _).hasGateauxDerivAt, fun h0 u _ ↦ ?_⟩
  have hsub := (convex_univ.convexOn_iff_forall_hasGateauxDerivWithinAt_le
    (fun z _ ↦ hasGateauxDerivWithinAt_univ.mpr (hdiff z).hasGateauxDerivAt.neg)).mp
    hconc.neg u_hat (mem_univ u_hat) u (mem_univ u)
  rwa [h0, neg_zero, zero_apply, add_zero, neg_le_neg_iff] at hsub
/-- Global maximizer existence for concave coercive maps (`\label{thm:concave}`). -/
theorem exists_isMaxOn_univ_of_concaveOn_coercive {𝒯 : H → ℝ} (hconc : ConcaveOn ℝ Set.univ 𝒯)
    (hdiff : ∀ u : H, GateauxDifferentiableAt ℝ 𝒯 u) (hcoerc : Tendsto 𝒯 (cobounded H) atBot) :
    ∃ u_hat : H, IsMaxOn 𝒯 Set.univ u_hat := by
  have hf_wlsc := hconc.neg.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
    ((lowerSemicontinuous_of_convexOn_univ_gateauxDifferentiableAt hconc.neg
      fun u ↦ (hdiff u).neg).lowerSemicontinuousOn Set.univ)
  obtain ⟨u_hat, -, hmin, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace ⟨0, mem_univ 0⟩
    TauCeti.isWeakSeqClosed_univ hf_wlsc (Or.inr (TauCeti.isNormCoerciveOn_univ.mpr
      (isNormCoercive_neg_iff_tendsto_cobounded_atBot.mpr hcoerc)))
  exact ⟨u_hat, fun _ hu ↦ neg_le_neg_iff.mp (EReal.coe_le_coe_iff.mp (hmin hu))⟩
/-- Unique maximizer for strictly concave coercive maps (`\label{thm:concave}`). -/
theorem existsUnique_isMaxOn_univ_of_strictConcaveOn_coercive {𝒯 : H → ℝ}
    (hstrict : StrictConcaveOn ℝ Set.univ 𝒯) (hdiff : ∀ u : H, GateauxDifferentiableAt ℝ 𝒯 u)
    (hcoerc : Tendsto 𝒯 (cobounded H) atBot) : ∃! u_hat : H, IsMaxOn 𝒯 Set.univ u_hat := by
  obtain ⟨u_hat, hmax⟩ := exists_isMaxOn_univ_of_concaveOn_coercive hstrict.concaveOn hdiff hcoerc
  exact ⟨u_hat, hmax, fun v hv ↦ hstrict.eq_of_isMaxOn hv hmax (mem_univ v) (mem_univ u_hat)⟩
/-- Unique maximizer and FOC equivalence under `β`-strong concavity (`\label{thm:concave}`). -/
theorem existsUnique_isMaxOn_univ_of_strongConcaveOn {𝒯 : H → ℝ} {β : ℝ} (hβ : 0 < β)
    (hstrong : StrongConcaveOn Set.univ β 𝒯) (hdiff : ∀ u : H, GateauxDifferentiableAt ℝ 𝒯 u) :
    (∃! u_hat : H, IsMaxOn 𝒯 Set.univ u_hat) ∧
      ∀ u : H, IsMaxOn 𝒯 Set.univ u ↔ gateauxGrad 𝒯 u = 0 := by
  have hstrict : StrictConcaveOn ℝ Set.univ 𝒯 := hstrong.strictConcaveOn hβ
  have hg_der : ∀ z ∈ (Set.univ : Set H), HasGateauxDerivWithinAt (fun u ↦ -(𝒯 u + β / 2 * ‖u‖ ^ 2))
      (-(gateauxDeriv ℝ 𝒯 z + (β / 2) • (2 • innerSL ℝ z))) Set.univ z := fun z _ ↦
    hasGateauxDerivWithinAt_univ.mpr (((hdiff z).hasGateauxDerivAt.add
      (((hasFDerivAt_id z).norm_sq.hasGateauxDerivAt).const_smul (β / 2))).neg)
  have hsub0 := (convex_univ.convexOn_iff_forall_hasGateauxDerivWithinAt_le hg_der).mp
    (strongConcaveOn_iff_convex.mp hstrong).neg 0 (mem_univ 0)
  have hcoerc_neg : TauCeti.IsNormCoercive (fun u : H ↦ ((-𝒯 u : ℝ) : EReal)) :=
    (TauCeti.isNormCoercive_add_strongDual_of_rpow_norm_le (E := H)
      (φ := fun u ↦ (((β / 2) * ‖u‖ ^ (2 : ℝ) - 𝒯 0 : ℝ) : EReal))
      (half_pos hβ) one_lt_two (fun _ ↦ le_rfl) (-gateauxDeriv ℝ 𝒯 0)).mono fun u ↦ by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, Real.rpow_two, neg_apply]; have h := hsub0 u trivial
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, sub_zero, map_zero, smul_zero, neg_apply] at h; linarith
  exact ⟨existsUnique_isMaxOn_univ_of_strictConcaveOn_coercive hstrict hdiff
    (isNormCoercive_neg_iff_tendsto_cobounded_atBot.mp hcoerc_neg),
    isMaxOn_univ_iff_gateauxGrad_eq_zero hstrict.concaveOn hdiff⟩
end HilbertGateaux
section GateauxGainFunctional
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
local instance instCompleteSpaceProgL2Optimality
    {ℱ₀ : Filtration (Icc (0 : ℝ) T) mΩ} {P₀ : Measure Ω} :
    CompleteSpace (ProgL2 ℱ₀ P₀) := completeSpace_progL2 ℱ₀ P₀
private theorem progL2_inner_smul_right {ℱ : Filtration (Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (x y : ProgL2 ℱ P) (r : ℝ) : ⟪x, r • y⟫_ℝ = r * ⟪x, y⟫_ℝ := real_inner_smul_right x y r
private theorem ae_omega_ae_time' {P : Measure Ω} [SFinite P] {Q : Icc (0 : ℝ) T × Ω → Prop}
    (hQ : ∀ᵐ p ∂(ambMeasure T P), Q p) : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), Q (s, ω) := by
  rw [ambMeasure_def] at hQ; exact Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hQ)
private theorem integrable_slice_mul {P : Measure Ω} [SFinite P] {ℱ : Filtration (Icc (0 : ℝ) T) mΩ}
    (u v : ProgL2 ℱ P) :
    Integrable (fun ω ↦ ∫ t, (u : _ → ℝ) (t, ω) * (v : _ → ℝ) (t, ω) ∂(timeMeasure T)) P :=
  (show Integrable (fun p : Icc (0 : ℝ) T × Ω ↦ (u : _ → ℝ) p * (v : _ → ℝ) p)
    ((timeMeasure T).prod P) from by
      rw [← ambMeasure_def]; exact (Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).integrable_mul
        (Lp.memLp (v : Lp ℝ 2 (ambMeasure T P)))).integral_prod_right
private theorem integrable_bdd_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) (k : α → ℝ) (hk : Measurable k) (c : ℝ) (hb : ∀ x, |k x| ≤ c) :
    Integrable (fun x ↦ k x * g x) μ :=
  hg.bdd_mul hk.aestronglyMeasurable (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hb x))
private theorem integral_time_setIntegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {g : α → ℝ} (hg : Integrable g μ) (m : α → Icc (0 : ℝ) T) (hm : Measurable m) :
    Integrable (fun x ↦ (T - (m x).1) * g x) μ ∧
      ∫ r : Icc (0 : ℝ) T, (∫ x in {x | m x ≤ r}, g x ∂μ) ∂(timeMeasure T) =
        ∫ x, (T - (m x).1) * g x ∂μ := by
  have hTm := integrable_bdd_mul hg (fun x ↦ T - (m x).1)
    (measurable_const.sub (measurable_subtype_coe.comp hm)) |T| fun x ↦ by
    rw [abs_of_nonneg (sub_nonneg.2 (m x).2.2)]
    exact (sub_le_self _ (m x).2.1).trans (le_abs_self _)
  let F : Icc (0 : ℝ) T × α → ℝ := fun p ↦ (if m p.2 ≤ p.1 then (1 : ℝ) else 0) * g p.2
  have hF := integrable_bdd_mul (hg.comp_snd (timeMeasure T))
    (fun p ↦ if m p.2 ≤ p.1 then (1 : ℝ) else 0)
    (Measurable.ite (measurableSet_le (hm.comp measurable_snd) measurable_fst)
      measurable_const measurable_const) 1 fun _ ↦ by split_ifs <;> norm_num
  refine ⟨hTm, ?_⟩
  calc ∫ r, (∫ x in {x | m x ≤ r}, g x ∂μ) ∂timeMeasure T = ∫ p, F p ∂(timeMeasure T).prod μ := by
        rw [integral_prod _ hF]; refine integral_congr_ae (.of_forall fun r ↦ ?_)
        dsimp only; rw [← integral_indicator (measurableSet_le hm measurable_const)]
        exact integral_congr_ae (.of_forall fun x ↦ by by_cases h : m x ≤ r <;> simp [h])
    _ = ∫ x, (T - (m x).1) * g x ∂μ := by
        rw [integral_prod_symm _ hF]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only [F]; rw [integral_mul_const]; congr 1
        rw [show (fun r : Icc (0 : ℝ) T ↦ if m x ≤ r then (1 : ℝ) else 0) =
            (Ici (m x)).indicator (fun _ ↦ (1 : ℝ)) by ext r; by_cases hr : m x ≤ r <;> simp [hr],
          integral_indicator measurableSet_Ici, setIntegral_Ici_timeMeasure (m x) (fun _ ↦ (1 : ℝ)),
          setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (m x).2.2)]
private theorem det_softPenalty_symm_integral (φ ϱ : ℝ) {α_fn β_fn : Icc (0 : ℝ) T → ℝ}
    (hα : Integrable α_fn (timeMeasure T)) (hβ : Integrable β_fn (timeMeasure T)) :
    φ * (∫ r, (∫ t in Iic r, α_fn t ∂(timeMeasure T)) *
          (∫ s in Iic r, β_fn s ∂(timeMeasure T)) ∂(timeMeasure T)) +
        ϱ * ((∫ t, α_fn t ∂(timeMeasure T)) * (∫ s, β_fn s ∂(timeMeasure T))) =
      (∫ t, α_fn t * (∫ s, penaltyKernel T φ ϱ t.1 s.1 * β_fn s ∂(timeMeasure T)) ∂(timeMeasure T))
        + ∫ s, (∫ t, penaltyKernel T φ ϱ s.1 t.1 * α_fn t ∂(timeMeasure T)) * β_fn s
            ∂(timeMeasure T) := by
  have hprod : Integrable (fun q : Icc (0 : ℝ) T × Icc (0 : ℝ) T ↦ α_fn q.1 * β_fn q.2)
      ((timeMeasure T).prod (timeMeasure T)) := hα.smul_prod hβ
  have ⟨hTm, hlhs⟩ := integral_time_setIntegral_le hprod (fun q ↦ max q.1 q.2)
    (measurable_fst.max measurable_snd)
  simp_rw [← setIntegral_prod_mul, show ∀ r : Icc (0 : ℝ) T, (Iic r ×ˢ Iic r : Set _) =
    {q | max q.1 q.2 ≤ r} from fun _ ↦ Set.ext fun _ ↦ max_le_iff.symm]
  have hH_m := ((isAdmissibleKernel_iff T (penaltyKernel T φ ϱ)).mp
    (isAdmissibleKernel_penaltyKernel T φ ϱ)).1
  have hbnd : ∀ t s : Icc (0 : ℝ) T, |penaltyKernel T φ ϱ t.1 s.1| ≤ |φ| * |T| + |ϱ| := fun t s ↦ by
    rw [penaltyKernel_apply]; split_ifs
    · refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg (t.2.1.trans t.2.2)]
      nlinarith [t.2.1, abs_nonneg φ]
    · rw [abs_zero]; positivity
  have hK₁ := integrable_bdd_mul hprod (fun q ↦ penaltyKernel T φ ϱ q.1.1 q.2.1) hH_m
    (|φ| * |T| + |ϱ|) fun q ↦ hbnd q.1 q.2
  have hK₂ := integrable_bdd_mul hprod (fun q ↦ penaltyKernel T φ ϱ q.2.1 q.1.1)
    (hH_m.comp (measurable_snd.prodMk measurable_fst)) (|φ| * |T| + |ϱ|) fun q ↦ hbnd q.2 q.1
  have hrhs1 : (∫ t, α_fn t * (∫ s, penaltyKernel T φ ϱ t.1 s.1 * β_fn s ∂(timeMeasure T))
      ∂(timeMeasure T)) = ∫ q, penaltyKernel T φ ϱ q.1.1 q.2.1 * (α_fn q.1 * β_fn q.2)
        ∂((timeMeasure T).prod (timeMeasure T)) := by
    rw [integral_prod _ hK₁]; refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have hrhs2 : (∫ s, (∫ t, penaltyKernel T φ ϱ s.1 t.1 * α_fn t ∂(timeMeasure T)) * β_fn s
      ∂(timeMeasure T)) = ∫ q, penaltyKernel T φ ϱ q.2.1 q.1.1 * (α_fn q.1 * β_fn q.2)
        ∂((timeMeasure T).prod (timeMeasure T)) := by
    rw [integral_prod_symm _ hK₂]; refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only; rw [← integral_mul_const]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hlhs, ← integral_prod_mul α_fn β_fn, ← integral_const_mul φ, ← integral_const_mul ϱ,
    ← integral_add (hTm.const_mul φ) (hprod.const_mul ϱ), hrhs1, hrhs2, ← integral_add hK₁ hK₂]
  have hdiag : ∀ᵐ q ∂((timeMeasure T).prod (timeMeasure T)), q.1 ≠ q.2 := by
    rw [ae_iff, show {q : Icc (0 : ℝ) T × Icc (0 : ℝ) T | ¬ q.1 ≠ q.2} = diagonal (Icc (0 : ℝ) T) by
      ext; simp, Measure.prod_apply isClosed_diagonal.measurableSet]
    refine (lintegral_congr fun t ↦ ?_).trans lintegral_zero
    rw [show Prod.mk t ⁻¹' diagonal (Icc (0 : ℝ) T) = {t} by ext; simp [eq_comm],
      timeMeasure_def, comap_subtype_coe_apply measurableSet_Icc, image_singleton,
      measure_singleton]
  refine integral_congr_ae (hdiag.mono fun q hq ↦ ?_)
  dsimp only [Pi.add_apply]; rw [penaltyKernel_apply, penaltyKernel_apply]
  rcases lt_or_gt_of_ne (fun heq : q.1.1 = q.2.1 ↦ hq (Subtype.ext heq)) with hlt | hgt
  · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte, max_eq_right (show q.1 ≤ q.2 from hlt.le)]; ring
  · simp only [hgt, not_lt.mpr hgt.le, ↓reduceIte, max_eq_left (show q.2 ≤ q.1 from hgt.le)]; ring
private theorem inventoryChangeAt_terminal_ae (ℱ : Filtration (Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (w : ProgL2 ℱ P) :
    ∀ᵐ ω ∂P, (inventoryChangeAt ℱ P ⟨T, ⟨hT, le_rfl⟩⟩ w : Ω → ℝ) ω =
      ∫ s, (w : _ → ℝ) (s, ω) ∂(timeMeasure T) :=
  (inventoryChangeAt_coeFn ℱ P ⟨T, ⟨hT, le_rfl⟩⟩ w).mono fun _ hω ↦ by
    rw [hω, show (Iic (⟨T, ⟨hT, le_rfl⟩⟩ : Icc (0 : ℝ) T) : Set _) = univ from
      Set.ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ s.2.2⟩, Measure.restrict_univ]
private theorem inner_terminalChange_eq (ℱ : Filtration (Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (f : ProgL2 ℱ P) (Z : Lp ℝ 2 P) :
    ⟪f, progCondExpL2 ℱ P (liftOmegaL2 T P Z)⟫_ℝ =
      ⟪inventoryChangeAt ℱ P ⟨T, ⟨hT, le_rfl⟩⟩ f, Z⟫_ℝ := by
  rw [inner_progCondExpL2_right, L2.inner_def]
  let fprod : Icc (0 : ℝ) T × Ω → ℝ := fun p ↦ (f : _ → ℝ) p * (liftOmegaL2 T P Z : _ → ℝ) p
  have hprod_int : Integrable fprod ((timeMeasure T).prod P) := by
    rw [← ambMeasure_def]; exact (Lp.memLp (f : Lp ℝ 2 (ambMeasure T P))).integrable_mul
      (Lp.memLp (liftOmegaL2 T P Z))
  change ∫ p, fprod p ∂(ambMeasure T P) = _
  rw [congrArg (fun μ ↦ ∫ p, fprod p ∂μ) (ambMeasure_def T P), integral_prod_symm _ hprod_int]
  refine integral_congr_ae ?_
  filter_upwards [inventoryChangeAt_terminal_ae ℱ P hT f,
    ae_omega_ae_time' (liftOmegaL2_coeFn T P Z)] with ω hchg hlift
  rw [real_inner_comm, RCLike.inner_apply, conj_trivial, hchg, ← integral_mul_const]
  exact integral_congr_ae (hlift.mono fun s hs ↦ by dsimp only [fprod] at hs ⊢; rw [hs])
private theorem hasDerivAt_affine_norm_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (c : ℝ) (x₀ : F) (L : E →L[ℝ] F) (u f : E) :
    HasDerivAt (fun ε : ℝ ↦ (c / 2) * ‖x₀ + L (u + ε • f)‖ ^ 2) (c * ⟪x₀ + L u, L f⟫_ℝ) 0 := by
  refine (((L.hasFDerivAt.const_add x₀).norm_sq.const_smul (c / 2)).hasGateauxDerivAt
    f).congr_deriv ?_
  simp only [smul_apply, comp_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul]
  ring
private theorem hasDerivAt_norm_sq_smul {ℱ : Filtration (Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (γ : ℝ) (u f : ProgL2 ℱ P) :
    HasDerivAt (fun ε : ℝ ↦ (γ / 2) * ‖u + ε • f‖ ^ 2) ⟪γ • u, f⟫_ℝ 0 :=
  ((hasDerivAt_affine_norm_sq γ (0 : ProgL2 ℱ P) (ContinuousLinearMap.id ℝ _) u f).congr_deriv
    (by rw [zero_add, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      ← real_inner_smul_left])).congr_of_eventuallyEq (.of_forall fun _ ↦ by simp)
variable (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [IsFiniteMeasure P]
/-- Soft-penalty adjoint decomposition in `ProgL2 ℱ P` (`\label{eq:expression_H_phi_rho}`). -/
theorem softPenalty_adjoint_eq_penaltyKernel (hT : 0 ≤ T) (X₀ φ ϱ : ℝ) (u : ProgL2 ℱ P) :
    φ • volterraAdjoint ℱ P (isAdmissibleKernel_unitKernel T) (inventoryProcess ℱ P X₀ u) +
        ϱ • progCondExpL2 ℱ P (liftOmegaL2 T P (terminalInventory ℱ P hT X₀ u)) =
      penaltyDrift ℱ P X₀ φ ϱ + volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u +
        volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u := by
  let hH := isAdmissibleKernel_penaltyKernel T φ ϱ; let tMax : Icc (0 : ℝ) T := ⟨T, ⟨hT, le_rfl⟩⟩
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [inner_add_right, progL2_inner_smul_right, progL2_inner_smul_right,
    ← inner_volterraOp_eq_volterraAdjoint, ← intOp_def, inventoryProcess_def, inner_add_right,
    inner_terminalChange_eq ℱ P hT, terminalInventory_def, inventoryAt_def, inner_add_right,
    inner_add_right, inner_add_right, ← inner_volterraOp_eq_volterraAdjoint]
  have hl1 (w : ProgL2 ℱ P) : Integrable (w : Icc (0 : ℝ) T × Ω → ℝ) ((timeMeasure T).prod P) := by
    rw [← ambMeasure_def]; exact (Lp.memLp (w : Lp ℝ 2 (ambMeasure T P))).integrable one_le_two
  have hintOp_ae : ∀ w : ProgL2 ℱ P, ∀ᵐ ω ∂P, ∀ᵐ t ∂(timeMeasure T),
      (intOp ℱ P w : _ → ℝ) (t, ω) = ∫ s in Iic t, (w : _ → ℝ) (s, ω) ∂(timeMeasure T) := fun w ↦
    (ae_omega_ae_time' (intOp_coeFn ℱ P w)).mono fun ω hω ↦ hω.mono fun t ht ↦ by
      dsimp only at ht ⊢; rw [ht, ← setIntegral_Iic_timeMeasure t (fun s ↦ evalProg w s ω)]
      exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [evalProg_coe])
  have hpenOp_ae : ∀ v : ProgL2 ℱ P, (volterraOp ℱ P hH v : Icc (0 : ℝ) T × Ω → ℝ)
      =ᵐ[ambMeasure T P] fun p ↦ ∫ s, penaltyKernel T φ ϱ p.1.1 s.1 * (v : _ → ℝ) (s, p.2)
        ∂(timeMeasure T) := fun v ↦ (volterraOp_coeFn ℱ P hH v).mono fun p hp ↦ by
    dsimp only at hp ⊢; rw [hp, ← setIntegral_Iic_timeMeasure p.1
      (fun s ↦ penaltyKernel T φ ϱ p.1.1 s * evalProg v s p.2),
      ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only; by_cases hle : s ≤ p.1
    · rw [indicator_of_mem (show s ∈ Iic p.1 from hle), evalProg_coe]
    · rw [indicator_of_notMem (show s ∉ Iic p.1 from hle), penaltyKernel_apply,
        ite_eq_right_iff.mpr fun hlt : s.1 < p.1.1 ↦ False.elim (hle hlt.le), zero_mul]
  have hlp_int (A B : Lp ℝ 2 P) : Integrable (fun ω ↦ ⟪(A : Ω → ℝ) ω, (B : Ω → ℝ) ω⟫_ℝ) P :=
    ((Lp.memLp A).integrable_mul (Lp.memLp B)).congr (.of_forall fun _ ↦ by simp [mul_comm])
  have hdrift : φ * ⟪intOp ℱ P f, constProgL2 ℱ P X₀⟫_ℝ +
      ϱ * ⟪inventoryChangeAt ℱ P tMax f, Lp.const 2 P X₀⟫_ℝ = ⟪f, penaltyDrift ℱ P X₀ φ ϱ⟫_ℝ := by
    rw [inner_progL2_eq, L2.inner_def, inner_progL2_eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_slice_mul (intOp ℱ P f) (constProgL2 ℱ P X₀)).const_mul φ)
        ((hlp_int (inventoryChangeAt ℱ P tMax f) (Lp.const 2 P X₀)).const_mul ϱ)]
    refine integral_congr_ae ?_
    filter_upwards [hintOp_ae f, ae_omega_ae_time' (constProgL2_coeFn ℱ P X₀),
      inventoryChangeAt_terminal_ae ℱ P hT f, Lp.coeFn_const 2 P X₀,
      ae_omega_ae_time' (penaltyDrift_coeFn ℱ P X₀ φ ϱ), (hl1 f).prod_left_ae]
      with ω hfi hc_p hfc hc_o hdr hfω
    dsimp only [Function.const_apply] at hc_o; have ⟨hTf, hfub⟩ :=
      integral_time_setIntegral_le hfω (fun s ↦ s) measurable_id
    have hdet : φ * (∫ t, (∫ s in Iic t, (f : _ → ℝ) (s, ω) ∂(timeMeasure T)) * X₀ ∂(timeMeasure T))
          + ϱ * (∫ t, (f : _ → ℝ) (t, ω) * X₀ ∂(timeMeasure T)) =
        ∫ t, (f : _ → ℝ) (t, ω) * (X₀ * (φ * (T - t.1) + ϱ)) ∂(timeMeasure T) := by
      rw [integral_mul_const, show (∫ t, ∫ s in Iic t, (f : _ → ℝ) (s, ω) ∂(timeMeasure T)
        ∂(timeMeasure T)) = ∫ s, (T - s.1) * (f : _ → ℝ) (s, ω) ∂(timeMeasure T) from hfub,
        integral_mul_const,
        show φ * ((∫ s, (T - s.1) * (f : _ → ℝ) (s, ω) ∂(timeMeasure T)) * X₀) +
            ϱ * ((∫ t, (f : _ → ℝ) (t, ω) ∂(timeMeasure T)) * X₀) =
          (φ * X₀) * (∫ s, (T - s.1) * (f : _ → ℝ) (s, ω) ∂(timeMeasure T)) +
            (ϱ * X₀) * ∫ t, (f : _ → ℝ) (t, ω) ∂(timeMeasure T) by ring,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (hTf.const_mul _) (hfω.const_mul _)]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    refine .trans ?_ (hdet.trans (integral_congr_ae (hdr.mono fun _ h ↦ by dsimp at h ⊢; rw [← h])))
    refine congrArg₂ (· + ·) (congrArg (φ * ·) (integral_congr_ae ((hfi.and hc_p).mono
      fun _ ⟨h1, h2⟩ ↦ by dsimp only at h2 ⊢; rw [h1, h2]))) (congrArg (ϱ * ·) ?_)
    rw [RCLike.inner_apply, conj_trivial, hfc, hc_o, mul_comm X₀, ← integral_mul_const]
  have hsymm : φ * ⟪intOp ℱ P f, intOp ℱ P u⟫_ℝ +
      ϱ * ⟪inventoryChangeAt ℱ P tMax f, inventoryChangeAt ℱ P tMax u⟫_ℝ =
      ⟪f, volterraOp ℱ P hH u⟫_ℝ + ⟪volterraOp ℱ P hH f, u⟫_ℝ := by
    rw [inner_progL2_eq, L2.inner_def, inner_progL2_eq, inner_progL2_eq, ← integral_const_mul,
      ← integral_const_mul,
      ← integral_add ((integrable_slice_mul (intOp ℱ P f) (intOp ℱ P u)).const_mul φ)
        ((hlp_int (inventoryChangeAt ℱ P tMax f) (inventoryChangeAt ℱ P tMax u)).const_mul ϱ),
      ← integral_add (integrable_slice_mul f (volterraOp ℱ P hH u))
        (integrable_slice_mul (volterraOp ℱ P hH f) u)]; refine integral_congr_ae ?_
    filter_upwards [hintOp_ae f, hintOp_ae u, inventoryChangeAt_terminal_ae ℱ P hT f,
      inventoryChangeAt_terminal_ae ℱ P hT u, ae_omega_ae_time' (hpenOp_ae u),
      ae_omega_ae_time' (hpenOp_ae f), (hl1 f).prod_left_ae, (hl1 u).prod_left_ae]
      with ω hfi hui hfc huc hHu hHf hfω huω
    refine .trans ?_ ((det_softPenalty_symm_integral φ ϱ hfω huω).trans ?_)
    · refine congrArg₂ (· + ·) (congrArg (φ * ·) (integral_congr_ae ((hfi.and hui).mono
        fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2]))) (congrArg (ϱ * ·) ?_)
      rw [real_inner_comm, RCLike.inner_apply, conj_trivial, hfc, huc]
    · exact congrArg₂ (· + ·)
        (integral_congr_ae (hHu.mono fun _ ht ↦ by dsimp only at ht ⊢; rw [← ht]))
        (integral_congr_ae (hHf.mono fun _ hs ↦ by dsimp only at hs ⊢; rw [← hs]))
  linarith
/-- Explicit Gâteaux derivative of `gainFunctional` (`\label{thm:FOC}`, `\label{Gat_diff_J}`). -/
theorem hasGateauxDerivAt_gainFunctional (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) :
    HasGateauxDerivAt (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T)
      (InnerProductSpace.toDual ℝ (ProgL2 ℱ P)
        (effectiveSignal ℱ P X₀ φ ϱ α - γ • u - nonlinearOp ℱ P hG hh g u -
          volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u -
          volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u)) u := by
  intro f; rw [InnerProductSpace.toDual_apply_apply, HasLineDerivAt]
  let tMax : Icc (0 : ℝ) T := ⟨T, ⟨hT, le_rfl⟩⟩; have h3 : HasDerivAt (fun ε : ℝ ↦
      ⟪compProgL2 ℱ P hh.hasLinearGrowth (distortionProcess ℱ P hG g (u + ε • f)), u + ε • f⟫_ℝ)
      ⟪nonlinearOp ℱ P hG hh g u, f⟫_ℝ 0 := by
    let z := distortionProcess ℱ P hG g u; let w := volterraOp ℱ P hG f; let μ := ambMeasure T P
    let hlin := hh.hasLinearGrowth; have hh_diff := ((hasBoundedDeriv_iff _).1 hh).1
    let m := mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z u
    rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [zero_add, zero_smul, add_zero]
    let I₁ : ℝ → ℝ := fun ε ↦ ε⁻¹ * ⟪compProgL2 ℱ P hlin (z + ε • w) - compProgL2 ℱ P hlin z, u⟫_ℝ
    let I₂ : ℝ → ℝ := fun ε ↦ ⟪compProgL2 ℱ P hlin (z + ε • w) - compProgL2 ℱ P hlin z, f⟫_ℝ
    have hslope : (fun ε : ℝ ↦ ε⁻¹ • (⟪compProgL2 ℱ P hlin
        (distortionProcess ℱ P hG g (u + ε • f)), u + ε • f⟫_ℝ - ⟪compProgL2 ℱ P hlin z, u⟫_ℝ))
        =ᶠ[𝓝[≠] 0] fun ε : ℝ ↦ I₁ ε + I₂ ε + ⟪compProgL2 ℱ P hlin z, f⟫_ℝ := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : ε ≠ 0 := hε; dsimp only [I₁, I₂, smul_eq_mul]
      rw [show distortionProcess ℱ P hG g (u + ε • f) = z + ε • w by
        rw [distortionProcess_def, map_add, map_smul, ← add_assoc, ← distortionProcess_def],
        inner_add_right, progL2_inner_smul_right, inner_sub_left, inner_sub_left]
      field_simp [hne]; ring
    have hI₂ : Tendsto I₂ (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun ε ↦ derivSupNorm h * ‖w‖ * ‖f‖ * |ε|) (fun ε ↦ ?_) ?_
      · rw [Real.norm_eq_abs]; refine (abs_real_inner_le_norm _ _).trans ?_
        have hlip := norm_compProgL2_sub_le ℱ P hh.lipschitzWith hlin (z + ε • w) z
        rw [Real.coe_toNNReal _ (derivSupNorm_nonneg hh), add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs] at hlip
        exact (mul_le_mul_of_nonneg_right hlip (norm_nonneg f)).trans_eq (by ring)
      · have h0 : Tendsto (fun ε : ℝ ↦ derivSupNorm h * ‖w‖ * ‖f‖ * |ε|) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul (derivSupNorm h * ‖w‖ * ‖f‖)
        exact h0.mono_left nhdsWithin_le_nhds
    let Φ : ℝ → Icc (0 : ℝ) T × Ω → ℝ := fun ε p ↦
      ε⁻¹ * (h ((z : _ → ℝ) p + ε * (w : _ → ℝ) p) - h ((z : _ → ℝ) p)) * (u : _ → ℝ) p
    let Φ₀ (p : Icc (0 : ℝ) T × Ω) : ℝ := deriv h ((z : _ → ℝ) p) * (w : _ → ℝ) p * (u : _ → ℝ) p
    have hI₁_eq : I₁ = fun ε ↦ ∫ p, Φ ε p ∂μ := funext fun ε ↦ by
      dsimp only [I₁]; rw [inner_progL2_ambMeasure, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (compProgL2 ℱ P hlin (z + ε • w) : Lp ℝ 2 μ)
          (compProgL2 ℱ P hlin z : Lp ℝ 2 μ), compProgL2_coeFn ℱ P hlin (z + ε • w),
        compProgL2_coeFn ℱ P hlin z, Lp.coeFn_add (z : Lp ℝ 2 μ) (ε • (w : Lp ℝ 2 μ)),
        Lp.coeFn_smul ε (w : Lp ℝ 2 μ)] with p h1 h2 h3 h4 h5
      have hcz : (((compProgL2 ℱ P hlin (z + ε • w) - compProgL2 ℱ P hlin z : ProgL2 ℱ P) :
          Lp ℝ 2 μ) : _ → ℝ) p = h ((z : _ → ℝ) p + ε * (w : _ → ℝ) p) - h ((z : _ → ℝ) p) :=
  (h1.trans (congrArg₂ (· - ·) h2 h3)).trans (congrArg (h · - _) (h4.trans (congrArg (_ + ·) h5)))
      dsimp only [Φ]; rw [hcz]; ring
    have hΦ₀_eq : ∫ p, Φ₀ p ∂μ = ⟪volterraAdjoint ℱ P hG m, f⟫_ℝ := by
      rw [real_inner_comm, ← inner_volterraOp_eq_volterraAdjoint, inner_progL2_ambMeasure]
      exact integral_congr_ae ((mulBoundedProgL2_coeFn ℱ P (measurable_deriv h)
    (abs_deriv_le_derivSupNorm hh) z u).mono fun _ h ↦ by dsimp [Φ₀, w, m] at h ⊢; rw [h]; ring)
    have hI₁ : Tendsto I₁ (𝓝[≠] 0) (𝓝 ⟪volterraAdjoint ℱ P hG m, f⟫_ℝ) := by
      rw [hI₁_eq, ← hΦ₀_eq]; have hz_m := Lp.aestronglyMeasurable (z : Lp ℝ 2 μ)
      have hw_m := Lp.aestronglyMeasurable (w : Lp ℝ 2 μ)
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p ↦ derivSupNorm h * |(w : _ → ℝ) p| * |(u : _ → ℝ) p|) ?_ ?_ ?_ ?_
      · exact .of_forall fun ε ↦ (((hh_diff.continuous.comp_aestronglyMeasurable
          (hz_m.add (hw_m.const_smul ε))).sub (hh_diff.continuous.comp_aestronglyMeasurable
          hz_m)).const_smul ε⁻¹).mul (Lp.aestronglyMeasurable (u : Lp ℝ 2 μ))
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have habs : |ε| ≠ 0 := abs_ne_zero.mpr hε; refine .of_forall fun p ↦ ?_
        dsimp only [Φ]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv]
        have hlip := abs_sub_le_derivSupNorm hh ((z : _ → ℝ) p + ε * (w : _ → ℝ) p) ((z : _ → ℝ) p)
        rw [add_sub_cancel_left, abs_mul] at hlip
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hlip
          (inv_nonneg.mpr (abs_nonneg ε))).trans_eq (by field_simp [habs])) (abs_nonneg _)
      · exact (((Lp.memLp (w : Lp ℝ 2 μ)).norm.integrable_mul
          (Lp.memLp (u : Lp ℝ 2 μ)).norm).const_mul (derivSupNorm h)).congr (.of_forall
          fun _ ↦ by dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc])
      · refine .of_forall fun p ↦ ?_
        have hd_aff : HasDerivAt (fun ε ↦ (z : _ → ℝ) p + ε * (w : _ → ℝ) p) ((w : _ → ℝ) p) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((w : _ → ℝ) p)).const_add ((z : _ → ℝ) p)
        have hd_comp := ((hh_diff _).hasDerivAt.comp 0 hd_aff).congr_deriv
          (by rw [show (z : _ → ℝ) p + 0 * (w : _ → ℝ) p = (z : _ → ℝ) p by ring])
        simpa only [Φ, Φ₀, Function.comp_apply, zero_add, zero_mul, add_zero, smul_eq_mul] using
          (hasDerivAt_iff_tendsto_slope_zero.mp hd_comp).mul_const ((u : _ → ℝ) p)
    have hsum := (hI₁.add hI₂).add (tendsto_const_nhds (x := ⟪compProgL2 ℱ P hlin z, f⟫_ℝ))
    rw [show ⟪volterraAdjoint ℱ P hG m, f⟫_ℝ + 0 + ⟪compProgL2 ℱ P hlin z, f⟫_ℝ =
      ⟪nonlinearOp ℱ P hG hh g u, f⟫_ℝ by rw [nonlinearOp_def, inner_add_left]; ring] at hsum
    exact hsum.congr' hslope.symm
  have h4 : HasDerivAt (fun ε : ℝ ↦ (φ / 2) * ‖inventoryProcess ℱ P X₀ (u + ε • f)‖ ^ 2)
      ⟪φ • volterraAdjoint ℱ P (isAdmissibleKernel_unitKernel T)
        (inventoryProcess ℱ P X₀ u), f⟫_ℝ 0 :=
    ((hasDerivAt_affine_norm_sq φ (constProgL2 ℱ P X₀) (intOp ℱ P) u f).congr_deriv (by
      rw [← inventoryProcess_def, intOp_def, real_inner_comm (volterraOp ℱ P _ f),
        inner_volterraOp_eq_volterraAdjoint, real_inner_comm _ f, ← real_inner_smul_left])
      ).congr_of_eventuallyEq (.of_forall fun _ ↦ by dsimp only; rw [← inventoryProcess_def])
  have h5 : HasDerivAt (fun ε : ℝ ↦ (ϱ / 2) * ‖terminalInventory ℱ P hT X₀ (u + ε • f)‖ ^ 2)
      ⟪ϱ • progCondExpL2 ℱ P (liftOmegaL2 T P (terminalInventory ℱ P hT X₀ u)), f⟫_ℝ 0 :=
    ((hasDerivAt_affine_norm_sq ϱ (Lp.const 2 P X₀) (inventoryChangeAt ℱ P tMax) u f).congr_deriv
      (by rw [← inventoryAt_def, ← terminalInventory_def ℱ P hT X₀ u,
        real_inner_comm (inventoryChangeAt ℱ P tMax f),
        ← inner_terminalChange_eq ℱ P hT f (terminalInventory ℱ P hT X₀ u),
        real_inner_comm _ f, ← real_inner_smul_left])).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by dsimp only; rw [terminalInventory_def, inventoryAt_def])
  refine (((((((innerSL ℝ α).hasGateauxDerivAt f).sub (hasDerivAt_norm_sq_smul γ u f)).sub h3).sub
    h4).sub h5).add (hasDerivAt_const 0 _)).congr_of_eventuallyEq (.of_forall fun ε ↦
    gainFunctional_def ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T (u + ε • f)) |>.congr_deriv ?_
  have hpen := congrArg (fun w ↦ ⟪w, f⟫_ℝ) (softPenalty_adjoint_eq_penaltyKernel ℱ P hT X₀ φ ϱ u)
  rw [inner_add_left, inner_add_left, inner_add_left] at hpen
  rw [effectiveSignal_def]; simp only [inner_sub_left, innerSL_apply_apply]; linarith
/-- `gainFunctional` is Gâteaux differentiable under `HasBoundedDeriv h` (`\label{thm:FOC}`). -/
theorem gateauxDifferentiableAt_gainFunctional (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) :
    GateauxDifferentiableAt ℝ (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T) u :=
  (hasGateauxDerivAt_gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T u).gateauxDifferentiableAt
/-- Explicit Gâteaux gradient formula for `gainFunctional` (`\label{Gat_diff_J}`). -/
theorem gateauxGrad_gainFunctional (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) :
    gateauxGrad (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T) u =
      effectiveSignal ℱ P X₀ φ ϱ α - γ • u - nonlinearOp ℱ P hG hh g u -
        volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u -
        volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u := by
  rw [gateauxGrad_def, (hasGateauxDerivAt_gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T
    u).gateauxDeriv, LinearIsometryEquiv.symm_apply_apply]
/-- Vanishing `gateauxGrad` of `gainFunctional` iff `IsFredholmSolution` (`\label{Gat_diff_J}`). -/
theorem gateauxGrad_gainFunctional_eq_zero_iff_isFredholmSolution (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) :
    gateauxGrad (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T) u = 0 ↔
      IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u := by
  rw [gateauxGrad_gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T u, isFredholmSolution_iff]
  refine ⟨fun h0 ↦ ?_, fun hsol ↦ by rw [← hsol]; abel⟩
  have h := congrArg (effectiveSignal ℱ P X₀ φ ϱ α - ·) h0; rw [sub_zero] at h; rw [← h]; abel
end GateauxGainFunctional
section MonotoneOptimality
/-- First projection extracting `HasBoundedDeriv h` from `IsAdmissibleImpact h`. -/
theorem IsAdmissibleImpact.hasBoundedDeriv {h : ℝ → ℝ} (hh : IsAdmissibleImpact h) :
    HasBoundedDeriv h := ((isAdmissibleImpact_iff h).mp hh).1
/-- Second projection extracting `HasStrictSublinearGrowth h` from `IsAdmissibleImpact h`. -/
theorem IsAdmissibleImpact.hasStrictSublinearGrowth {h : ℝ → ℝ} (hh : IsAdmissibleImpact h) :
  HasStrictSublinearGrowth h := ((isAdmissibleImpact_iff h).mp hh).2
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
variable (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [IsFiniteMeasure P]
/-- Quadratic-form identity for `𝐇_{φ,ϱ} + 𝐇_{φ,ϱ}^*` (`\label{thm:conc_conditions}`). -/
theorem inner_penaltyKernel_symm_eq (hT : 0 ≤ T) (φ ϱ : ℝ) (w : ProgL2 ℱ P) :
    ⟪w, (volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) +
        volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ)) w⟫_ℝ =
      φ * ‖intOp ℱ P w‖ ^ 2 + ϱ * ‖inventoryChangeAt ℱ P ⟨T, ⟨hT, le_rfl⟩⟩ w‖ ^ 2 := by
  have hpen := softPenalty_adjoint_eq_penaltyKernel ℱ P hT 0 φ ϱ w
  have hdr0 : penaltyDrift ℱ P 0 φ ϱ = 0 := progL2_ext_ae.mpr <|
    (penaltyDrift_coeFn ℱ P 0 φ ϱ).trans ((Lp.coeFn_zero ℝ 2 (ambMeasure T P)).symm.mono
      fun _ hp ↦ (zero_mul _).trans hp)
  have hc0 : constProgL2 ℱ P (0 : ℝ) = 0 := progL2_ext_ae.mpr <|
    (constProgL2_coeFn ℱ P 0).trans (Lp.coeFn_zero ℝ 2 (ambMeasure T P)).symm
  have hlp0 : Lp.const 2 P (0 : ℝ) = 0 := Lp.ext_iff.mpr <|
    (Lp.coeFn_const 2 P (0 : ℝ)).trans (Lp.coeFn_zero ℝ 2 P).symm
  rw [hdr0, zero_add, inventoryProcess_def, hc0, zero_add, terminalInventory_def, inventoryAt_def,
    hlp0, zero_add] at hpen; rw [add_apply, ← hpen, inner_add_right, progL2_inner_smul_right,
    progL2_inner_smul_right, ← inner_volterraOp_eq_volterraAdjoint, ← intOp_def,
    real_inner_self_eq_norm_sq, inner_terminalChange_eq ℱ P hT, real_inner_self_eq_norm_sq]
/-- Positive semi-definiteness of `penaltyKernel T φ ϱ` (`\label{thm:conc_conditions}`). -/
theorem isPosSemidefKernel_penaltyKernel (hT : 0 ≤ T) {φ ϱ : ℝ} (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) :
    IsPosSemidefKernel ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) :=
  (isPosSemidefKernel_iff_add_adjoint ℱ P _).mpr fun w ↦ by
    rw [inner_penaltyKernel_symm_eq ℱ P hT]; positivity
/-- Monotonicity of `𝐀` and `0 ≤ φ, ϱ` give `γ`-strong concavity (`\label{thm:conc_conditions}`). -/
theorem strongConcaveOn_gainFunctional_of_isMonotoneOp (hT : 0 ≤ T) (X₀ γ : ℝ) {φ ϱ : ℝ}
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ}
    (hh : HasBoundedDeriv h) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P)
    (hmono : IsMonotoneOp ℱ P hG hh g) :
    StrongConcaveOn Set.univ γ (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T) := by
  have : CompleteSpace (ProgL2 ℱ P) := completeSpace_progL2 ℱ P
  rw [strongConcaveOn_iff_convex]; let hH := isAdmissibleKernel_penaltyKernel T φ ϱ
  let J_tilde : ProgL2 ℱ P → ℝ := fun u ↦
    -(gainFunctional ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u + (γ / 2) * ‖u‖ ^ 2)
  let f' : ProgL2 ℱ P → ProgL2 ℱ P →L[ℝ] ℝ := fun u ↦ InnerProductSpace.toDual ℝ (ProgL2 ℱ P)
    (-effectiveSignal ℱ P X₀ φ ϱ α + nonlinearOp ℱ P hG hh g u +
      volterraOp ℱ P hH u + volterraAdjoint ℱ P hH u)
  have hf'_der : ∀ z ∈ (univ : Set (ProgL2 ℱ P)), HasGateauxDerivWithinAt J_tilde (f' z) univ z :=
    fun z _ ↦ hasGateauxDerivWithinAt_univ.mpr fun v ↦
      ((((hasGateauxDerivAt_gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T z v).add
        (hasDerivAt_norm_sq_smul γ z v)).neg).congr_deriv (by
          dsimp only [f']; rw [InnerProductSpace.toDual_apply_apply,
            InnerProductSpace.toDual_apply_apply, ← inner_add_left, ← inner_neg_left]
          congr 1; abel)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  simpa only [J_tilde, Pi.neg_def, neg_neg] using
    ((convex_univ.convexOn_iff_forall_hasGateauxDerivWithinAt_monotone hf'_der).mpr fun x _ y _ ↦ by
      dsimp only [f', sub_apply]; rw [← map_sub (InnerProductSpace.toDual ℝ (ProgL2 ℱ P)),
        InnerProductSpace.toDual_apply_apply, real_inner_comm, show
          (-effectiveSignal ℱ P X₀ φ ϱ α + nonlinearOp ℱ P hG hh g y +
              volterraOp ℱ P hH y + volterraAdjoint ℱ P hH y) -
            (-effectiveSignal ℱ P X₀ φ ϱ α + nonlinearOp ℱ P hG hh g x +
              volterraOp ℱ P hH x + volterraAdjoint ℱ P hH x) =
          (nonlinearOp ℱ P hG hh g y - nonlinearOp ℱ P hG hh g x) +
            (volterraOp ℱ P hH + volterraAdjoint ℱ P hH) (y - x) by
          rw [add_apply, map_sub, map_sub]; abel, inner_add_right]
      exact add_nonneg ((isMonotoneOp_iff ℱ P hG hh g).mp hmono y x)
        ((isPosSemidefKernel_iff_add_adjoint ℱ P hH).mp
          (isPosSemidefKernel_penaltyKernel ℱ P hT hφ hϱ) (y - x))).neg
/-- Unique optimal control and Fredholm solution under monotonicity (`\label{T:mainnonlinear}`). -/
theorem existsUnique_optimalStrategy_of_isMonotoneOp (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ}
    (hh : HasBoundedDeriv h) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P)
    (hmono : IsMonotoneOp ℱ P hG hh g) :
    (∃! u_hat : ProgL2 ℱ P, IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u_hat) ∧
      (∃! u_hat : ProgL2 ℱ P, IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat) ∧
      ∀ u : ProgL2 ℱ P, IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u ↔
        IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u := by
  have : CompleteSpace (ProgL2 ℱ P) := completeSpace_progL2 ℱ P
  obtain ⟨⟨u_hat, hmax, huniq⟩, hchar⟩ := existsUnique_isMaxOn_univ_of_strongConcaveOn hγ
    (strongConcaveOn_gainFunctional_of_isMonotoneOp ℱ P hT X₀ γ hφ hϱ hG hh α g S_T hmono)
    (gateauxDifferentiableAt_gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T)
  have heq : ∀ u : ProgL2 ℱ P, IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u ↔
      IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u := fun u ↦
    (isOptimalStrategy_iff ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u).trans ((hchar u).trans
      (gateauxGrad_gainFunctional_eq_zero_iff_isFredholmSolution ℱ P hT X₀ γ φ ϱ hG hh α g S_T u))
  have hopt := (isOptimalStrategy_iff ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u_hat).mpr hmax
  exact ⟨⟨u_hat, hopt, fun v h ↦ huniq v ((isOptimalStrategy_iff _ _ _ _ _ _ _ _ _ _ _ _ v).mp h)⟩,
    ⟨u_hat, (heq u_hat).mp hopt, fun v hv ↦
      huniq v ((isOptimalStrategy_iff _ _ _ _ _ _ _ _ _ _ _ _ v).mp ((heq v).mpr hv))⟩, heq⟩
/-- Unique admissible optimal control and Fredholm solution (`\label{T:mainnonlinear}`). -/
theorem existsUnique_optimalStrategy_mainNonlinear (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ}
    (hh : IsAdmissibleImpact h) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P)
    (hmono : IsMonotoneOp ℱ P hG hh.hasBoundedDeriv g) :
    (∃! u_hat : ProgL2 ℱ P, IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u_hat) ∧
      (∃! u_hat : ProgL2 ℱ P, IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh.hasBoundedDeriv α g u_hat) ∧
      ∀ u : ProgL2 ℱ P, IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u ↔
        IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh.hasBoundedDeriv α g u :=
  existsUnique_optimalStrategy_of_isMonotoneOp ℱ P hT X₀ hγ hφ hϱ hG hh.hasBoundedDeriv α g S_T
    hmono
end MonotoneOptimality
section Coercivity
private theorem coercive_of_quadratic_upper_bound {E : Type*} [SeminormedAddCommGroup E]
    (𝒯 : E → ℝ) {η A B C₀ ζ : ℝ} (hη : 0 < η) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hub : ∀ u : E, 𝒯 u ≤ -η * ‖u‖ ^ 2 + A * ‖u‖ ^ (1 + ζ) + B * ‖u‖ + C₀) :
    Tendsto 𝒯 (cobounded E) atBot ∧ TauCeti.IsNormCoercive (fun u ↦ ((-𝒯 u : ℝ) : EReal)) := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (sub_pos.mpr hζ1)).const_mul_atTop
    (show 0 < η / 4 by positivity)).eventually_ge_atTop A)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    ((tendsto_id.const_mul_atTop (show 0 < η / 4 by positivity)).eventually_ge_atTop B)
  let R : ℝ := max 1 (max R₁ R₂)
  have hcoerc : TauCeti.IsNormCoercive (fun u ↦ ((-𝒯 u : ℝ) : EReal)) := by
    refine TauCeti.isNormCoercive_of_rpow_norm_le (φ := fun u ↦ ((-𝒯 u : ℝ) : EReal)) (α := η / 2)
      (β := C₀ + A * R ^ (1 + ζ) + B * R + (η / 2) * R ^ 2) (p := 2) (half_pos hη) one_le_two
      fun u ↦ ?_
    rw [EReal.coe_le_coe_iff, Real.rpow_two]; have hu := hub u; rcases le_or_gt ‖u‖ R with hs | hl
    · nlinarith [sq_nonneg ‖u‖, pow_le_pow_left₀ (norm_nonneg u) hs 2,
        mul_le_mul_of_nonneg_left hs hB, mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (z := 1 + ζ) (norm_nonneg u) hs (by linarith)) hA]
    · have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hl.le)
      have hA_le := hR₁ ‖u‖ (((le_max_left R₁ R₂).trans (le_max_right 1 _)).trans hl.le)
      have hB_le : B ≤ (η / 4) * ‖u‖ :=
        hR₂ ‖u‖ (((le_max_right R₁ R₂).trans (le_max_right 1 _)).trans hl.le)
      have hpow : ‖u‖ ^ (1 - ζ) * ‖u‖ ^ (1 + ζ) = ‖u‖ ^ 2 := by
        rw [← Real.rpow_add hu_pos, show 1 - ζ + (1 + ζ) = (2 : ℝ) by ring, Real.rpow_two]
      have htail : 0 ≤ A * R ^ (1 + ζ) + B * R + (η / 2) * R ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hu_pos.le (1 + ζ)),
        mul_le_mul_of_nonneg_right hB_le hu_pos.le]
  exact ⟨isNormCoercive_neg_iff_tendsto_cobounded_atBot.mp hcoerc, hcoerc⟩
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
variable (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
/-- Cauchy–Schwarz upper bound on `gainFunctional` (`\label{eq:estimate_on_J_for_coercivity}`). -/
theorem gainFunctional_le_of_nonneg_penalties [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ : ℝ)
    {φ ϱ : ℝ} (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) :
    gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T u ≤
      ‖α‖ * ‖u‖ + X₀ * (∫ ω, (S_T : Ω → ℝ) ω ∂P) - (γ / 2) * ‖u‖ ^ 2 +
        ‖compProgL2 ℱ P hh (distortionProcess ℱ P hG g u)‖ * ‖u‖ := by
  rw [gainFunctional_def]; have h34 : 0 ≤ (φ / 2) * ‖inventoryProcess ℱ P X₀ u‖ ^ 2 +
      (ϱ / 2) * ‖terminalInventory ℱ P hT X₀ u‖ ^ 2 := by positivity
  linarith [(le_abs_self _).trans (abs_real_inner_le_norm α u), (neg_le_abs _).trans
    (abs_real_inner_le_norm (compProgL2 ℱ P hh (distortionProcess ℱ P hG g u)) u)]
/-- Sublinear growth `L²` bound on `h(Z^u)` in `ProgL2 ℱ P` (`\label{eq:estimate_on_h}`). -/
theorem norm_compProgL2_distortion_le_of_strictSublinear [IsProbabilityMeasure P] (hT : 0 ≤ T)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh : HasLinearGrowth h) {ζ : ℝ}
    (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ} (hC : 0 < C) (hbound : ∀ x : ℝ, |h x| ≤ C * (1 + |x| ^ ζ))
    (g u : ProgL2 ℱ P) : ‖compProgL2 ℱ P hh (distortionProcess ℱ P hG g u)‖ ≤ Real.sqrt 2 * C *
      (Real.sqrt T + T ^ ((1 - ζ) / 2) * (‖g‖ + Real.sqrt (T * kernelConst T G) * ‖u‖) ^ ζ) := by
  let z := distortionProcess ℱ P hG g u; let μ := ambMeasure T P
  have hμ : μ univ = ENNReal.ofReal T := by dsimp [μ]; rw [ambMeasure_def, ← univ_prod_univ,
    Measure.prod_prod, timeMeasure_univ_ennreal, measure_univ, mul_one]
  let f₁ : Icc (0 : ℝ) T × Ω → ℝ := fun _ ↦ 1
  let f₂ : Icc (0 : ℝ) T × Ω → ℝ := fun p ↦ ‖(z : _ → ℝ) p‖ ^ ζ
  have he1 : eLpNorm (compProgL2 ℱ P hh z : _ → ℝ) 2 μ ≤ ‖C‖ₑ * (eLpNorm f₁ 2 μ + eLpNorm f₂ 2 μ) :=
    (eLpNorm_mono_ae_real (Lp.aestronglyMeasurable (compProgL2 ℱ P hh z : Lp ℝ 2 μ))
      ((compProgL2_coeFn ℱ P hh z).mono fun p hp ↦ by
        change ‖(compProgL2 ℱ P hh z : _ → ℝ) p‖ ≤ (C • (f₁ + f₂)) p
        dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, f₁, f₂]
        rw [Real.norm_eq_abs, hp, Real.norm_eq_abs]; exact hbound _)).trans
      ((eLpNorm_const_smul_le (c := C) (f := f₁ + f₂)).trans
        (mul_le_mul_right (eLpNorm_add_le one_le_two) ‖C‖ₑ))
  have hf1 : eLpNorm f₁ 2 μ = ENNReal.ofReal (Real.sqrt T) := by
    rw [eLpNorm_const' (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top, eNorm_one, one_mul, hμ,
      ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg hT (by norm_num), ← Real.sqrt_eq_rpow]
  let pζ : ℝ≥0∞ := 2 * ENNReal.ofReal ζ
  have hpζ_pos : 0 < pζ := ENNReal.mul_pos two_ne_zero (ENNReal.ofReal_pos.mpr hζ.1).ne'
  have hpζ_le : pζ ≤ 2 := by simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr hζ.2.le) 2
  have hexp : (1 / pζ.toReal - 1 / (2 : ℝ≥0∞).toReal) * ζ = (1 - ζ) / 2 := by
    rw [show pζ.toReal = 2 * ζ by dsimp [pζ]; rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hζ.1.le], ENNReal.toReal_ofNat]; field_simp [hζ.1.ne']
  have hf2 : eLpNorm f₂ 2 μ ≤ ENNReal.ofReal (T ^ ((1 - ζ) / 2) * ‖z‖ ^ ζ) := by
    rw [eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable (z : Lp ℝ 2 μ)) hζ.1]
    refine (ENNReal.rpow_le_rpow
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hpζ_le hpζ_pos) hζ.1.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hζ.1.le, ← ENNReal.rpow_mul, hexp, hμ,
      show eLpNorm (z : _ → ℝ) 2 μ = ENNReal.ofReal ‖z‖ by
        rw [show ‖z‖ = ‖(z : Lp ℝ 2 μ)‖ from rfl, Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (z : Lp ℝ 2 μ)).ne],
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hζ.1.le,
      ENNReal.ofReal_rpow_of_nonneg hT (div_nonneg (sub_nonneg.mpr hζ.2.le) zero_le_two),
      mul_comm, ENNReal.ofReal_mul (by positivity)]
  have hdist_le : ‖z‖ ≤ ‖g‖ + Real.sqrt (T * kernelConst T G) * ‖u‖ := by
    dsimp [z]; rw [distortionProcess_def]; exact (norm_add_le _ _).trans
      (add_le_add le_rfl (norm_volterraOp_le ℱ P hT hG u))
  have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
  calc ‖compProgL2 ℱ P hh z‖ ≤ C * (Real.sqrt T + T ^ ((1 - ζ) / 2) * ‖z‖ ^ ζ) := by
        rw [show ‖compProgL2 ℱ P hh z‖ = ‖(compProgL2 ℱ P hh z : Lp ℝ 2 μ)‖ from rfl, Lp.norm_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he1.trans ((mul_le_mul_right
          (add_le_add hf1.le hf2) ‖C‖ₑ).trans_eq (by rw [Real.eNorm_eq_ofReal hC.le,
            ← ENNReal.ofReal_add (Real.sqrt_nonneg T) (by positivity),
            ← ENNReal.ofReal_mul hC.le])))).trans_eq (ENNReal.toReal_ofReal (by positivity))
    _ ≤ C * (Real.sqrt T + T ^ ((1 - ζ) / 2) *
          (‖g‖ + Real.sqrt (T * kernelConst T G) * ‖u‖) ^ ζ) := by have := hζ.1.le; gcongr
    _ ≤ Real.sqrt 2 * C * (Real.sqrt T + T ^ ((1 - ζ) / 2) *
          (‖g‖ + Real.sqrt (T * kernelConst T G) * ‖u‖) ^ ζ) :=
        (le_mul_of_one_le_left (by positivity) h12).trans_eq (by ring)
/-- Lipschitz `L²` bound on `h(Z^u)` in `ProgL2 ℱ P` (`\label{eq:interm_coercivity_regularize}`). -/
theorem norm_compProgL2_distortion_le_of_hasBoundedDeriv [IsFiniteMeasure P] (hT : 0 ≤ T)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (g u : ProgL2 ℱ P) : ‖compProgL2 ℱ P hh.hasLinearGrowth (distortionProcess ℱ P hG g u)‖ ≤
      ‖compProgL2 ℱ P hh.hasLinearGrowth g‖ +
        derivSupNorm h * Real.sqrt (T * kernelConst T G) * ‖u‖ := by
  let z := distortionProcess ℱ P hG g u; let hlin := hh.hasLinearGrowth
  have htri : ‖compProgL2 ℱ P hlin z‖ ≤
      ‖compProgL2 ℱ P hlin g‖ + ‖compProgL2 ℱ P hlin z - compProgL2 ℱ P hlin g‖ := by
    simpa only [add_sub_cancel] using
      norm_add_le (compProgL2 ℱ P hlin g) (compProgL2 ℱ P hlin z - compProgL2 ℱ P hlin g)
  have hlip := norm_compProgL2_sub_le ℱ P hh.lipschitzWith hlin z g
  rw [Real.coe_toNNReal _ (derivSupNorm_nonneg hh), show z - g = volterraOp ℱ P hG u by
    dsimp [z]; rw [distortionProcess_def, add_sub_cancel_left]] at hlip
  linarith [mul_le_mul_of_nonneg_left (norm_volterraOp_le ℱ P hT hG u) (derivSupNorm_nonneg hh)]
/-- Norm coercivity of `-gainFunctional` under strict sublinearity (`\label{lemma:coercive}`). -/
theorem isNormCoercive_neg_gainFunctional_of_strictSublinear [IsProbabilityMeasure P] (hT : 0 ≤ T)
    (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh_lin : HasLinearGrowth h)
    (hh_sub : HasStrictSublinearGrowth h) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) :
    TauCeti.IsNormCoercive
      (fun u ↦ ((-gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α g S_T u : ℝ) : EReal)) := by
  obtain ⟨ζ, hζ, C, hC, hbound⟩ := (hasStrictSublinearGrowth_iff h).mp hh_sub
  let K : ℝ := Real.sqrt (T * kernelConst T G); have hK : 0 ≤ K := Real.sqrt_nonneg _
  refine (coercive_of_quadratic_upper_bound (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α g S_T)
    (η := γ / 2) (A := Real.sqrt 2 * C * T ^ ((1 - ζ) / 2) * K ^ ζ)
    (B := ‖α‖ + Real.sqrt 2 * C * (Real.sqrt T + T ^ ((1 - ζ) / 2) * ‖g‖ ^ ζ))
    (C₀ := X₀ * ∫ ω, (S_T : Ω → ℝ) ω ∂P) (ζ := ζ)
    (half_pos hγ) hζ.1.le hζ.2 (by positivity) (by positivity) fun u ↦ ?_).2
  have h1 := gainFunctional_le_of_nonneg_penalties ℱ P hT X₀ γ hφ hϱ hG hh_lin α g S_T u
  have h2 := mul_le_mul_of_nonneg_right
    (norm_compProgL2_distortion_le_of_strictSublinear ℱ P hT hG hh_lin hζ hC hbound g u)
    (norm_nonneg u)
  have hsub : (‖g‖ + K * ‖u‖) ^ ζ ≤ ‖g‖ ^ ζ + K ^ ζ * ‖u‖ ^ ζ :=
    (Real.rpow_add_le_add_rpow (norm_nonneg g) (mul_nonneg hK (norm_nonneg u)) hζ.1.le
      hζ.2.le).trans_eq (by rw [Real.mul_rpow hK (norm_nonneg u)])
  have h3 : (‖g‖ + K * ‖u‖) ^ ζ * ‖u‖ ≤ ‖g‖ ^ ζ * ‖u‖ + K ^ ζ * ‖u‖ ^ (1 + ζ) := by
    refine (mul_le_mul_of_nonneg_right hsub (norm_nonneg u)).trans_eq ?_
    rw [add_mul, mul_assoc, ← Real.rpow_add_one' (norm_nonneg u) (by linarith [hζ.1]), add_comm ζ 1]
  linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Real.sqrt 2 * C * T ^ ((1 - ζ) / 2))]
/-- Divergence of `gainFunctional` along `cobounded` (`\label{lemma:coercive}`). -/
theorem tendsto_gainFunctional_cobounded_atBot_of_strictSublinear [IsProbabilityMeasure P]
    (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh_lin : HasLinearGrowth h)
    (hh_sub : HasStrictSublinearGrowth h) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) :
    Tendsto (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α g S_T) (cobounded (ProgL2 ℱ P)) atBot :=
  isNormCoercive_neg_iff_tendsto_cobounded_atBot.mp
  (isNormCoercive_neg_gainFunctional_of_strictSublinear ℱ P hT X₀ hγ hφ hϱ hG hh_lin hh_sub α g S_T)
/-- Coercivity of `-gainFunctional` under three impact regimes (`\label{lemma:coercive}`). -/
theorem coercive_neg_gainFunctional [IsProbabilityMeasure P] (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ}
    (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P)
    (hcond : (h = id ∧ IsPosSemidefKernel ℱ P hG) ∨ HasStrictSublinearGrowth h ∨
      derivSupNorm h * Real.sqrt (T * kernelConst T G) < γ / 2) :
    Tendsto (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T)
      (cobounded (ProgL2 ℱ P)) atBot ∧ TauCeti.IsNormCoercive (fun u ↦
        ((-gainFunctional ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u : ℝ) : EReal)) := by
  let J := gainFunctional ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T
  rcases hcond with ⟨rfl, hpsd⟩ | hh_sub | hsmall
  · exact coercive_of_quadratic_upper_bound J (η := γ / 2) (A := 0) (B := ‖α - g‖)
      (C₀ := X₀ * ∫ ω, (S_T : Ω → ℝ) ω ∂P) (ζ := 0) (half_pos hγ) le_rfl zero_lt_one le_rfl
      (norm_nonneg _) fun u ↦ by
        simp only [zero_mul, add_zero, J]
        have hcomp_id : compProgL2 ℱ P hh.hasLinearGrowth (distortionProcess ℱ P hG g u) =
            g + volterraOp ℱ P hG u := by
          rw [← distortionProcess_def, progL2_ext_ae]; exact compProgL2_coeFn ℱ P _ _
        rw [gainFunctional_def, hcomp_id, inner_add_left]
        have h34 : 0 ≤ (φ / 2) * ‖inventoryProcess ℱ P X₀ u‖ ^ 2 +
            (ϱ / 2) * ‖terminalInventory ℱ P hT X₀ u‖ ^ 2 := by positivity
        linarith [show ⟪α, u⟫_ℝ - ⟪g, u⟫_ℝ ≤ ‖α - g‖ * ‖u‖ by
            rw [← inner_sub_left]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ u),
          show 0 ≤ ⟪volterraOp ℱ P hG u, u⟫_ℝ by
            rw [real_inner_comm]; exact (isPosSemidefKernel_iff ℱ P hG).mp hpsd u]
  · exact ⟨tendsto_gainFunctional_cobounded_atBot_of_strictSublinear ℱ P hT X₀ hγ hφ hϱ hG
      hh.hasLinearGrowth hh_sub α g S_T, isNormCoercive_neg_gainFunctional_of_strictSublinear ℱ P hT
      X₀ hγ hφ hϱ hG hh.hasLinearGrowth hh_sub α g S_T⟩
  · exact coercive_of_quadratic_upper_bound J
      (η := γ / 2 - derivSupNorm h * Real.sqrt (T * kernelConst T G)) (A := 0)
      (B := ‖α‖ + ‖compProgL2 ℱ P hh.hasLinearGrowth g‖) (C₀ := X₀ * ∫ ω, (S_T : Ω → ℝ) ω ∂P)
      (ζ := 0) (sub_pos.mpr hsmall) le_rfl zero_lt_one le_rfl (by positivity) fun u ↦ by
        simp only [zero_mul, add_zero, J]; nlinarith [gainFunctional_le_of_nonneg_penalties ℱ P hT
          X₀ γ hφ hϱ hG hh.hasLinearGrowth α g S_T u, mul_le_mul_of_nonneg_right
          (norm_compProgL2_distortion_le_of_hasBoundedDeriv ℱ P hT hG hh g u) (norm_nonneg u)]
end Coercivity
end Papers.arxiv_2503_04323
