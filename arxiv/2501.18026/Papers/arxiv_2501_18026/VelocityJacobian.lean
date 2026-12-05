module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.MollifiedFlow

import PaperLib.AlgebraicTopology.Sphere.Degree
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Positivity and Divergence Bounds for the Flow Jacobian Determinant

Formalizes `domainFDerivDet` ($\det D\Phi^v_{s,t}$), its almost-everywhere strict positivity via
sphere degree theory (`ae_domainFDerivDet_pos`), the two-sided divergence-integral bounds of
Lemma 4.2 eq. (24) (citing Ambrosio–Crippa eq. (2.6); `ae_domainFDerivDet_bounds`, repaired with
$+\int_s^t \|[\mathrm{div}\,
v_\tau]^+\|_\infty\,d\tau$ in the upper exponent), and the almost-everywhere inverse-determinant
identity (`domainFDerivDet_comp_ae`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace

private abbrev stdBasis {d : ℕ} (i : Fin d) : EuclideanDomain d :=
  EuclideanSpace.basisFun (Fin d) ℝ i

private def stdToMat (d : ℕ) :
    (EuclideanDomain d →L[ℝ] EuclideanDomain d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  { toLinearMap := (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
    cont := ((LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional }

private theorem stdToMat_apply {d : ℕ} (L : EuclideanDomain d →L[ℝ] EuclideanDomain d)
    (i j : Fin d) : stdToMat d L i j = (L (stdBasis j)).ofLp i := by
  change (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap) i j = _
  rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]; rfl

private theorem stdToMat_det {d : ℕ} (L : EuclideanDomain d →L[ℝ] EuclideanDomain d) :
    (stdToMat d L).det = L.det :=
  LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap

private theorem stdToMat_id (d : ℕ) :
    stdToMat d (ContinuousLinearMap.id ℝ (EuclideanDomain d)) = 1 := by
  ext i j
  change (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis LinearMap.id) i j = _
  rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, LinearMap.id_apply,
    PiLp.basisFun_repr]
  simp [Matrix.one_apply]

private theorem fderiv_comp_add_const {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (u : EuclideanDomain d → F) (x c : EuclideanDomain d) :
    fderiv ℝ (fun y ↦ u (y + c)) x = fderiv ℝ u (x + c) := by
  by_cases hu : DifferentiableAt ℝ u (x + c)
  · exact (hu.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const c)).fderiv
  · have hnu : ¬DifferentiableAt ℝ (fun y ↦ u (y + c)) x := fun hd ↦ by
      have hd' : DifferentiableAt ℝ (fun y ↦ u (y + c)) ((fun z ↦ z - c) (x + c)) := by
        simpa [add_sub_cancel_right] using hd
      exact hu ((hd'.comp (x + c) (differentiableAt_id.sub_const c)).congr_of_eventuallyEq
        (.of_forall fun z ↦ by simp [sub_add_cancel]))
    rw [fderiv_zero_of_not_differentiableAt hu, fderiv_zero_of_not_differentiableAt hnu]

private theorem normalize_ne_neg_of_norm_sub_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : E} (hb : b ≠ 0) (hab : ‖a - b‖ < ‖b‖) :
    NormedSpace.normalize a ≠ -NormedSpace.normalize b := by
  have ha : a ≠ 0 := fun h ↦ by simp [h] at hab
  intro heq
  have ha' : a = -(‖a‖ / ‖b‖) • b := by
    have h1 : ‖a‖⁻¹ • a = -(‖b‖⁻¹ • b) := heq
    calc a = ‖a‖ • (‖a‖⁻¹ • a) := (smul_inv_smul₀ (norm_ne_zero_iff.mpr ha) a).symm
      _ = ‖a‖ • (-(‖b‖⁻¹ • b)) := by rw [h1]
      _ = -(‖a‖ / ‖b‖) • b := by rw [smul_neg, smul_smul, div_eq_mul_inv, neg_smul]
  have hnorm : ‖a - b‖ = (‖a‖ / ‖b‖ + 1) * ‖b‖ := by
    conv_lhs => rw [ha']
    rw [show -(‖a‖ / ‖b‖) • b - b = -((‖a‖ / ‖b‖ + 1) • b) by
        rw [add_smul, one_smul, neg_add, sub_eq_add_neg, neg_smul],
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hge : ‖b‖ ≤ ‖a - b‖ := by
    rw [hnorm]
    exact le_mul_of_one_le_left (norm_nonneg b)
      (by linarith [div_nonneg (norm_nonneg a) (norm_nonneg b)])
  linarith

private theorem sphereDegree_normalizeCLM {m : ℕ} [Nontrivial (EuclideanDomain (m + 1))]
    (A : EuclideanDomain (m + 1) →L[ℝ] EuclideanDomain (m + 1)) (hA : A.det ≠ 0) :
    (TauCeti.normalizeToSphere (fun u : sphere (0 : EuclideanDomain (m + 1)) 1 ↦ A u)
      (A.continuous.comp continuous_subtype_val) fun u hu ↦
        hA (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
          ((Submodule.ne_bot_iff _).mpr
            ⟨(u : EuclideanDomain (m + 1)), hu, ne_zero_of_mem_unit_sphere u⟩))).sphereDegree =
      SignType.sign A.det := by
  have hker : A.toLinearMap.ker = ⊥ := by
    by_contra h; exact hA (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hA0 : ∀ u : EuclideanDomain (m + 1), u ≠ 0 → A u ≠ 0 := fun u hu hAu ↦
    hu (LinearMap.ker_eq_bot.mp hker (by simpa using hAu))
  let e := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let f : Fin (m + 1) → EuclideanDomain (m + 1) := fun i ↦ A (e i)
  have hf_li : LinearIndependent ℝ f := e.toBasis.linearIndependent.map' A.toLinearMap hker
  have hfin : Module.finrank ℝ (EuclideanDomain (m + 1)) = Fintype.card (Fin (m + 1)) := by simp
  let Q := InnerProductSpace.gramSchmidtOrthonormalBasis hfin f
  let U : EuclideanDomain (m + 1) ≃ₗᵢ[ℝ] EuclideanDomain (m + 1) := e.equiv Q (Equiv.refl _)
  let R : EuclideanDomain (m + 1) →L[ℝ] EuclideanDomain (m + 1) :=
    U.symm.toLinearIsometry.toContinuousLinearMap.comp A
  have hR_mat_tri : (stdToMat (m + 1) R).IsUpperTriangular := by
    intro i j hij
    rw [stdToMat_apply]
    change (U.symm (f j)).ofLp i = 0
    rw [← EuclideanSpace.inner_basisFun_real (Fin (m + 1)) (U.symm (f j)) i]
    have hU : (e.equiv Q (Equiv.refl (Fin (m + 1)))) (e i) = Q i :=
      e.equiv_apply_basis Q (Equiv.refl (Fin (m + 1))) i
    rw [show inner ℝ (U.symm (f j)) (e i) = inner ℝ (Q i) (f j) from by
      simpa [U, hU, real_inner_comm] using U.symm.inner_map_eq_flip (f j) (e i)]
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hfin f hij
  have hR_mat_diag : ∀ i, 0 < (stdToMat (m + 1) R) i i := fun i ↦ by
    rw [stdToMat_apply]
    change 0 < (U.symm (f i)).ofLp i
    rw [← EuclideanSpace.inner_basisFun_real (Fin (m + 1)) (U.symm (f i)) i]
    have hU : (e.equiv Q (Equiv.refl (Fin (m + 1)))) (e i) = Q i :=
      e.equiv_apply_basis Q (Equiv.refl (Fin (m + 1))) i
    rw [show inner ℝ (U.symm (f i)) (e i) = inner ℝ (Q i) (f i) from by
      simpa [U, hU, real_inner_comm] using U.symm.inner_map_eq_flip (f i) (e i)]
    have hne : InnerProductSpace.gramSchmidtNormed ℝ f i ≠ 0 := by
      intro h0
      have h1 := InnerProductSpace.gramSchmidtNormed_unit_length i hf_li
      rw [h0, norm_zero] at h1; norm_num at h1
    rw [show Q i = InnerProductSpace.gramSchmidtNormed ℝ f i from
      InnerProductSpace.gramSchmidtOrthonormalBasis_apply hfin hne,
      InnerProductSpace.gramSchmidtNormed, inner_smul_left, RCLike.conj_to_real]
    have hdef := InnerProductSpace.gramSchmidt_def'' ℝ f i
    have horth : inner ℝ (InnerProductSpace.gramSchmidt ℝ f i) (f i) =
        ‖InnerProductSpace.gramSchmidt ℝ f i‖ ^ 2 := by
      conv_lhs => rhs; rw [hdef]
      rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum, Finset.sum_eq_zero, add_zero]
      intro k hk
      rw [inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ f
        (ne_of_gt (Finset.mem_Iio.mp hk)), mul_zero]
    rw [horth]
    have hgn : 0 < ‖InnerProductSpace.gramSchmidt ℝ f i‖ :=
      norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i hf_li)
    change 0 < ‖InnerProductSpace.gramSchmidt ℝ f i‖⁻¹ * ‖InnerProductSpace.gramSchmidt ℝ f i‖ ^ 2
    positivity
  have hR_det_pos : 0 < R.det := by
    rw [← stdToMat_det, Matrix.det_of_isUpperTriangular hR_mat_tri]
    exact Finset.prod_pos fun i _ ↦ hR_mat_diag i
  have hR0 : ∀ u : sphere (0 : EuclideanDomain (m + 1)) 1, R u ≠ 0 := fun u h0 ↦
    hA0 u (ne_zero_of_mem_unit_sphere u) (by simpa [R] using congrArg U h0)
  have hR_ne_neg : ∀ u : sphere (0 : EuclideanDomain (m + 1)) 1,
      TauCeti.normalizeToSphere (fun u : sphere (0 : EuclideanDomain (m + 1)) 1 ↦ R u)
        (R.continuous.comp continuous_subtype_val) hR0 u ≠ -u := by
    intro u heq
    have h1 := congrArg
      (fun x : sphere (0 : EuclideanDomain (m + 1)) 1 ↦ (x : EuclideanDomain (m + 1))) heq
    rw [TauCeti.coe_normalizeToSphere_apply, NormedSpace.normalize] at h1
    have hRu_ne : R u ≠ 0 := hR0 u
    have hRu_neg : (R + ‖R u‖ • ContinuousLinearMap.id ℝ (EuclideanDomain (m + 1))) u = 0 := by
      have h2 := congrArg (‖R u‖ • ·) h1
      rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hRu_ne),
        show (↑(-u) : EuclideanDomain (m + 1)) = -(u : EuclideanDomain (m + 1)) from rfl,
        smul_neg] at h2
      change R u + ‖R u‖ • (u : EuclideanDomain (m + 1)) = 0
      conv_lhs => left; rw [h2]
      rw [neg_add_cancel]
    have hdet0 : (R + ‖R u‖ • ContinuousLinearMap.id ℝ (EuclideanDomain (m + 1))).det = 0 :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        ((Submodule.ne_bot_iff _).mpr
          ⟨(u : EuclideanDomain (m + 1)), hRu_neg, ne_zero_of_mem_unit_sphere u⟩)
    have htri : (stdToMat (m + 1)
        (R + ‖R u‖ • ContinuousLinearMap.id ℝ (EuclideanDomain (m + 1)))).IsUpperTriangular := by
      intro i j hij
      have hij' : i ≠ j := hij.ne'
      rw [map_add, map_smul, stdToMat_id, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij', smul_zero, add_zero]
      exact hR_mat_tri hij
    have hdet_pos : 0 < (R + ‖R u‖ • ContinuousLinearMap.id ℝ (EuclideanDomain (m + 1))).det := by
      rw [← stdToMat_det, Matrix.det_of_isUpperTriangular htri]
      refine Finset.prod_pos fun i _ ↦ ?_
      rw [map_add, map_smul, stdToMat_id, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      exact add_pos_of_pos_of_nonneg (hR_mat_diag i) (norm_nonneg _)
    linarith
  have hR_deg : (TauCeti.normalizeToSphere (fun u : sphere (0 : EuclideanDomain (m + 1)) 1 ↦ R u)
      (R.continuous.comp continuous_subtype_val) hR0).sphereDegree = 1 :=
    ContinuousMap.sphereDegree_eq_one_of_forall_ne_neg hR_ne_neg
  have hcomp : TauCeti.normalizeToSphere (fun u : sphere (0 : EuclideanDomain (m + 1)) 1 ↦ A u)
      (A.continuous.comp continuous_subtype_val) (fun u ↦ hA0 u (ne_zero_of_mem_unit_sphere u)) =
      (⟨U.toLinearIsometry.unitSphereMap, U.toLinearIsometry.continuous_unitSphereMap⟩ :
        C(sphere (0 : EuclideanDomain (m + 1)) 1,
          sphere (0 : EuclideanDomain (m + 1)) 1)).comp
        (TauCeti.normalizeToSphere (fun u : sphere (0 : EuclideanDomain (m + 1)) 1 ↦ R u)
          (R.continuous.comp continuous_subtype_val) hR0) := by
    ext u : 2
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      LinearIsometry.coe_unitSphereMap_apply, TauCeti.coe_normalizeToSphere_apply,
      NormedSpace.normalize, R, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      map_smul, U.apply_symm_apply, U.symm.norm_map]
  rw [hcomp, ContinuousMap.sphereDegree_comp, hR_deg, mul_one,
    ContinuousMap.sphereDegree_unitSphereMap]
  have hA_eq : A.toLinearMap = U.toLinearIsometry.toLinearMap ∘ₗ R.toLinearMap := by
    ext x; simp [R]
  have hA_det : A.det = LinearMap.det U.toLinearIsometry.toLinearMap * R.det := by
    change LinearMap.det A.toLinearMap = _
    rw [hA_eq, LinearMap.det_comp]
  rw [hA_det, sign_mul, sign_pos hR_det_pos, mul_one]

private lemma clm_sphere_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) : Continuous (fun u : sphere (0 : E) 1 ↦ L u) :=
  L.continuous.comp continuous_subtype_val

private lemma continuous_shift_sphere_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (hf : Continuous f) (x : E) (ρ : ℝ) :
    Continuous fun u : sphere (0 : E) 1 ↦ f (x + ρ • (u : E)) - f x :=
  (hf.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))).sub
    continuous_const

private lemma continuous_homotopy_sphere_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (hf : Continuous f) (x : E) (r δ : ℝ) :
    Continuous fun p : unitInterval × sphere (0 : E) 1 ↦
      f (x + ((1 - (p.1 : ℝ)) * r + (p.1 : ℝ) * δ) • (p.2 : E)) - f x :=
  (hf.comp (continuous_const.add
    ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)).comp continuous_fst |>.smul
      (continuous_subtype_val.comp continuous_snd)))).sub continuous_const

private theorem det_fderiv_pos_of_differentiableAt_abs_det_pos {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {x : EuclideanDomain d}
    (hx : DifferentiableAt ℝ (velocityLiftFlow v hv s t) x)
    (hdet : 0 < |(fderiv ℝ (velocityLiftFlow v hv s t) x).det|) :
    0 < (fderiv ℝ (velocityLiftFlow v hv s t) x).det := by
  cases d with
  | zero =>
    have h0 : stdToMat 0 (fderiv ℝ (velocityLiftFlow v hv s t) x) = 1 := by
      ext i; exact i.elim0
    rw [← stdToMat_det, h0, Matrix.det_one]; exact one_pos
  | succ m =>
    let _inst : Nontrivial (EuclideanDomain (m + 1)) :=
      Module.nontrivial_of_finrank_eq_succ (R := ℝ) (n := m) (by simp)
    let Φ := velocityLiftFlow v hv s t
    let L := fderiv ℝ Φ x
    have hL_det : L.det ≠ 0 := abs_pos.mp hdet
    have hL_ker : ∀ u : sphere (0 : EuclideanDomain (m + 1)) 1, L u ≠ 0 := fun u hu ↦
      hL_det (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        ((Submodule.ne_bot_iff _).mpr
          ⟨(u : EuclideanDomain (m + 1)), hu, ne_zero_of_mem_unit_sphere u⟩))
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : EuclideanDomain (m + 1)) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one)
      (L.continuous.norm.continuousOn)
    let c : ℝ := ‖L (u₀ : EuclideanDomain (m + 1))‖
    have hc : 0 < c := norm_pos_iff.mpr (hL_ker ⟨u₀, hu₀⟩)
    have hc_le : ∀ u : sphere (0 : EuclideanDomain (m + 1)) 1, c ≤ ‖L u‖ :=
      fun u ↦ hmin u.2
    obtain ⟨r₀, hr₀, hr₀_b⟩ := Metric.eventually_nhds_iff.mp (hx.hasFDerivAt.isLittleO.bound
      (by positivity : 0 < c / 4))
    let r : ℝ := min (r₀ / 2) 1
    have hr : 0 < r := lt_min (half_pos hr₀) one_pos
    have hΦ_diff : ∀ u : sphere (0 : EuclideanDomain (m + 1)) 1,
        ‖Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x - r • L u‖ ≤ (c / 4) * r := fun u ↦ by
      have hdist : dist (x + r • (u : EuclideanDomain (m + 1))) x < r₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
          mem_sphere_zero_iff_norm.mp u.2, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hr₀)
      simpa [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hr.le,
        mem_sphere_zero_iff_norm.mp u.2] using hr₀_b hdist
    have hΦ_lb : ∀ u : sphere (0 : EuclideanDomain (m + 1)) 1,
        (3 / 4 : ℝ) * c * r ≤ ‖Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x‖ := fun u ↦ by
      have h1 := norm_sub_norm_le (r • L u)
        (r • L u - (Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x))
      rw [sub_sub_cancel] at h1
      have h2 := hΦ_diff u
      rw [norm_sub_rev] at h2
      have h3 : ‖r • L u‖ = r * ‖L u‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      linarith [hc_le u, mul_le_mul_of_nonneg_left (hc_le u) hr.le]
    have hΦ_ne : ∀ u : sphere (0 : EuclideanDomain (m + 1)) 1,
        Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x ≠ 0 := fun u ↦
      norm_pos_iff.mp ((by positivity : 0 < (3 / 4 : ℝ) * c * r).trans_le (hΦ_lb u))
    let T : ℝ≥0 := max s.toNNReal t.toNNReal + 1
    have hsT : s ≤ (T : ℝ) := le_coe_max_toNNReal_add_one_left s t
    have htT : t ≤ (T : ℝ) := le_coe_max_toNNReal_add_one_right s t
    obtain ⟨n, hn⟩ := tendstoUniformly_mollFlow hv T hsT htT ((1 / 4 : ℝ) * c * r) (by positivity)
    let Φn := mollFlow hv T n s t
    have hΦn_close : ∀ u : sphere (0 : EuclideanDomain (m + 1)) 1,
        ‖(Φn (x + r • (u : EuclideanDomain (m + 1))) - Φn x) -
          (Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x)‖ <
          ‖Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x‖ := fun u ↦ by
      have h1 : ‖Φn (x + r • (u : EuclideanDomain (m + 1))) -
          Φ (x + r • (u : EuclideanDomain (m + 1)))‖ ≤ (1 / 4 : ℝ) * c * r := by
        simpa [dist_eq_norm] using hn n le_rfl _
      have h2 : ‖Φn x - Φ x‖ ≤ (1 / 4 : ℝ) * c * r := by
        simpa [dist_eq_norm] using hn n le_rfl x
      calc ‖(Φn (x + r • (u : EuclideanDomain (m + 1))) - Φn x) -
            (Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x)‖
          = ‖(Φn (x + r • (u : EuclideanDomain (m + 1))) -
                Φ (x + r • (u : EuclideanDomain (m + 1)))) - (Φn x - Φ x)‖ := by abel_nf
        _ ≤ ‖Φn (x + r • (u : EuclideanDomain (m + 1))) -
                Φ (x + r • (u : EuclideanDomain (m + 1)))‖ + ‖Φn x - Φ x‖ := norm_sub_le _ _
        _ ≤ (1 / 2 : ℝ) * c * r := by linarith
        _ < (3 / 4 : ℝ) * c * r := by nlinarith
        _ ≤ ‖Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x‖ := hΦ_lb u
    have hΦn_inj : ∀ {ρ : ℝ}, ρ ≠ 0 → ∀ u : sphere (0 : EuclideanDomain (m + 1)) 1,
        Φn (x + ρ • (u : EuclideanDomain (m + 1))) - Φn x ≠ 0 := fun {ρ} hρ u h0 ↦ by
      have heq := injOn_mollFlow hv T n s t Set.univ (Set.mem_univ _) (Set.mem_univ _)
        (sub_eq_zero.mp h0)
      have hsm : ρ • (u : EuclideanDomain (m + 1)) = 0 := by simpa using heq
      rcases smul_eq_zero.mp hsm with h | h
      · exact hρ h
      · exact ne_zero_of_mem_unit_sphere u h
    let Ln := fderiv ℝ Φn x
    have hLn_det : Ln.det ≠ 0 := (det_fderiv_mollFlow_pos hv T n s t x).ne'
    have hLn_ker : ∀ u : sphere (0 : EuclideanDomain (m + 1)) 1, Ln u ≠ 0 := fun u hu ↦
      hLn_det (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        ((Submodule.ne_bot_iff _).mpr
          ⟨(u : EuclideanDomain (m + 1)), hu, ne_zero_of_mem_unit_sphere u⟩))
    obtain ⟨u₁, hu₁, hmin₁⟩ := (isCompact_sphere (0 : EuclideanDomain (m + 1)) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) (Ln.continuous.norm.continuousOn)
    let cn : ℝ := ‖Ln (u₁ : EuclideanDomain (m + 1))‖
    have hcn : 0 < cn := norm_pos_iff.mpr (hLn_ker ⟨u₁, hu₁⟩)
    obtain ⟨δ₀, hδ₀, hδ₀_b⟩ := Metric.eventually_nhds_iff.mp
      (((differentiable_mollFlow hv T n s t x).hasFDerivAt.isLittleO).bound
        (by positivity : 0 < cn / 2))
    let δ : ℝ := min (δ₀ / 2) r
    have hδ : 0 < δ := lt_min (half_pos hδ₀) hr
    have hΦn_cont : Continuous Φn := continuous_iff_continuousAt.mpr fun z ↦
      (differentiable_mollFlow hv T n s t z).continuousAt
    have hc_cont : ∀ ρ : ℝ, Continuous fun u : sphere (0 : EuclideanDomain (m + 1)) 1 ↦
        Φn (x + ρ • (u : EuclideanDomain (m + 1))) - Φn x :=
      continuous_shift_sphere_sub Φn hΦn_cont x
    let fL := TauCeti.normalizeToSphere (fun u : sphere (0 : EuclideanDomain (m + 1)) 1 ↦ L u)
      (clm_sphere_continuous L) hL_ker
    have hΦ_cont : Continuous Φ := (lipschitzWith_velocityLiftFlow_any hv s t).continuous
    let g_r := TauCeti.normalizeToSphere
      (fun u : sphere (0 : EuclideanDomain (m + 1)) 1 ↦
        Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x)
      (continuous_shift_sphere_sub Φ hΦ_cont x r)
      hΦ_ne
    let g_nr := TauCeti.normalizeToSphere
      (fun u : sphere (0 : EuclideanDomain (m + 1)) 1 ↦
        Φn (x + r • (u : EuclideanDomain (m + 1))) - Φn x) (hc_cont r) (hΦn_inj hr.ne')
    let g_nδ := TauCeti.normalizeToSphere
      (fun u : sphere (0 : EuclideanDomain (m + 1)) 1 ↦
        Φn (x + δ • (u : EuclideanDomain (m + 1))) - Φn x) (hc_cont δ) (hΦn_inj hδ.ne')
    let fLn := TauCeti.normalizeToSphere (fun u : sphere (0 : EuclideanDomain (m + 1)) 1 ↦ Ln u)
      (clm_sphere_continuous Ln) hLn_ker
    have h1 : fL.Homotopic g_r := (ContinuousMap.homotopic_of_forall_ne_neg fun u ↦ by
      refine ne_of_apply_ne Subtype.val ?_
      change (g_r u : EuclideanDomain (m + 1)) ≠ -(fL u : EuclideanDomain (m + 1))
      rw [TauCeti.coe_normalizeToSphere_apply, TauCeti.coe_normalizeToSphere_apply,
        ← NormedSpace.normalize_smul_of_pos (inv_pos.mpr hr)]
      refine normalize_ne_neg_of_norm_sub_lt (hL_ker u) ?_
      have hb := hΦ_diff u
      have hsm : ‖r⁻¹ • (Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x) - L u‖ =
          r⁻¹ * ‖Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x - r • L u‖ := by
        conv_rhs =>
          rw [← Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← norm_smul, smul_sub, smul_smul,
            inv_mul_cancel₀ hr.ne', one_smul]
      rw [hsm]
      calc r⁻¹ * ‖Φ (x + r • (u : EuclideanDomain (m + 1))) - Φ x - r • L u‖
          ≤ r⁻¹ * ((c / 4) * r) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hr.le)
        _ = c / 4 := by field_simp
        _ < c := by linarith
        _ ≤ ‖L u‖ := hc_le u).symm
    have h2 : g_r.Homotopic g_nr := (ContinuousMap.homotopic_of_forall_ne_neg fun u ↦ by
      refine ne_of_apply_ne Subtype.val ?_
      change (g_nr u : EuclideanDomain (m + 1)) ≠ -(g_r u : EuclideanDomain (m + 1))
      rw [TauCeti.coe_normalizeToSphere_apply, TauCeti.coe_normalizeToSphere_apply]
      exact normalize_ne_neg_of_norm_sub_lt (hΦ_ne u) (hΦn_close u)).symm
    have h3 : g_nr.Homotopic g_nδ := by
      let path : unitInterval × sphere (0 : EuclideanDomain (m + 1)) 1 →
          EuclideanDomain (m + 1) := fun p ↦
        Φn (x + ((1 - (p.1 : ℝ)) * r + (p.1 : ℝ) * δ) • (p.2 : EuclideanDomain (m + 1))) - Φn x
      have hp_pos : ∀ t : unitInterval, 0 < (1 - (t : ℝ)) * r + (t : ℝ) * δ := fun t ↦ by
        rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht0 | ht0
        · rw [← ht0, sub_zero, one_mul, zero_mul, add_zero]; exact hr
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one t)) hr.le)
            (mul_pos ht0 hδ)
      have hp_cont : Continuous path := continuous_homotopy_sphere_sub Φn hΦn_cont x r δ
      refine ⟨{
        toFun := TauCeti.normalizeToSphere path hp_cont fun p ↦ hΦn_inj (hp_pos p.1).ne' p.2
        continuous_toFun :=
          (TauCeti.normalizeToSphere path hp_cont fun p ↦ hΦn_inj (hp_pos p.1).ne' p.2).continuous
        map_zero_left u := Subtype.ext (by simp [path, g_nr])
        map_one_left u := Subtype.ext (by simp [path, g_nδ]) }⟩
    have h4 : g_nδ.Homotopic fLn := ContinuousMap.homotopic_of_forall_ne_neg fun u ↦ by
      refine ne_of_apply_ne Subtype.val ?_
      change (g_nδ u : EuclideanDomain (m + 1)) ≠ -(fLn u : EuclideanDomain (m + 1))
      rw [TauCeti.coe_normalizeToSphere_apply, TauCeti.coe_normalizeToSphere_apply,
        ← NormedSpace.normalize_smul_of_pos (inv_pos.mpr hδ)]
      refine normalize_ne_neg_of_norm_sub_lt (hLn_ker u) ?_
      have hdist : dist (x + δ • (u : EuclideanDomain (m + 1))) x < δ₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
          mem_sphere_zero_iff_norm.mp u.2, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ₀)
      have hb := hδ₀_b hdist
      simp only [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hδ.le,
        mem_sphere_zero_iff_norm.mp u.2, mul_one] at hb
      have hsm : ‖δ⁻¹ • (Φn (x + δ • (u : EuclideanDomain (m + 1))) - Φn x) - Ln u‖ =
          δ⁻¹ * ‖Φn (x + δ • (u : EuclideanDomain (m + 1))) - Φn x - δ • Ln u‖ := by
        conv_rhs =>
          rw [← Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), ← norm_smul, smul_sub, smul_smul,
            inv_mul_cancel₀ hδ.ne', one_smul]
      rw [hsm]
      calc δ⁻¹ * ‖Φn (x + δ • (u : EuclideanDomain (m + 1))) - Φn x - δ • Ln u‖
          ≤ δ⁻¹ * ((cn / 2) * δ) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hδ.le)
        _ = cn / 2 := by field_simp
        _ < cn := by linarith
        _ ≤ ‖Ln u‖ := hmin₁ u.2
    have hdeg_eq : fL.sphereDegree = fLn.sphereDegree :=
      (h1.trans (h2.trans (h3.trans h4))).sphereDegree_eq
    rw [sphereDegree_normalizeCLM L hL_det, sphereDegree_normalizeCLM Ln hLn_det,
      sign_pos (det_fderiv_mollFlow_pos hv T n s t x)] at hdeg_eq
    have hsig : SignType.sign L.det = 1 := by
      cases hs : SignType.sign L.det <;> simp_all
    exact sign_eq_one_iff.mp hsig

/-- The Jacobian determinant $\det D\Phi^v_{s,t}(x)$ of the flow on $\Omega$. -/
@[expose] def domainFDerivDet {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : DomainType d k) : ℝ :=
  (fderiv ℝ (velocityLiftFlow v hv s t) (domainLift d k x)).det

/-- Definitional equality for `domainFDerivDet`. -/
theorem domainFDerivDet_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) :
    domainFDerivDet v hv s t =
      fun x ↦ (fderiv ℝ (velocityLiftFlow v hv s t) (domainLift d k x)).det := rfl

/-- Pointwise evaluation equality for `domainFDerivDet`. -/
theorem domainFDerivDet_apply {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : DomainType d k) :
    domainFDerivDet v hv s t x =
      (fderiv ℝ (velocityLiftFlow v hv s t) (domainLift d k x)).det := rfl

@[simp, grind =]
theorem domainFDerivDet_euclidean {d : ℕ}
    {v : ℝ≥0 → DomainType d .euclidean → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : DomainType d .euclidean) :
    domainFDerivDet v hv s t x = (fderiv ℝ (velocityLiftFlow v hv s t) x).det := rfl

/-- Covering-map invariance of `domainFDerivDet` under `domainMk`. -/
theorem domainFDerivDet_domainMk {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : EuclideanDomain d) :
    domainFDerivDet v hv s t (domainMk d k x) =
      (fderiv ℝ (velocityLiftFlow v hv s t) x).det := by
  cases k with
  | euclidean => rfl
  | torus =>
    let z := domainLift d .torus (FlatTorus.mk x) - x
    have hadd : domainLift d .torus (FlatTorus.mk x) = x + z := by simp [z]
    have heq : (fun y ↦ velocityLiftFlow v hv s t (y + z)) =
        fun y ↦ velocityLiftFlow v hv s t y + z :=
      funext fun y ↦ velocityLiftFlow_add_of_mem_integerLattice hv s t y
        (domainLift_sub_mem_integerLattice x)
    have hf : fderiv ℝ (fun y ↦ velocityLiftFlow v hv s t y + z) x =
        fderiv ℝ (velocityLiftFlow v hv s t) x := by
      by_cases hd : DifferentiableAt ℝ (velocityLiftFlow v hv s t) x
      · exact (hd.hasFDerivAt.add_const z).fderiv
      · have hnd : ¬DifferentiableAt ℝ (fun y ↦ velocityLiftFlow v hv s t y + z) x :=
          fun h ↦ hd (by simpa using h.sub_const z)
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
    change (fderiv ℝ (velocityLiftFlow v hv s t) (domainLift d .torus (FlatTorus.mk x))).det = _
    rw [hadd, ← fderiv_comp_add_const, heq, hf]

/-- Borel measurability of `domainFDerivDet v hv s t`. -/
theorem measurable_domainFDerivDet {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (s t : ℝ) :
    Measurable (domainFDerivDet v hv s t) := by
  have heq : domainFDerivDet v hv s t = fun x ↦
      (stdToMat d (fderiv ℝ (velocityLiftFlow v hv s t) (domainLift d k x))).det :=
    funext fun x ↦ by simp [domainFDerivDet, stdToMat_det]
  rw [heq]
  exact ((continuous_id.matrix_det.comp (stdToMat d).continuous).measurable.comp
    (measurable_fderiv (𝕜 := ℝ) (f := velocityLiftFlow v hv s t))).comp
      (measurable_domainLift d k)

/-- Almost-everywhere strict positivity `0 < det DΦ^v_{s,t}(x)` for all `s, t : ℝ`. -/
theorem ae_domainFDerivDet_pos {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (s t : ℝ) :
    ∀ᵐ x ∂domainLebesgue d k, 0 < domainFDerivDet v hv s t x := by
  let T : ℝ≥0 := max s.toNNReal t.toNNReal + 1
  let L := (vClamped_lip_bound hv T).choose
  let B : ℝ := |t - s| * ((d : ℝ) * (L : ℝ))
  have hpos_ae : ∀ᵐ y ∂(volume : Measure (EuclideanDomain d)),
      0 < (fderiv ℝ (velocityLiftFlow v hv s t) y).det := by
    have hlow : ∀ᵐ y ∂(volume : Measure (EuclideanDomain d)),
        Real.exp (-B) ≤ |(fderiv ℝ (velocityLiftFlow v hv s t) y).det| := by
      refine (ae_abs_det_between hv s t (cHigh := fun _ ↦ Real.exp B) (L_high := Real.exp B)
        (Real.exp_pos (-B)).le (Real.exp_pos B).le
        tendsto_const_nhds tendsto_const_nhds ⟨0, fun n _ y ↦ ?_⟩).mono fun y hy ↦ hy.1
      rw [det_fderiv_mollFlow]
      have hlip : ∀ τ, |liftDiv (mollField v T n τ) (mollFlow hv T n s τ y)| ≤
          (d : ℝ) * (L : ℝ) :=
        fun τ ↦ abs_liftDiv_le_of_lipschitzWith (lipschitzWith_mollField_slice hv T n τ) _
      have hint : |∫ τ in s..t, liftDiv (mollField v T n τ) (mollFlow hv T n s τ y)| ≤ B := by
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := s) (b := t) (f := fun τ ↦ liftDiv (mollField v T n τ) (mollFlow hv T n s τ y))
          (C := (d : ℝ) * (L : ℝ)) fun τ _ ↦ by rw [Real.norm_eq_abs]; exact hlip τ
        rw [Real.norm_eq_abs, mul_comm] at hnorm
        exact hnorm
      have hle := abs_le.mp hint
      exact ⟨Real.exp_le_exp.mpr hle.1, Real.exp_le_exp.mpr hle.2⟩
    filter_upwards [(lipschitzWith_velocityLiftFlow_any hv s t).ae_differentiableAt, hlow]
      with y hyd hyb
    exact det_fderiv_pos_of_differentiableAt_abs_det_pos hv s t hyd
      ((Real.exp_pos (-B)).trans_le hyb)
  filter_upwards [ae_domainLebesgue_of_ae_volume (k := k) hpos_ae] with x hx
  exact hx

/-- **Lemma 4.2, eq. (24) (citing Ambrosio–Crippa eq. (2.6); repaired)**: for $s \le t$, for
$\lambda$-a.e. $x \in \Omega$,
$$\exp\!\left(-\int_s^t \|[\mathrm{div}\, v_\tau]^-\|_\infty\,d\tau\right)
  \le \det D\Phi^v_{s,t}(x) \le
  \exp\!\left(\int_s^t \|[\mathrm{div}\, v_\tau]^+\|_\infty\,d\tau\right).$$ -/
theorem ae_domainFDerivDet_bounds {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) :
    ∀ᵐ x ∂domainLebesgue d k,
      Real.exp (-∫ τ in s..t, velocityDivNegNorm v τ.toNNReal) ≤ domainFDerivDet v hv s t x ∧
        domainFDerivDet v hv s t x ≤ Real.exp (∫ τ in s..t, velocityDivPosNorm v τ.toNNReal) := by
  let T : ℝ≥0 := max s.toNNReal t.toNNReal + 1
  have htT : t ≤ (T : ℝ) := le_coe_max_toNNReal_add_one_right s t
  let bP_n := fun n : ℕ ↦ timeMollConv n (bPosClamped v T)
  let bN_n := fun n : ℕ ↦ timeMollConv n (bNegClamped v T)
  have hcLow_lim : Tendsto (fun n ↦ Real.exp (-∫ τ in s..t, bN_n n τ)) atTop
      (𝓝 (Real.exp (-∫ τ in s..t, bNegClamped v T τ))) :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp
      (tendsto_integral_timeMollConv hst (continuous_bNegClamped hv T))
  have hcHigh_lim : Tendsto (fun n ↦ Real.exp (∫ τ in s..t, bP_n n τ)) atTop
      (𝓝 (Real.exp (∫ τ in s..t, bPosClamped v T τ))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_integral_timeMollConv hst (continuous_bPosClamped hv T))
  have hbound : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ y : EuclideanDomain d,
      Real.exp (-∫ τ in s..t, bN_n n τ) ≤ (fderiv ℝ (mollFlow hv T n s t) y).det ∧
        (fderiv ℝ (mollFlow hv T n s t) y).det ≤ Real.exp (∫ τ in s..t, bP_n n τ) := by
    refine ⟨0, fun n _ y ↦ ?_⟩
    rw [det_fderiv_mollFlow]
    have hcont_l := continuous_liftDiv_mollField_flow hv T n s y
    refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
    · rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on hst
        ((continuous_timeMollConv n (continuous_bNegClamped hv T)).neg.intervalIntegrable s t)
        (hcont_l.intervalIntegrable s t) fun τ _ ↦ (liftDiv_mollField_bounds hv T n τ _).1
    · exact intervalIntegral.integral_mono_on hst (hcont_l.intervalIntegrable s t)
        ((continuous_timeMollConv n (continuous_bPosClamped hv T)).intervalIntegrable s t)
        fun τ _ ↦ (liftDiv_mollField_bounds hv T n τ _).2
  have hb_vol := ae_abs_det_between hv s t (Real.exp_pos _).le (Real.exp_pos _).le
    hcLow_lim hcHigh_lim hbound
  have heq_pos : ∫ τ in s..t, bPosClamped v T τ = ∫ τ in s..t, velocityDivPosNorm v τ.toNNReal :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hst] at hτ
      exact bPosClamped_eq_of_le v (hτ.2.trans htT)
  have heq_neg : ∫ τ in s..t, bNegClamped v T τ = ∫ τ in s..t, velocityDivNegNorm v τ.toNNReal :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hst] at hτ
      exact bNegClamped_eq_of_le v (hτ.2.trans htT)
  filter_upwards [ae_domainFDerivDet_pos hv s t, ae_domainLebesgue_of_ae_volume (k := k) hb_vol]
    with x hxpos hxb
  rw [heq_pos, heq_neg] at hxb
  rw [domainFDerivDet_apply] at hxpos ⊢
  rwa [abs_of_pos hxpos] at hxb

/-- Almost-everywhere inverse-determinant identity for `domainFDerivDet`:
$\det D\Phi^v_{t,s}(\Phi^v_{s,t}(x)) \cdot \det D\Phi^v_{s,t}(x) = 1$. -/
theorem domainFDerivDet_comp_ae {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (s t : ℝ) :
    ∀ᵐ x ∂domainLebesgue d k,
      domainFDerivDet v hv t s (velocityFlow v hv s t x) * domainFDerivDet v hv s t x = 1 := by
  let Φ := velocityLiftFlow v hv s t
  let Ψ := velocityLiftFlow v hv t s
  have hcomp : ∀ y : EuclideanDomain d, Ψ (Φ y) = y := fun y ↦ by
    simp [Φ, Ψ, velocityLiftFlow_trans, velocityLiftFlow_self]
  have hae_Ψ : ∀ᵐ z ∂(volume : Measure (EuclideanDomain d)), DifferentiableAt ℝ Ψ z :=
    (lipschitzWith_velocityLiftFlow_any hv t s).ae_differentiableAt
  have hpre0 : (volume : Measure (EuclideanDomain d))
      (Φ ⁻¹' {z | ¬DifferentiableAt ℝ Ψ z}) = 0 := by
    have hsub : Φ ⁻¹' {z | ¬DifferentiableAt ℝ Ψ z} ⊆ Ψ '' {z | ¬DifferentiableAt ℝ Ψ z} :=
      fun y hy ↦ ⟨Φ y, hy, hcomp y⟩
    exact measure_mono_null hsub
      (((lipschitzWith_velocityLiftFlow_any hv t s).lipschitzOnWith
          (s := {z | ¬DifferentiableAt ℝ Ψ z})).addHaar_image_eq_zero
        volume volume le_rfl (ae_iff.mp hae_Ψ))
  have hae_vol : ∀ᵐ y ∂(volume : Measure (EuclideanDomain d)),
      (fderiv ℝ Ψ (Φ y)).det * (fderiv ℝ Φ y).det = 1 := by
    filter_upwards [(lipschitzWith_velocityLiftFlow_any hv s t).ae_differentiableAt,
      compl_mem_ae_iff.mpr hpre0] with y hyd hyψ
    have hc : (fderiv ℝ Ψ (Φ y)).comp (fderiv ℝ Φ y) =
        ContinuousLinearMap.id ℝ (EuclideanDomain d) := by
      have h1 := ((show DifferentiableAt ℝ Ψ (Φ y) by simpa using hyψ).hasFDerivAt.comp y
        hyd.hasFDerivAt)
      have h2 : Ψ ∘ Φ = id := funext hcomp
      rw [h2] at h1
      exact h1.fderiv.symm.trans fderiv_id
    change LinearMap.det (fderiv ℝ Ψ (Φ y)).toLinearMap *
      LinearMap.det (fderiv ℝ Φ y).toLinearMap = 1
    rw [← LinearMap.det_comp, show (fderiv ℝ Ψ (Φ y)).toLinearMap ∘ₗ (fderiv ℝ Φ y).toLinearMap =
      LinearMap.id from congrArg ContinuousLinearMap.toLinearMap hc, LinearMap.det_id]
  filter_upwards [ae_domainLebesgue_of_ae_volume (k := k) hae_vol] with x hx
  have hfl : velocityFlow v hv s t x = domainMk d k (Φ (domainLift d k x)) := by
    conv_lhs => rw [← domainMk_domainLift k x, ← domainMk_velocityLiftFlow]
  rw [hfl, domainFDerivDet_domainMk, domainFDerivDet_apply]
  exact hx

end Papers.arxiv_2501_18026

end
