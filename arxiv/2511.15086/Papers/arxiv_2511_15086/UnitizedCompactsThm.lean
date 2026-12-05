module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumitra Daptari, Koki Igarashi, Jumpei
   Nakamura, Ryotaro Tanaka, "On relationship among three types of Birkhoff-James
   orthogonality", arXiv:2511.15086, https://arxiv.org/abs/2511.15086. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15086.CompactAndDichotomy
public import Papers.arxiv_2511_15086.UnitizedCompacts

import PaperLib.Analysis.CStarAlgebra.Prime
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Equivalence of $\perp_{BJ}^q$ and $\perp_{BJ}$ on $\mathcal{K}(\mathcal{H})^\sim$ for
Nonseparable $\mathcal{H}$

Main proof of Theorem 4.2 (`\label{th5.3}`) on the canonical carrier `Unitization ℂ
(CompactIdealCarrier H)` for Daptari, Igarashi, Nakamura, and Tanaka (`arXiv:2511.15086`).
-/

open Filter Set Topology Unitization
open scoped ComplexOrder CStarAlgebra InnerProductSpace

@[expose] public section

namespace Papers.arxiv_2511_15086

section UnitizedCompactsTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped CompactIdealCarrier

local notation "CompactIdeal" => CompactIdealCarrier
local notation "UnitizedCompact" => Unitization ℂ (CompactIdealCarrier H)

private lemma star_conj_le_of_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x y : A} (hxy : x ≤ y) (z : A) :
    star z * x * z ≤ star z * y * z := by
  obtain ⟨w, hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hxy)
  have hdiff : star z * y * z - star z * x * z = star (w * z) * (w * z) := by
    calc star z * y * z - star z * x * z = star z * (y - x) * z := by noncomm_ring
      _ = star z * (star w * w) * z := by rw [hw]
      _ = star (w * z) * (w * z) := by rw [star_mul]; noncomm_ring
  exact sub_nonneg.mp (hdiff ▸ star_mul_self_nonneg (w * z))

private lemma subtypeL_adjoint_comp_subtypeL (E : Submodule ℂ H) [CompleteSpace E] :
    E.subtypeL.adjoint ∘L E.subtypeL = 1 := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun w ↦ ?_
  calc ⟪w, (E.subtypeL.adjoint ∘L E.subtypeL) u⟫_ℂ
      = ⟪w, E.subtypeL.adjoint (E.subtypeL u)⟫_ℂ := rfl
    _ = ⟪E.subtypeL w, E.subtypeL u⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right E.subtypeL w (E.subtypeL u)
    _ = ⟪w, u⟫_ℂ := rfl
    _ = ⟪w, (1 : E →L[ℂ] E) u⟫_ℂ := rfl

private lemma subtypeL_comp_subtypeL_adjoint (E : Submodule ℂ H) [CompleteSpace E] :
    E.subtypeL ∘L E.subtypeL.adjoint = E.starProjection := by
  have hP_adj : (E.starProjection).adjoint = E.starProjection := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (Submodule.starProjection_isSymmetric E)
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun w ↦ ?_
  let u_E : E := E.subtypeL.adjoint v
  let w_E : E := ⟨E.starProjection w, E.starProjection_apply_mem w⟩
  calc ⟪w, (E.subtypeL ∘L E.subtypeL.adjoint) v⟫_ℂ
      = ⟪w, (u_E : H)⟫_ℂ := rfl
    _ = ⟪w, E.starProjection (u_E : H)⟫_ℂ := by
        rw [Submodule.starProjection_eq_self_iff.mpr u_E.2]
    _ = ⟪E.starProjection w, (u_E : H)⟫_ℂ := by
        rw [← hP_adj, ContinuousLinearMap.adjoint_inner_right, hP_adj]
    _ = ⟪w_E, u_E⟫_ℂ := rfl
    _ = ⟪E.subtypeL w_E, v⟫_ℂ := ContinuousLinearMap.adjoint_inner_right E.subtypeL w_E v
    _ = ⟪E.starProjection w, v⟫_ℂ := rfl
    _ = ⟪w, E.starProjection v⟫_ℂ := by
        rw [← hP_adj, ContinuousLinearMap.adjoint_inner_right, hP_adj]

private noncomputable def liftCompactIdealSubmodule (E : Submodule ℂ H) [CompleteSpace E]
    (f : CompactIdeal E) : CompactIdeal H :=
  ⟨E.subtypeL ∘L f.toCLM ∘L E.subtypeL.adjoint,
    ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
      (((ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp f.mem_ideal).comp_clm
        E.subtypeL.adjoint).clm_comp E.subtypeL)⟩

private lemma liftCompactIdealSubmodule_mul (E : Submodule ℂ H) [CompleteSpace E]
    (f g : CompactIdeal E) :
    liftCompactIdealSubmodule E (f * g) =
      liftCompactIdealSubmodule E f * liftCompactIdealSubmodule E g := by
  ext v
  change (E.subtypeL ∘L (f.toCLM * g.toCLM) ∘L E.subtypeL.adjoint) v =
    ((E.subtypeL ∘L f.toCLM ∘L E.subtypeL.adjoint) *
      (E.subtypeL ∘L g.toCLM ∘L E.subtypeL.adjoint)) v
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
  congr 1
  have hmid : (f.toCLM ∘L (1 : E →L[ℂ] E) ∘L g.toCLM) (E.subtypeL.adjoint v) =
      (f.toCLM ∘L (E.subtypeL.adjoint ∘L E.subtypeL) ∘L g.toCLM) (E.subtypeL.adjoint v) := by
    rw [subtypeL_adjoint_comp_subtypeL E]
  simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using hmid

private lemma liftCompactIdealSubmodule_star (E : Submodule ℂ H) [CompleteSpace E]
    (f : CompactIdeal E) :
    liftCompactIdealSubmodule E (star f) = star (liftCompactIdealSubmodule E f) := by
  ext v
  change (E.subtypeL ∘L star f.toCLM ∘L E.subtypeL.adjoint) v =
    (star (E.subtypeL ∘L f.toCLM ∘L E.subtypeL.adjoint)) v
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

private lemma liftCompactIdealSubmodule_nonneg (E : Submodule ℂ H) [CompleteSpace E]
    {f : CompactIdeal E} (hf0 : 0 ≤ f) : 0 ≤ liftCompactIdealSubmodule E f := by
  obtain ⟨g, hg⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf0
  rw [hg, liftCompactIdealSubmodule_mul, liftCompactIdealSubmodule_star]
  exact star_mul_self_nonneg (liftCompactIdealSubmodule E g)

private lemma liftCompactIdealSubmodule_norm_le (E : Submodule ℂ H) [CompleteSpace E]
    (f : CompactIdeal E) : ‖liftCompactIdealSubmodule E f‖ ≤ ‖f‖ := by
  change ‖E.subtypeL ∘L f.toCLM ∘L E.subtypeL.adjoint‖ ≤ ‖f.toCLM‖
  have hsub_le : ‖E.subtypeL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by rw [one_mul]; rfl
  have hadj_le : ‖E.subtypeL.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hsub_le
  calc ‖E.subtypeL ∘L f.toCLM ∘L E.subtypeL.adjoint‖
    _ ≤ ‖E.subtypeL‖ * ‖f.toCLM ∘L E.subtypeL.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖f.toCLM‖ * ‖E.subtypeL.adjoint‖) :=
        mul_le_mul hsub_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖f.toCLM‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hadj_le (norm_nonneg _)) zero_le_one
    _ = ‖f.toCLM‖ := by ring

private lemma continuous_liftCompactIdealSubmodule (E : Submodule ℂ H) [CompleteSpace E] :
    Continuous (liftCompactIdealSubmodule (H := H) E) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun g hfg ↦ ?_⟩
  rw [dist_eq_norm] at hfg ⊢
  change ‖liftCompactIdealSubmodule E (g - f)‖ < ε
  exact (liftCompactIdealSubmodule_norm_le E (g - f)).trans_lt hfg

private lemma starProjection_mul_liftCompactIdealSubmodule (E : Submodule ℂ H) [CompleteSpace E]
    (f : CompactIdeal E) :
    E.starProjection * (liftCompactIdealSubmodule E f).toCLM =
      (liftCompactIdealSubmodule E f).toCLM := by
  ext v
  simp only [mul_apply_eq_comp, ← subtypeL_comp_subtypeL_adjoint E, ContinuousLinearMap.comp_apply]
  change E.subtypeL ((E.subtypeL.adjoint ∘L E.subtypeL) (f.toCLM (E.subtypeL.adjoint v))) =
    E.subtypeL (f.toCLM (E.subtypeL.adjoint v))
  rw [subtypeL_adjoint_comp_subtypeL E, one_apply_eq_self]

private lemma liftCompactIdealSubmodule_mul_starProjection (E : Submodule ℂ H) [CompleteSpace E]
    (f : CompactIdeal E) :
    (liftCompactIdealSubmodule E f).toCLM * E.starProjection =
      (liftCompactIdealSubmodule E f).toCLM := by
  ext v
  simp only [mul_apply_eq_comp, ← subtypeL_comp_subtypeL_adjoint E, ContinuousLinearMap.comp_apply]
  change E.subtypeL (f.toCLM ((E.subtypeL.adjoint ∘L E.subtypeL) (E.subtypeL.adjoint v))) =
    E.subtypeL (f.toCLM (E.subtypeL.adjoint v))
  rw [subtypeL_adjoint_comp_subtypeL E, one_apply_eq_self]

private lemma tendsto_compactPartState_liftCompactIdealSubmodule_sq
    (hH : ¬ FiniteDimensional ℂ H)
    {ρ : WeakDual ℂ (UnitizedCompact)} (hρ : ρ ∈ TauCeti.stateSpace (UnitizedCompact))
    {x : UnitizedCompact} (hx_norm : ‖x‖ = 1)
    (hu_x : compactPartState ρ (star x * x) = ((compactMass ρ : ℝ) : ℂ))
    {E : Submodule ℂ H} [CompleteSpace E]
    (hE_orth_le : Eᗮ ≤ (LinearMap.ker (((1 : H →L[ℂ] H) -
      star (unitizationCompactHom x) * unitizationCompactHom x).toLinearMap))ᗮ) :
    Tendsto (fun f : CompactIdeal E ↦
        compactPartState ρ
          ((liftCompactIdealSubmodule E f * liftCompactIdealSubmodule E f : CompactIdeal H) :
            UnitizedCompact))
      (CStarAlgebra.approximateUnit (CompactIdeal E))
      (𝓝 ((compactMass ρ : ℝ) : ℂ)) := by
  let P_E : H →L[ℂ] H := E.starProjection
  let Q : H →L[ℂ] H := Eᗮ.starProjection
  have hPE_adj : P_E.adjoint = P_E := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (Submodule.starProjection_isSymmetric E)
  have hQ_adj : Q.adjoint = Q := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (Submodule.starProjection_isSymmetric Eᗮ)
  have hPE_id : P_E + Q = 1 := by
    ext v
    rw [add_apply, one_apply_eq_self]
    apply ext_inner_left ℂ
    intro w
    have horth : Q (w - P_E w) = w - P_E w :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.sub_starProjection_mem_orthogonal w)
    have hzero : ⟪P_E w, Q v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal E (Q v)).mp (Eᗮ.starProjection_apply_mem v)
        (P_E w) (E.starProjection_apply_mem w)
    have hw_split : w = P_E w + (w - P_E w) := (add_sub_cancel (P_E w) w).symm
    calc ⟪w, P_E v + Q v⟫_ℂ
        = ⟪w, P_E v⟫_ℂ + ⟪w, Q v⟫_ℂ := inner_add_right w _ _
      _ = ⟪P_E w, v⟫_ℂ + ⟪P_E w + (w - P_E w), Q v⟫_ℂ := by
          rw [← hPE_adj, ContinuousLinearMap.adjoint_inner_right, hPE_adj]; nth_rw 2 [hw_split]
      _ = ⟪P_E w, v⟫_ℂ + (⟪P_E w, Q v⟫_ℂ + ⟪w - P_E w, Q v⟫_ℂ) := by rw [inner_add_left]
      _ = ⟪P_E w, v⟫_ℂ + ⟪Q (w - P_E w), v⟫_ℂ := by
          rw [hzero, zero_add, ← hQ_adj, ContinuousLinearMap.adjoint_inner_right, hQ_adj]
      _ = ⟪P_E w + (w - P_E w), v⟫_ℂ := by rw [horth, inner_add_left]
      _ = ⟪w, v⟫_ℂ := by rw [← hw_split]
  let lE := CStarAlgebra.approximateUnit (CompactIdeal E)
  have hlE := CStarAlgebra.increasingApproximateUnit (CompactIdeal E)
  have hneE := hlE.neBot
  let φ_E : WeakDual ℂ (CompactIdeal E) := StrongDual.toWeakDual
    { toFun := fun f ↦ ρ ((liftCompactIdealSubmodule E f : CompactIdeal H) : UnitizedCompact)
      map_add' := fun f g ↦ by
        have hadd : liftCompactIdealSubmodule E (f + g) =
            liftCompactIdealSubmodule E f + liftCompactIdealSubmodule E g := by
          ext v
          change (E.subtypeL ∘L (f.toCLM + g.toCLM) ∘L E.subtypeL.adjoint) v =
            ((liftCompactIdealSubmodule E f).toCLM + (liftCompactIdealSubmodule E g).toCLM) v
          simp only [liftCompactIdealSubmodule, add_apply, ContinuousLinearMap.comp_apply, map_add]
        rw [hadd, Unitization.inr_add]
        change (WeakDual.toStrongDual ρ) _ = _
        rw [map_add, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply]
      map_smul' := fun c f ↦ by
        have hsmul : liftCompactIdealSubmodule E (c • f) =
            c • liftCompactIdealSubmodule E f := by
          ext v
          change (E.subtypeL ∘L (c • f.toCLM) ∘L E.subtypeL.adjoint) v =
            (c • (liftCompactIdealSubmodule E f).toCLM) v
          simp only [liftCompactIdealSubmodule, smul_apply, ContinuousLinearMap.comp_apply,
            map_smul]
        rw [hsmul, Unitization.inr_smul, RingHom.id_apply]
        change (WeakDual.toStrongDual ρ) _ = _
        rw [map_smul, WeakDual.toStrongDual_apply, smul_eq_mul]
      cont := (WeakDual.toStrongDual ρ).continuous.comp
        (Unitization.continuous_inr.comp (continuous_liftCompactIdealSubmodule E)) }
  have hφE_pos : ∀ f : CompactIdeal E, 0 ≤ f → 0 ≤ φ_E f := fun f hf0 ↦
    TauCeti.map_nonneg_of_mem_stateSpace hρ
      (Unitization.inr_nonneg_iff.mpr (liftCompactIdealSubmodule_nonneg E hf0))
  have hφE_lim := WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hφE_pos
  have hφE_norm : ‖WeakDual.toStrongDual φ_E‖ = compactMass ρ := by
    refine le_antisymm ?_ ?_
    · have hre := Complex.continuous_re.continuousAt.tendsto.comp hφE_lim
      refine le_of_tendsto hre ?_
      filter_upwards [hlE.eventually_nonneg, hlE.eventually_norm] with f hf0 hf1
      exact le_csSup (compactMass_bddAbove hρ)
        ⟨liftCompactIdealSubmodule E f, liftCompactIdealSubmodule_nonneg E hf0,
          (liftCompactIdealSubmodule_norm_le E f).trans hf1, rfl⟩
    · refine csSup_le ⟨0, ⟨0, le_rfl, by simp, by simp⟩⟩ ?_
      rintro _ ⟨a, ha0, ha1, rfl⟩
      let aE : CompactIdeal E :=
        ⟨E.subtypeL.adjoint ∘L a.toCLM ∘L E.subtypeL,
          ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
            (((ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp a.mem_ideal).comp_clm
              E.subtypeL).clm_comp E.subtypeL.adjoint)⟩
      let PaP : CompactIdeal H := liftCompactIdealSubmodule E aE
      let aQ : CompactIdeal H := ⟨a.toCLM * Q,
        (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right _ Q a.mem_ideal⟩
      let Qa : CompactIdeal H := ⟨Q * a.toCLM,
        (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_left Q _ a.mem_ideal⟩
      let QaQ : CompactIdeal H := ⟨Q * a.toCLM * Q,
        (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right _ Q Qa.mem_ideal⟩
      have ha_split : (a : UnitizedCompact) =
          (PaP : UnitizedCompact) + (aQ : UnitizedCompact) +
            (Qa : UnitizedCompact) - (QaQ : UnitizedCompact) := by
        apply (injective_unitizationCompactHom hH)
        rw [map_sub, map_add, map_add]
        ext v
        have hPQ : P_E = 1 - Q := eq_sub_of_add_eq hPE_id
        change (unitizationCompactHom (a : UnitizedCompact)) v =
          (unitizationCompactHom (PaP : UnitizedCompact) +
            unitizationCompactHom (aQ : UnitizedCompact) +
            unitizationCompactHom (Qa : UnitizedCompact) -
            unitizationCompactHom (QaQ : UnitizedCompact)) v
        simp only [unitizationCompactHom_apply, Unitization.fst_inr, zero_smul, zero_add,
          Unitization.snd_inr]
        have hPaP_clm : PaP.toCLM = P_E * a.toCLM * P_E := by
          dsimp [P_E]
          ext w
          rw [← subtypeL_comp_subtypeL_adjoint E]
          rfl
        change a.toCLM v = (PaP.toCLM + a.toCLM * Q + Q * a.toCLM - Q * a.toCLM * Q) v
        rw [hPaP_clm]
        have hop : a.toCLM = P_E * a.toCLM * P_E + a.toCLM * Q + Q * a.toCLM - Q * a.toCLM * Q := by
          rw [hPQ]; noncomm_ring
        conv_lhs => rw [hop]
      have ha_eq_PaP : ρ (a : UnitizedCompact) = φ_E aE := by
        rw [← compactPartState_inr, ha_split]
        change (compactPartState ρ).toLinearMap _ = _
        rw [map_sub, map_add, map_add]
        change compactPartState ρ (PaP : UnitizedCompact) +
          compactPartState ρ (aQ : UnitizedCompact) +
          compactPartState ρ (Qa : UnitizedCompact) -
          compactPartState ρ (QaQ : UnitizedCompact) = _
        have h1 :=
          (compactPartState_mul_proj_eq_zero_of_mem_orthogonal hH hρ hx_norm hu_x hE_orth_le a).1
        have h2 :=
          (compactPartState_mul_proj_eq_zero_of_mem_orthogonal hH hρ hx_norm hu_x hE_orth_le a).2
        have h3 :=
          (compactPartState_mul_proj_eq_zero_of_mem_orthogonal hH hρ hx_norm hu_x hE_orth_le Qa).1
        rw [h1, h2, h3, add_zero, add_zero, sub_zero]
        exact compactPartState_inr ρ PaP
      have haE_norm : ‖aE‖ ≤ 1 := by
        change ‖E.subtypeL.adjoint ∘L a.toCLM ∘L E.subtypeL‖ ≤ 1
        have hsub_le : ‖E.subtypeL‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by rw [one_mul]; rfl
        have hadj_le : ‖E.subtypeL.adjoint‖ ≤ 1 := by
          rw [LinearIsometryEquiv.norm_map]; exact hsub_le
        calc ‖E.subtypeL.adjoint ∘L a.toCLM ∘L E.subtypeL‖
          _ ≤ ‖E.subtypeL.adjoint‖ * ‖a.toCLM ∘L E.subtypeL‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖a.toCLM‖ * ‖E.subtypeL‖) :=
              mul_le_mul hadj_le (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _) zero_le_one
          _ ≤ 1 * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul ha1 hsub_le (norm_nonneg _) zero_le_one)
                zero_le_one
          _ = 1 := by ring
      rw [ha_eq_PaP]
      exact (Complex.re_le_norm (φ_E aE)).trans
        (((WeakDual.toStrongDual φ_E).le_opNorm aE).trans
          (mul_le_of_le_one_right (norm_nonneg _) haE_norm))
  have hφE_lim' : Tendsto (fun f : CompactIdeal E ↦ φ_E f) lE (𝓝 ((compactMass ρ : ℝ) : ℂ)) := by
    simpa only [hφE_norm] using hφE_lim
  have h2 : Tendsto (fun f : CompactIdeal E ↦
      ρ ((liftCompactIdealSubmodule E (f * f) : CompactIdeal H) : UnitizedCompact)) lE
      (𝓝 ((compactMass ρ : ℝ) : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hne_s : {t : ℝ | ∃ b : CompactIdeal E, 0 ≤ b ∧ ‖b‖ ≤ 1 ∧ (φ_E b).re = t}.Nonempty :=
      ⟨0, 0, le_rfl, by simp, by simp⟩
    have hsup_eq : sSup {t : ℝ | ∃ b : CompactIdeal E, 0 ≤ b ∧ ‖b‖ ≤ 1 ∧ (φ_E b).re = t} =
        compactMass ρ := by
      refine le_antisymm ?_ ?_
      · refine csSup_le hne_s ?_
        rintro _ ⟨b, hb0, hb1, rfl⟩
        exact (Complex.re_le_norm (φ_E b)).trans
          (((WeakDual.toStrongDual φ_E).le_opNorm b).trans
            ((mul_le_of_le_one_right (norm_nonneg _) hb1).trans hφE_norm.le))
      · have hre := Complex.continuous_re.continuousAt.tendsto.comp hφE_lim'
        refine le_of_tendsto hre ?_
        filter_upwards [hlE.eventually_nonneg, hlE.eventually_norm] with f hf0 hf1
        exact le_csSup ⟨compactMass ρ, by
          rintro _ ⟨b, _, hb1, rfl⟩
          exact (Complex.re_le_norm (φ_E b)).trans
            (((WeakDual.toStrongDual φ_E).le_opNorm b).trans
              ((mul_le_of_le_one_right (norm_nonneg _) hb1).trans hφE_norm.le))⟩
          ⟨f, hf0, hf1, rfl⟩
    obtain ⟨t₀, ⟨b, hb0, hb1, rfl⟩, ht₀⟩ :=
      exists_lt_of_lt_csSup hne_s (hsup_eq.symm ▸ sub_lt_self (compactMass ρ) (half_pos hε))
    have hb_le1 : (liftCompactIdealSubmodule E b : UnitizedCompact) ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _
        (Unitization.inr_nonneg_iff.mpr (liftCompactIdealSubmodule_nonneg E hb0))).mp
        (by simpa [Unitization.norm_inr] using (liftCompactIdealSubmodule_norm_le E b).trans hb1)
    have hmul_b : Tendsto (fun f : CompactIdeal E ↦ f * b * f) lE (𝓝 b) := by
      have h1b : Tendsto (fun f : CompactIdeal E ↦ f * b) lE (𝓝 b) := hlE.tendsto_mul_right b
      have h1_sub : Tendsto (fun f : CompactIdeal E ↦ f * b - b) lE (𝓝 0) := by
        rw [← sub_self b]; exact h1b.sub_const b
      have hdiff : Tendsto (fun f : CompactIdeal E ↦ (f * b) * f - b * f) lE (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1_zero := tendsto_zero_iff_norm_tendsto_zero.mp h1_sub
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1_zero
        filter_upwards [hlE.eventually_norm] with f hf1
        rw [← sub_mul]
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hf1)
      have hsum := hdiff.add (hlE.tendsto_mul_left b)
      rw [zero_add] at hsum
      exact hsum.congr fun f ↦ sub_add_cancel (f * b * f) (b * f)
    have hφ_b : Tendsto (fun f : CompactIdeal E ↦ φ_E (f * b * f)) lE (𝓝 (φ_E b)) :=
      ((WeakDual.toStrongDual φ_E).continuous.tendsto _).comp hmul_b
    have h_ev_b := Metric.tendsto_nhds.mp hφ_b (ε / 2) (half_pos hε)
    filter_upwards [hlE.eventually_nonneg, hlE.eventually_norm, h_ev_b] with f hf0 hf1 hb_close
    have hef0 : 0 ≤ liftCompactIdealSubmodule E f := liftCompactIdealSubmodule_nonneg E hf0
    have hef_sa : IsSelfAdjoint (liftCompactIdealSubmodule E f : UnitizedCompact) :=
      (Unitization.inr_nonneg_iff.mpr hef0).isSelfAdjoint
    have hef_le1 : (liftCompactIdealSubmodule E f : UnitizedCompact) ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ (Unitization.inr_nonneg_iff.mpr hef0)).mp
        (by simpa [Unitization.norm_inr] using (liftCompactIdealSubmodule_norm_le E f).trans hf1)
    have hconj_b : ((liftCompactIdealSubmodule E (f * b * f) : CompactIdeal H) : UnitizedCompact) ≤
        ((liftCompactIdealSubmodule E (f * f) : CompactIdeal H) : UnitizedCompact) := by
      rw [liftCompactIdealSubmodule_mul, liftCompactIdealSubmodule_mul,
        liftCompactIdealSubmodule_mul,
        Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_mul]
      have h := star_conj_le_of_le hb_le1 (liftCompactIdealSubmodule E f : UnitizedCompact)
      rwa [hef_sa.star_eq, mul_one] at h
    have hconj_1 : ((liftCompactIdealSubmodule E (f * f) : CompactIdeal H) : UnitizedCompact) ≤
        (liftCompactIdealSubmodule E f : UnitizedCompact) := by
      rw [liftCompactIdealSubmodule_mul, Unitization.inr_mul]
      let u_f : UnitizedCompact := (liftCompactIdealSubmodule E f : UnitizedCompact)
      have hsqrt_sa : IsSelfAdjoint (CFC.sqrt u_f) := (CFC.sqrt_nonneg _).isSelfAdjoint
      have hsqrt_mul : CFC.sqrt u_f * CFC.sqrt u_f = u_f :=
        CFC.sqrt_mul_sqrt_self _ (Unitization.inr_nonneg_iff.mpr hef0)
      have h := star_conj_le_of_le hef_le1 (CFC.sqrt u_f)
      rw [hsqrt_sa.star_eq, mul_one, hsqrt_mul] at h
      have hmul4 : CFC.sqrt u_f * u_f * CFC.sqrt u_f = u_f * u_f := by
        calc CFC.sqrt u_f * u_f * CFC.sqrt u_f
          _ = CFC.sqrt u_f * (CFC.sqrt u_f * CFC.sqrt u_f) * CFC.sqrt u_f := by
                nth_rw 2 [← hsqrt_mul]
          _ = (CFC.sqrt u_f * CFC.sqrt u_f) * (CFC.sqrt u_f * CFC.sqrt u_f) := by
                simp only [mul_assoc]
          _ = u_f * u_f := by rw [hsqrt_mul]
      rwa [hmul4] at h
    have hdiff_nn : 0 ≤ φ_E f - φ_E (f * f) := by
      have hnn := TauCeti.map_nonneg_of_mem_stateSpace hρ (sub_nonneg.mpr hconj_1)
      change 0 ≤ ρ.toLinearMap
        ((liftCompactIdealSubmodule E f : UnitizedCompact) -
          ((liftCompactIdealSubmodule E (f * f) : CompactIdeal H) : UnitizedCompact)) at hnn
      rw [map_sub] at hnn
      exact hnn
    have hre1 : (φ_E (f * b * f)).re ≤ (φ_E (f * f)).re := by
      have hnn := TauCeti.map_nonneg_of_mem_stateSpace hρ (sub_nonneg.mpr hconj_b)
      have hre := (Complex.nonneg_iff.mp hnn).1
      change (ρ.toLinearMap
        (((liftCompactIdealSubmodule E (f * f) : CompactIdeal H) : UnitizedCompact) -
          ((liftCompactIdealSubmodule E (f * b * f) : CompactIdeal H) :
            UnitizedCompact))).re ≥ 0 at hre
      rw [map_sub, Complex.sub_re] at hre
      change (φ_E (f * f)).re - (φ_E (f * b * f)).re ≥ 0 at hre
      linarith
    have hre2 : (φ_E (f * f)).re ≤ compactMass ρ := by
      have hre := (Complex.nonneg_iff.mp hdiff_nn).1
      rw [Complex.sub_re, sub_nonneg] at hre
      exact hre.trans (le_csSup (compactMass_bddAbove hρ)
        ⟨liftCompactIdealSubmodule E f, hef0,
          (liftCompactIdealSubmodule_norm_le E f).trans hf1, rfl⟩)
    have hb_re_diff : |(φ_E (f * b * f)).re - (φ_E b).re| < ε / 2 := by
      have h1 : ‖(WeakDual.toStrongDual φ_E) (f * b * f) -
          (WeakDual.toStrongDual φ_E) b‖ < ε / 2 := by
        simpa only [dist_eq_norm, WeakDual.toStrongDual_apply] using hb_close
      exact (Complex.abs_re_le_norm _).trans_lt h1
    have hnorm_eq :
        ‖ρ ((liftCompactIdealSubmodule E (f * f) : CompactIdeal H) : UnitizedCompact) -
          ((compactMass ρ : ℝ) : ℂ)‖ =
        |((φ_E (f * f)).re - compactMass ρ)| := by
      have hsub_sa :
          (ρ ((liftCompactIdealSubmodule E (f * f) : CompactIdeal H) : UnitizedCompact) -
            ((compactMass ρ : ℝ) : ℂ)).im = 0 := by
        have hff0 : (0 : CompactIdeal E) ≤ f * f := by
          nth_rw 1 [← hf0.isSelfAdjoint.star_eq]
          exact star_mul_self_nonneg f
        have hnn_ff := TauCeti.map_nonneg_of_mem_stateSpace hρ
          (Unitization.inr_nonneg_iff.mpr (liftCompactIdealSubmodule_nonneg E hff0))
        rw [Complex.sub_im, (Complex.nonneg_iff.mp hnn_ff).2, Complex.ofReal_im, sub_zero]
      rw [← Complex.re_add_im
          (ρ ((liftCompactIdealSubmodule E (f * f) : CompactIdeal H) : UnitizedCompact) -
            ((compactMass ρ : ℝ) : ℂ)),
        hsub_sa, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
        Complex.sub_re, Complex.ofReal_re]
      rfl
    rw [dist_eq_norm, hnorm_eq, abs_lt]
    constructor <;> linarith [abs_lt.mp hb_re_diff]
  refine h2.congr' (Eventually.of_forall fun f ↦ ?_)
  rw [liftCompactIdealSubmodule_mul, ← compactPartState_inr]

private lemma mem_closure_numericalRange_of_compactPartState
    (hH : ¬ FiniteDimensional ℂ H)
    {ρ : WeakDual ℂ (UnitizedCompact)} (hρ : ρ ∈ TauCeti.stateSpace (UnitizedCompact))
    {x y : UnitizedCompact} (hx_norm : ‖x‖ = 1)
    (hu_x : compactPartState ρ (star x * x) = ((compactMass ρ : ℝ) : ℂ))
    (hr_pos : 0 < compactMass ρ)
    {E : Submodule ℂ H} [CompleteSpace E] [Nontrivial E]
    (hE_orth_le : Eᗮ ≤ (LinearMap.ker (((1 : H →L[ℂ] H) -
      star (unitizationCompactHom x) * unitizationCompactHom x).toLinearMap))ᗮ) :
    let S_E : E →L[ℂ] E := E.subtypeL.adjoint ∘L
      (star (unitizationCompactHom x) * unitizationCompactHom y) ∘L E.subtypeL
    ((compactMass ρ)⁻¹ : ℝ) • compactPartState ρ (star x * y) ∈ closure S_E.numericalRange := by
  intro S_E
  let z₀ : ℂ := ((compactMass ρ)⁻¹ : ℝ) • compactPartState ρ (star x * y)
  by_contra hz₀
  let W : Set ℂ := closure S_E.numericalRange
  have hW_ne : W.Nonempty := (S_E.numericalRange_nonempty).closure
  have hW_closed : IsClosed W := isClosed_closure
  have hW_conv : Convex ℝ W := (ContinuousLinearMap.convex_numericalRange S_E).closure
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hW_ne hW_closed.isComplete hW_conv z₀
  have hdiff_ne : z₀ - w₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h] at hw₀_mem
    exact hz₀ hw₀_mem
  have hdiff_pos : 0 < ‖z₀ - w₀‖ := norm_pos_iff.mpr hdiff_ne
  let α : ℂ := ((‖z₀ - w₀‖ : ℝ)⁻¹ : ℝ) • (z₀ - w₀)
  have hsep : ∀ w ∈ W, (star α * w).re ≤ (star α * w₀).re := by
    intro w hw
    have hinner := (norm_eq_iInf_iff_real_inner_le_zero hW_conv hw₀_mem).mp hw₀_min w hw
    have hre1 : (star (z₀ - w₀) * (w - w₀)).re ≤ 0 := by
      simpa [RCLike.inner_apply, mul_comm] using hinner
    have hα_eq : star α * (w - w₀) =
        ((‖z₀ - w₀‖⁻¹ : ℝ) : ℂ) * (star (z₀ - w₀) * (w - w₀)) := by
      dsimp [α]; rw [map_mul, Complex.conj_ofReal]; ring
    have hre2 : (star α * (w - w₀)).re ≤ 0 := by
      rw [hα_eq, Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hdiff_pos.le) hre1
    rw [mul_sub, Complex.sub_re, sub_nonpos] at hre2
    exact hre2
  have hstrict : (star α * w₀).re < (star α * z₀).re := by
    have hval : star α * (z₀ - w₀) = ((‖z₀ - w₀‖ : ℝ) : ℂ) := by
      dsimp [α]
      rw [map_mul, Complex.conj_ofReal, mul_assoc,
        mul_comm ((starRingEnd ℂ) (z₀ - w₀)) (z₀ - w₀), RCLike.mul_conj,
        sq, ← mul_assoc]
      have h_inv : ((‖z₀ - w₀‖⁻¹ : ℝ) : ℂ) * ((‖z₀ - w₀‖ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hdiff_pos.ne', Complex.ofReal_one]
      calc ((‖z₀ - w₀‖⁻¹ : ℝ) : ℂ) * ((‖z₀ - w₀‖ : ℝ) : ℂ) * ((‖z₀ - w₀‖ : ℝ) : ℂ)
          = 1 * ((‖z₀ - w₀‖ : ℝ) : ℂ) := congrArg (· * ((‖z₀ - w₀‖ : ℝ) : ℂ)) h_inv
        _ = ((‖z₀ - w₀‖ : ℝ) : ℂ) := one_mul _
    have hre : (star α * (z₀ - w₀)).re = ‖z₀ - w₀‖ := by rw [hval, Complex.ofReal_re]
    rw [mul_sub, Complex.sub_re] at hre
    linarith
  let m : ℝ := (star α * w₀).re
  let H_op : E →L[ℂ] E := (2⁻¹ : ℂ) • (star α • S_E + α • star S_E)
  have hH_sa : IsSelfAdjoint H_op := by
    rw [IsSelfAdjoint]
    change star ((2⁻¹ : ℂ) • (star α • S_E + α • star S_E)) = _
    have hα_star : star (star α) = α := star_star α
    rw [star_smul, star_add, star_smul, hα_star, star_smul, star_star S_E, add_comm]
    congr 1
    rw [star_inv₀, Complex.star_def, Complex.conj_ofNat]
  have hH_le : H_op ≤ (m : ℂ) • (1 : E →L[ℂ] E) := by
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff_complex]
    intro u
    have hm_sa : IsSelfAdjoint ((m : ℂ) • (1 : E →L[ℂ] E)) := by
      rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
    refine ⟨(hm_sa.sub hH_sa).isSymmetric.coe_re_inner_apply_self u, ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let u₁ : E := ((‖u‖ : ℂ)⁻¹) • u
      have hu₁_norm : ‖u₁‖ = 1 := by
        dsimp [u₁]
        have hu_coe_ne : ‖(u : H)‖ ≠ 0 := hu_pos.ne'
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hu_coe_ne]
      have hu₁_mem : ⟪u₁, S_E u₁⟫_ℂ ∈ W :=
        subset_closure (S_E.inner_apply_self_mem_numericalRange hu₁_norm)
      have hquad : (⟪u₁, H_op u₁⟫_ℂ).re = (star α * ⟪u₁, S_E u₁⟫_ℂ).re := by
        change (⟪u₁, ((2⁻¹ : ℂ) • (star α • S_E + α • star S_E)) u₁⟫_ℂ).re =
          (star α * ⟪u₁, S_E u₁⟫_ℂ).re
        rw [smul_apply, add_apply, smul_apply, smul_apply,
          inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
          ContinuousLinearMap.star_eq_adjoint S_E,
          ContinuousLinearMap.adjoint_inner_right S_E,
          ← inner_conj_symm (S_E u₁) u₁]
        have hsum : star α * ⟪u₁, S_E u₁⟫_ℂ + α * starRingEnd ℂ ⟪u₁, S_E u₁⟫_ℂ =
            ((2 * (star α * ⟪u₁, S_E u₁⟫_ℂ).re : ℝ) : ℂ) := by
          have hst : α * starRingEnd ℂ ⟪u₁, S_E u₁⟫_ℂ =
              star (star α * ⟪u₁, S_E u₁⟫_ℂ) := by
            rw [star_mul, star_star, mul_comm]; rfl
          rw [hst, Complex.star_def, Complex.add_conj]
        rw [hsum]
        norm_num [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hle1 : (⟪u₁, H_op u₁⟫_ℂ).re ≤ m := hquad ▸ hsep _ hu₁_mem
      have hscale : (⟪u, ((m : ℂ) • (1 : E →L[ℂ] E) - H_op) u⟫_ℂ).re =
          ‖u‖ ^ 2 * (m - (⟪u₁, H_op u₁⟫_ℂ).re) := by
        have hu_eq : u = ((‖u‖ : ℝ) : ℂ) • u₁ := by
          rw [show u₁ = ((‖u‖ : ℂ)⁻¹) • u from rfl, smul_smul,
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu_pos.ne'), one_smul]
        have h_u1_inner : ⟪u₁, ((m : ℂ) • (1 : E →L[ℂ] E) - H_op) u₁⟫_ℂ =
            (m : ℂ) - ⟪u₁, H_op u₁⟫_ℂ := by
          rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
            inner_self_eq_norm_sq_to_K, hu₁_norm]
          norm_num
        have hinner_u : ⟪u, ((m : ℂ) • (1 : E →L[ℂ] E) - H_op) u⟫_ℂ =
            (starRingEnd ℂ ((‖u‖ : ℝ) : ℂ) * ((‖u‖ : ℝ) : ℂ)) *
              ⟪u₁, ((m : ℂ) • (1 : E →L[ℂ] E) - H_op) u₁⟫_ℂ := by
          calc ⟪u, ((m : ℂ) • (1 : E →L[ℂ] E) - H_op) u⟫_ℂ
              = ⟪((‖u‖ : ℝ) : ℂ) • u₁,
                  ((m : ℂ) • (1 : E →L[ℂ] E) - H_op) (((‖u‖ : ℝ) : ℂ) • u₁)⟫_ℂ :=
                congrArg₂ (inner ℂ) hu_eq (congrArg _ hu_eq)
            _ = ⟪((‖u‖ : ℝ) : ℂ) • u₁,
                  ((‖u‖ : ℝ) : ℂ) • (((m : ℂ) • (1 : E →L[ℂ] E) - H_op) u₁)⟫_ℂ := by
                rw [map_smul]
            _ = (starRingEnd ℂ ((‖u‖ : ℝ) : ℂ) * ((‖u‖ : ℝ) : ℂ)) *
                  ⟪u₁, ((m : ℂ) • (1 : E →L[ℂ] E) - H_op) u₁⟫_ℂ := by
                rw [inner_smul_left, inner_smul_right, mul_assoc]
        rw [hinner_u, h_u1_inner, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
          zero_mul, sub_zero]
      change 0 ≤ (⟪((m : ℂ) • (1 : E →L[ℂ] E) - H_op) u, u⟫_ℂ).re
      rw [← inner_conj_symm, Complex.conj_re, hscale]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hle1)
  let z_alg : UnitizedCompact := (2⁻¹ : ℂ) • (star α • (star x * y) + α • (star y * x))
  let P_E : H →L[ℂ] H := E.starProjection
  have hPE_sa : IsSelfAdjoint P_E :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Submodule.starProjection_isSymmetric E)
  have hPE_adj : P_E.adjoint = P_E := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hPE_sa
  have hPE_id : P_E + Eᗮ.starProjection = 1 := by
    have hQ_adj : (Eᗮ.starProjection).adjoint = Eᗮ.starProjection := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
        (Submodule.starProjection_isSymmetric Eᗮ)
    ext v
    rw [add_apply, one_apply_eq_self]
    apply ext_inner_left ℂ
    intro w
    have horth : Eᗮ.starProjection (w - P_E w) = w - P_E w :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.sub_starProjection_mem_orthogonal w)
    have hzero : ⟪P_E w, Eᗮ.starProjection v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal E (Eᗮ.starProjection v)).mp (Eᗮ.starProjection_apply_mem v)
        (P_E w) (E.starProjection_apply_mem w)
    have hw_split : w = P_E w + (w - P_E w) := (add_sub_cancel (P_E w) w).symm
    calc ⟪w, P_E v + Eᗮ.starProjection v⟫_ℂ
        = ⟪w, P_E v⟫_ℂ + ⟪w, Eᗮ.starProjection v⟫_ℂ := inner_add_right w _ _
      _ = ⟪P_E w, v⟫_ℂ + ⟪P_E w + (w - P_E w), Eᗮ.starProjection v⟫_ℂ := by
          rw [← hPE_adj, ContinuousLinearMap.adjoint_inner_right, hPE_adj]; nth_rw 2 [hw_split]
      _ = ⟪P_E w, v⟫_ℂ + (⟪P_E w, Eᗮ.starProjection v⟫_ℂ +
            ⟪w - P_E w, Eᗮ.starProjection v⟫_ℂ) := by
          rw [inner_add_left]
      _ = ⟪P_E w, v⟫_ℂ + ⟪Eᗮ.starProjection (w - P_E w), v⟫_ℂ := by
          rw [hzero, zero_add, ← hQ_adj, ContinuousLinearMap.adjoint_inner_right, hQ_adj]
      _ = ⟪P_E w + (w - P_E w), v⟫_ℂ := by rw [horth, inner_add_left]
      _ = ⟪w, v⟫_ℂ := by rw [← hw_split]
  have h_ambient_le : P_E * unitizationCompactHom z_alg * P_E ≤ (m : ℂ) • P_E := by
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff_complex]
    intro v
    have hsym : IsSelfAdjoint ((m : ℂ) • P_E - P_E * unitizationCompactHom z_alg * P_E) := by
      have hz_sa : IsSelfAdjoint (unitizationCompactHom z_alg) := by
        rw [IsSelfAdjoint, ← map_star]; congr 1
        change star ((2⁻¹ : ℂ) • (star α • (star x * y) + α • (star y * x))) =
          (2⁻¹ : ℂ) • (star α • (star x * y) + α • (star y * x))
        have hα_star : star (star α) = α := star_star α
        rw [star_smul, star_add, star_smul, hα_star, star_smul, star_mul, star_mul,
          star_star, star_star, add_comm]
        congr 1
        rw [star_inv₀, Complex.star_def, Complex.conj_ofNat]
      rw [IsSelfAdjoint, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal,
        hPE_sa.star_eq, star_mul, star_mul, hPE_sa.star_eq, hz_sa.star_eq, mul_assoc]
    refine ⟨hsym.isSymmetric.coe_re_inner_apply_self v, ?_⟩
    let u_E : E := E.subtypeL.adjoint v
    have hPEv : P_E v = (u_E : H) := by
      apply ext_inner_left ℂ
      intro w
      let w_E : E := ⟨P_E w, E.starProjection_apply_mem w⟩
      calc ⟪w, P_E v⟫_ℂ
          = ⟪P_E w, v⟫_ℂ := by
              rw [← hPE_adj, ContinuousLinearMap.adjoint_inner_right, hPE_adj]
        _ = ⟪E.subtypeL w_E, v⟫_ℂ := rfl
        _ = ⟪w_E, u_E⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right E.subtypeL w_E v).symm
        _ = ⟪P_E w, (u_E : H)⟫_ℂ := rfl
        _ = ⟪w, P_E (u_E : H)⟫_ℂ := by
              rw [← hPE_adj, ContinuousLinearMap.adjoint_inner_right, hPE_adj]
        _ = ⟪w, (u_E : H)⟫_ℂ := by rw [Submodule.starProjection_eq_self_iff.mpr u_E.2]
    have hinner_eq : ⟪v, ((m : ℂ) • P_E - P_E * unitizationCompactHom z_alg * P_E) v⟫_ℂ =
        ⟪u_E, ((m : ℂ) • (1 : E →L[ℂ] E) - H_op) u_E⟫_ℂ := by
      have h1 : ⟪v, ((m : ℂ) • P_E) v⟫_ℂ = ⟪u_E, ((m : ℂ) • (1 : E →L[ℂ] E)) u_E⟫_ℂ := by
        rw [smul_apply, inner_smul_right, hPEv, smul_apply, one_apply_eq_self,
          inner_smul_right, Submodule.coe_inner]
        congr 1
        calc ⟪v, (u_E : H)⟫_ℂ = ⟪v, P_E v⟫_ℂ := by rw [hPEv]
          _ = ⟪v, (P_E * P_E) v⟫_ℂ := by rw [E.isIdempotentElem_starProjection.eq]
          _ = ⟪v, P_E (P_E v)⟫_ℂ := rfl
          _ = ⟪P_E v, P_E v⟫_ℂ := by
                rw [← hPE_adj, ContinuousLinearMap.adjoint_inner_right, hPE_adj]
          _ = ⟪(u_E : H), (u_E : H)⟫_ℂ := by rw [hPEv]
      have h2 : ⟪v, (P_E * unitizationCompactHom z_alg * P_E) v⟫_ℂ = ⟪u_E, H_op u_E⟫_ℂ := by
        change ⟪v, P_E ((unitizationCompactHom z_alg) (P_E v))⟫_ℂ = ⟪u_E, H_op u_E⟫_ℂ
        rw [← hPE_adj, ContinuousLinearMap.adjoint_inner_right, hPE_adj, hPEv]
        have hz_eq : unitizationCompactHom z_alg = (2⁻¹ : ℂ) •
            (star α • (star (unitizationCompactHom x) * unitizationCompactHom y) +
             α • (star (unitizationCompactHom y) * unitizationCompactHom x)) := by
          change unitizationCompactHom
            ((2⁻¹ : ℂ) • (star α • (star x * y) + α • (star y * x))) = _
          rw [map_smul, map_add, map_smul, map_smul, map_mul, map_mul, map_star, map_star]
        rw [hz_eq]
        have h_adj : ContinuousLinearMap.adjoint
            (star (unitizationCompactHom x) * unitizationCompactHom y) =
            star (unitizationCompactHom y) * unitizationCompactHom x := by
          rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star]
        change ⟪(u_E : H), ((2⁻¹ : ℂ) •
            (star α • (star (unitizationCompactHom x) * unitizationCompactHom y) +
             α • (star (unitizationCompactHom y) * unitizationCompactHom x))) (u_E : H)⟫_ℂ =
          ⟪u_E, ((2⁻¹ : ℂ) • (star α • S_E + α • star S_E)) u_E⟫_ℂ
        simp only [smul_apply, add_apply, inner_add_right, inner_smul_right]
        congr 1; congr 1
        · congr 1
          change ⟪E.subtypeL u_E,
              ((star (unitizationCompactHom x) * unitizationCompactHom y) ∘L E.subtypeL) u_E⟫_ℂ =
            ⟪u_E, S_E u_E⟫_ℂ
          rw [← ContinuousLinearMap.adjoint_inner_right]; rfl
        · congr 1
          rw [ContinuousLinearMap.star_eq_adjoint S_E,
            ContinuousLinearMap.adjoint_inner_right S_E]
          change ⟪(u_E : H),
              (star (unitizationCompactHom y) * unitizationCompactHom x) (u_E : H)⟫_ℂ =
            ⟪(E.subtypeL.adjoint ∘L (star (unitizationCompactHom x) * unitizationCompactHom y) ∘L
              E.subtypeL) u_E, u_E⟫_ℂ
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            Submodule.subtypeL_apply, ContinuousLinearMap.adjoint_inner_left,
            Submodule.subtypeL_apply, ← h_adj, ContinuousLinearMap.adjoint_inner_right]
      rw [sub_apply, inner_sub_right, sub_apply, inner_sub_right, h1, h2]
    change 0 ≤ (⟪((m : ℂ) • P_E - P_E * unitizationCompactHom z_alg * P_E) v, v⟫_ℂ).re
    rw [← inner_conj_symm, Complex.conj_re, hinner_eq]
    have hpos :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hH_le)).inner_nonneg_right u_E
    exact (Complex.nonneg_iff.mp hpos).1
  let Q : H →L[ℂ] H := Eᗮ.starProjection
  let K : CompactIdeal H := z_alg.snd
  let KQ : CompactIdeal H := ⟨K.toCLM * Q,
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right _ Q K.mem_ideal⟩
  let QK : CompactIdeal H := ⟨Q * K.toCLM,
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_left Q _ K.mem_ideal⟩
  let QKQ : CompactIdeal H := ⟨Q * K.toCLM * Q,
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right _ Q QK.mem_ideal⟩
  let PKP : CompactIdeal H := ⟨P_E * K.toCLM * P_E,
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right _ P_E
      ((ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_left P_E _ K.mem_ideal)⟩
  have hK_split : (K : UnitizedCompact) =
      (PKP : UnitizedCompact) + (KQ : UnitizedCompact) +
        (QK : UnitizedCompact) - (QKQ : UnitizedCompact) := by
    apply (injective_unitizationCompactHom hH)
    rw [map_sub, map_add, map_add]
    ext v
    have hPQ : P_E = 1 - Q := eq_sub_of_add_eq hPE_id
    change (unitizationCompactHom (K : UnitizedCompact)) v =
      (unitizationCompactHom (PKP : UnitizedCompact) +
        unitizationCompactHom (KQ : UnitizedCompact) +
        unitizationCompactHom (QK : UnitizedCompact) -
        unitizationCompactHom (QKQ : UnitizedCompact)) v
    simp only [unitizationCompactHom_apply, Unitization.fst_inr, zero_smul, zero_add,
      Unitization.snd_inr]
    change K.toCLM v =
      (P_E * K.toCLM * P_E + K.toCLM * Q + Q * K.toCLM - Q * K.toCLM * Q) v
    have hop : K.toCLM = P_E * K.toCLM * P_E + K.toCLM * Q + Q * K.toCLM - Q * K.toCLM * Q := by
      rw [hPQ]; noncomm_ring
    conv_lhs => rw [hop]
  have hKQ0 :=
    (compactPartState_mul_proj_eq_zero_of_mem_orthogonal hH hρ hx_norm hu_x hE_orth_le K).1
  have hQK0 :=
    (compactPartState_mul_proj_eq_zero_of_mem_orthogonal hH hρ hx_norm hu_x hE_orth_le K).2
  have hQKQ0 :=
    (compactPartState_mul_proj_eq_zero_of_mem_orthogonal hH hρ hx_norm hu_x hE_orth_le QK).1
  have hu_K_eq : compactPartState ρ (K : UnitizedCompact) =
      compactPartState ρ (PKP : UnitizedCompact) := by
    rw [hK_split]
    change (compactPartState ρ).toLinearMap _ = _
    rw [map_sub, map_add, map_add]
    change compactPartState ρ (PKP : UnitizedCompact) + compactPartState ρ (KQ : UnitizedCompact) +
      compactPartState ρ (QK : UnitizedCompact) - compactPartState ρ (QKQ : UnitizedCompact) = _
    rw [hKQ0, hQK0, hQKQ0, add_zero, add_zero, sub_zero]
  let liftE := liftCompactIdealSubmodule (H := H) E
  let lE := CStarAlgebra.approximateUnit (CompactIdeal E)
  have hlE := CStarAlgebra.increasingApproximateUnit (CompactIdeal E)
  have hneE := hlE.neBot
  have h_app_ineq (f : CompactIdeal E) (hf0 : 0 ≤ f) :
      (z_alg.fst *
        compactPartState ρ ((liftE f * liftE f : CompactIdeal H) : UnitizedCompact) +
        compactPartState ρ ((liftE f * K * liftE f : CompactIdeal H) : UnitizedCompact)).re ≤
      m * (compactPartState ρ ((liftE f * liftE f : CompactIdeal H) : UnitizedCompact)).re := by
    let ef : CompactIdeal H := liftE f
    have hef0 : 0 ≤ ef := liftCompactIdealSubmodule_nonneg E hf0
    have h_alg_le : z_alg.fst • ((ef * ef : CompactIdeal H) : UnitizedCompact) +
        ((ef * K * ef : CompactIdeal H) : UnitizedCompact) ≤
        (m : ℂ) • ((ef * ef : CompactIdeal H) : UnitizedCompact) := by
      rw [← sub_nonneg]
      let D_comp : CompactIdeal H :=
        (m : ℂ) • (ef * ef) - (z_alg.fst • (ef * ef) + ef * K * ef)
      have hD_eq : (m : ℂ) • ((ef * ef : CompactIdeal H) : UnitizedCompact) -
          (z_alg.fst • ((ef * ef : CompactIdeal H) : UnitizedCompact) +
            ((ef * K * ef : CompactIdeal H) : UnitizedCompact)) =
          (D_comp : UnitizedCompact) := by
        rw [← Unitization.inr_smul, ← Unitization.inr_smul, ← Unitization.inr_add,
          ← Unitization.inr_sub]
      rw [hD_eq, Unitization.inr_nonneg_iff]
      change (0 : H →L[ℂ] H) ≤ D_comp.toCLM
      have hef_sa : IsSelfAdjoint ef.toCLM :=
        (show (0 : H →L[ℂ] H) ≤ ef.toCLM from hef0).isSelfAdjoint
      have hconj := star_conj_le_of_le h_ambient_le ef.toCLM
      rw [hef_sa.star_eq] at hconj
      have hlhs : ef.toCLM * (P_E * unitizationCompactHom z_alg * P_E) * ef.toCLM =
          z_alg.fst • (ef.toCLM * ef.toCLM) + ef.toCLM * K.toCLM * ef.toCLM := by
        have h1 : ef.toCLM * (P_E * unitizationCompactHom z_alg * P_E) * ef.toCLM =
            (ef.toCLM * P_E) * unitizationCompactHom z_alg * (P_E * ef.toCLM) := by
          simp only [mul_assoc]
        rw [h1, liftCompactIdealSubmodule_mul_starProjection E f,
          starProjection_mul_liftCompactIdealSubmodule E f,
          unitizationCompactHom_apply, mul_add, add_mul,
          mul_smul_comm, smul_mul_assoc, mul_one]
      have hrhs : ef.toCLM * ((m : ℂ) • P_E) * ef.toCLM =
          (m : ℂ) • (ef.toCLM * ef.toCLM) := by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc,
          starProjection_mul_liftCompactIdealSubmodule E f]
      rw [hlhs, hrhs] at hconj
      exact sub_nonneg.mpr hconj
    have hpos := (Complex.nonneg_iff.mp (compactPartState_nonneg hρ (sub_nonneg.mpr h_alg_le))).1
    change 0 ≤ ((compactPartState ρ).toLinearMap _).re at hpos
    rw [map_sub, map_add, map_smul, map_smul] at hpos
    change 0 ≤ ((m : ℂ) * compactPartState ρ ((ef * ef : CompactIdeal H) : UnitizedCompact) -
      (z_alg.fst * compactPartState ρ ((ef * ef : CompactIdeal H) : UnitizedCompact) +
        compactPartState ρ ((ef * K * ef : CompactIdeal H) : UnitizedCompact))).re at hpos
    rw [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] at hpos
    exact hpos
  let K_E : CompactIdeal E :=
    ⟨E.subtypeL.adjoint ∘L K.toCLM ∘L E.subtypeL,
      ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
        (((ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp K.mem_ideal).comp_clm
          E.subtypeL).clm_comp E.subtypeL.adjoint)⟩
  have h_liftE_KE : liftE K_E = PKP := by
    refine CompactIdealCarrier.ext (ContinuousLinearMap.ext fun v ↦ ?_)
    change (E.subtypeL ∘L (E.subtypeL.adjoint ∘L K.toCLM ∘L E.subtypeL) ∘L E.subtypeL.adjoint) v =
      (P_E * K.toCLM * P_E) v
    dsimp [P_E]
    rw [← subtypeL_comp_subtypeL_adjoint E]
    rfl
  have h_liftE_fKEf (f : CompactIdeal E) : liftE (f * K_E * f) = liftE f * K * liftE f := by
    ext v
    change (E.subtypeL ∘L (f.toCLM * K_E.toCLM * f.toCLM) ∘L E.subtypeL.adjoint) v =
      ((liftE f).toCLM * K.toCLM * (liftE f).toCLM) v
    simp only [liftE, liftCompactIdealSubmodule, K_E, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply]
  have hmul_PKP : Tendsto (fun f : CompactIdeal E ↦ liftE f * K * liftE f) lE (𝓝 PKP) := by
    have h1 : Tendsto (fun f : CompactIdeal E ↦ f * K_E) lE (𝓝 K_E) := hlE.tendsto_mul_right K_E
    have hdiff : Tendsto (fun f : CompactIdeal E ↦ (f * K_E) * f - K_E * f) lE (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1_zero := tendsto_zero_iff_norm_tendsto_zero.mp (sub_self K_E ▸ h1.sub_const K_E)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1_zero
      filter_upwards [hlE.eventually_norm] with f hf1
      rw [← sub_mul]
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hf1)
    have hsum := hdiff.add (hlE.tendsto_mul_left K_E)
    rw [zero_add] at hsum
    have hKE_tend : Tendsto (fun f : CompactIdeal E ↦ f * K_E * f) lE (𝓝 K_E) :=
      hsum.congr fun f ↦ sub_add_cancel _ _
    have hcomp : Tendsto (fun f : CompactIdeal E ↦ liftE (f * K_E * f)) lE (𝓝 (liftE K_E)) :=
      (continuous_liftCompactIdealSubmodule E).continuousAt.tendsto.comp hKE_tend
    rw [h_liftE_KE] at hcomp
    exact hcomp.congr fun f ↦ h_liftE_fKEf f
  have hlim_PKP : Tendsto (fun f : CompactIdeal E ↦
      compactPartState ρ ((liftE f * K * liftE f : CompactIdeal H) : UnitizedCompact)) lE
      (𝓝 (compactPartState ρ (PKP : UnitizedCompact))) :=
    ((WeakDual.toStrongDual (compactPartState ρ)).continuous.tendsto _).comp
      (Unitization.continuous_inr.continuousAt.tendsto.comp hmul_PKP)
  have hlim_ee := tendsto_compactPartState_liftCompactIdealSubmodule_sq
    hH hρ hx_norm hu_x hE_orth_le
  have hlim_lhs : Tendsto (fun f : CompactIdeal E ↦
      (z_alg.fst *
        compactPartState ρ ((liftE f * liftE f : CompactIdeal H) : UnitizedCompact) +
        compactPartState ρ ((liftE f * K * liftE f : CompactIdeal H) : UnitizedCompact)).re) lE
      (𝓝 (z_alg.fst * ((compactMass ρ : ℝ) : ℂ) +
        compactPartState ρ (PKP : UnitizedCompact)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp ((hlim_ee.const_mul z_alg.fst).add hlim_PKP)
  have hlim_rhs : Tendsto (fun f : CompactIdeal E ↦
      m * (compactPartState ρ ((liftE f * liftE f : CompactIdeal H) : UnitizedCompact)).re) lE
      (𝓝 (m * (((compactMass ρ : ℝ) : ℂ)).re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hlim_ee).const_mul m
  have hlim_le : (z_alg.fst * ((compactMass ρ : ℝ) : ℂ) +
      compactPartState ρ (PKP : UnitizedCompact)).re ≤
      m * (((compactMass ρ : ℝ) : ℂ)).re :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (hlE.eventually_nonneg.mono fun f hf0 ↦ h_app_ineq f hf0)
  rw [← hu_K_eq] at hlim_le
  have hz_alg_val : compactPartState ρ z_alg =
      z_alg.fst * ((compactMass ρ : ℝ) : ℂ) + compactPartState ρ (K : UnitizedCompact) := by
    have hz_split : z_alg = z_alg.fst • (1 : UnitizedCompact) + (K : UnitizedCompact) :=
      Unitization.ext (by simp) (by simp [K])
    conv_lhs => rw [hz_split]
    change (compactPartState ρ).toLinearMap _ = _
    rw [map_add, map_smul]
    change z_alg.fst • compactPartState ρ 1 + compactPartState ρ (K : UnitizedCompact) = _
    rw [compactPartState_one, smul_eq_mul, mul_comm z_alg.fst]
  rw [← hz_alg_val, Complex.ofReal_re] at hlim_le
  have h_z_alg_re : (compactPartState ρ z_alg).re = compactMass ρ * (star α * z₀).re := by
    let ω_u : UnitizedCompact →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
      (compactPartState ρ).toLinearMap
      fun a ha ↦ compactPartState_nonneg hρ ha
    have hstar_yx : ω_u (star y * x) = star (ω_u (star x * y)) := by
      have h := map_star ω_u (star x * y)
      rwa [star_mul, star_star] at h
    have hval : compactPartState ρ z_alg =
        (2⁻¹ : ℂ) * (star α * compactPartState ρ (star x * y) +
          α * star (compactPartState ρ (star x * y))) := by
      have h1 : (compactPartState ρ).toLinearMap z_alg =
          (2⁻¹ : ℂ) * (star α * (compactPartState ρ).toLinearMap (star x * y) +
            α * (compactPartState ρ).toLinearMap (star y * x)) := by
        dsimp [z_alg]
        simp only [map_smul, map_add, smul_eq_mul]
      change (compactPartState ρ).toLinearMap z_alg = _
      rw [h1]
      change (2⁻¹ : ℂ) * (star α * compactPartState ρ (star x * y) +
        α * ω_u (star y * x)) = _
      rw [hstar_yx]
      rfl
    have hsum : star α * compactPartState ρ (star x * y) +
        α * star (compactPartState ρ (star x * y)) =
        ((2 * (star α * compactPartState ρ (star x * y)).re : ℝ) : ℂ) := by
      have hst : α * star (compactPartState ρ (star x * y)) =
          star (star α * compactPartState ρ (star x * y)) := by
        rw [star_mul, star_star, mul_comm]
      rw [hst, Complex.star_def, Complex.add_conj]
    rw [hval, hsum, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    have hz0_mul : compactPartState ρ (star x * y) = ((compactMass ρ : ℝ) : ℂ) * z₀ := by
      dsimp [z₀]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
        Complex.ofReal_one, one_mul]
    rw [hz0_mul, mul_left_comm (star α), Complex.re_ofReal_mul]
    ring
  rw [h_z_alg_re, mul_comm m (compactMass ρ)] at hlim_le
  have h_le_m : (star α * z₀).re ≤ m := le_of_mul_le_mul_left hlim_le hr_pos
  linarith

private lemma finiteDimensional_ker_one_sub_star_mul_of_norm_lt_one
    {x : UnitizedCompact} (hx : ‖x.fst‖ < 1) :
    FiniteDimensional ℂ (LinearMap.ker (((1 : H →L[ℂ] H) -
      star (unitizationCompactHom x) * unitizationCompactHom x : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
  let c : ℂ := x.fst
  let A : CompactIdeal H := x.snd
  let T : H →L[ℂ] H := unitizationCompactHom x
  have hT_eq : T = c • (1 : H →L[ℂ] H) + A.toCLM := rfl
  let As : H →L[ℂ] H := star A.toCLM
  let K₀ : H →L[ℂ] H := c • As + star c • A.toCLM + As * A.toCLM
  have hK₀_cpt : IsCompactOperator K₀ := by
    have hA : IsCompactOperator A.toCLM :=
      ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp A.2
    have hAs : IsCompactOperator As := by
      dsimp [As]; rw [ContinuousLinearMap.star_eq_adjoint]; exact hA.adjoint
    exact ((hAs.smul c).add (hA.smul (star c))).add (hAs.comp_clm A.toCLM)
  have h1T : (1 : H →L[ℂ] H) - star T * T = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - K₀ := by
    rw [hT_eq]; dsimp [K₀, As]
    rw [star_add, star_smul, star_one, add_mul, mul_add, mul_add, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, one_mul, mul_one, smul_smul,
      mul_comm (star c) c, Complex.star_def, RCLike.mul_conj,
      ← Complex.coe_smul (1 - ‖c‖ ^ 2), Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, sub_smul, one_smul]
    abel_nf; ac_rfl
  have hδ_pos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  let S_op : H →L[ℂ] H := ((1 - ‖c‖ ^ 2 : ℝ)⁻¹ : ℂ) • K₀
  have hS_cpt : IsCompactOperator S_op := hK₀_cpt.smul _
  have hE_le : LinearMap.ker (((1 : H →L[ℂ] H) - star T * T : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
      LinearMap.ker ((S_op - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    change ((1 : H →L[ℂ] H) - star T * T) u = 0 at hu
    rw [h1T, sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hu
    change S_op u - u = 0; dsimp [S_op]
    rw [smul_apply, ← hu, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hδ_pos.ne'), one_smul, sub_self]
  let K_S := LinearMap.ker ((S_op - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hK_closed : IsClosed (K_S : Set H) := isClosed_eq (S_op - 1).continuous continuous_const
  have : FiniteDimensional ℂ K_S := by
    refine FiniteDimensional.of_isCompact_closedBall ℂ (c := (0 : K_S)) zero_lt_one ?_
    have hsub : Metric.closedBall (0 : K_S) 1 ⊆
        (Subtype.val : K_S → H) ⁻¹' closure (S_op '' Metric.closedBall 0 1) := by
      intro u hu
      have hu_eq : S_op (u : H) = (u : H) := by
        have h := u.2; rw [LinearMap.mem_ker] at h; exact sub_eq_zero.mp h
      rw [Set.mem_preimage, ← hu_eq]
      exact subset_closure ⟨(u : H), by simpa using hu, rfl⟩
    have h_amb : IsCompact ((Subtype.val : K_S → H) '' Metric.closedBall (0 : K_S) 1) := by
      refine ((isCompactOperator_iff_isCompact_closure_image_closedBall
        (S_op : H →ₗ[ℂ] H) zero_lt_one).mp hS_cpt).of_isClosed_subset
        (hK_closed.isClosedEmbedding_subtypeVal.isClosedMap _ Metric.isClosed_closedBall) ?_
      rintro _ ⟨u, hu, rfl⟩; exact hsub hu
    rw [← Subtype.val_injective.preimage_image (Metric.closedBall (0 : K_S) 1)]
    exact hK_closed.isClosedEmbedding_subtypeVal.isCompact_preimage h_amb
  exact Submodule.finiteDimensional_of_le hE_le

private lemma exists_state_apply_eq_one_apply_eq_zero {C : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {a b : C} (ha0 : 0 ≤ a) (ha1 : ‖a‖ = 1) (hab : BirkhoffJamesOrthogonal ℂ a b) :
    ∃ ρ ∈ TauCeti.stateSpace C, ρ a = 1 ∧ ρ b = 0 := by
  have hab_lin (u v : ℂ) : ‖u‖ ≤ ‖u • a + v • b‖ := by
    by_cases hu : u = 0
    · simp [hu]
    · have heq : u • a + v • b = u • (a + (u⁻¹ * v) • b) := by
        rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
      calc ‖u‖ = ‖u‖ * ‖a‖ := by rw [ha1, mul_one]
        _ ≤ ‖u‖ * ‖a + (u⁻¹ * v) • b‖ :=
            mul_le_mul_of_nonneg_left (hab (u⁻¹ * v)) (norm_nonneg u)
        _ = ‖u • a + v • b‖ := by rw [heq, norm_smul]
  have hab_uniq {u₁ v₁ u₂ v₂ : ℂ} (h : u₁ • a + v₁ • b = u₂ • a + v₂ • b) : u₁ = u₂ := by
    have h0 : (u₁ - u₂) • a + (v₁ - v₂) • b = 0 := by
      calc (u₁ - u₂) • a + (v₁ - v₂) • b = (u₁ • a + v₁ • b) - (u₂ • a + v₂ • b) := by module
        _ = 0 := sub_eq_zero.mpr h
    have hn := hab_lin (u₁ - u₂) (v₁ - v₂)
    rw [h0, norm_zero] at hn
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
  let W : Submodule ℂ C := Submodule.span ℂ {a, b}
  let toFun : W → ℂ := fun w ↦ (Submodule.mem_span_pair.mp w.2).choose
  have htoFun (u v : ℂ) (w : W) (hw : u • a + v • b = (w : C)) : toFun w = u :=
    hab_uniq ((Submodule.mem_span_pair.mp w.2).choose_spec.choose_spec.trans hw.symm)
  let g₀ : W →ₗ[ℂ] ℂ :=
    { toFun := toFun
      map_add' := fun w₁ w₂ ↦ by
        obtain ⟨u₁, v₁, hw₁⟩ := Submodule.mem_span_pair.mp w₁.2
        obtain ⟨u₂, v₂, hw₂⟩ := Submodule.mem_span_pair.mp w₂.2
        rw [htoFun u₁ v₁ w₁ hw₁, htoFun u₂ v₂ w₂ hw₂]
        refine htoFun (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) ?_
        calc (u₁ + u₂) • a + (v₁ + v₂) • b = (u₁ • a + v₁ • b) + (u₂ • a + v₂ • b) := by module
          _ = (w₁ : C) + (w₂ : C) := by rw [hw₁, hw₂]
          _ = ((w₁ + w₂ : W) : C) := rfl
      map_smul' := fun c w ↦ by
        obtain ⟨u, v, hw⟩ := Submodule.mem_span_pair.mp w.2
        rw [htoFun u v w hw, RingHom.id_apply, smul_eq_mul]
        refine htoFun (c * u) (c * v) (c • w) ?_
        calc (c * u) • a + (c * v) • b = c • (u • a + v • b) := by module
          _ = c • (w : C) := by rw [hw]
          _ = ((c • w : W) : C) := rfl }
  have hg₀_bound (w : W) : ‖g₀ w‖ ≤ 1 * ‖w‖ := by
    obtain ⟨u, v, hw⟩ := Submodule.mem_span_pair.mp w.2
    rw [one_mul]; change ‖toFun w‖ ≤ ‖(w : C)‖; rw [htoFun u v w hw, ← hw]; exact hab_lin u v
  let f₀ : StrongDual ℂ W := g₀.mkContinuous 1 hg₀_bound
  obtain ⟨f, hf_ext, hf_norm⟩ := exists_extension_norm_eq W f₀
  have hf_norm_le : ‖f‖ ≤ 1 := hf_norm.trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  have hfa : f a = 1 := by
    let wa : W := ⟨a, Submodule.subset_span (by simp)⟩
    exact (hf_ext wa).trans (htoFun 1 0 wa (by simp [wa]))
  have hfb : f b = 0 := by
    let wb : W := ⟨b, Submodule.subset_span (by simp)⟩
    exact (hf_ext wb).trans (htoFun 0 1 wb (by simp [wb]))
  have h1_norm : ‖(1 : C)‖ = 1 := by
    have hsq1 : ‖(1 : C)‖ * ‖(1 : C)‖ = ‖(1 : C)‖ := by
      rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
    have hfac : ‖(1 : C)‖ * (‖(1 : C)‖ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exfalso
      have ha0' : ‖a‖ ≤ 0 := by
        calc ‖a‖ = ‖a * 1‖ := by rw [mul_one]
          _ ≤ ‖a‖ * ‖(1 : C)‖ := norm_mul_le a 1
          _ = 0 := by rw [h0, mul_zero]
      linarith
    · linarith
  have ha_le1 : a ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg a ha0).mp ha1.le
  have haa_le : a * a ≤ a := by
    rw [← sub_nonneg]
    have h0 : 0 ≤ CFC.sqrt a * ((1 : C) - a) * star (CFC.sqrt a) := by
      obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr ha_le1)
      have hrew : CFC.sqrt a * ((1 : C) - a) * star (CFC.sqrt a) =
          star (s * star (CFC.sqrt a)) * (s * star (CFC.sqrt a)) := by
        rw [hs, star_mul, star_star]; noncomm_ring
      rw [hrew]; exact star_mul_self_nonneg _
    have hsqrt_mul : CFC.sqrt a * CFC.sqrt a = a := CFC.sqrt_mul_sqrt_self a ha0
    have hrew : CFC.sqrt a * ((1 : C) - a) * star (CFC.sqrt a) = a - a * a := by
      have hmul4 : CFC.sqrt a * a * CFC.sqrt a = a * a := by
        calc CFC.sqrt a * a * CFC.sqrt a
          _ = CFC.sqrt a * (CFC.sqrt a * CFC.sqrt a) * CFC.sqrt a := by nth_rw 2 [← hsqrt_mul]
          _ = (CFC.sqrt a * CFC.sqrt a) * (CFC.sqrt a * CFC.sqrt a) := by simp only [mul_assoc]
          _ = a * a := by rw [hsqrt_mul]
      rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, mul_sub, mul_one, sub_mul, hmul4, hsqrt_mul]
    rwa [hrew] at h0
  let d : C := (1 : C) - (2 : ℝ) • a
  have hd_norm : ‖d‖ ≤ 1 := by
    have hd_sa : IsSelfAdjoint d := by
      dsimp [d]; rw [IsSelfAdjoint, star_sub, star_one, star_smul, star_trivial,
        ha0.isSelfAdjoint.star_eq]
    have hdd_le : star d * d ≤ 1 := by
      rw [hd_sa.star_eq]; dsimp [d]
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_mul_assoc,
        mul_smul_comm, smul_smul, ← sub_nonneg]
      have hrew :
          (1 : C) - ((1 : C) - (2 : ℝ) • a - ((2 : ℝ) • a - ((2 : ℝ) * (2 : ℝ)) • (a * a))) =
          (4 : ℝ) • (a - a * a) := by module
      rw [hrew]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr haa_le)
    have hsq : ‖d‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hdd_le (star_mul_self_nonneg d)).trans
        h1_norm.le
    nlinarith [norm_nonneg d]
  have hf1_norm : ‖f 1‖ ≤ 1 :=
    (f.le_opNorm 1).trans ((mul_le_of_le_one_right (norm_nonneg f) h1_norm.le).trans hf_norm_le)
  have hf1_sub2 : ‖f 1 - 2‖ ≤ 1 := by
    have hfd : f d = f 1 - 2 := by
      dsimp [d]; rw [← Complex.coe_smul, map_sub, map_smul, smul_eq_mul, hfa]; norm_num
    rw [← hfd]
    exact (f.le_opNorm d).trans
      ((mul_le_mul hf_norm_le hd_norm (norm_nonneg d) zero_le_one).trans_eq (one_mul 1))
  have hf1_re : (f 1).re = 1 := by
    have h1 : (f 1).re ≤ 1 := (Complex.re_le_norm (f 1)).trans hf1_norm
    have h2 : (2 - f 1).re ≤ 1 := by
      refine (Complex.re_le_norm (2 - f 1)).trans ?_
      rw [norm_sub_rev]; exact hf1_sub2
    simp only [Complex.sub_re, Complex.re_ofNat] at h2
    linarith
  have hf1_im : (f 1).im = 0 := by
    have h1 : ‖f 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f 1)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hf1_re] at h1
    nlinarith [sq_nonneg (f 1).im]
  have hf1 : f 1 = 1 := Complex.ext hf1_re hf1_im
  have hf_norm_eq : ‖f‖ = 1 := by
    have h1 := f.le_opNorm 1
    rw [hf1, h1_norm, norm_one, mul_one] at h1
    exact le_antisymm hf_norm_le h1
  refine ⟨StrongDual.toWeakDual f,
    TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨hf_norm_eq, hf1⟩, hfa, hfb⟩

/-- **Theorem 4.2 (`\label{th5.3}`) on `Unitization ℂ (CompactIdealCarrier H)`**: for every
nonseparable infinite-dimensional complex Hilbert space $\mathcal{H}$, quasi-strong and ordinary
Birkhoff–James orthogonality coincide on `Unitization ℂ (CompactIdealCarrier H)`. -/
theorem bjEquivQuasiStrong_unitization_compactIdealCarrier_of_not_separable
    (hsep : ¬ TopologicalSpace.SeparableSpace H) (hH : ¬ FiniteDimensional ℂ H) :
    BJEquivQuasiStrong (UnitizedCompact) (UnitizedCompact) := by
  intro x y
  refine ⟨quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames, fun h ↦ ?_⟩
  by_cases hx0 : x = 0
  · refine ⟨stateAtInfinity, stateAtInfinity_mem_extremePoints_stateSpace, ?_, ?_⟩ <;> simp [hx0]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let x₁ : UnitizedCompact := ((‖x‖ : ℝ)⁻¹ : ℝ) • x
    have hx₁_norm : ‖x₁‖ = 1 := by
      dsimp [x₁]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hx₁_bj : BirkhoffJamesOrthogonal ℂ x₁ y := by
      intro c
      have h1 := h ((‖x‖ : ℂ) * c)
      have hscale : ‖x₁ + c • y‖ = ‖x‖⁻¹ * ‖x + ((‖x‖ : ℂ) * c) • y‖ := by
        have heq : x₁ + c • y = ((‖x‖ : ℝ)⁻¹ : ℝ) • (x + ((‖x‖ : ℂ) * c) • y) := by
          dsimp [x₁]
          rw [smul_add, ← Complex.coe_smul ‖x‖⁻¹ ((↑‖x‖ * c) • y), smul_smul,
            ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hx_pos.ne', Complex.ofReal_one,
            one_mul]
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      rw [hscale, hx₁_norm]
      calc (1 : ℝ) = ‖x‖⁻¹ * ‖x‖ := (inv_mul_cancel₀ hx_pos.ne').symm
        _ ≤ ‖x‖⁻¹ * ‖x + ((‖x‖ : ℂ) * c) • y‖ :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hx_pos.le)
    have h_inner_bj : BirkhoffJamesOrthogonal ℂ
        (cstarInner (UnitizedCompact) x₁ x₁) (cstarInner (UnitizedCompact) x₁ y) :=
      (birkhoffJamesOrthogonal_iff_cstarInner x₁ y).mp hx₁_bj
    have hxx_norm : ‖star x₁ * x₁‖ = 1 := by
      rw [CStarRing.norm_star_mul_self, hx₁_norm, mul_one]
    have hxx_nn : 0 ≤ star x₁ * x₁ := star_mul_self_nonneg x₁
    have hxx_le1 : star x₁ * x₁ ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ hxx_nn).mp hxx_norm.le
    obtain ⟨ρ, hρ, hρ_xx, hρ_xy⟩ :=
      exists_state_apply_eq_one_apply_eq_zero hxx_nn hxx_norm h_inner_bj
    change ρ (star x₁ * y) = 0 at hρ_xy
    have hscale_back : ∀ ψ ∈ extremePoints ℝ (TauCeti.stateSpace (UnitizedCompact)),
        ψ (star x₁ * x₁) = 1 → ψ (star x₁ * y) = 0 →
        QuasiStrongBirkhoffJamesOrthogonal (UnitizedCompact) x y := by
      intro ψ hψ hψ_xx hψ_xy
      refine ⟨ψ, hψ, ?_, ?_⟩
      · have hxx_eq : cstarInner (UnitizedCompact) x x =
            ((‖x‖ ^ 2 : ℝ) : ℂ) • (star x₁ * x₁) := by
          dsimp [x₁]
          have h1 : (‖x‖ ^ 2) * (‖x‖⁻¹ * ‖x‖⁻¹) = 1 := by field_simp [hx_pos.ne']
          rw [cstarInner_self_apply (UnitizedCompact), star_smul, star_trivial (‖x‖⁻¹),
            smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, ← Complex.coe_smul,
            mul_assoc, h1, Complex.ofReal_one, one_smul]
        rw [hxx_eq]
        change (WeakDual.toStrongDual ψ) _ = _
        rw [map_smul, smul_eq_mul, WeakDual.toStrongDual_apply, hψ_xx, mul_one]
      · have hxy_eq : cstarInner (UnitizedCompact) x y = ((‖x‖ : ℝ) : ℂ) • (star x₁ * y) := by
          dsimp [x₁]
          rw [cstarInner_self_apply (UnitizedCompact), star_smul, star_trivial (‖x‖⁻¹),
            smul_mul_assoc, smul_smul, ← Complex.coe_smul, mul_inv_cancel₀ hx_pos.ne',
            Complex.ofReal_one, one_smul]
        rw [hxy_eq]
        change (WeakDual.toStrongDual ψ) _ = _
        rw [map_smul, smul_eq_mul, WeakDual.toStrongDual_apply, hψ_xy, mul_zero]
    obtain ⟨hu_x, hs_x⟩ := compactPartState_apply_eq_of_apply_eq_one hρ hxx_nn hxx_le1 hρ_xx
    let r : ℝ := compactMass ρ
    have hr_nn : 0 ≤ r := compactMass_nonneg hρ
    have hr_le : r ≤ 1 := compactMass_le_one hρ
    let c : ℂ := x₁.fst
    have hc_le : ‖c‖ ≤ 1 := by
      have h1 := TauCeti.norm_apply_le_of_mem_stateSpace
        stateAtInfinity_mem_extremePoints_stateSpace.1 x₁
      simpa [c, hx₁_norm] using h1
    have hinf_xx : stateAtInfinity (star x₁ * x₁) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      simp [stateAtInfinity_apply, Unitization.fst_mul, Unitization.fst_star,
        RCLike.conj_mul, Complex.ofReal_pow, c]
    have h_sing_eq : (1 - r) * (1 - ‖c‖ ^ 2) = 0 := by
      have h1 := congrArg Complex.re hs_x
      rw [hinf_xx, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at h1
      linarith
    let E := LinearMap.ker (((1 : H →L[ℂ] H) -
      star (unitizationCompactHom x₁) * unitizationCompactHom x₁ : H →L[ℂ] H) : H →ₗ[ℂ] H)
    have : CompleteSpace E := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
    by_cases hc_lt : ‖c‖ < 1
    · -- Case 1: `|c| < 1`, so `r = 1` and `ker(1 - T^* T)` is finite-dimensional
      have hr_eq1 : r = 1 := by
        have hpos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
        have h0 : 1 - r = 0 := (mul_eq_zero.mp h_sing_eq).resolve_right hpos.ne'
        linarith
      have hr_pos : 0 < r := by linarith
      have hu_xy : compactPartState ρ (star x₁ * y) = 0 := by
        have h1 := state_eq_compactPartState_add_singularPart hρ (star x₁ * y)
        change ρ (star x₁ * y) = compactPartState ρ (star x₁ * y) +
          ((1 - compactMass ρ : ℝ) : ℂ) * stateAtInfinity (star x₁ * y) at h1
        rw [hρ_xy, show compactMass ρ = 1 from hr_eq1, sub_self, Complex.ofReal_zero,
          zero_mul, add_zero] at h1
        exact h1.symm
      have hE_fd : FiniteDimensional ℂ E :=
        finiteDimensional_ker_one_sub_star_mul_of_norm_lt_one hc_lt
      have hE_nt : Nontrivial E := by
        rw [Submodule.nontrivial_iff_ne_bot]
        intro hbot
        have hQ_one : Eᗮ.starProjection = 1 := by
          ext v
          rw [one_apply_eq_self, Submodule.starProjection_eq_self_iff, Submodule.mem_orthogonal]
          intro u hu
          rw [hbot, Submodule.mem_bot] at hu
          simp [hu]
        have hu_K_zero : ∀ K : CompactIdeal H, compactPartState ρ (K : UnitizedCompact) = 0 := by
          intro K
          have h1 := (compactPartState_mul_proj_eq_zero_of_mem_orthogonal hH hρ hx₁_norm hu_x
            (le_rfl : Eᗮ ≤ _) K).1
          have heq : (⟨K.toCLM * Eᗮ.starProjection,
              (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right _ _ K.mem_ideal⟩ :
              CompactIdeal H) = K := by
            ext v; change (K.toCLM * Eᗮ.starProjection) v = K.toCLM v; rw [hQ_one, mul_one]
          rwa [heq] at h1
        have hre_xx := congrArg Complex.re hu_x
        rw [compactPartState_apply, ← compactPartState_inr, hu_K_zero, add_zero] at hre_xx
        change (((r : ℝ) : ℂ) * (star x₁ * x₁).fst).re = r at hre_xx
        rw [hr_eq1, Complex.ofReal_one, one_mul] at hre_xx
        have hfst_le : ‖(star x₁ * x₁).fst‖ ≤ ‖c‖ ^ 2 := by
          rw [Unitization.fst_mul, Unitization.fst_star, norm_mul, norm_star, sq]
        have hfst_re : ((star x₁ * x₁).fst).re ≤ ‖c‖ ^ 2 :=
          (Complex.re_le_norm _).trans hfst_le
        nlinarith [norm_nonneg c]
      let S_E : E →L[ℂ] E := E.subtypeL.adjoint ∘L
        (star (unitizationCompactHom x₁) * unitizationCompactHom y) ∘L E.subtypeL
      have h0_cl : (0 : ℂ) ∈ closure S_E.numericalRange := by
        have hmem := mem_closure_numericalRange_of_compactPartState (y := y) hH hρ hx₁_norm hu_x
          hr_pos (le_rfl : Eᗮ ≤ Eᗮ)
        rwa [hu_xy, smul_zero] at hmem
      have hS_closed : IsClosed S_E.numericalRange := by
        rw [ContinuousLinearMap.numericalRange_def]
        exact ((isCompact_sphere (0 : E) 1).image (continuous_id.inner S_E.continuous)).isClosed
      rw [hS_closed.closure_eq] at h0_cl
      obtain ⟨η₀, hη₀_norm, hη₀_val⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp h0_cl
      let η : H := (η₀ : H)
      have hη_norm : ‖η‖ = 1 := by simpa [η] using hη₀_norm
      have hη_ker : ((1 : H →L[ℂ] H) -
          star (unitizationCompactHom x₁) * unitizationCompactHom x₁) η = 0 :=
        LinearMap.mem_ker.mp η₀.2
      have hη_xx : unitizedVectorState η (star x₁ * x₁) = 1 := by
        rw [unitizedVectorState_apply, map_mul, map_star]
        have h1 : (star (unitizationCompactHom x₁) * unitizationCompactHom x₁) η = η :=
          (sub_eq_zero.mp hη_ker).symm
        rw [h1, inner_self_eq_norm_sq_to_K, hη_norm]; simp
      have hη_xy : unitizedVectorState η (star x₁ * y) = 0 := by
        rw [unitizedVectorState_apply, map_mul, map_star]
        simpa [S_E, η, ContinuousLinearMap.adjoint_inner_right] using hη₀_val
      exact hscale_back (unitizedVectorState η)
        (unitizedVectorState_mem_extremePoints_stateSpace hH hη_norm) hη_xx hη_xy
    · -- Case 2: `|c| = 1`, use nonseparability of `H` to find a common kernel vector `ζ`
      have hc_eq1 : ‖c‖ = 1 := le_antisymm hc_le (not_lt.mp hc_lt)
      have hinf_xx1 : stateAtInfinity (star x₁ * x₁) = 1 := by
        rw [hinf_xx, hc_eq1]; simp
      by_cases hinf_xy : stateAtInfinity (star x₁ * y) = 0
      · exact hscale_back stateAtInfinity stateAtInfinity_mem_extremePoints_stateSpace
          hinf_xx1 hinf_xy
      · let d : ℂ := y.fst
        have hinf_xy_val : stateAtInfinity (star x₁ * y) = star c * d := by
          simp [stateAtInfinity_apply, Unitization.fst_mul, Unitization.fst_star, c, d]
        have hr_pos : 0 < r := by
          refine lt_of_le_of_ne hr_nn (fun hr0 ↦ hinf_xy ?_)
          have h1 := state_eq_compactPartState_add_singularPart hρ (star x₁ * y)
          rw [hρ_xy] at h1
          have hu0 : compactPartState ρ (star x₁ * y) = 0 := by
            have hK0 : ρ ((star x₁ * y).snd : UnitizedCompact) = 0 := by
              have h_pos_0 : ∀ a : CompactIdeal H, 0 ≤ a → ρ (a : UnitizedCompact) = 0 := by
                intro a ha0
                by_cases ha_eq0 : a = 0
                · simp [ha_eq0]
                · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_eq0
                  let a₁ : CompactIdeal H := ‖a‖⁻¹ • a
                  have ha₁_0 : 0 ≤ a₁ := smul_nonneg (inv_nonneg.mpr ha_pos.le) ha0
                  have ha₁_1 : ‖a₁‖ ≤ 1 := by
                    dsimp [a₁]
                    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
                      inv_mul_cancel₀ ha_pos.ne']
                  have hre_le : (ρ (a₁ : UnitizedCompact)).re ≤ r :=
                    le_csSup (compactMass_bddAbove hρ) ⟨a₁, ha₁_0, ha₁_1, rfl⟩
                  have hnn := TauCeti.map_nonneg_of_mem_stateSpace hρ
                    (Unitization.inr_nonneg_iff.mpr ha₁_0)
                  have hre0 : (ρ (a₁ : UnitizedCompact)).re = 0 :=
                    le_antisymm (hre_le.trans_eq hr0.symm) (Complex.nonneg_iff.mp hnn).1
                  have ha₁_val : ρ (a₁ : UnitizedCompact) = 0 :=
                    Complex.ext hre0 (Complex.nonneg_iff.mp hnn).2.symm
                  have ha_eq : (a : UnitizedCompact) =
                      ((‖a‖ : ℝ) : ℂ) • (a₁ : UnitizedCompact) := by
                    dsimp [a₁]
                    rw [Unitization.inr_smul, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
                  rw [ha_eq]
                  change (WeakDual.toStrongDual ρ) _ = 0
                  rw [map_smul, smul_eq_mul, WeakDual.toStrongDual_apply, ha₁_val, mul_zero]
              obtain ⟨ω, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hρ
              let K_snd : CompactIdeal H := (star x₁ * y).snd
              have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω 1 (K_snd : UnitizedCompact)
              rw [star_one, one_mul, one_mul] at hcs
              have hsq0 : ω (star (K_snd : UnitizedCompact) * (K_snd : UnitizedCompact)) = 0 := by
                rw [← Unitization.inr_star, ← Unitization.inr_mul]
                exact h_pos_0 _ (star_mul_self_nonneg K_snd)
              rw [hsq0, norm_zero, mul_zero] at hcs
              exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
            rw [compactPartState_apply, show compactMass ρ = 0 from hr0.symm,
              Complex.ofReal_zero, zero_mul, zero_add, hK0]
          rw [hu0, zero_add, show compactMass ρ = 0 from hr0.symm,
            sub_zero, Complex.ofReal_one, one_mul] at h1
          exact h1.symm
        let A_op : H →L[ℂ] H := x₁.snd.toCLM
        let B_op : H →L[ℂ] H := y.snd.toCLM
        have hA_cpt : IsCompactOperator A_op :=
          ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp x₁.snd.mem_ideal
        have hB_cpt : IsCompactOperator B_op :=
          ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp y.snd.mem_ideal
        obtain ⟨ζ, hζ_norm, hAζ, hAsζ, hBζ, hBsζ⟩ :=
          exists_unit_mem_ker_of_not_separable hsep hA_cpt hB_cpt
        have hx₁_ζ : unitizationCompactHom x₁ ζ = c • ζ := by
          rw [unitizationCompactHom_apply, add_apply, smul_apply, one_apply_eq_self]
          change c • ζ + A_op ζ = c • ζ; rw [hAζ, add_zero]
        have hsx₁_ζ : star (unitizationCompactHom x₁) ζ = star c • ζ := by
          rw [unitizationCompactHom_apply, star_add, star_smul, star_one,
            add_apply, smul_apply, one_apply_eq_self]
          change star c • ζ + (star A_op) ζ = star c • ζ; rw [hAsζ, add_zero]
        have hy_ζ : unitizationCompactHom y ζ = d • ζ := by
          rw [unitizationCompactHom_apply, add_apply, smul_apply, one_apply_eq_self]
          change d • ζ + B_op ζ = d • ζ; rw [hBζ, add_zero]
        have hζ_mem_E : ζ ∈ E := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
            mul_apply_eq_comp, hx₁_ζ, map_smul, hsx₁_ζ,
            smul_smul, mul_comm c (star c), Complex.star_def, RCLike.conj_mul, hc_eq1]
          simp
        have : Nontrivial E := ⟨⟨ζ, hζ_mem_E⟩, 0, fun h0 ↦ by
          have : ζ = 0 := congrArg Subtype.val h0
          rw [this, norm_zero] at hζ_norm; exact zero_ne_one hζ_norm⟩
        let S_E : E →L[ℂ] E := E.subtypeL.adjoint ∘L
          (star (unitizationCompactHom x₁) * unitizationCompactHom y) ∘L E.subtypeL
        let K_xy : H →L[ℂ] H := (star x₁ * y).snd.toCLM
        have hK_xy_cpt : IsCompactOperator K_xy :=
          ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp (star x₁ * y).snd.mem_ideal
        let K_E : E →L[ℂ] E := E.subtypeL.adjoint ∘L K_xy ∘L E.subtypeL
        have hK_E_cpt : IsCompactOperator K_E :=
          (hK_xy_cpt.comp_clm E.subtypeL).clm_comp E.subtypeL.adjoint
        have hS_E_eq : S_E = K_E + (star c * d) • (1 : E →L[ℂ] E) := by
          have hop : star (unitizationCompactHom x₁) * unitizationCompactHom y =
              (star c * d) • (1 : H →L[ℂ] H) + K_xy := by
            rw [← map_star, ← map_mul, unitizationCompactHom_apply,
              Unitization.fst_mul, Unitization.fst_star]
          have hproj : ∀ u : E, E.subtypeL.adjoint (u : H) = u := by
            intro u; apply ext_inner_left ℂ; intro v
            rw [ContinuousLinearMap.adjoint_inner_right]; rfl
          ext u
          have h1 : S_E u = E.subtypeL.adjoint
              ((star (unitizationCompactHom x₁) * unitizationCompactHom y) (u : H)) := rfl
          rw [h1, hop]
          change (E.subtypeL.adjoint ((star c * d) • (u : H) + K_xy (u : H)) : H) =
            (K_E u + (star c * d) • u : H)
          rw [map_add, map_smul, hproj, add_comm]; rfl
        let ζ_E : E := ⟨ζ, hζ_mem_E⟩
        have hζ_E_norm : ‖ζ_E‖ = 1 := hζ_norm
        have hS_ζ : ⟪ζ_E, S_E ζ_E⟫_ℂ = star c * d := by
          have h1 : S_E ζ_E = E.subtypeL.adjoint
              ((star (unitizationCompactHom x₁) * unitizationCompactHom y) ζ) := rfl
          rw [h1, ContinuousLinearMap.adjoint_inner_right E.subtypeL ζ_E _,
            mul_apply_eq_comp, hy_ζ, map_smul, hsx₁_ζ,
            smul_smul, inner_smul_right, Submodule.subtypeL_apply, inner_self_eq_norm_sq_to_K,
            hζ_norm]
          simp [mul_comm]
        have h0_KE : (0 : ℂ) ∈ K_E.numericalRange := by
          rw [ContinuousLinearMap.mem_numericalRange_iff]
          refine ⟨ζ_E, hζ_E_norm, ?_⟩
          have h1 := congrArg (fun z : ℂ ↦ z - star c * d) hS_ζ
          rw [hS_E_eq, add_apply, smul_apply, one_apply_eq_self, inner_add_right,
            inner_smul_right, inner_self_eq_norm_sq_to_K, hζ_E_norm] at h1
          simpa using h1
        have hKE_closed : IsClosed K_E.numericalRange :=
          isClosed_numericalRange_of_isCompactOperator_of_zero_mem hK_E_cpt h0_KE
        have hSE_closed : IsClosed S_E.numericalRange := by
          have himg : S_E.numericalRange = (fun z : ℂ ↦ z + star c * d) '' K_E.numericalRange := by
            ext z
            simp only [ContinuousLinearMap.mem_numericalRange_iff, Set.mem_image]
            constructor
            · rintro ⟨u, hu, rfl⟩
              refine ⟨⟪u, K_E u⟫_ℂ, ⟨u, hu, rfl⟩, ?_⟩
              rw [hS_E_eq, add_apply, smul_apply, one_apply_eq_self, inner_add_right,
                inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
              simp
            · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
              refine ⟨u, hu, ?_⟩
              rw [hS_E_eq, add_apply, smul_apply, one_apply_eq_self, inner_add_right,
                inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
              simp
          rw [himg]
          exact (Homeomorph.addRight (star c * d)).isClosedMap _ hKE_closed
        let w₁ : ℂ := ((r⁻¹ : ℝ) : ℂ) * compactPartState ρ (star x₁ * y)
        have hw₁_mem : w₁ ∈ S_E.numericalRange := by
          rw [← hSE_closed.closure_eq]
          exact mem_closure_numericalRange_of_compactPartState hH hρ hx₁_norm hu_x hr_pos
            (le_rfl : Eᗮ ≤ Eᗮ)
        have hw₂_mem : star c * d ∈ S_E.numericalRange := by
          rw [ContinuousLinearMap.mem_numericalRange_iff]
          exact ⟨ζ_E, hζ_E_norm, hS_ζ⟩
        have hconv_0 : (r : ℝ) • w₁ + (1 - r : ℝ) • (star c * d) = 0 := by
          have h1 := state_eq_compactPartState_add_singularPart hρ (star x₁ * y)
          rw [hρ_xy, hinf_xy_val] at h1
          have hu_val : compactPartState ρ (star x₁ * y) =
              -((1 - r : ℝ) : ℂ) * (star c * d) := by
            linear_combination -h1
          dsimp [w₁]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
            Complex.ofReal_one, one_mul, hu_val, Complex.star_def]
          ring
        have h0_SE : (0 : ℂ) ∈ S_E.numericalRange := by
          rw [← hconv_0]
          exact (ContinuousLinearMap.convex_numericalRange S_E) hw₁_mem hw₂_mem
            hr_nn (sub_nonneg.mpr hr_le) (add_sub_cancel r 1)
        obtain ⟨η₀, hη₀_norm, hη₀_val⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp h0_SE
        let η : H := (η₀ : H)
        have hη_norm : ‖η‖ = 1 := by simpa [η] using hη₀_norm
        have hη_ker : ((1 : H →L[ℂ] H) -
            star (unitizationCompactHom x₁) * unitizationCompactHom x₁) η = 0 :=
          LinearMap.mem_ker.mp η₀.2
        have hη_xx : unitizedVectorState η (star x₁ * x₁) = 1 := by
          rw [unitizedVectorState_apply, map_mul, map_star]
          have h1 : (star (unitizationCompactHom x₁) * unitizationCompactHom x₁) η = η :=
            (sub_eq_zero.mp hη_ker).symm
          rw [h1, inner_self_eq_norm_sq_to_K, hη_norm]
          simp
        have hη_xy : unitizedVectorState η (star x₁ * y) = 0 := by
          rw [unitizedVectorState_apply, map_mul, map_star]
          simpa [S_E, η, ContinuousLinearMap.adjoint_inner_right] using hη₀_val
        exact hscale_back (unitizedVectorState η)
          (unitizedVectorState_mem_extremePoints_stateSpace hH hη_norm) hη_xx hη_xy

end UnitizedCompactsTheorem
end Papers.arxiv_2511_15086
end
