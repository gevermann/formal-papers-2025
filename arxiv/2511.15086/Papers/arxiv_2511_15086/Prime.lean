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

public import PaperLib.Analysis.CStarAlgebra.IdealLattice
public import PaperLib.Analysis.CStarAlgebra.Prime
public import Papers.arxiv_2511_15086.Defs

import Papers.arxiv_2511_15086.Commutative
import PaperLib.Analysis.CStarAlgebra.Excision
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart

/-!
# Primeness from Equivalence of Quasi-Strong and Ordinary Birkhoff–James Orthogonality

Formalization of Lemmas 3.3–3.4, Theorem 3.5, and Corollary 3.6 of Daptari,
Igarashi, Nakamura, and Tanaka (`arXiv:2511.15086`).
-/

public section

open Filter MulOpposite Set Topology Unitization
open scoped ComplexOrder CStarAlgebra InnerProductSpace

namespace Papers.arxiv_2511_15086

/-! ### Helper Lemmas for States on Closed Two-Sided Ideals (Lemmas 3.3 and 3.4) -/

section IdealStates

theorem instStarOrderedRingIdeal {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] :
    StarOrderedRing I :=
  StarOrderedRing.of_nonneg_iff
    (fun {a b} (hab : (a : A) ≤ (b : A)) {c} ↦ add_le_add_right hab (c : A))
    (fun x ↦ ⟨fun hx ↦ by
      let s : I := ⟨CFC.sqrt (x : A),
        I.mem_toNonUnitalStarSubalgebra.mp
          (cfcₙ_nnreal_mem NNReal.sqrt (I.mem_toNonUnitalStarSubalgebra.mpr x.2))⟩
      have hs_eq : star s * s = x := Subtype.ext (by
        change star (CFC.sqrt (x : A)) * CFC.sqrt (x : A) = (x : A)
        rw [(CFC.sqrt_nonneg (x : A)).isSelfAdjoint.star_eq,
          CFC.sqrt_mul_sqrt_self (x : A) hx])
      exact AddSubmonoid.subset_closure ⟨s, hs_eq⟩,
    fun hx ↦ by
      induction hx using AddSubmonoid.closure_induction with
      | mem _ h =>
        obtain ⟨s, rfl⟩ := h
        change (0 : A) ≤ star (s : A) * (s : A)
        exact star_mul_self_nonneg (s : A)
      | zero => exact le_rfl
      | add _ _ _ _ hu hv =>
        change (0 : A) ≤ _ + _
        exact add_nonneg hu hv⟩)

attribute [local instance] instStarOrderedRingIdeal

private lemma complex_norm_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  have h := Complex.nonneg_iff.mp hz
  have hz_eq : z = (z.re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact h.2.symm
  rw [hz_eq, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg h.1]

private lemma mul_self_le_self_of_nonneg_of_norm_le_one {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {w : A} (hw0 : 0 ≤ w) (hw1 : ‖w‖ ≤ 1) :
    w * w ≤ w := by
  rw [← sub_nonneg, ← Unitization.inr_nonneg_iff, Unitization.inr_sub, Unitization.inr_mul]
  let w₁ : A⁺¹ := (w : A⁺¹)
  have hw₁_nn : 0 ≤ w₁ := Unitization.inr_nonneg_iff.mpr hw0
  have hw₁_le : w₁ ≤ 1 := by
    have h1 := hw₁_nn.isSelfAdjoint.le_algebraMap_norm_self
    rw [Unitization.norm_inr, Algebra.algebraMap_eq_smul_one] at h1
    have h2 : ‖w‖ • (1 : A⁺¹) ≤ (1 : ℝ) • (1 : A⁺¹) :=
      smul_le_smul_of_nonneg_right hw1 zero_le_one
    rw [one_smul] at h2; exact h1.trans h2
  have h0 : 0 ≤ CFC.sqrt w₁ * ((1 : A⁺¹) - w₁) * star (CFC.sqrt w₁) := by
    obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hw₁_le)
    have hrew : CFC.sqrt w₁ * ((1 : A⁺¹) - w₁) * star (CFC.sqrt w₁) =
        star (s * star (CFC.sqrt w₁)) * (s * star (CFC.sqrt w₁)) := by
      rw [hs, star_mul, star_star]; noncomm_ring
    rw [hrew]; exact star_mul_self_nonneg _
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt w₁) := (CFC.sqrt_nonneg w₁).isSelfAdjoint
  have hsqrt_mul : CFC.sqrt w₁ * CFC.sqrt w₁ = w₁ := CFC.sqrt_mul_sqrt_self w₁ hw₁_nn
  have hrew : CFC.sqrt w₁ * ((1 : A⁺¹) - w₁) * star (CFC.sqrt w₁) = w₁ - w₁ * w₁ := by
    have hmul4 : CFC.sqrt w₁ * w₁ * CFC.sqrt w₁ = w₁ * w₁ := by
      calc CFC.sqrt w₁ * w₁ * CFC.sqrt w₁
        _ = CFC.sqrt w₁ * (CFC.sqrt w₁ * CFC.sqrt w₁) * CFC.sqrt w₁ := by nth_rw 2 [← hsqrt_mul]
        _ = (CFC.sqrt w₁ * CFC.sqrt w₁) * (CFC.sqrt w₁ * CFC.sqrt w₁) := by simp only [mul_assoc]
        _ = w₁ * w₁ := by rw [hsqrt_mul]
    rw [hsqrt_sa.star_eq, mul_sub, mul_one, sub_mul, hmul4, hsqrt_mul]
  rw [hrew] at h0
  exact h0

private lemma one_sub_star_mul_self_le {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {e : B} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    star (1 - e) * (1 - e) ≤ 1 - e := by
  let d : B := 1 - e
  have hd_sa : IsSelfAdjoint d := by
    dsimp [d]; rw [IsSelfAdjoint, star_sub, star_one, he0.isSelfAdjoint.star_eq]
  have hd_nn : 0 ≤ d := sub_nonneg.mpr he1
  have hd_le_one : d ≤ 1 := sub_le_self 1 he0
  rw [hd_sa.star_eq]
  have h0 : 0 ≤ CFC.sqrt d * ((1 : B) - d) * star (CFC.sqrt d) := by
    obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hd_le_one)
    have hrew : CFC.sqrt d * ((1 : B) - d) * star (CFC.sqrt d) =
        star (s * star (CFC.sqrt d)) * (s * star (CFC.sqrt d)) := by
      rw [hs, star_mul, star_star]; noncomm_ring
    rw [hrew]; exact star_mul_self_nonneg _
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt d) := (CFC.sqrt_nonneg d).isSelfAdjoint
  have hsqrt_mul : CFC.sqrt d * CFC.sqrt d = d := CFC.sqrt_mul_sqrt_self d hd_nn
  have hrew : CFC.sqrt d * ((1 : B) - d) * star (CFC.sqrt d) = d - d * d := by
    have hmul4 : CFC.sqrt d * d * CFC.sqrt d = d * d := by
      calc CFC.sqrt d * d * CFC.sqrt d
        _ = CFC.sqrt d * (CFC.sqrt d * CFC.sqrt d) * CFC.sqrt d := by nth_rw 2 [← hsqrt_mul]
        _ = (CFC.sqrt d * CFC.sqrt d) * (CFC.sqrt d * CFC.sqrt d) := by simp only [mul_assoc]
        _ = d * d := by rw [hsqrt_mul]
    rw [hsqrt_sa.star_eq, mul_sub, mul_one, sub_mul, hmul4, hsqrt_mul]
  rwa [hrew, sub_nonneg] at h0

/-- Restriction of a bounded linear functional on a $C^*$-algebra `A` to a closed two-sided
ideal `I`. -/
@[nolint defsWithUnderscore]
noncomputable def idealRestrict {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (φ : WeakDual ℂ A) : WeakDual ℂ I :=
  TauCeti.pullbackFunctional I I.starAlgHom φ

@[simp]
lemma idealRestrict_apply {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (φ : WeakDual ℂ A) (x : I) :
    idealRestrict I φ x = φ (x : A) := by
  rw [idealRestrict, TauCeti.pullbackFunctional_apply, TwoSidedIdeal.starAlgHom_apply]

private lemma norm_pullbackFunctional_eq_zero_or_one_of_rep {A H : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    {ρ : WeakDual ℂ A} (hρ : ρ ∈ TauCeti.stateSpace A)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hirr : π.IsIrreducible)
    (ξ₀ : H) (hξ₀_norm : ‖ξ₀‖ = 1) (hρ_inner : ∀ z : A, ρ z = ⟪ξ₀, π z ξ₀⟫_ℂ) :
    ‖WeakDual.toStrongDual (idealRestrict I ρ)‖ = 0 ∨
      ‖WeakDual.toStrongDual (idealRestrict I ρ)‖ = 1 := by
  let τ := idealRestrict I ρ
  have hτ_le : ‖WeakDual.toStrongDual τ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, WeakDual.toStrongDual_apply, idealRestrict_apply]
      exact TauCeti.norm_apply_le_of_mem_stateSpace hρ (x : A)
  have h11 : ⟪ξ₀, ξ₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ₀_norm]; norm_num
  let K : Submodule ℂ H :=
    (Submodule.span ℂ (Set.range fun x : I ↦ π (x : A) ξ₀)).topologicalClosure
  have hK_cl : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have hK_inv : π.IsInvariantSubspace K := by
    intro a v hv
    have hpre : K ≤ K.comap (π a).toLinearMap :=
      (Submodule.span ℂ (Set.range fun x : I ↦ π (x : A) ξ₀)).topologicalClosure_minimal
        (Submodule.span_le.mpr (by
          rintro _ ⟨x, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
            ← mul_apply_eq_comp, ← map_mul]
          exact Submodule.le_topologicalClosure _
            (Submodule.subset_span ⟨⟨a * (x : A), I.mul_mem_left a (x : A) x.2⟩, rfl⟩)))
        (hK_cl.preimage (π a).continuous)
    exact hpre hv
  rcases hirr.2 K hK_cl hK_inv with hbot | htop
  · left
    have hτ0 : WeakDual.toStrongDual τ = 0 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [zero_apply, WeakDual.toStrongDual_apply, idealRestrict_apply]
      have hx_mem : π (x : A) ξ₀ ∈ K :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)
      rw [hbot, Submodule.mem_bot] at hx_mem
      rw [hρ_inner (x : A), hx_mem, inner_zero_right]
    rw [hτ0, norm_zero]
  · right
    refine le_antisymm hτ_le (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hξ₀_mem : ξ₀ ∈ K := by rw [htop]; trivial
    obtain ⟨w, hw_span, hw_lt⟩ := Metric.mem_closure_iff.mp hξ₀_mem (ε / 3) (by positivity)
    rw [dist_eq_norm] at hw_lt
    have hw_lt' : ‖w - ξ₀‖ < ε / 3 := by rwa [norm_sub_rev] at hw_lt
    have hl := CStarAlgebra.increasingApproximateUnit I
    have hne := hl.neBot
    have htend_w : Tendsto (fun e : I ↦ π (e : A) w) (CStarAlgebra.approximateUnit I) (𝓝 w) := by
      revert hw_span
      refine Submodule.span_induction (fun _ hmem ↦ ?_)
        (by simpa only [map_zero] using tendsto_const_nhds)
        (fun u v _ _ hu hv ↦ by simpa only [map_add] using hu.add hv)
        (fun c u _ hu ↦ by simpa only [map_smul] using hu.const_smul c)
      rcases hmem with ⟨x, rfl⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hx_lim : Tendsto (fun e : I ↦ ‖e * x - x‖) (CStarAlgebra.approximateUnit I) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_right x)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun e ↦ ?_) hx_lim
      have hrew : π (e : A) (π (x : A) ξ₀) - π (x : A) ξ₀ = π ((e * x - x : I) : A) ξ₀ := by
        rw [← mul_apply_eq_comp, ← map_mul, ← sub_apply, ← map_sub]
        rfl
      rw [hrew]
      calc ‖π ((e * x - x : I) : A) ξ₀‖
        _ ≤ ‖π ((e * x - x : I) : A)‖ * ‖ξ₀‖ := (π _).le_opNorm ξ₀
        _ ≤ ‖((e * x - x : I) : A)‖ * 1 :=
            (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π _)
              (norm_nonneg ξ₀)).trans_eq (by rw [hξ₀_norm])
        _ = ‖e * x - x‖ := mul_one _
    have hev : ∀ᶠ e : I in CStarAlgebra.approximateUnit I,
        0 ≤ e ∧ ‖e‖ ≤ 1 ∧ ‖π (e : A) w - w‖ < ε / 3 := by
      refine hl.eventually_nonneg.and (hl.eventually_norm.and ?_)
      have h1 := Metric.tendsto_nhds.mp htend_w (ε / 3) (by positivity)
      filter_upwards [h1] with e he; simpa [dist_eq_norm] using he
    obtain ⟨e, _, he1, hew⟩ := hev.exists
    have hπe_norm : ‖π (e : A)‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le π (e : A)).trans he1
    have he_ξ₀ : ‖π (e : A) ξ₀ - ξ₀‖ < ε := by
      have hdecomp : π (e : A) ξ₀ - ξ₀ =
          π (e : A) (ξ₀ - w) + (π (e : A) w - w) + (w - ξ₀) := by simp only [map_sub]; abel
      rw [hdecomp]
      have ht1 : ‖π (e : A) (ξ₀ - w)‖ < ε / 3 :=
        ((π (e : A)).le_of_opNorm_le hπe_norm _).trans_lt (by simpa [one_mul] using hw_lt)
      exact norm_add₃_le.trans_lt (by linarith)
    have hτe_val : τ e = ⟪ξ₀, π (e : A) ξ₀⟫_ℂ := by
      rw [idealRestrict_apply, hρ_inner]
    have h1_sub : ‖(1 : ℂ) - τ e‖ < ε := by
      rw [hτe_val, ← h11, ← inner_sub_right]
      calc ‖⟪ξ₀, ξ₀ - π (e : A) ξ₀⟫_ℂ‖ ≤ ‖ξ₀‖ * ‖ξ₀ - π (e : A) ξ₀‖ := norm_inner_le_norm _ _
        _ = ‖π (e : A) ξ₀ - ξ₀‖ := by rw [hξ₀_norm, one_mul, norm_sub_rev]
        _ < ε := he_ξ₀
    have hτe_le : ‖τ e‖ ≤ ‖WeakDual.toStrongDual τ‖ := by
      calc ‖τ e‖ ≤ ‖WeakDual.toStrongDual τ‖ * ‖e‖ := (WeakDual.toStrongDual τ).le_opNorm e
        _ ≤ ‖WeakDual.toStrongDual τ‖ * 1 := mul_le_mul_of_nonneg_left he1 (norm_nonneg _)
        _ = ‖WeakDual.toStrongDual τ‖ := mul_one _
    have h1_le : 1 ≤ ‖τ e‖ + ‖(1 : ℂ) - τ e‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖τ e + ((1 : ℂ) - τ e)‖ := by ring_nf
        _ ≤ ‖τ e‖ + ‖(1 : ℂ) - τ e‖ := norm_add_le _ _
    have hτ_eq : ‖WeakDual.toStrongDual τ‖ =
        ‖WeakDual.toStrongDual (idealRestrict I ρ)‖ := rfl
    rw [← hτ_eq]; linarith

/-- **Norm dichotomy for pure-state restrictions**: the restriction of a pure state `ρ` of a
$C^*$-algebra `A` to any closed two-sided ideal `I` has operator norm either `0` or `1`. -/
theorem norm_pullbackFunctional_eq_zero_or_one_of_pure {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {ρ : WeakDual ℂ A} (hρ : ρ ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    ‖WeakDual.toStrongDual (idealRestrict I ρ)‖ = 0 ∨
      ‖WeakDual.toStrongDual (idealRestrict I ρ)‖ = 1 := by
  let ω := CStarAlgebra.unitizationGNS hρ.1
  have hω1 : ω 1 = 1 := by simp [ω]
  refine norm_pullbackFunctional_eq_zero_or_one_of_rep I hρ.1
    (ω.gnsStarAlgHom.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A))
    (CStarAlgebra.isIrreducible_gnsStarAlgHom_comp_inr hρ)
    ω.gnsVector (ω.norm_gnsVector hω1) fun z ↦ ?_
  have h1 : ω (z : A⁺¹) = ρ z := CStarAlgebra.unitizationExtend_inr ρ z
  rw [← h1, ← PositiveLinearMap.inner_gnsVector_coe, ← ω.gnsNonUnitalStarAlgHom_apply_gnsVector]
  rfl

private lemma state_tendsto_approximateUnit_mul_of_restrict_norm_eq_one {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A)
    (hnorm : ‖WeakDual.toStrongDual (idealRestrict I φ)‖ = 1)
    (a : A) :
    Tendsto (fun e : I ↦ φ ((e : A) * a)) (CStarAlgebra.approximateUnit I) (𝓝 (φ a)) := by
  let τ := idealRestrict I φ
  have hτ_pos : ∀ x : I, 0 ≤ x → 0 ≤ τ x := fun x hx ↦ by
    rw [idealRestrict_apply]
    exact TauCeti.map_nonneg_of_mem_stateSpace hφ hx
  have hl := CStarAlgebra.increasingApproximateUnit I
  have hne := hl.neBot
  have htend_e : Tendsto (fun e : I ↦ φ (e : A)) (CStarAlgebra.approximateUnit I) (𝓝 (1 : ℂ)) := by
    have h1 := WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hτ_pos
    rw [hnorm, Complex.ofReal_one] at h1
    simpa only [τ, idealRestrict_apply] using h1
  let φ₁ := CStarAlgebra.unitizationExtend φ
  have hφ₁_mem : φ₁ ∈ TauCeti.stateSpace A⁺¹ := CStarAlgebra.unitizationExtend_mem_stateSpace hφ
  let ω₁ := TauCeti.stateToPositiveLinearMap φ₁ hφ₁_mem
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ e : I in CStarAlgebra.approximateUnit I,
      ‖φ ((e : A) * a) - φ a‖ ^ 2 ≤ ‖(1 : ℂ) - φ (e : A)‖ * ‖a‖ ^ 2 := by
    filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he0 he1
    have he_nn : (0 : A⁺¹) ≤ (e : A⁺¹) := Unitization.inr_nonneg_iff.mpr he0
    have he_le1 : (e : A⁺¹) ≤ 1 := by
      have h1 := he_nn.isSelfAdjoint.le_algebraMap_norm_self
      rw [Unitization.norm_inr, Algebra.algebraMap_eq_smul_one] at h1
      have h2 : ‖(e : A)‖ • (1 : A⁺¹) ≤ (1 : ℝ) • (1 : A⁺¹) :=
        smul_le_smul_of_nonneg_right he1 zero_le_one
      rw [one_smul] at h2; exact h1.trans h2
    let d : A⁺¹ := (1 : A⁺¹) - (e : A⁺¹)
    have hd_sa : IsSelfAdjoint d := by
      dsimp [d]; rw [IsSelfAdjoint, star_sub, star_one, he_nn.isSelfAdjoint.star_eq]
    have hd_sq_le : star d * d ≤ d := one_sub_star_mul_self_le he_nn he_le1
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω₁ d (a : A⁺¹)
    have hleft : ω₁ (star d * (a : A⁺¹)) = φ a - φ ((e : A) * a) := by
      change φ₁ (star d * (a : A⁺¹)) = _; rw [hd_sa.star_eq]; dsimp [d]
      rw [sub_mul, one_mul, ← Unitization.inr_mul]
      change (WeakDual.toStrongDual φ₁) ((a : A⁺¹) - (((e : A) * a : A) : A⁺¹)) = _
      rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
        CStarAlgebra.unitizationExtend_inr, CStarAlgebra.unitizationExtend_inr]
    have hright1 : ‖ω₁ (star d * d)‖ ≤ ‖(1 : ℂ) - φ (e : A)‖ := by
      have hnn1 : 0 ≤ ω₁ (star d * d) := ω₁.map_nonneg (star_mul_self_nonneg d)
      have hle1 : ω₁ (star d * d) ≤ ω₁ d := OrderHomClass.mono ω₁ hd_sq_le
      have hd_val : ω₁ d = (1 : ℂ) - φ (e : A) := by
        change (WeakDual.toStrongDual φ₁) ((1 : A⁺¹) - (e : A⁺¹)) = _
        rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
          TauCeti.map_one_of_mem_stateSpace hφ₁_mem, CStarAlgebra.unitizationExtend_inr]
      rw [hd_val] at hle1
      have hre := (Complex.nonneg_iff.mp (sub_nonneg.mpr hle1)).1
      rw [Complex.sub_re, sub_nonneg] at hre
      rw [complex_norm_of_nonneg hnn1]
      exact hre.trans (Complex.re_le_norm _)
    have hright2 : ‖ω₁ (star (a : A⁺¹) * (a : A⁺¹))‖ ≤ ‖a‖ ^ 2 := by
      change ‖φ₁ (star (a : A⁺¹) * (a : A⁺¹))‖ ≤ ‖a‖ ^ 2
      calc ‖φ₁ (star (a : A⁺¹) * (a : A⁺¹))‖
        _ ≤ ‖WeakDual.toStrongDual φ₁‖ * ‖star (a : A⁺¹) * (a : A⁺¹)‖ :=
            (WeakDual.toStrongDual φ₁).le_opNorm _
        _ = ‖a‖ ^ 2 := by
            rw [TauCeti.norm_toStrongDual_of_mem_stateSpace hφ₁_mem, one_mul,
              CStarRing.norm_star_mul_self, Unitization.norm_inr, sq]
    rw [hleft, norm_sub_rev] at hcs
    exact hcs.trans (mul_le_mul hright1 hright2 (norm_nonneg _) (norm_nonneg _))
  have hlim_rhs : Tendsto (fun e : I ↦ Real.sqrt (‖(1 : ℂ) - φ (e : A)‖ * ‖a‖ ^ 2))
      (CStarAlgebra.approximateUnit I) (𝓝 0) := by
    have h1 : Tendsto (fun e : I ↦ (1 : ℂ) - φ (e : A)) (CStarAlgebra.approximateUnit I) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub htend_e
    have h2 : Tendsto (fun e : I ↦ ‖(1 : ℂ) - φ (e : A)‖ * ‖a‖ ^ 2)
        (CStarAlgebra.approximateUnit I) (𝓝 0) := by
      simpa using h1.norm.mul_const (‖a‖ ^ 2)
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h2
  refine squeeze_zero_norm' ?_ hlim_rhs
  filter_upwards [hbound] with e he
  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact Real.le_sqrt_of_sq_le he

/-- **Unique state extension from a closed two-sided ideal**: if two states `φ, ψ` of `A` agree on
a closed two-sided ideal `I` and their common restriction to `I` has norm `1`, then `φ = ψ`. -/
theorem unique_state_extension_of_norm_eq_one {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {φ ψ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) (hψ : ψ ∈ TauCeti.stateSpace A)
    (heq : idealRestrict I φ = idealRestrict I ψ)
    (hnorm : ‖WeakDual.toStrongDual (idealRestrict I φ)‖ = 1) : φ = ψ := by
  have hne := (CStarAlgebra.increasingApproximateUnit I).neBot
  have hnorm' : ‖WeakDual.toStrongDual (idealRestrict I ψ)‖ = 1 := by rw [← heq]; exact hnorm
  refine DFunLike.ext _ _ fun a ↦ ?_
  have h1 := state_tendsto_approximateUnit_mul_of_restrict_norm_eq_one I hφ hnorm a
  have h2 := state_tendsto_approximateUnit_mul_of_restrict_norm_eq_one I hψ hnorm' a
  have hfun : (fun e : I ↦ φ ((e : A) * a)) = (fun e : I ↦ ψ ((e : A) * a)) := by
    funext e
    simpa only [idealRestrict_apply] using
      DFunLike.congr_fun heq (⟨(e : A) * a, I.mul_mem_right (e : A) a e.2⟩ : I)
  rw [hfun] at h1; exact tendsto_nhds_unique h1 h2

private lemma extendIdealState_cauchy {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {τ : WeakDual ℂ I} (hτ : τ ∈ TauCeti.stateSpace I) (a : A) :
    Cauchy (Filter.map (fun e : I ↦ τ ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩)
      (CStarAlgebra.approximateUnit I)) := by
  let ω := TauCeti.stateToPositiveLinearMap τ hτ
  have hl := CStarAlgebra.increasingApproximateUnit I
  have hne := hl.neBot
  rw [Metric.cauchy_iff]
  refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
  have hpos_K : 0 < 2 * (‖a‖ ^ 2 + 1) := by positivity
  have htend_e : Tendsto (fun e : I ↦ τ e) (CStarAlgebra.approximateUnit I) (𝓝 (1 : ℂ)) := by
    simpa [TauCeti.norm_toStrongDual_of_mem_stateSpace hτ] using
      WeakDual.tendsto_approximateUnit_norm_of_map_nonneg
        (fun x hx ↦ TauCeti.map_nonneg_of_mem_stateSpace hτ hx)
  let δ : ℝ := (ε / 2) ^ 2 / (2 * (‖a‖ ^ 2 + 1))
  have hδ_pos : 0 < δ := div_pos (sq_pos_of_pos (half_pos hε)) hpos_K
  obtain ⟨e₀, ⟨he₀_nn, he₀_lt⟩, he₀_sub⟩ :=
    ((CStarAlgebra.hasBasis_approximateUnit I).tendsto_iff Metric.nhds_basis_ball).mp
      htend_e δ hδ_pos
  let U : Set I := {x : I | e₀ ≤ x} ∩ Metric.closedBall 0 1
  have hU_mem : U ∈ CStarAlgebra.approximateUnit I :=
    (CStarAlgebra.hasBasis_approximateUnit I).mem_of_mem ⟨he₀_nn, he₀_lt⟩
  have he₀_in : e₀ ∈ U :=
    ⟨le_rfl, by simp only [Metric.mem_closedBall, dist_zero_right]; exact he₀_lt.le⟩
  have hstep : ∀ u ∈ U,
      ‖τ ⟨(u : A) * a, I.mul_mem_right _ a u.2⟩ -
        τ ⟨(e₀ : A) * a, I.mul_mem_right _ a e₀.2⟩‖ < ε / 2 := by
    intro u hu
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
    let d : I := u - e₀
    have hd_nn : 0 ≤ d := sub_nonneg.mpr hu.1
    have hd_norm : ‖d‖ ≤ 1 :=
      (CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_self u he₀_nn) hd_nn).trans hu_norm
    let s : I := CFC.sqrt d
    have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg d).isSelfAdjoint
    have hs_mul : s * s = d := CFC.sqrt_mul_sqrt_self d hd_nn
    let y : I := ⟨(s : A) * a, I.mul_mem_right (s : A) a s.2⟩
    have hdiff_eq : τ ⟨(u : A) * a, I.mul_mem_right _ a u.2⟩ -
        τ ⟨(e₀ : A) * a, I.mul_mem_right _ a e₀.2⟩ = ω (star s * y) := by
      have hsub : (⟨(u : A) * a, I.mul_mem_right _ a u.2⟩ : I) -
          ⟨(e₀ : A) * a, I.mul_mem_right _ a e₀.2⟩ = star s * y := by
        apply Subtype.ext
        change (u : A) * a - (e₀ : A) * a = ((star s : I) : A) * (y : A)
        rw [hs_sa.star_eq]
        change (u : A) * a - (e₀ : A) * a = (s : A) * ((s : A) * a)
        have hss_a : (s : A) * (s : A) = (u : A) - (e₀ : A) := congrArg Subtype.val hs_mul
        rw [← mul_assoc, hss_a, sub_mul]
      change (WeakDual.toStrongDual τ) ⟨(u : A) * a, I.mul_mem_right _ a u.2⟩ -
        (WeakDual.toStrongDual τ) ⟨(e₀ : A) * a, I.mul_mem_right _ a e₀.2⟩ =
        (WeakDual.toStrongDual τ) (star s * y)
      rw [← map_sub, WeakDual.toStrongDual_apply, hsub]; rfl
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω s y
    have hss_norm : ‖ω (star s * s)‖ < 2 * δ := by
      rw [hs_sa.star_eq, hs_mul]
      have heq : ω d = (τ u - 1) - (τ e₀ - 1) := by
        change (WeakDual.toStrongDual τ) (u - e₀) = _
        rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply]; ring
      rw [heq]
      have hu_lt : ‖τ u - 1‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using he₀_sub u hu
      have he₀_lt' : ‖τ e₀ - 1‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using he₀_sub e₀ he₀_in
      calc ‖(τ u - 1) - (τ e₀ - 1)‖ ≤ ‖τ u - 1‖ + ‖τ e₀ - 1‖ := norm_sub_le _ _
        _ < δ + δ := add_lt_add hu_lt he₀_lt'
        _ = 2 * δ := by ring
    have hy_norm : ‖ω (star y * y)‖ ≤ ‖a‖ ^ 2 + 1 := by
      change ‖τ (star y * y)‖ ≤ ‖a‖ ^ 2 + 1
      have hyn : ‖star y * y‖ ≤ ‖a‖ ^ 2 := by
        calc ‖star y * y‖ = ‖y‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
          _ = ‖(s : A) * a‖ ^ 2 := rfl
          _ ≤ (‖(s : A)‖ * ‖a‖) ^ 2 := by gcongr; exact norm_mul_le _ _
          _ = ‖s‖ ^ 2 * ‖a‖ ^ 2 := by rw [mul_pow]; rfl
          _ = ‖d‖ * ‖a‖ ^ 2 := by
              have hsq_d : ‖s‖ ^ 2 = ‖d‖ := by
                rw [sq, ← CStarRing.norm_star_mul_self, hs_sa.star_eq, hs_mul]
              rw [hsq_d]
          _ ≤ 1 * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right hd_norm (sq_nonneg _)
          _ = ‖a‖ ^ 2 := one_mul _
      calc ‖τ (star y * y)‖ ≤ ‖WeakDual.toStrongDual τ‖ * ‖star y * y‖ :=
            (WeakDual.toStrongDual τ).le_opNorm _
        _ ≤ 1 * ‖a‖ ^ 2 := mul_le_mul (TauCeti.norm_toStrongDual_of_mem_stateSpace hτ).le
            hyn (norm_nonneg _) zero_le_one
        _ ≤ ‖a‖ ^ 2 + 1 := by linarith
    have hsq_lt : ‖ω (star s * y)‖ ^ 2 < (ε / 2) ^ 2 := by
      calc ‖ω (star s * y)‖ ^ 2 ≤ ‖ω (star s * s)‖ * ‖ω (star y * y)‖ := hcs
        _ ≤ ‖ω (star s * s)‖ * (‖a‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
        _ < (2 * δ) * (‖a‖ ^ 2 + 1) := mul_lt_mul_of_pos_right hss_norm (by positivity)
        _ = (ε / 2) ^ 2 := by dsimp [δ]; field_simp [hpos_K.ne']
    rw [hdiff_eq]
    nlinarith [norm_nonneg (ω (star s * y)), half_pos hε]
  refine ⟨(fun e : I ↦ τ ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩) '' U,
    Filter.image_mem_map hU_mem, ?_⟩
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
  rw [dist_eq_norm]
  calc ‖τ ⟨(u₁ : A) * a, I.mul_mem_right _ a u₁.2⟩ -
        τ ⟨(u₂ : A) * a, I.mul_mem_right _ a u₂.2⟩‖
    _ = ‖(τ ⟨(u₁ : A) * a, I.mul_mem_right _ a u₁.2⟩ -
          τ ⟨(e₀ : A) * a, I.mul_mem_right _ a e₀.2⟩) -
        (τ ⟨(u₂ : A) * a, I.mul_mem_right _ a u₂.2⟩ -
          τ ⟨(e₀ : A) * a, I.mul_mem_right _ a e₀.2⟩)‖ := by abel_nf
    _ ≤ ‖τ ⟨(u₁ : A) * a, I.mul_mem_right _ a u₁.2⟩ -
          τ ⟨(e₀ : A) * a, I.mul_mem_right _ a e₀.2⟩‖ +
        ‖τ ⟨(u₂ : A) * a, I.mul_mem_right _ a u₂.2⟩ -
          τ ⟨(e₀ : A) * a, I.mul_mem_right _ a e₀.2⟩‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hstep u₁ hu₁) (hstep u₂ hu₂)
    _ = ε := add_halves ε

private noncomputable def extendIdealStateVal {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {τ : WeakDual ℂ I} (hτ : τ ∈ TauCeti.stateSpace I) (a : A) : ℂ :=
  (CompleteSpace.complete (extendIdealState_cauchy I hτ a)).choose

private lemma tendsto_extendIdealStateVal {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {τ : WeakDual ℂ I} (hτ : τ ∈ TauCeti.stateSpace I) (a : A) :
    Tendsto (fun e : I ↦ τ ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩)
      (CStarAlgebra.approximateUnit I) (𝓝 (extendIdealStateVal I hτ a)) :=
  (CompleteSpace.complete (extendIdealState_cauchy I hτ a)).choose_spec

private noncomputable def extendIdealStateLinearMap {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {τ : WeakDual ℂ I} (hτ : τ ∈ TauCeti.stateSpace I) : A →ₗ[ℂ] ℂ where
  toFun := extendIdealStateVal I hτ
  map_add' a b := by
    have hne := (CStarAlgebra.increasingApproximateUnit I).neBot
    have hab := tendsto_extendIdealStateVal I hτ (a + b)
    have hsum : Tendsto (fun e : I ↦ τ ⟨(e : A) * (a + b), I.mul_mem_right _ (a + b) e.2⟩)
        (CStarAlgebra.approximateUnit I)
        (𝓝 (extendIdealStateVal I hτ a + extendIdealStateVal I hτ b)) := by
      have hadd := (tendsto_extendIdealStateVal I hτ a).add (tendsto_extendIdealStateVal I hτ b)
      have hfun : (fun e : I ↦ τ ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩ +
          τ ⟨(e : A) * b, I.mul_mem_right _ b e.2⟩) =
          (fun e : I ↦ τ ⟨(e : A) * (a + b), I.mul_mem_right _ (a + b) e.2⟩) := by
        funext e
        have heq : (⟨(e : A) * a, I.mul_mem_right _ a e.2⟩ : I) +
            ⟨(e : A) * b, I.mul_mem_right _ b e.2⟩ =
            ⟨(e : A) * (a + b), I.mul_mem_right _ (a + b) e.2⟩ :=
          Subtype.ext (mul_add (e : A) a b).symm
        change (WeakDual.toStrongDual τ) _ + (WeakDual.toStrongDual τ) _ =
          (WeakDual.toStrongDual τ) _
        rw [← map_add, heq]
      rwa [hfun] at hadd
    exact tendsto_nhds_unique hab hsum
  map_smul' c a := by
    have hne := (CStarAlgebra.increasingApproximateUnit I).neBot
    have hca := tendsto_extendIdealStateVal I hτ (c • a)
    have hsm : Tendsto (fun e : I ↦ τ ⟨(e : A) * (c • a), I.mul_mem_right _ (c • a) e.2⟩)
        (CStarAlgebra.approximateUnit I) (𝓝 (c • extendIdealStateVal I hτ a)) := by
      have hsc := (tendsto_extendIdealStateVal I hτ a).const_smul c
      have hfun : (fun e : I ↦ c • τ ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩) =
          (fun e : I ↦ τ ⟨(e : A) * (c • a), I.mul_mem_right _ (c • a) e.2⟩) := by
        funext e
        have heq : c • (⟨(e : A) * a, I.mul_mem_right _ a e.2⟩ : I) =
            ⟨(e : A) * (c • a), I.mul_mem_right _ (c • a) e.2⟩ :=
          Subtype.ext (mul_smul_comm c (e : A) a).symm
        change c • (WeakDual.toStrongDual τ) _ = (WeakDual.toStrongDual τ) _
        rw [← map_smul, heq]
      rwa [hfun] at hsc
    exact tendsto_nhds_unique hca hsm

private noncomputable def extendIdealState {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {τ : WeakDual ℂ I} (hτ : τ ∈ TauCeti.stateSpace I) : WeakDual ℂ A :=
  let hl := CStarAlgebra.increasingApproximateUnit I
  have hne := hl.neBot
  StrongDual.toWeakDual <|
    LinearMap.mkContinuous (extendIdealStateLinearMap I hτ) 1 fun a ↦ by
      rw [one_mul]; change ‖extendIdealStateVal I hτ a‖ ≤ ‖a‖
      refine le_of_tendsto (tendsto_extendIdealStateVal I hτ a).norm ?_
      filter_upwards [hl.eventually_norm] with e he
      calc ‖τ ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩‖
        _ ≤ ‖WeakDual.toStrongDual τ‖ * ‖(⟨(e : A) * a, I.mul_mem_right _ a e.2⟩ : I)‖ :=
            (WeakDual.toStrongDual τ).le_opNorm _
        _ ≤ 1 * (‖e‖ * ‖a‖) :=
            mul_le_mul (TauCeti.norm_toStrongDual_of_mem_stateSpace hτ).le
              (norm_mul_le (e : A) a) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖a‖) := by gcongr
        _ = ‖a‖ := by ring

private lemma pullback_extendIdealState {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {τ : WeakDual ℂ I} (hτ : τ ∈ TauCeti.stateSpace I) :
    idealRestrict I (extendIdealState I hτ) = τ := by
  have hl := CStarAlgebra.increasingApproximateUnit I
  have hne := hl.neBot
  refine DFunLike.ext _ _ fun y ↦ ?_
  rw [idealRestrict_apply]
  have h1 := tendsto_extendIdealStateVal I hτ (y : A)
  have h2 : Tendsto (fun e : I ↦ τ (e * y)) (CStarAlgebra.approximateUnit I) (𝓝 (τ y)) :=
    ((WeakDual.toStrongDual τ).continuous.tendsto y).comp (hl.tendsto_mul_right y)
  have hfun : (fun e : I ↦ τ ⟨(e : A) * (y : A), I.mul_mem_right _ (y : A) e.2⟩) =
      (fun e : I ↦ τ (e * y)) := by funext e; congr 1
  rw [hfun] at h1; exact tendsto_nhds_unique h1 h2

private lemma extendIdealState_mem_stateSpace {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {τ : WeakDual ℂ I} (hτ : τ ∈ TauCeti.stateSpace I) :
    extendIdealState I hτ ∈ TauCeti.stateSpace A := by
  have hl := CStarAlgebra.increasingApproximateUnit I
  have hne := hl.neBot
  rw [TauCeti.mem_stateSpace_iff]
  refine ⟨fun a ha ↦ ?_, le_antisymm ?_ ?_⟩
  · let φ₁ := CStarAlgebra.unitizationExtend τ
    have hφ₁_mem : φ₁ ∈ TauCeti.stateSpace I⁺¹ := CStarAlgebra.unitizationExtend_mem_stateSpace hτ
    let ω₁ := TauCeti.stateToPositiveLinearMap φ₁ hφ₁_mem
    have htend_e : Tendsto (fun e : I ↦ τ e) (CStarAlgebra.approximateUnit I) (𝓝 (1 : ℂ)) := by
      simpa [TauCeti.norm_toStrongDual_of_mem_stateSpace hτ] using
        WeakDual.tendsto_approximateUnit_norm_of_map_nonneg
          (fun x hx ↦ TauCeti.map_nonneg_of_mem_stateSpace hτ hx)
    have hdiff_zero : Tendsto (fun e : I ↦
        τ ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩ -
        τ ⟨(e : A) * a * (e : A),
          I.mul_mem_right ((e : A) * a) (e : A) (I.mul_mem_right (e : A) a e.2)⟩)
        (CStarAlgebra.approximateUnit I) (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ᶠ e : I in CStarAlgebra.approximateUnit I,
          ‖τ ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩ -
            τ ⟨(e : A) * a * (e : A),
              I.mul_mem_right ((e : A) * a) (e : A) (I.mul_mem_right (e : A) a e.2)⟩‖ ^ 2 ≤
          ‖(1 : ℂ) - τ e‖ * ‖a‖ ^ 2 := by
        filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he0 he1
        have he_nn : (0 : I⁺¹) ≤ (e : I⁺¹) := Unitization.inr_nonneg_iff.mpr he0
        have he_le1 : (e : I⁺¹) ≤ 1 := by
          have h1 := he_nn.isSelfAdjoint.le_algebraMap_norm_self
          rw [Unitization.norm_inr, Algebra.algebraMap_eq_smul_one] at h1
          have h2 : ‖e‖ • (1 : I⁺¹) ≤ (1 : ℝ) • (1 : I⁺¹) :=
            smul_le_smul_of_nonneg_right he1 zero_le_one
          rw [one_smul] at h2; exact h1.trans h2
        let w : I := ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩
        let d : I⁺¹ := (1 : I⁺¹) - (e : I⁺¹)
        have hd_sq_le : star d * d ≤ d := one_sub_star_mul_self_le he_nn he_le1
        have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω₁ (star (w : I⁺¹)) d
        rw [star_star] at hcs
        have hleft : ω₁ ((w : I⁺¹) * d) =
            τ ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩ -
            τ ⟨(e : A) * a * (e : A),
              I.mul_mem_right ((e : A) * a) (e : A) (I.mul_mem_right (e : A) a e.2)⟩ := by
          change φ₁ ((w : I⁺¹) * d) = _; dsimp [d]; rw [mul_sub, mul_one, ← Unitization.inr_mul]
          have hwe : w * e = ⟨(e : A) * a * (e : A),
              I.mul_mem_right ((e : A) * a) (e : A) (I.mul_mem_right (e : A) a e.2)⟩ :=
            Subtype.ext rfl
          change (WeakDual.toStrongDual φ₁) ((w : I⁺¹) - ((w * e : I) : I⁺¹)) = _
          rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
            CStarAlgebra.unitizationExtend_inr, CStarAlgebra.unitizationExtend_inr, hwe]
        have hr1 : ‖ω₁ ((w : I⁺¹) * star (w : I⁺¹))‖ ≤ ‖a‖ ^ 2 := by
          change ‖φ₁ ((w : I⁺¹) * star (w : I⁺¹))‖ ≤ ‖a‖ ^ 2
          have hw_norm : ‖w‖ ≤ ‖a‖ :=
            (norm_mul_le (e : A) a).trans (mul_le_of_le_one_left (norm_nonneg a) he1)
          calc ‖φ₁ ((w : I⁺¹) * star (w : I⁺¹))‖
            _ ≤ ‖WeakDual.toStrongDual φ₁‖ * ‖(w : I⁺¹) * star (w : I⁺¹)‖ :=
                (WeakDual.toStrongDual φ₁).le_opNorm _
            _ ≤ 1 * (‖(w : I⁺¹)‖ * ‖star (w : I⁺¹)‖) :=
                mul_le_mul (TauCeti.norm_toStrongDual_of_mem_stateSpace hφ₁_mem).le
                  (norm_mul_le _ _) (norm_nonneg _) zero_le_one
            _ ≤ ‖a‖ ^ 2 := by rw [norm_star, Unitization.norm_inr, one_mul, ← sq]; gcongr
        have hr2 : ‖ω₁ (star d * d)‖ ≤ ‖(1 : ℂ) - τ e‖ := by
          have hnn1 : 0 ≤ ω₁ (star d * d) := ω₁.map_nonneg (star_mul_self_nonneg d)
          have hle1 : ω₁ (star d * d) ≤ ω₁ d := OrderHomClass.mono ω₁ hd_sq_le
          have hd_val : ω₁ d = (1 : ℂ) - τ e := by
            change (WeakDual.toStrongDual φ₁) ((1 : I⁺¹) - (e : I⁺¹)) = _
            rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
              TauCeti.map_one_of_mem_stateSpace hφ₁_mem, CStarAlgebra.unitizationExtend_inr]
          rw [hd_val] at hle1
          have hre := (Complex.nonneg_iff.mp (sub_nonneg.mpr hle1)).1
          rw [Complex.sub_re, sub_nonneg] at hre
          rw [complex_norm_of_nonneg hnn1]; exact hre.trans (Complex.re_le_norm _)
        rw [hleft] at hcs
        calc ‖τ ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩ -
              τ ⟨(e : A) * a * (e : A),
                I.mul_mem_right ((e : A) * a) (e : A) (I.mul_mem_right (e : A) a e.2)⟩‖ ^ 2
          _ ≤ ‖ω₁ ((w : I⁺¹) * star (w : I⁺¹))‖ * ‖ω₁ (star d * d)‖ := hcs
          _ ≤ ‖a‖ ^ 2 * ‖(1 : ℂ) - τ e‖ := mul_le_mul hr1 hr2 (norm_nonneg _) (sq_nonneg _)
          _ = ‖(1 : ℂ) - τ e‖ * ‖a‖ ^ 2 := mul_comm _ _
      have hlim_rhs : Tendsto (fun e : I ↦ Real.sqrt (‖(1 : ℂ) - τ e‖ * ‖a‖ ^ 2))
          (CStarAlgebra.approximateUnit I) (𝓝 0) := by
        have h1 : Tendsto (fun e : I ↦ (1 : ℂ) - τ e) (CStarAlgebra.approximateUnit I) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub htend_e
        have h2 : Tendsto (fun e : I ↦ ‖(1 : ℂ) - τ e‖ * ‖a‖ ^ 2)
            (CStarAlgebra.approximateUnit I) (𝓝 0) := by
          simpa using h1.norm.mul_const (‖a‖ ^ 2)
        simpa only [Real.sqrt_zero, Function.comp_def] using
          (Real.continuous_sqrt.tendsto 0).comp h2
      refine squeeze_zero_norm' ?_ hlim_rhs
      filter_upwards [hbound] with e he
      rw [Real.norm_of_nonneg (norm_nonneg _), sub_zero]; exact Real.le_sqrt_of_sq_le he
    have heq_val : extendIdealState I hτ a = extendIdealStateVal I hτ a := by
      simp only [extendIdealState, StrongDual.toWeakDual_apply, LinearMap.mkContinuous_apply]
      rfl
    have htend_sym : Tendsto (fun e : I ↦
        τ ⟨(e : A) * a * (e : A),
          I.mul_mem_right ((e : A) * a) (e : A) (I.mul_mem_right (e : A) a e.2)⟩)
        (CStarAlgebra.approximateUnit I) (𝓝 (extendIdealState I hτ a)) := by
      rw [heq_val]
      simpa using (tendsto_extendIdealStateVal I hτ a).sub hdiff_zero
    have hev_nn : ∀ᶠ e : I in CStarAlgebra.approximateUnit I,
        0 ≤ τ ⟨(e : A) * a * (e : A),
          I.mul_mem_right ((e : A) * a) (e : A) (I.mul_mem_right (e : A) a e.2)⟩ := by
      filter_upwards [hl.eventually_nonneg] with e he0
      refine TauCeti.map_nonneg_of_mem_stateSpace hτ ?_
      change 0 ≤ (e : A) * a * (e : A)
      obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
      have he0' : (0 : A) ≤ (e : A) := he0
      have he_sa : star (e : A) = (e : A) := he0'.isSelfAdjoint.star_eq
      have hrew : (e : A) * a * (e : A) = star (s * (e : A)) * (s * (e : A)) := by
        rw [hs, star_mul, he_sa]; noncomm_ring
      rw [hrew]; exact star_mul_self_nonneg _
    have hre_nn : 0 ≤ (extendIdealState I hτ a).re :=
      ge_of_tendsto ((Complex.continuous_re.tendsto _).comp htend_sym)
        (hev_nn.mono fun _ h ↦ (Complex.nonneg_iff.mp h).1)
    have him_eq : (extendIdealState I hτ a).im = 0 :=
      tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp htend_sym)
        (tendsto_const_nhds.congr' (hev_nn.mono fun _ h ↦ (Complex.nonneg_iff.mp h).2))
    exact Complex.nonneg_iff.mpr ⟨hre_nn, him_eq.symm⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    rw [one_mul, WeakDual.toStrongDual_apply]
    change ‖extendIdealStateVal I hτ a‖ ≤ ‖a‖
    refine le_of_tendsto (tendsto_extendIdealStateVal I hτ a).norm ?_
    filter_upwards [hl.eventually_norm] with e he
    calc ‖τ ⟨(e : A) * a, I.mul_mem_right _ a e.2⟩‖
      _ ≤ ‖WeakDual.toStrongDual τ‖ * ‖(⟨(e : A) * a, I.mul_mem_right _ a e.2⟩ : I)‖ :=
          (WeakDual.toStrongDual τ).le_opNorm _
      _ ≤ 1 * (‖e‖ * ‖a‖) :=
          mul_le_mul (TauCeti.norm_toStrongDual_of_mem_stateSpace hτ).le
            (norm_mul_le (e : A) a) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖a‖) := by gcongr
      _ = ‖a‖ := by ring
  · rw [← TauCeti.norm_toStrongDual_of_mem_stateSpace hτ]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    rw [WeakDual.toStrongDual_apply]
    have hy : τ y = extendIdealState I hτ (y : A) := by
      have h := DFunLike.congr_fun (pullback_extendIdealState I hτ) y
      rw [idealRestrict_apply] at h
      exact h.symm
    rw [hy]; exact (WeakDual.toStrongDual (extendIdealState I hτ)).le_opNorm (y : A)

/-- **Lemma 3.3**: If `ρ` is a pure state of a $C^*$-algebra `A` and `I` is a
closed two-sided ideal of `A` such that `‖ρ|_I‖ = 1`, then `ρ|_I` is a pure state of `I`. -/
theorem mem_extremePoints_stateSpace_restrict_of_norm_eq_one {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {ρ : WeakDual ℂ A} (hρ : ρ ∈ extremePoints ℝ (TauCeti.stateSpace A))
    (hnorm : ‖WeakDual.toStrongDual (idealRestrict I ρ)‖ = 1) :
    idealRestrict I ρ ∈ extremePoints ℝ (TauCeti.stateSpace I) := by
  let τ₀ := idealRestrict I ρ
  have hτ₀_mem : τ₀ ∈ TauCeti.stateSpace I :=
    TauCeti.mem_stateSpace_iff.mpr ⟨fun x hx ↦ by
      rw [idealRestrict_apply]
      exact TauCeti.map_nonneg_of_mem_stateSpace hρ.1 hx, hnorm⟩
  refine ⟨hτ₀_mem, fun τ₁ hτ₁ τ₂ hτ₂ ⟨s, t, hs, ht, hst, hcomb⟩ ↦ ?_⟩
  let ρ₁ := extendIdealState I hτ₁
  let ρ₂ := extendIdealState I hτ₂
  have hρ₁ : ρ₁ ∈ TauCeti.stateSpace A := extendIdealState_mem_stateSpace I hτ₁
  have hρ₂ : ρ₂ ∈ TauCeti.stateSpace A := extendIdealState_mem_stateSpace I hτ₂
  let ψ : WeakDual ℂ A := s • ρ₁ + t • ρ₂
  have hψ : ψ ∈ TauCeti.stateSpace A := TauCeti.convex_stateSpace hρ₁ hρ₂ hs.le ht.le hst
  have hψ_agree : idealRestrict I ψ = idealRestrict I ρ := by
    refine DFunLike.ext _ _ fun y ↦ ?_
    have h1 := DFunLike.congr_fun (pullback_extendIdealState I hτ₁) y
    have h2 := DFunLike.congr_fun (pullback_extendIdealState I hτ₂) y
    have h3 := DFunLike.congr_fun hcomb y
    rw [idealRestrict_apply] at h1 h2 ⊢
    change (s • WeakDual.toStrongDual ρ₁ + t • WeakDual.toStrongDual ρ₂) (y : A) = τ₀ y
    rw [add_apply, smul_apply, smul_apply, WeakDual.toStrongDual_apply,
      WeakDual.toStrongDual_apply, h1, h2]
    change (s • WeakDual.toStrongDual τ₁ + t • WeakDual.toStrongDual τ₂) y = τ₀ y at h3
    rw [add_apply, smul_apply, smul_apply, WeakDual.toStrongDual_apply,
      WeakDual.toStrongDual_apply] at h3
    exact h3
  have hψ_eq_ρ : ψ = ρ :=
    unique_state_extension_of_norm_eq_one I hψ hρ.1 hψ_agree (by rw [hψ_agree]; exact hnorm)
  have hρ₁_eq_ρ : ρ₁ = ρ := hρ.2 hρ₁ hρ₂ ⟨s, t, hs, ht, hst, hψ_eq_ρ⟩
  rw [← pullback_extendIdealState I hτ₁]
  exact congrArg (idealRestrict I) hρ₁_eq_ρ

/-- **Lemma 3.4**: Let `I` and `J` be closed two-sided ideals of a $C^*$-algebra
`A` such that `I ⊓ J = ⊥`, and let `ρ` be a pure state of `A` with `‖ρ|_(I ⊔ J)‖ = 1`. Then
`ρ|_I = 0` or `ρ|_J = 0`. -/
theorem pullbackFunctional_eq_zero_or_eq_zero_of_inf_eq_bot {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {I J : TwoSidedIdeal A} [hI : IsClosed (I : Set A)] [hJ : IsClosed (J : Set A)]
    (hIJ : I ⊓ J = ⊥) {ρ : WeakDual ℂ A} (hρ : ρ ∈ extremePoints ℝ (TauCeti.stateSpace A))
    (_hnorm : ‖WeakDual.toStrongDual (@idealRestrict A _ _ _ (I ⊔ J : TwoSidedIdeal A)
      (TwoSidedIdeal.isClosed_sup I J) ρ)‖ = 1) :
    idealRestrict I ρ = 0 ∨ idealRestrict J ρ = 0 := by
  rcases norm_pullbackFunctional_eq_zero_or_one_of_pure I hρ with hI0 | hI1
  · left; exact DFunLike.ext _ _ fun x ↦ congrArg (fun f : I →L[ℂ] ℂ ↦ f x) (norm_eq_zero.mp hI0)
  · rcases norm_pullbackFunctional_eq_zero_or_one_of_pure J hρ with hJ0 | hJ1
    · right; exact DFunLike.ext _ _ fun y ↦ congrArg (fun f : J →L[ℂ] ℂ ↦ f y) (norm_eq_zero.mp hJ0)
    · exfalso
      let τI := idealRestrict I ρ
      let τJ := idealRestrict J ρ
      have hτI_pos : ∀ x : I, 0 ≤ x → 0 ≤ τI x := fun x hx ↦ by
        rw [idealRestrict_apply]; exact TauCeti.map_nonneg_of_mem_stateSpace hρ.1 hx
      have hτJ_pos : ∀ y : J, 0 ≤ y → 0 ≤ τJ y := fun y hy ↦ by
        rw [idealRestrict_apply]; exact TauCeti.map_nonneg_of_mem_stateSpace hρ.1 hy
      have hlI := CStarAlgebra.increasingApproximateUnit I
      have hlJ := CStarAlgebra.increasingApproximateUnit J
      have hneI := hlI.neBot
      have hneJ := hlJ.neBot
      have htendI :
          Tendsto (fun e : I ↦ ρ (e : A)) (CStarAlgebra.approximateUnit I) (𝓝 (1 : ℂ)) := by
        have h1 := WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hτI_pos
        rw [hI1, Complex.ofReal_one] at h1
        simpa only [τI, idealRestrict_apply] using h1
      have htendJ :
          Tendsto (fun f : J ↦ ρ (f : A)) (CStarAlgebra.approximateUnit J) (𝓝 (1 : ℂ)) := by
        have h1 := WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hτJ_pos
        rw [hJ1, Complex.ofReal_one] at h1
        simpa only [τJ, idealRestrict_apply] using h1
      have hevI : ∀ᶠ e : I in CStarAlgebra.approximateUnit I,
          0 ≤ e ∧ ‖e‖ ≤ 1 ∧ 3 / 4 < (ρ (e : A)).re := by
        refine hlI.eventually_nonneg.and (hlI.eventually_norm.and ?_)
        have hre := (Complex.continuous_re.tendsto (1 : ℂ)).comp htendI
        exact (tendsto_order.mp hre).1 (3 / 4) (by norm_num)
      have hevJ : ∀ᶠ f : J in CStarAlgebra.approximateUnit J,
          0 ≤ f ∧ ‖f‖ ≤ 1 ∧ 3 / 4 < (ρ (f : A)).re := by
        refine hlJ.eventually_nonneg.and (hlJ.eventually_norm.and ?_)
        have hre := (Complex.continuous_re.tendsto (1 : ℂ)).comp htendJ
        exact (tendsto_order.mp hre).1 (3 / 4) (by norm_num)
      obtain ⟨e, he0, he1, he_re⟩ := hevI.exists
      obtain ⟨f, hf0, hf1, hf_re⟩ := hevJ.exists
      have hef0 : (e : A) * (f : A) = 0 := by
        rw [← TwoSidedIdeal.mem_bot A, ← hIJ]
        exact ⟨I.mul_mem_right (e : A) (f : A) e.2, J.mul_mem_left (e : A) (f : A) f.2⟩
      have hfe0 : (f : A) * (e : A) = 0 := by
        rw [← TwoSidedIdeal.mem_bot A, ← hIJ]
        exact ⟨I.mul_mem_left (f : A) (e : A) e.2, J.mul_mem_right (f : A) (e : A) f.2⟩
      let z : A := (e : A) + (f : A)
      have hz_nn : 0 ≤ z := add_nonneg he0 hf0
      have hz_sq_le : z * z ≤ z := by
        have hzz : z * z = (e : A) * (e : A) + (f : A) * (f : A) := by
          dsimp [z]; rw [add_mul, mul_add, mul_add, hef0, hfe0]; abel
        rw [hzz]
        exact add_le_add (mul_self_le_self_of_nonneg_of_norm_le_one he0 he1)
          (mul_self_le_self_of_nonneg_of_norm_le_one hf0 hf1)
      have hz_norm : ‖z‖ ≤ 1 := by
        have hsq : ‖z‖ ^ 2 ≤ ‖z‖ := by
          rw [sq, ← CStarRing.norm_star_mul_self, hz_nn.isSelfAdjoint.star_eq]
          have hz_sq_nn : 0 ≤ z * z := by
            simpa only [hz_nn.isSelfAdjoint.star_eq] using star_mul_self_nonneg z
          exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hz_sq_le hz_sq_nn
        nlinarith [norm_nonneg z]
      have hρz : (ρ z).re ≤ 1 := by
        calc (ρ z).re ≤ ‖ρ z‖ := Complex.re_le_norm _
          _ ≤ ‖WeakDual.toStrongDual ρ‖ * ‖z‖ := (WeakDual.toStrongDual ρ).le_opNorm z
          _ ≤ 1 * 1 := mul_le_mul (TauCeti.norm_toStrongDual_of_mem_stateSpace hρ.1).le
              hz_norm (norm_nonneg z) zero_le_one
          _ = 1 := mul_one 1
      have hρz_eq : (ρ z).re = (ρ (e : A)).re + (ρ (f : A)).re := by
        change ((WeakDual.toStrongDual ρ) ((e : A) + (f : A))).re = _
        rw [map_add, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, Complex.add_re]
      linarith

end IdealStates

/-! ### Theorem 3.5: Primeness from Equivalence of Quasi-Strong and Original Orthogonality -/

section Theorem3_5

private lemma exists_op_smul_ne_zero_of_isFull' {A M : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M]
    [CStarModule Aᵐᵒᵖ M] (hfull : IsFullCStarModule A M) {a : A} (ha : a ≠ 0) :
    ∃ m : M, op a • m ≠ 0 := by
  by_contra! hall
  let S := Submodule.span ℂ (Set.range fun p : M × M ↦ cstarInner A p.1 p.2)
  have hS_ann : ∀ b ∈ S, b * a = 0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨⟨m₁, m₂⟩, rfl⟩
      rw [← cstarInner_op_smul_right, hall m₂, cstarInner_zero_right]
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_mul_assoc, hx, smul_zero]
  have hcl_ann : ∀ b : A, b * a = 0 := by
    intro b
    have hb_mem : b ∈ (S.topologicalClosure : Set A) := by rw [hfull]; trivial
    have hclosed : IsClosed {x : A | x * a = 0} :=
      isClosed_eq (continuous_mul_const a) continuous_const
    exact hclosed.mem_of_tendsto (mem_closure_iff_seq_limit.mp hb_mem).choose_spec.2
      (Eventually.of_forall fun n ↦
        hS_ann _ ((mem_closure_iff_seq_limit.mp hb_mem).choose_spec.1 n))
  have hstar : star a * a = 0 := hcl_ann (star a)
  have hnorm : ‖a‖ ^ 2 = 0 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hstar, norm_zero]
  exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- **Theorem 3.5**: If `M` is a full right Hilbert `A`-module over a
complex $C^*$-algebra `A` on which quasi-strong and ordinary Birkhoff–James orthogonality are
equivalent, then `A` is a prime ring. -/
theorem isPrimeRing_of_bjEquivQuasiStrong (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]
    (hfull : IsFullCStarModule A M) (heq : BJEquivQuasiStrong A M) :
    IsPrimeRing A := by
  rw [isPrimeRing_iff_isPrime_bot, TwoSidedIdeal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {I₀ J₀} hIJ₀ ↦ ?_⟩
  · rcases subsingleton_or_nontrivial A with hsub | _
    · obtain ⟨ρ, hρ, -, -⟩ := (heq 0 0).mpr (birkhoffJamesOrthogonal_zero_left ℂ 0)
      have hzero : WeakDual.toStrongDual ρ = 0 := by ext a; simp [Subsingleton.elim a 0]
      have hnorm := TauCeti.norm_toStrongDual_of_mem_stateSpace hρ.1
      rw [hzero, norm_zero] at hnorm; exact zero_ne_one hnorm
    · obtain ⟨x, hx⟩ := exists_ne (0 : A)
      exact hx ((TwoSidedIdeal.mem_bot A).mp (htop.symm ▸ TwoSidedIdeal.mem_top A))
  · by_contra! hnot
    obtain ⟨hI₀_ne, hJ₀_ne⟩ := hnot
    let I : TwoSidedIdeal A := I₀.topologicalClosure
    let J : TwoSidedIdeal A := J₀.topologicalClosure
    have hI_cl : IsClosed (I : Set A) := I₀.isClosed_topologicalClosure
    have hJ_cl : IsClosed (J : Set A) := J₀.isClosed_topologicalClosure
    have hIJ_mul : ∀ x ∈ I, ∀ y ∈ J, x * y = 0 := by
      intro x hx y hy
      rw [TwoSidedIdeal.mem_topologicalClosure] at hx hy
      have h0 : x * y ∈ closure ({0} : Set A) :=
        map_mem_closure₂ continuous_mul hx hy fun a ha b hb ↦ by
          rw [Set.mem_singleton_iff, ← TwoSidedIdeal.mem_bot A]
          exact hIJ₀ (TwoSidedIdeal.mul_mem_mul ha hb)
      rwa [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at h0
    have hIJ_inf : I ⊓ J = ⊥ := by
      refine eq_bot_iff.mpr fun z ⟨hzI, hzJ⟩ ↦ ?_
      rw [TwoSidedIdeal.mem_bot]
      have hprod : star z * z = 0 := hIJ_mul (star z) (I.star_mem_of_isClosed hzI) z hzJ
      have hsq : ‖z‖ ^ 2 = 0 := by rw [sq, ← CStarRing.norm_star_mul_self, hprod, norm_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    obtain ⟨a, haI₀, ha_ne⟩ : ∃ a ∈ I₀, a ≠ 0 := by
      by_contra! hall; exact hI₀_ne fun x hx ↦ (TwoSidedIdeal.mem_bot A).mpr (hall x hx)
    obtain ⟨b, hbJ₀, hb_ne⟩ : ∃ b ∈ J₀, b ≠ 0 := by
      by_contra! hall; exact hJ₀_ne fun y hy ↦ (TwoSidedIdeal.mem_bot A).mpr (hall y hy)
    have haI : a ∈ I := I₀.le_topologicalClosure haI₀
    have hbJ : b ∈ J := J₀.le_topologicalClosure hbJ₀
    obtain ⟨x₀, hx₀⟩ := exists_op_smul_ne_zero_of_isFull' hfull ha_ne
    obtain ⟨y₀, hy₀⟩ := exists_op_smul_ne_zero_of_isFull' hfull hb_ne
    let u : M := ‖op a • x₀‖⁻¹ • (op a • x₀)
    let v : M := ‖op b • y₀‖⁻¹ • (op b • y₀)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
    have hv_norm : ‖v‖ = 1 := by
      dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]
    let p : A := cstarInner A u u
    let q : A := cstarInner A v v
    have hp_nn : 0 ≤ p := cstarInner_self_nonneg A u
    have hq_nn : 0 ≤ q := cstarInner_self_nonneg A v
    have hp_norm : ‖p‖ = 1 := by dsimp [p]; rw [norm_cstarInner_self A u, hu_norm, one_pow]
    have hq_norm : ‖q‖ = 1 := by dsimp [q]; rw [norm_cstarInner_self A v, hv_norm, one_pow]
    have hpI : p ∈ I := by
      dsimp only [p, u]; rw [← Complex.coe_smul, cstarInner_smul_left, cstarInner_smul_right,
        cstarInner_op_smul_right]
      exact I.smul_mem_of_isClosed _ (I.smul_mem_of_isClosed _ (I.mul_mem_left _ a haI))
    have hqJ : q ∈ J := by
      dsimp only [q, v]; rw [← Complex.coe_smul, cstarInner_smul_left, cstarInner_smul_right,
        cstarInner_op_smul_right]
      exact J.smul_mem_of_isClosed _ (J.smul_mem_of_isClosed _ (J.mul_mem_left _ b hbJ))
    have hpq : p * q = 0 := hIJ_mul p hpI q hqJ
    have hqp : q * p = 0 := by
      rw [← star_star (q * p), star_mul, hp_nn.isSelfAdjoint.star_eq,
        hq_nn.isSelfAdjoint.star_eq, hpq, star_zero]
    have huv_inner : cstarInner A u v = 0 := by
      have h1 : cstarInner A u v ∈ I := by
        dsimp only [u]; rw [← Complex.coe_smul, cstarInner_smul_left, cstarInner_op_smul_left]
        exact I.smul_mem_of_isClosed _
          (I.mul_mem_right (star a) _ (I.star_mem_of_isClosed haI))
      have h2 : cstarInner A u v ∈ J := by
        dsimp only [v]; rw [← Complex.coe_smul, cstarInner_smul_right, cstarInner_op_smul_right]
        exact J.smul_mem_of_isClosed _ (J.mul_mem_left _ b hbJ)
      rw [← TwoSidedIdeal.mem_bot A, ← hIJ_inf]; exact ⟨h1, h2⟩
    have hvu_inner : cstarInner A v u = 0 := by rw [← star_cstarInner, huv_inner, star_zero]
    have hlin_inner (α β : ℂ) :
        cstarInner A (α • u + β • v) (α • u + β • v) =
          (‖α‖ ^ 2 : ℝ) • p + (‖β‖ ^ 2 : ℝ) • q := by
      simp only [cstarInner_add_left, cstarInner_add_right, cstarInner_smul_left,
        cstarInner_smul_right, huv_inner, hvu_inner, smul_zero, add_zero, zero_add,
        ← Complex.coe_smul, p, q]
      have ha_sq : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, RCLike.conj_mul, Complex.ofReal_pow]; rfl
      have hb_sq : star β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, RCLike.conj_mul, Complex.ofReal_pow]; rfl
      rw [smul_smul, smul_smul, mul_comm α (star α), mul_comm β (star β), ha_sq, hb_sq]
    have hpq_sum_norm : ‖p + q‖ ≤ 1 := by
      have hsq_le : (p + q) * (p + q) ≤ p + q := by
        have hexp : (p + q) * (p + q) = p * p + q * q := by
          rw [add_mul, mul_add, mul_add, hpq, hqp]; abel
        rw [hexp]
        exact add_le_add (mul_self_le_self_of_nonneg_of_norm_le_one hp_nn hp_norm.le)
          (mul_self_le_self_of_nonneg_of_norm_le_one hq_nn hq_norm.le)
      have hsq_nn : 0 ≤ (p + q) * (p + q) := by
        simpa only [(add_nonneg hp_nn hq_nn).isSelfAdjoint.star_eq] using
          star_mul_self_nonneg (p + q)
      have hsq : ‖p + q‖ ^ 2 ≤ ‖p + q‖ := by
        rw [sq, ← CStarRing.norm_star_mul_self, (add_nonneg hp_nn hq_nn).isSelfAdjoint.star_eq]
        exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hsq_le hsq_nn
      nlinarith [norm_nonneg (p + q)]
    have hnorm_comb (α β : ℂ) : ‖α • u + β • v‖ ^ 2 = max (‖α‖ ^ 2) (‖β‖ ^ 2) := by
      rw [← norm_cstarInner_self A (α • u + β • v), hlin_inner]
      let r₁ : ℝ := ‖α‖ ^ 2
      let r₂ : ℝ := ‖β‖ ^ 2
      let m : ℝ := max r₁ r₂
      have hm_nn : 0 ≤ m := le_max_of_le_left (sq_nonneg _)
      refine le_antisymm ?_ ?_
      · have hle : r₁ • p + r₂ • q ≤ m • (p + q) := by
          rw [smul_add]
          exact add_le_add (smul_le_smul_of_nonneg_right (le_max_left r₁ r₂) hp_nn)
            (smul_le_smul_of_nonneg_right (le_max_right r₁ r₂) hq_nn)
        calc ‖r₁ • p + r₂ • q‖ ≤ ‖m • (p + q)‖ :=
              CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
                (add_nonneg (smul_nonneg (sq_nonneg _) hp_nn) (smul_nonneg (sq_nonneg _) hq_nn))
          _ = m * ‖p + q‖ := by rw [norm_smul, Real.norm_of_nonneg hm_nn]
          _ ≤ m * 1 := mul_le_mul_of_nonneg_left hpq_sum_norm hm_nn
          _ = m := mul_one m
      · refine max_le ?_ ?_
        · have hle : r₁ • p ≤ r₁ • p + r₂ • q :=
            le_add_of_nonneg_right (smul_nonneg (sq_nonneg _) hq_nn)
          calc r₁ = ‖r₁ • p‖ := by
                rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), hp_norm, mul_one]
            _ ≤ ‖r₁ • p + r₂ • q‖ :=
                CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (smul_nonneg (sq_nonneg _) hp_nn)
        · have hle : r₂ • q ≤ r₁ • p + r₂ • q :=
            le_add_of_nonneg_left (smul_nonneg (sq_nonneg _) hp_nn)
          calc r₂ = ‖r₂ • q‖ := by
                rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), hq_norm, mul_one]
            _ ≤ ‖r₁ • p + r₂ • q‖ :=
                CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (smul_nonneg (sq_nonneg _) hq_nn)
    have huv_norm : ‖u + v‖ = 1 := by
      have h := hnorm_comb 1 1
      simp only [one_smul, norm_one, one_pow, max_self] at h
      nlinarith [norm_nonneg (u + v)]
    have hbj : BirkhoffJamesOrthogonal ℂ (u + v) (u - v) := by
      intro c
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hrew : (u + v) + c • (u - v) = (1 + c) • u + (1 - c) • v := by
        rw [smul_sub, add_smul, sub_smul, one_smul, one_smul]; abel
      rw [huv_norm, one_pow, hrew, hnorm_comb]
      have htri : (2 : ℝ) ≤ ‖1 + c‖ + ‖1 - c‖ := by
        calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
          _ = ‖(1 + c) + (1 - c)‖ := by ring_nf
          _ ≤ ‖1 + c‖ + ‖1 - c‖ := norm_add_le _ _
      rcases le_total ‖1 + c‖ ‖1 - c‖ with hle | hle
      · exact le_max_of_le_right (one_le_pow₀ (by linarith))
      · exact le_max_of_le_left (one_le_pow₀ (by linarith))
    obtain ⟨ρ, hρ, hρ_xx, hρ_xy⟩ := (heq (u + v) (u - v)).mpr hbj
    have hxx_eq : cstarInner A (u + v) (u + v) = p + q := by
      have h := hlin_inner 1 1
      simpa only [one_smul, norm_one, one_pow] using h
    have hxy_eq : cstarInner A (u + v) (u - v) = p - q := by
      simp only [cstarInner_add_left, cstarInner_sub_right, huv_inner, hvu_inner, p, q]; abel
    rw [hxx_eq, huv_norm, one_pow, Complex.ofReal_one] at hρ_xx
    rw [hxy_eq] at hρ_xy
    have hρ_sum : ρ p + ρ q = 1 := by
      have h := hρ_xx; change (WeakDual.toStrongDual ρ) (p + q) = 1 at h
      rwa [map_add, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply] at h
    have hρ_sub : ρ p = ρ q := by
      have h := hρ_xy; change (WeakDual.toStrongDual ρ) (p - q) = 0 at h
      rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, sub_eq_zero] at h
      exact h
    let K := (I ⊔ J : TwoSidedIdeal A)
    have hK_cl : IsClosed (K : Set A) := TwoSidedIdeal.isClosed_sup I J
    have hK_norm : ‖WeakDual.toStrongDual (idealRestrict K ρ)‖ = 1 := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        rw [one_mul, WeakDual.toStrongDual_apply, idealRestrict_apply]
        exact TauCeti.norm_apply_le_of_mem_stateSpace hρ.1 (x : A)
      · let pqK : K := ⟨p + q, TwoSidedIdeal.mem_sup.mpr ⟨p, hpI, q, hqJ, rfl⟩⟩
        have hval : (idealRestrict K ρ) pqK = 1 := by
          rw [idealRestrict_apply]
          exact hρ_xx
        calc (1 : ℝ) = ‖(idealRestrict K ρ) pqK‖ := by rw [hval, norm_one]
          _ ≤ ‖WeakDual.toStrongDual (idealRestrict K ρ)‖ * ‖pqK‖ :=
              (WeakDual.toStrongDual (idealRestrict K ρ)).le_opNorm pqK
          _ ≤ ‖WeakDual.toStrongDual (idealRestrict K ρ)‖ * 1 :=
              mul_le_mul_of_nonneg_left hpq_sum_norm (norm_nonneg _)
          _ = ‖WeakDual.toStrongDual (idealRestrict K ρ)‖ := mul_one _
    rcases pullbackFunctional_eq_zero_or_eq_zero_of_inf_eq_bot hIJ_inf hρ hK_norm with hI0 | hJ0
    · have hp0 : ρ p = 0 := by
        have h := DFunLike.congr_fun hI0 ⟨p, hpI⟩; rwa [idealRestrict_apply] at h
      rw [hp0, ← hρ_sub, hp0, add_zero] at hρ_sum; exact zero_ne_one hρ_sum
    · have hq0 : ρ q = 0 := by
        have h := DFunLike.congr_fun hJ0 ⟨q, hqJ⟩; rwa [idealRestrict_apply] at h
      rw [hq0, hρ_sub, hq0, add_zero] at hρ_sum; exact zero_ne_one hρ_sum

/-- **Theorem 3.5 (literal algebra hypothesis)**: if quasi-strong and ordinary
Birkhoff–James orthogonality are equivalent on `A` itself (as stated literally in `main.tex`),
then `A` is a prime ring. -/
theorem isPrimeRing_of_bjEquivQuasiStrong_algebra (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]
    (hfull : IsFullCStarModule A M) (heq : BJEquivQuasiStrong A A) :
    IsPrimeRing A :=
  isPrimeRing_of_bjEquivQuasiStrong A M hfull fun x y ↦
    (quasiStrongBirkhoffJamesOrthogonal_iff_cstarInner x y).trans
      ((heq (cstarInner A x x) (cstarInner A x y)).trans
        (birkhoffJamesOrthogonal_iff_cstarInner x y).symm)

end Theorem3_5

/-! ### Corollary 3.6: Characterization of Equivalence of Strong and Original Orthogonality -/

section Corollary3_6

private lemma pullback_unitization_pure' {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ₁ : WeakDual ℂ A⁺¹}
    (hφ₁ : φ₁ ∈ extremePoints ℝ (TauCeti.stateSpace A⁺¹))
    {u : A} (hu_norm : ‖u‖ = 1) (hu_val : φ₁ (u : A⁺¹) = 1) :
    TauCeti.pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ ∈
      extremePoints ℝ (TauCeti.stateSpace A) := by
  let ψ := TauCeti.pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
  have hψ_mem : ψ ∈ TauCeti.stateSpace A := by
    rw [TauCeti.mem_stateSpace_iff]
    refine ⟨fun a ha ↦ ?_, le_antisymm ?_ ?_⟩
    · rw [TauCeti.pullbackFunctional_apply]
      exact TauCeti.map_nonneg_of_mem_stateSpace hφ₁.1 (Unitization.inr_nonneg_iff.mpr ha)
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
      rw [one_mul, WeakDual.toStrongDual_apply, TauCeti.pullbackFunctional_apply]
      calc ‖φ₁ (a : A⁺¹)‖ ≤ ‖WeakDual.toStrongDual φ₁‖ * ‖(a : A⁺¹)‖ :=
            (WeakDual.toStrongDual φ₁).le_opNorm _
        _ = ‖a‖ := by
            rw [TauCeti.norm_toStrongDual_of_mem_stateSpace hφ₁.1, one_mul, Unitization.norm_inr]
    · calc (1 : ℝ) = ‖φ₁ (u : A⁺¹)‖ := by rw [hu_val, norm_one]
        _ = ‖(WeakDual.toStrongDual ψ) u‖ := by
            rw [WeakDual.toStrongDual_apply, TauCeti.pullbackFunctional_apply]; rfl
        _ ≤ ‖WeakDual.toStrongDual ψ‖ * ‖u‖ := (WeakDual.toStrongDual ψ).le_opNorm u
        _ = ‖WeakDual.toStrongDual ψ‖ := by rw [hu_norm, mul_one]
  refine ⟨hψ_mem, fun ψ₁ hψ₁ ψ₂ hψ₂ ⟨s, t, hs, ht, hst, hcomb⟩ ↦ ?_⟩
  have hcomb_ext :
      s • CStarAlgebra.unitizationExtend ψ₁ + t • CStarAlgebra.unitizationExtend ψ₂ =
        CStarAlgebra.unitizationExtend ψ := by
    refine DFunLike.ext _ _ fun w ↦ ?_
    have hw : w = w.fst • (1 : A⁺¹) + (w.snd : A⁺¹) :=
      Unitization.ext (by simp) (by simp)
    have h_inr := DFunLike.congr_fun hcomb w.snd
    change s • ψ₁ w.snd + t • ψ₂ w.snd = ψ w.snd at h_inr
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    change s • (WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ψ₁))
        (w.fst • 1 + (w.snd : A⁺¹)) +
      t • (WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ψ₂))
        (w.fst • 1 + (w.snd : A⁺¹)) =
      (WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ψ)) (w.fst • 1 + (w.snd : A⁺¹))
    simp only [map_add, map_smul, WeakDual.toStrongDual_apply,
      TauCeti.map_one_of_mem_stateSpace (CStarAlgebra.unitizationExtend_mem_stateSpace hψ₁),
      TauCeti.map_one_of_mem_stateSpace (CStarAlgebra.unitizationExtend_mem_stateSpace hψ₂),
      TauCeti.map_one_of_mem_stateSpace (CStarAlgebra.unitizationExtend_mem_stateSpace hψ_mem),
      CStarAlgebra.unitizationExtend_inr]
    calc s • (w.fst • (1 : ℂ) + ψ₁ w.snd) + t • (w.fst • (1 : ℂ) + ψ₂ w.snd)
      _ = ((s + t : ℝ) : ℂ) * w.fst + (s • ψ₁ w.snd + t • ψ₂ w.snd) := by
          simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_add]; ring
      _ = w.fst • (1 : ℂ) + ψ w.snd := by
          rw [hst, Complex.ofReal_one, one_mul, h_inr, smul_eq_mul, mul_one]
  have h_ext_eq : CStarAlgebra.unitizationExtend ψ = φ₁ := by
    refine DFunLike.ext _ _ fun w ↦ ?_
    have hw : w = w.fst • (1 : A⁺¹) + (w.snd : A⁺¹) := Unitization.ext (by simp) (by simp)
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    change (WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ψ))
        (w.fst • 1 + (w.snd : A⁺¹)) =
      (WeakDual.toStrongDual φ₁) (w.fst • 1 + (w.snd : A⁺¹))
    simp only [map_add, map_smul, WeakDual.toStrongDual_apply,
      TauCeti.map_one_of_mem_stateSpace (CStarAlgebra.unitizationExtend_mem_stateSpace hψ_mem),
      TauCeti.map_one_of_mem_stateSpace hφ₁.1, CStarAlgebra.unitizationExtend_inr, ψ,
      TauCeti.pullbackFunctional_apply]; rfl
  have h1 := hφ₁.2 (CStarAlgebra.unitizationExtend_mem_stateSpace hψ₁)
    (CStarAlgebra.unitizationExtend_mem_stateSpace hψ₂)
    ⟨s, t, hs, ht, hst, h_ext_eq ▸ hcomb_ext⟩
  refine DFunLike.ext _ _ fun a ↦ ?_
  have ha := DFunLike.congr_fun h1 (a : A⁺¹)
  simpa [CStarAlgebra.unitizationExtend_inr] using ha

private lemma bjEquivStrong_iff_and {A M : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] [NormedAddCommGroup M] [NormedSpace ℂ M]
    [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M] :
    BJEquivStrong A M ↔ BJEquivStrongQuasiStrong A M ∧ BJEquivQuasiStrong A M := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ⟨strongBirkhoffJamesOrthogonal_imp_quasiStrong,
      fun hq ↦ (h x y).mpr (quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames hq)⟩,
    fun x y ↦ ⟨quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames,
      fun hbj ↦ strongBirkhoffJamesOrthogonal_imp_quasiStrong ((h x y).mpr hbj)⟩⟩,
    fun ⟨h1, h2⟩ x y ↦ (h1 x y).trans (h2 x y)⟩

private lemma bjEquivQuasiStrong_of_starAlgEquiv_complex {A M : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]
    (e : A ≃⋆ₐ[ℂ] ℂ) : BJEquivQuasiStrong A M := by
  intro x y
  rw [quasiStrongBirkhoffJamesOrthogonal_iff_cstarInner (A := A),
    birkhoffJamesOrthogonal_iff_cstarInner (A := A)]
  refine ⟨quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames, fun hbj ↦ ?_⟩
  let a : A := cstarInner A x x
  let b : A := cstarInner A x y
  by_cases ha : a = 0
  · obtain ⟨ρ, hρ⟩ := extremePoints_stateSpace_nonempty (A := A)
    exact ⟨ρ, hρ, by simp [a, ha], by simp [a, ha]⟩
  · have hb0 : b = 0 := by
      by_contra hb
      have heb : e b ≠ 0 := fun h0 ↦ hb (e.injective (h0.trans (map_zero e).symm))
      have h_iso : Isometry e := StarAlgEquiv.isometry e
      have hstep := hbj (-(e a / e b))
      have hnorm_eq : ‖a + (-(e a / e b)) • b‖ = 0 := by
        rw [← h_iso.norm_map_of_map_zero (map_zero e), map_add, map_smul, smul_eq_mul,
          neg_mul, div_mul_cancel₀ _ heb, add_neg_cancel, norm_zero]
      rw [hnorm_eq] at hstep
      exact ha (norm_eq_zero.mp (le_antisymm hstep (norm_nonneg a)))
    have : Nontrivial A⁺¹ := ⟨(1 : A⁺¹), 0, one_ne_zero⟩
    obtain ⟨φ₁, hφ₁, hφ₁_val⟩ := TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm
      (Unitization.inr_nonneg_iff.mpr (cstarInner_self_nonneg A x))
    rw [Unitization.norm_inr, norm_cstarInner_self A x] at hφ₁_val
    have hx_norm_pos : 0 < ‖x‖ ^ 2 := by
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      dsimp [a] at ha_pos; rwa [norm_cstarInner_self A x] at ha_pos
    let u : A := (‖x‖ ^ 2)⁻¹ • a
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u, a]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_norm_pos.le),
        norm_cstarInner_self A x, inv_mul_cancel₀ hx_norm_pos.ne']
    have hu_val : φ₁ (u : A⁺¹) = 1 := by
      dsimp [u, a]; rw [Unitization.inr_smul, ← Complex.coe_smul]
      change (WeakDual.toStrongDual φ₁) _ = 1
      rw [map_smul, WeakDual.toStrongDual_apply, hφ₁_val, smul_eq_mul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hx_norm_pos.ne', Complex.ofReal_one]
    have ha_sq : a * a = (‖x‖ ^ 2 : ℝ) • a := by
      apply e.injective
      change e (a * a) = e ((‖x‖ ^ 2 : ℝ) • a)
      have hea_nn : 0 ≤ e a := map_nonneg e (cstarInner_self_nonneg A x)
      have hea_eq : e a = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.eq_coe_norm_of_nonneg hea_nn, (StarAlgEquiv.isometry e).norm_map_of_map_zero
          (map_zero e), norm_cstarInner_self A x]
      rw [map_mul e a a, ← Complex.coe_smul, map_smul e ((‖x‖ ^ 2 : ℝ) : ℂ) a, smul_eq_mul, hea_eq]
    refine ⟨TauCeti.pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁,
      pullback_unitization_pure' hφ₁ hu_norm hu_val, ?_, ?_⟩
    · rw [cstarInner_self_apply, star_cstarInner, TauCeti.pullbackFunctional_apply,
        show cstarInner A x x * cstarInner A x x = (‖x‖ ^ 2 : ℝ) • a from ha_sq]
      change (WeakDual.toStrongDual φ₁) (((‖x‖ ^ 2 : ℝ) • a : A) : A⁺¹) = _
      rw [Unitization.inr_smul, ← Complex.coe_smul, map_smul, WeakDual.toStrongDual_apply,
        hφ₁_val, smul_eq_mul, ← Complex.ofReal_mul, ← pow_add, norm_cstarInner_self A x,
        ← pow_mul, show 2 + 2 = 2 * 2 by decide]
    · simp [b, hb0, cstarInner_self_apply]

/-- **Corollary 3.6 (Arambašić–Rajić, 2015), general $C^*$-algebra case**: in a full right
Hilbert `A`-module `M` over a nontrivial $C^*$-algebra `A`, strong and ordinary Birkhoff–James
orthogonality are equivalent if and only if `A` is $*$-isomorphic to `ℂ`. -/
theorem bjEquivStrong_iff_nonempty_nonUnitalStarAlgEquiv_complex (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M] (hfull : IsFullCStarModule A M) :
    BJEquivStrong A M ↔ Nonempty (A ≃⋆ₐ[ℂ] ℂ) := by
  rw [bjEquivStrong_iff_and]
  refine ⟨fun ⟨hsq, hqb⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hcomm : IsMulCommutative A :=
      (bjEquivStrongQuasiStrong_iff_isMulCommutative A M hfull).mp hsq
    have hprime : IsPrimeRing A := isPrimeRing_of_bjEquivQuasiStrong A M hfull hqb
    have hcomm1 : ∀ x y : A⁺¹, x * y = y * x := fun x y ↦
      Unitization.ext (mul_comm x.fst y.fst)
        (by simp [Unitization.snd_mul, add_comm, hcomm.is_comm.comm])
    obtain ⟨ρ, hρ⟩ := extremePoints_stateSpace_nonempty (A := A)
    obtain ⟨c, _, _, hρc⟩ := CStarAlgebra.exists_nonneg_norm_eq_one_apply_eq_one hρ
    let φ₁ := CStarAlgebra.unitizationExtend ρ
    have hφ₁_char : φ₁ ∈ WeakDual.characterSpace ℂ A⁺¹ := by
      let : CommRing A⁺¹ := { (inferInstance : Ring A⁺¹) with mul_comm := hcomm1 }
      let : CommCStarAlgebra A⁺¹ := { (inferInstance : CStarAlgebra A⁺¹) with mul_comm := hcomm1 }
      exact TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace (A := A⁺¹).mp
        (CStarAlgebra.unitizationExtend_mem_extremePoints_stateSpace hρ)
    let χ₁ : WeakDual.characterSpace ℂ A⁺¹ := ⟨φ₁, hφ₁_char⟩
    let χ : A →⋆ₙₐ[ℂ] ℂ :=
      { toFun := fun a ↦ ρ a
        map_smul' := fun z a ↦ by
          change (WeakDual.toStrongDual ρ) (z • a) = z • ρ a
          rw [map_smul, WeakDual.toStrongDual_apply]
        map_zero' := map_zero (WeakDual.toStrongDual ρ)
        map_add' := fun a b ↦ by
          change (WeakDual.toStrongDual ρ) (a + b) = ρ a + ρ b
          rw [map_add, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply]
        map_mul' := fun a b ↦ by
          have h1 : χ₁ (((a * b : A) : A⁺¹)) = χ₁ (a : A⁺¹) * χ₁ (b : A⁺¹) := by
            rw [Unitization.inr_mul, map_mul]
          change φ₁ (((a * b : A) : A⁺¹)) = φ₁ (a : A⁺¹) * φ₁ (b : A⁺¹) at h1
          simpa [φ₁, CStarAlgebra.unitizationExtend_inr] using h1
        map_star' := fun a ↦ by
          have h1 : χ₁ (star (a : A⁺¹)) = star (χ₁ (a : A⁺¹)) := map_star χ₁ (a : A⁺¹)
          rw [← Unitization.inr_star] at h1
          change φ₁ ((star a : A) : A⁺¹) = star (φ₁ (a : A⁺¹)) at h1
          simpa [φ₁, CStarAlgebra.unitizationExtend_inr] using h1 }
    have hχ_inj : Function.Injective χ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      by_contra hz0
      have hdom : ∀ u v : A, u * v = 0 → u = 0 ∨ v = 0 := by
        intro u v huv
        have hp_bot := (TwoSidedIdeal.isPrime_iff.mp (isPrimeRing_iff_isPrime_bot.mp hprime)).2
          (I := TwoSidedIdeal.span ({u} : Set A)) (J := TwoSidedIdeal.span ({v} : Set A))
        have hmul_le : TwoSidedIdeal.span ({u} : Set A) * TwoSidedIdeal.span ({v} : Set A) ≤ ⊥ := by
          refine TwoSidedIdeal.mul_le.mpr fun a ha b hb ↦ ?_
          rw [TwoSidedIdeal.mem_bot]
          have ha_mul : ∀ y : A, u * y = 0 → a * y = 0 := by
            induction ha using TwoSidedIdeal.span_induction with
            | mem _ h => rcases h with rfl; exact fun _ hy ↦ hy
            | zero => intro _ _; exact zero_mul _
            | add _ _ _ _ ih1 ih2 => intro y hy; rw [add_mul, ih1 y hy, ih2 y hy, add_zero]
            | neg _ _ ih => intro y hy; rw [neg_mul, ih y hy, neg_zero]
            | left_absorb r _ _ ih => intro y hy; rw [mul_assoc, ih y hy, mul_zero]
            | right_absorb _ b' _ ih =>
              intro y hy
              rw [mul_assoc, hcomm.is_comm.comm _ y, ← mul_assoc, ih y hy, zero_mul]
          refine ha_mul b ?_
          induction hb using TwoSidedIdeal.span_induction with
          | mem _ h => rcases h with rfl; exact huv
          | zero => exact mul_zero u
          | add _ _ _ _ ih1 ih2 => rw [mul_add, ih1, ih2, add_zero]
          | neg _ _ ih => rw [mul_neg, ih, neg_zero]
          | left_absorb r _ _ ih =>
            rw [← mul_assoc, hcomm.is_comm.comm u r, mul_assoc, ih, mul_zero]
          | right_absorb _ b' _ ih => rw [← mul_assoc, ih, zero_mul]
        rcases hp_bot hmul_le with hu_bot | hv_bot
        · left; exact (TwoSidedIdeal.mem_bot A).mp (hu_bot (TwoSidedIdeal.subset_span rfl))
        · right; exact (TwoSidedIdeal.mem_bot A).mp (hv_bot (TwoSidedIdeal.subset_span rfl))
      let p : A := star z * z
      have hp_nn : 0 ≤ p := star_mul_self_nonneg z
      have hp_sa1 : IsSelfAdjoint (p : A⁺¹) := Unitization.isSelfAdjoint_inr.mpr hp_nn.isSelfAdjoint
      have hp_ne : p ≠ 0 := fun h0 ↦
        hz0 (norm_eq_zero.mp (sq_eq_zero_iff.mp
          (by rw [sq, ← CStarRing.norm_star_mul_self]; change ‖p‖ = 0; rw [h0, norm_zero])))
      have hp_norm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
      have hχp : χ p = 0 := by dsimp [p]; rw [map_mul, hz, mul_zero]
      have h0_mem : (0 : ℝ) ∈ spectrum ℝ (p : A⁺¹) := by
        rw [spectrum.zero_mem_iff]
        rintro ⟨u, hu⟩
        have hmul1 : (p : A⁺¹) * (u⁻¹ : (A⁺¹)ˣ) = 1 := by
          rw [← hu]; exact u.mul_inv
        have h1 : χ₁ ((p : A⁺¹) * (u⁻¹ : (A⁺¹)ˣ)) = χ₁ 1 := congrArg χ₁ hmul1
        rw [map_mul, map_one] at h1
        have hχ₁p : χ₁ (p : A⁺¹) = 0 := by
          change φ₁ (p : A⁺¹) = 0; rw [CStarAlgebra.unitizationExtend_inr]; exact hχp
        rw [hχ₁p, zero_mul] at h1
        exact zero_ne_one h1
      have hnorm_mem : ‖p‖ ∈ spectrum ℝ (p : A⁺¹) := by
        by_contra hnot
        have hopen : IsOpen (spectrum ℝ (p : A⁺¹))ᶜ :=
          (spectrum.isCompact (p : A⁺¹)).isClosed.isOpen_compl
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen ‖p‖ hnot
        let r : ℝ := max 0 (‖p‖ - δ / 2)
        have hr_nn : 0 ≤ r := le_max_left _ _
        have hr_lt : r < ‖p‖ := max_lt hp_norm_pos (by linarith)
        have hcongr_id : cfc (fun t : ℝ ↦ t) (p : A⁺¹) = cfc (fun t : ℝ ↦ min t r) (p : A⁺¹) := by
          refine cfc_congr fun t ht ↦ ?_
          have ht0 : 0 ≤ t :=
            spectrum_nonneg_of_nonneg (Unitization.inr_nonneg_iff.mpr hp_nn) ht
          have ht_le : t ≤ ‖p‖ := by
            have h1 := spectrum.norm_le_norm_of_mem ht
            rw [Real.norm_of_nonneg ht0, Unitization.norm_inr] at h1
            exact h1
          have ht_lt : t < ‖p‖ - δ / 2 := by
            by_contra hge
            push Not at hge
            have hdist : dist t ‖p‖ < δ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_le)]; linarith
            exact hball hdist ht
          exact (min_eq_left (ht_lt.le.trans (le_max_right _ _))).symm
        have hle_norm : ‖(p : A⁺¹)‖ ≤ r := by
          have h1 : ‖cfc (fun t : ℝ ↦ min t r) (p : A⁺¹)‖ ≤ r := by
            refine norm_cfc_le hr_nn fun t ht ↦ ?_
            have ht0 : 0 ≤ t :=
              spectrum_nonneg_of_nonneg (Unitization.inr_nonneg_iff.mpr hp_nn) ht
            rw [Real.norm_of_nonneg (le_min ht0 hr_nn)]
            exact min_le_right _ _
          rwa [← hcongr_id, cfc_id' ℝ (p : A⁺¹) hp_sa1] at h1
        rw [Unitization.norm_inr] at hle_norm
        linarith
      let mid : ℝ := ‖p‖ / 2
      have hmid_pos : 0 < mid := half_pos hp_norm_pos
      let g₁ : ℝ → ℝ := fun t ↦ max 0 (t - mid)
      let g₂ : ℝ → ℝ := fun t ↦ max 0 (mid - t)
      have hg₁_cont : Continuous g₁ := by dsimp [g₁]; fun_prop
      have hg₂_cont : Continuous g₂ := by dsimp [g₂]; fun_prop
      have hg₁₂ : (fun t ↦ g₁ t * g₂ t) = 0 := by
        ext t; simp only [Pi.zero_apply, g₁, g₂]
        rcases le_total t mid with htm | htm
        · rw [max_eq_left (sub_nonpos.mpr htm), zero_mul]
        · rw [max_eq_left (sub_nonpos.mpr htm), mul_zero]
      let a₁ : A⁺¹ := cfc g₁ (p : A⁺¹)
      let b₁ : A⁺¹ := cfc g₂ (p : A⁺¹)
      have ha₁b₁ : a₁ * b₁ = 0 := by
        dsimp [a₁, b₁]
        rw [← cfc_mul g₁ g₂ (p : A⁺¹) hg₁_cont.continuousOn hg₂_cont.continuousOn,
          hg₁₂, cfc_zero ℝ (p : A⁺¹)]
      have ha₁_ne : a₁ ≠ 0 := by
        intro h0
        have hnorm0 : ‖cfc g₁ (p : A⁺¹)‖ = 0 := by change ‖a₁‖ = 0; rw [h0, norm_zero]
        have hle := norm_apply_le_norm_cfc g₁ (p : A⁺¹) hnorm_mem hg₁_cont.continuousOn
        rw [hnorm0] at hle
        have hg₁_pos : 0 < g₁ ‖p‖ := lt_max_of_lt_right (by dsimp [mid]; linarith)
        rw [Real.norm_of_nonneg hg₁_pos.le] at hle; linarith
      have hb₁_ne : b₁ ≠ 0 := by
        intro h0
        have hnorm0 : ‖cfc g₂ (p : A⁺¹)‖ = 0 := by change ‖b₁‖ = 0; rw [h0, norm_zero]
        have hle := norm_apply_le_norm_cfc g₂ (p : A⁺¹) h0_mem hg₂_cont.continuousOn
        rw [hnorm0] at hle
        have hg₂_pos : 0 < g₂ 0 := lt_max_of_lt_right (by dsimp [mid]; linarith)
        rw [Real.norm_of_nonneg hg₂_pos.le] at hle; linarith
      let pa : A := (p : A⁺¹).snd * a₁.snd + a₁.fst • p
      have hpa_inr : (pa : A⁺¹) = (p : A⁺¹) * a₁ := by
        apply Unitization.ext
        · simp [Unitization.fst_mul]
        · simp [pa, Unitization.snd_mul, add_comm]
      let pb : A := (p : A⁺¹).snd * b₁.snd + b₁.fst • p
      have hpb_inr : (pb : A⁺¹) = (p : A⁺¹) * b₁ := by
        apply Unitization.ext
        · simp [Unitization.fst_mul]
        · simp [pb, Unitization.snd_mul, add_comm]
      have hpapb : pa * pb = 0 := by
        apply Unitization.inr_injective (R := ℂ)
        rw [Unitization.inr_mul, hpa_inr, hpb_inr, Unitization.inr_zero]
        calc ((p : A⁺¹) * a₁) * ((p : A⁺¹) * b₁)
          _ = (p : A⁺¹) * (a₁ * (p : A⁺¹)) * b₁ := by simp only [mul_assoc]
          _ = (p : A⁺¹) * ((p : A⁺¹) * a₁) * b₁ := by rw [hcomm1 a₁ (p : A⁺¹)]
          _ = (p : A⁺¹) * (p : A⁺¹) * (a₁ * b₁) := by simp only [mul_assoc]
          _ = 0 := by rw [ha₁b₁, mul_zero]
      rcases hdom pa pb hpapb with hpa0 | hpb0
      · have hp_a₁ : (p : A⁺¹) * a₁ = 0 := by
          rw [← hpa_inr, hpa0, Unitization.inr_zero]
        have hnorm_pa : ‖(p : A⁺¹) * a₁‖ = 0 := by rw [hp_a₁, norm_zero]
        have hcfc : cfc (fun t : ℝ ↦ t * g₁ t) (p : A⁺¹) = (p : A⁺¹) * a₁ := by
          rw [cfc_mul (fun t : ℝ ↦ t) g₁ (p : A⁺¹) continuous_id.continuousOn
            hg₁_cont.continuousOn, cfc_id' ℝ (p : A⁺¹) hp_sa1]
        have hle := norm_apply_le_norm_cfc (fun t : ℝ ↦ t * g₁ t) (p : A⁺¹) hnorm_mem
          (continuous_id.mul hg₁_cont).continuousOn
        rw [hcfc, hnorm_pa] at hle
        have hpos : 0 ≤ ‖p‖ * g₁ ‖p‖ := mul_nonneg (norm_nonneg _) (le_max_left _ _)
        rw [Real.norm_of_nonneg hpos] at hle
        have hg₁_pos : 0 < g₁ ‖p‖ := lt_max_of_lt_right (by dsimp [mid]; linarith)
        have hprod_pos : 0 < ‖p‖ * g₁ ‖p‖ := mul_pos hp_norm_pos hg₁_pos
        linarith
      · have hp_b₁ : (p : A⁺¹) * b₁ = 0 := by
          rw [← hpb_inr, hpb0, Unitization.inr_zero]
        let bc : A := (b₁ * (c : A⁺¹)).snd
        have hbc_inr : (bc : A⁺¹) = b₁ * (c : A⁺¹) := by
          apply Unitization.ext
          · simp [Unitization.fst_mul]
          · rfl
        have hpbc : p * bc = 0 := by
          apply Unitization.inr_injective (R := ℂ)
          rw [Unitization.inr_mul, hbc_inr, ← mul_assoc, hp_b₁, zero_mul, Unitization.inr_zero]
        rcases hdom p bc hpbc with hp0 | hbc0
        · exact hp_ne hp0
        · have hb₁c0 : b₁ * (c : A⁺¹) = 0 := by rw [← hbc_inr, hbc0, Unitization.inr_zero]
          have h1 : χ₁ (b₁ * (c : A⁺¹)) = 0 := by rw [hb₁c0, map_zero]
          rw [map_mul] at h1
          have hχ₁c : χ₁ (c : A⁺¹) = 1 := by
            change φ₁ (c : A⁺¹) = 1; rw [CStarAlgebra.unitizationExtend_inr]; exact hρc
          rw [hχ₁c, mul_one] at h1
          let k : ℝ → ℝ := fun t ↦ max (-1) (-(mid / max t (mid / 2)))
          have hk_cont : Continuous k := by
            dsimp [k]
            refine continuous_const.max (Continuous.neg (continuous_const.div
              (continuous_id.max continuous_const) fun t ↦ ?_))
            linarith [le_max_right t (mid / 2)]
          have hcongr : cfc (fun t : ℝ ↦ t * k t) (p : A⁺¹) =
              cfc (fun t : ℝ ↦ g₂ t - mid) (p : A⁺¹) := by
            refine cfc_congr fun t ht ↦ ?_
            have ht0 : 0 ≤ t :=
              spectrum_nonneg_of_nonneg (Unitization.inr_nonneg_iff.mpr hp_nn) ht
            rcases le_total t mid with htm | htm
            · have hmax : max t (mid / 2) ≤ mid := max_le htm (by linarith)
              have hmax_pos : 0 < max t (mid / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
              have hdiv : 1 ≤ mid / max t (mid / 2) := (one_le_div hmax_pos).mpr hmax
              have hk_val : k t = -1 := max_eq_left (by linarith)
              have hg₂_val : g₂ t = mid - t := max_eq_right (sub_nonneg.mpr htm)
              rw [hk_val, hg₂_val]; ring
            · have hmax : max t (mid / 2) = t := max_eq_left (by linarith)
              have ht_pos : 0 < t := lt_of_lt_of_le hmid_pos htm
              have hdiv : mid / t ≤ 1 := (div_le_one ht_pos).mpr htm
              have hk_val : k t = -(mid / t) := by
                dsimp [k]; rw [hmax]; exact max_eq_right (by linarith)
              have hg₂_val : g₂ t = 0 := max_eq_left (sub_nonpos.mpr htm)
              rw [hk_val, hg₂_val, mul_neg, mul_div_cancel₀ _ ht_pos.ne', zero_sub]
          have hcfc_lhs : cfc (fun t : ℝ ↦ t * k t) (p : A⁺¹) = (p : A⁺¹) * cfc k (p : A⁺¹) := by
            rw [cfc_mul (fun t : ℝ ↦ t) k (p : A⁺¹) continuous_id.continuousOn hk_cont.continuousOn,
              cfc_id' ℝ (p : A⁺¹) hp_sa1]
          have hcfc_rhs : cfc (fun t : ℝ ↦ g₂ t - mid) (p : A⁺¹) = b₁ - mid • (1 : A⁺¹) := by
            rw [cfc_sub g₂ (fun _ : ℝ ↦ mid) (p : A⁺¹) hg₂_cont.continuousOn
              continuous_const.continuousOn, cfc_const mid (p : A⁺¹),
              Algebra.algebraMap_eq_smul_one]
          have heq_alg : (p : A⁺¹) * cfc k (p : A⁺¹) = b₁ - ((mid : ℝ) : ℂ) • (1 : A⁺¹) := by
            rw [← hcfc_lhs, hcongr, hcfc_rhs, Complex.coe_smul]
          have hχ₁_eq := congrArg χ₁ heq_alg
          rw [map_mul, map_sub, map_smul, map_one] at hχ₁_eq
          have hχ₁p : χ₁ (p : A⁺¹) = 0 := by
            change φ₁ (p : A⁺¹) = 0; rw [CStarAlgebra.unitizationExtend_inr]; exact hχp
          rw [hχ₁p, zero_mul, h1, smul_eq_mul, mul_one, zero_sub] at hχ₁_eq
          have hmid0 : ((mid : ℝ) : ℂ) = 0 := neg_eq_zero.mp hχ₁_eq.symm
          linarith [Complex.ofReal_eq_zero.mp hmid0]
    have hχ_bij : Function.Bijective χ := by
      refine ⟨hχ_inj, fun w ↦ ⟨w • c, ?_⟩⟩
      rw [map_smul, smul_eq_mul]; change w * ρ c = w; rw [hρc, mul_one]
    exact ⟨StarAlgEquiv.ofBijective χ hχ_bij⟩
  · have hcomm : IsMulCommutative A :=
      ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    exact ⟨(bjEquivStrongQuasiStrong_iff_isMulCommutative A M hfull).mpr hcomm,
      bjEquivQuasiStrong_of_starAlgEquiv_complex e⟩

/-- **Corollary 3.6 (Arambašić–Rajić, 2015), unital $C^*$-algebra case**: in a full right
Hilbert `A`-module `M` over a nontrivial unital $C^*$-algebra `A`, strong and ordinary
Birkhoff–James orthogonality are equivalent if and only if `A` is unital-$*$-isomorphic to `ℂ`. -/
theorem bjEquivStrong_iff_nonempty_starAlgEquiv_complex (A : Type*)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M] (hfull : IsFullCStarModule A M) :
    BJEquivStrong A M ↔ Nonempty (A ≃⋆ₐ[ℂ] ℂ) := by
  rw [bjEquivStrong_iff_and]
  refine ⟨fun ⟨hsq, hqb⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hcomm : IsMulCommutative A :=
      (bjEquivStrongQuasiStrong_iff_isMulCommutative A M hfull).mp hsq
    have hprime : IsPrimeRing A := isPrimeRing_of_bjEquivQuasiStrong A M hfull hqb
    have hcenter : Subalgebra.center ℂ A = ⊥ := CStarAlgebra.center_eq_bot_of_isPrimeRing
    let f : ℂ →⋆ₐ[ℂ] A :=
      { toAlgHom := Algebra.ofId ℂ A
        map_star' := fun z ↦ by simp [Algebra.algebraMap_eq_smul_one] }
    have hf_bij : Function.Bijective f := by
      refine ⟨fun c₁ c₂ h ↦ ?_, fun a ↦ ?_⟩
      · have h0 : algebraMap ℂ A (c₁ - c₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
        rw [Algebra.algebraMap_eq_smul_one, smul_eq_zero] at h0
        exact sub_eq_zero.mp (h0.resolve_right one_ne_zero)
      · have ha_mem : a ∈ Subalgebra.center ℂ A :=
          Subalgebra.mem_center_iff.mpr fun b ↦ hcomm.is_comm.comm b a
        rw [hcenter, Algebra.mem_bot] at ha_mem
        exact ha_mem
    exact ⟨(StarAlgEquiv.ofBijective f hf_bij).symm⟩
  · have hcomm : IsMulCommutative A :=
      ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    exact ⟨(bjEquivStrongQuasiStrong_iff_isMulCommutative A M hfull).mpr hcomm,
      bjEquivQuasiStrong_of_starAlgEquiv_complex e⟩

end Corollary3_6

end Papers.arxiv_2511_15086
