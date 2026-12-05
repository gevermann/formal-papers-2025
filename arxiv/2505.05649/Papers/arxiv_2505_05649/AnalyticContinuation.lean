module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Pietrzycki, "Cowen-Douglas operators
   and analytic continuation", arXiv:2505.05649, https://arxiv.org/abs/2505.05649. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05649.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Analytic Continuation and Boundary Spectrum on Invariant Subspaces

Formalizes the analytic continuation machinery and boundary spectral characterization for
closed `L`-invariant subspaces in a complete Section 2 analytic function space, in Lean with
standard axioms.

## Main declarations

* `IsSection2Space.leftInvResolvent_mem_of_mem`,
  `IsSection2Space.forall_isUnit_one_sub_smul_restrictInvariant`, and
  `IsSection2Space.coe_leftInvResolvent_restrictInvariant`: invariance of `(1 - λ • L)⁻¹ʳ` on
  any closed `L`-invariant subspace `M` for `λ ∈ Ω` via Neumann series and analytic
  continuation in `B ⧸ M`.
* `kerAnalyticNbhd`, `kerAnalyticExt`, and `analyticContinuation`: uniform analytic neighborhood
  of `closure Ω` for `ker L`, linear analytic extension on `ker L`, and the analytic
  continuation `λ ↦ c_λ(f)(λ)` of `f ∈ M` on `{λ | IsUnit (1 - λ • L|_M)} ∩ kerAnalyticNbhd`.
* `exists_analyticOnNhd_of_inv_notMem_spectrum`,
  `inv_notMem_spectrum_iff_forall_analytic_at_frontier`,
  `inv_mem_spectrum_iff_not_forall_analytic_at_frontier`,
  `spectrum_inter_inv_frontier_eq`, and `spectrum_inter_frontier_eq_of_inv_frontier`: forward
  analytic extension past non-spectral boundary points and the repaired boundary spectral
  characterization under norm convergence of the approximating resolvent sequence.

## Source correspondence

Formalizes the analytic continuation construction (`\tilde{f}`), invariance of `(I - λ L)⁻¹`
on closed invariant subspaces, and the repaired boundary spectral characterization from Section 2
and Section 3 of Paweł Pietrzycki, "Cowen-Douglas operators and analytic continuation",
`arXiv:2505.05649`.

## Formalization notes

See `README.md#formalization-notes` regarding the norm-convergence hypothesis and the
inversion of `frontier (spectrum Mz)` in the boundary spectral characterization.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2505_05649

/-! ### Invariance of `(1 - λ • L)⁻¹` on closed `L`-invariant subspaces -/

section ResolventInvariance

variable {E B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- On a closed `L`-invariant subspace `M` of a Banach Section 2 space, the resolvent
`leftInvResolvent L lam` maps `M` into itself for every `lam ∈ Ω`. -/
theorem IsSection2Space.leftInvResolvent_mem_of_mem [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M)
    {lam : ℂ} (hlam : lam ∈ Ω) {f : B} (hf : f ∈ M) :
    leftInvResolvent L lam f ∈ M := by
  have : IsClosed (M : Set B) := hM_closed
  set r : ℝ := (‖L‖ + 1)⁻¹
  have hr_pos : 0 < r := by positivity
  set U : Set ℂ := Ω ∪ Metric.ball (0 : ℂ) r
  have h0_cl : (0 : ℂ) ∈ closure Ω := by
    rw [← h.spectrum_eq]
    exact h.zero_mem_spectrum h.pos
  have h_inter : (Ω ∩ Metric.ball (0 : ℂ) r).Nonempty := by
    obtain ⟨w, hwΩ, hw_dist⟩ := Metric.mem_closure_iff.mp h0_cl r hr_pos
    exact ⟨w, hwΩ, by simpa [Metric.mem_ball, dist_comm] using hw_dist⟩
  have hU_pre : IsPreconnected U :=
    h.isConnected.isPreconnected.union' h_inter isPreconnected_ball
  have h_ball_norm : ∀ μ ∈ Metric.ball (0 : ℂ) r, ‖μ • L‖ < 1 := by
    intro μ hμ
    have hμ_norm : ‖μ‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hμ
    rw [norm_smul]
    calc ‖μ‖ * ‖L‖ ≤ ‖μ‖ * (‖L‖ + 1) := by gcongr; linarith
      _ < r * (‖L‖ + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hU_unit : ∀ μ ∈ U, IsUnit (1 - μ • L) := by
    intro μ hμ
    rcases hμ with hμΩ | hμB
    · exact h.forall_isUnit_one_sub_smul μ hμΩ
    · exact (Units.oneSub (μ • L) (h_ball_norm μ hμB)).isUnit
  have h_ball_mem : ∀ μ ∈ Metric.ball (0 : ℂ) r, leftInvResolvent L μ f ∈ M := by
    intro μ hμ
    have hnorm : ‖μ • L‖ < 1 := h_ball_norm μ hμ
    have hHasSum : HasSum (fun k : ℕ ↦ ((μ • L) ^ k) f) (leftInvResolvent L μ f) := by
      have h1 := hasSum_geom_series_inverse (μ • L) hnorm
      rw [← leftInvResolvent_def] at h1
      exact h1.map (ContinuousLinearMap.apply ℂ B f) (ContinuousLinearMap.continuous _)
    have hpow_mem : ∀ k : ℕ, ((μ • L) ^ k) f ∈ M := by
      intro k
      induction k with
      | zero => simpa using hf
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, smul_apply]
        exact M.smul_mem μ (hM _ ih)
    exact hM_closed.mem_of_tendsto hHasSum
      (Eventually.of_forall fun s ↦ M.sum_mem fun k _ ↦ hpow_mem k)
  let g : ℂ → (B ⧸ M) := fun μ ↦ M.mkQL (leftInvResolvent L μ f)
  have hg_an : AnalyticOnNhd ℂ g U := by
    have hlin : AnalyticOnNhd ℂ (fun μ : ℂ ↦ (1 - μ • L : B →L[ℂ] B)) U :=
      analyticOnNhd_const.sub (analyticOnNhd_id.smul analyticOnNhd_const)
    have hres : AnalyticOnNhd ℂ (fun μ : ℂ ↦ leftInvResolvent L μ) U := by
      simp_rw [leftInvResolvent_def]
      exact (analyticOnNhd_inverse (𝕜 := ℂ) (A := B →L[ℂ] B)).comp hlin hU_unit
    exact fun μ hμ ↦
      ((M.mkQL.comp (ContinuousLinearMap.apply ℂ B f)).analyticAt _).comp (hres μ hμ)
  have hg_ev : g =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with μ hμ
    change M.mkQL (leftInvResolvent L μ f) = 0
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h_ball_mem μ hμ
  have hg_lam : g lam = 0 :=
    hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_pre
      (Or.inr (Metric.mem_ball_self hr_pos)) hg_ev (Or.inl hlam)
  change M.mkQL (leftInvResolvent L lam f) = 0 at hg_lam
  rwa [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hg_lam

/-- On a closed `L`-invariant subspace `M` of a Banach Section 2 space, `1 - lam • (L|_M)`
is invertible for every `lam ∈ Ω`. -/
theorem IsSection2Space.forall_isUnit_one_sub_smul_restrictInvariant [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M) :
    ∀ lam ∈ Ω, IsUnit (1 - lam • restrictInvariant L M hM) := by
  intro lam hlam
  have hunit : IsUnit (1 - lam • L) := h.forall_isUnit_one_sub_smul lam hlam
  have hmem : ∀ f ∈ M, leftInvResolvent L lam f ∈ M :=
    fun f hf ↦ h.leftInvResolvent_mem_of_mem hM_closed hM hlam hf
  let R : M →L[ℂ] M := (leftInvResolvent L lam).restrict hmem
  have h_right : (1 - lam • restrictInvariant L M hM) * R = 1 := by
    ext f
    have hcoe := one_sub_smul_leftInvResolvent_apply hunit f.1
    simpa [R, restrictInvariant_apply] using hcoe
  have h_left : R * (1 - lam • restrictInvariant L M hM) = 1 := by
    ext f
    have hcoe := leftInvResolvent_one_sub_smul_apply hunit f.1
    simpa [R, restrictInvariant_apply] using hcoe
  exact ⟨⟨1 - lam • restrictInvariant L M hM, R, h_right, h_left⟩, rfl⟩

/-- On a closed `L`-invariant subspace `M` of a Banach Section 2 space, the resolvent of
`L|_M` agrees with the ambient resolvent of `L` for every `lam ∈ Ω`. -/
theorem IsSection2Space.coe_leftInvResolvent_restrictInvariant [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M)
    {lam : ℂ} (hlam : lam ∈ Ω) (f : M) :
    (leftInvResolvent (restrictInvariant L M hM) lam f : B) =
      leftInvResolvent L lam (f : B) := by
  have hunit : IsUnit (1 - lam • L) := h.forall_isUnit_one_sub_smul lam hlam
  have hunit_M : IsUnit (1 - lam • restrictInvariant L M hM) :=
    h.forall_isUnit_one_sub_smul_restrictInvariant hM_closed hM lam hlam
  have h_eq : (1 - lam • L) (leftInvResolvent (restrictInvariant L M hM) lam f : B) = f.1 := by
    have h1 := one_sub_smul_leftInvResolvent_apply hunit_M f
    have hcoe := congrArg Subtype.val h1
    simpa [restrictInvariant_apply] using hcoe
  calc (leftInvResolvent (restrictInvariant L M hM) lam f : B)
      = leftInvResolvent L lam ((1 - lam • L)
          (leftInvResolvent (restrictInvariant L M hM) lam f : B)) :=
        (leftInvResolvent_one_sub_smul_apply hunit _).symm
    _ = leftInvResolvent L lam (f : B) := by rw [h_eq]

/-- In a Banach Section 2 space, for every nonzero `lam ∈ Ω` and every closed `L`-invariant
subspace `M`, `lam⁻¹` does not lie in the spectrum of `L|_M`. -/
theorem IsSection2Space.inv_notMem_spectrum_restrictInvariant [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M)
    {lam : ℂ} (hlam : lam ∈ Ω) (hne : lam ≠ 0) :
    lam⁻¹ ∉ spectrum ℂ (restrictInvariant L M hM) :=
  (isUnit_one_sub_smul_iff_inv_notMem_spectrum _ hne).mp
    (h.forall_isUnit_one_sub_smul_restrictInvariant hM_closed hM lam hlam)

end ResolventInvariance

/-! ### Uniform analytic neighborhood for `ker L` and `analyticContinuation` -/

section KerAnalyticExtension

variable {E B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Existence of a single open neighborhood `U` of `closure Ω` and a `ℂ`-linear analytic
continuation map `ker L →ₗ[ℂ] (ℂ → E)` extending every vector in `ker L` analytically to `U`. -/
theorem exists_kerAnalyticNbhd_and_ext {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L) :
    ∃ U : Set ℂ, IsOpen U ∧ closure Ω ⊆ U ∧
      ∃ Φ : LinearMap.ker (L : B →ₗ[ℂ] B) →ₗ[ℂ] (ℂ → E),
        (∀ v : LinearMap.ker (L : B →ₗ[ℂ] B), AnalyticOnNhd ℂ (Φ v) U) ∧
        (∀ v : LinearMap.ker (L : B →ₗ[ℂ] B), ∀ z : ↥Ω, Φ v z.1 = toFun v.1 z) := by
  have : FiniteDimensional ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)) := h.finiteDimensional_ker
  let b := Module.finBasis ℂ (LinearMap.ker (L : B →ₗ[ℂ] B))
  have hbasis : ∀ i, ∃ U : Set ℂ, IsOpen U ∧ closure Ω ⊆ U ∧
      ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧ ∀ z : ↥Ω, F z.1 = toFun (b i).1 z :=
    fun i ↦ h.isKerAnalyticNearClosure (b i).1 (b i).2
  choose U_fam hU_open hU_cl F_fam hF_an hF_eq using hbasis
  refine ⟨⋂ i, U_fam i, isOpen_iInter_of_finite hU_open, subset_iInter hU_cl,
    (b.constr ℂ F_fam : LinearMap.ker (L : B →ₗ[ℂ] B) →ₗ[ℂ] (ℂ → E)), ?_, ?_⟩
  · intro v
    have hfun : (fun z : ℂ ↦ (b.constr ℂ F_fam v) z) =
        fun z : ℂ ↦ ∑ i, (b.equivFun v i) • (F_fam i z) := by
      ext z
      rw [b.constr_apply_fintype ℂ]
      simp [Finset.sum_apply, Pi.smul_apply]
    change AnalyticOnNhd ℂ (fun z : ℂ ↦ (b.constr ℂ F_fam v) z) (⋂ i, U_fam i)
    rw [hfun]
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun i _ ↦ ?_
    exact ((hF_an i).mono (iInter_subset U_fam i)).const_smul
  · intro v z
    have hv : v = ∑ i, b.equivFun v i • b i := (b.sum_equivFun v).symm
    have h_lhs : (b.constr ℂ F_fam v) z.1 = ∑ i, b.equivFun v i • F_fam i z.1 := by
      rw [b.constr_apply_fintype ℂ]
      simp [Finset.sum_apply, Pi.smul_apply]
    have h_rhs : toFun v.1 z = ∑ i, b.equivFun v i • toFun (b i).1 z := by
      have hv_coe : v.1 = ∑ i, b.equivFun v i • (b i).1 := by
        conv_lhs => rw [hv]
        simp only [Submodule.coe_sum, Submodule.coe_smul]
      rw [hv_coe, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply]
    rw [h_lhs, h_rhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hF_eq i z]

/-- A uniform open neighborhood of `closure Ω` on which every element of `ker L` admits a
simultaneous analytic continuation via `kerAnalyticExt h`. -/
def kerAnalyticNbhd {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L) : Set ℂ :=
  Classical.choose (exists_kerAnalyticNbhd_and_ext h)

/-- A `ℂ`-linear analytic continuation map sending each `v ∈ ker L` to a function `ℂ → E`
analytic on `kerAnalyticNbhd h` and agreeing with `toFun v.1` on `Ω`. -/
def kerAnalyticExt {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L) :
    LinearMap.ker (L : B →ₗ[ℂ] B) →ₗ[ℂ] (ℂ → E) :=
  Classical.choose (Classical.choose_spec (exists_kerAnalyticNbhd_and_ext h)).2.2

/-- The uniform neighborhood `kerAnalyticNbhd h` is open. -/
theorem isOpen_kerAnalyticNbhd {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L) :
    IsOpen (kerAnalyticNbhd h) :=
  (Classical.choose_spec (exists_kerAnalyticNbhd_and_ext h)).1

/-- The uniform neighborhood `kerAnalyticNbhd h` contains `closure Ω`. -/
theorem closure_subset_kerAnalyticNbhd {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L) :
    closure Ω ⊆ kerAnalyticNbhd h :=
  (Classical.choose_spec (exists_kerAnalyticNbhd_and_ext h)).2.1

/-- The uniform neighborhood `kerAnalyticNbhd h` contains `Ω`. -/
theorem subset_kerAnalyticNbhd {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L) :
    Ω ⊆ kerAnalyticNbhd h :=
  subset_closure.trans (closure_subset_kerAnalyticNbhd h)

/-- For every `v ∈ ker L`, `kerAnalyticExt h v` is analytic on `kerAnalyticNbhd h`. -/
theorem analyticOnNhd_kerAnalyticExt {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L) (v : LinearMap.ker (L : B →ₗ[ℂ] B)) :
    AnalyticOnNhd ℂ (kerAnalyticExt h v) (kerAnalyticNbhd h) :=
  (Classical.choose_spec (Classical.choose_spec (exists_kerAnalyticNbhd_and_ext h)).2.2).1 v

/-- On `Ω`, `kerAnalyticExt h v` coincides with `toFun v.1`. -/
@[simp]
theorem kerAnalyticExt_eq_toFun {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L) (v : LinearMap.ker (L : B →ₗ[ℂ] B)) (z : ↥Ω) :
    kerAnalyticExt h v z.1 = toFun v.1 z :=
  (Classical.choose_spec (Classical.choose_spec (exists_kerAnalyticNbhd_and_ext h)).2.2).2 v z

/-- Any analytic continuation `G` of `toFun v.1` on an open set `V` agrees with
`kerAnalyticExt h v` at every point of `closure Ω ∩ V`. -/
theorem kerAnalyticExt_eq_of_analyticOnNhd {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L) (v : LinearMap.ker (L : B →ₗ[ℂ] B))
    {V : Set ℂ} (hVo : IsOpen V) {G : ℂ → E} (hG : AnalyticOnNhd ℂ G V)
    (hG_eq : ∀ z : ↥Ω, z.1 ∈ V → G z.1 = toFun v.1 z)
    {ξ : ℂ} (hξ_cl : ξ ∈ closure Ω) (hξ_V : ξ ∈ V) :
    G ξ = kerAnalyticExt h v ξ := by
  have hξ_inter : ξ ∈ kerAnalyticNbhd h ∩ V := ⟨closure_subset_kerAnalyticNbhd h hξ_cl, hξ_V⟩
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp ((isOpen_kerAnalyticNbhd h).inter hVo) ξ hξ_inter
  obtain ⟨w, hwΩ, hw_dist⟩ := Metric.mem_closure_iff.mp hξ_cl r hr_pos
  have hw_ball : w ∈ Metric.ball ξ r := by simpa [Metric.mem_ball, dist_comm] using hw_dist
  have h_ev : G =ᶠ[𝓝 w] kerAnalyticExt h v := by
    have h_open : IsOpen (Ω ∩ Metric.ball ξ r) := h.isOpen.inter Metric.isOpen_ball
    filter_upwards [h_open.mem_nhds ⟨hwΩ, hw_ball⟩] with z hz
    have hzV : z ∈ V := (hr_sub hz.2).2
    rw [hG_eq ⟨z, hz.1⟩ hzV, kerAnalyticExt_eq_toFun h v ⟨z, hz.1⟩]
  exact (hG.mono (hr_sub.trans inter_subset_right)).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_kerAnalyticExt h v).mono (hr_sub.trans inter_subset_left))
    isPreconnected_ball hw_ball h_ev (Metric.mem_ball_self hr_pos)

/-- The analytic continuation `f̃(λ) := c_λ(f)(λ)` associated to an element `f : M` of an
`L`-invariant submodule `M`. -/
def analyticContinuation {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M)
    (f : M) (lam : ℂ) : E :=
  kerAnalyticExt h ⟨cCoeff Mz L M hM lam f, cCoeff_mem_ker h.left_inv M hM lam f⟩ lam

/-- Definitional unfolding of `analyticContinuation`. -/
theorem analyticContinuation_def {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M)
    (f : M) (lam : ℂ) :
    analyticContinuation h M hM f lam =
      kerAnalyticExt h ⟨cCoeff Mz L M hM lam f, cCoeff_mem_ker h.left_inv M hM lam f⟩ lam :=
  rfl

/-- Additivity of `analyticContinuation` in `f`. -/
@[simp]
theorem analyticContinuation_add {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M)
    (f g : M) (lam : ℂ) :
    analyticContinuation h M hM (f + g) lam =
      analyticContinuation h M hM f lam + analyticContinuation h M hM g lam := by
  simp only [analyticContinuation_def]
  have hsub :
      (⟨cCoeff Mz L M hM lam (f + g), cCoeff_mem_ker h.left_inv M hM lam (f + g)⟩ :
        LinearMap.ker (L : B →ₗ[ℂ] B)) =
      ⟨cCoeff Mz L M hM lam f, cCoeff_mem_ker h.left_inv M hM lam f⟩ +
        ⟨cCoeff Mz L M hM lam g, cCoeff_mem_ker h.left_inv M hM lam g⟩ :=
    Subtype.ext (cCoeff_add Mz L M hM lam f g)
  rw [hsub, map_add, Pi.add_apply]

/-- Scalar homogeneity of `analyticContinuation` in `f`. -/
@[simp]
theorem analyticContinuation_smul {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M)
    (c : ℂ) (f : M) (lam : ℂ) :
    analyticContinuation h M hM (c • f) lam = c • analyticContinuation h M hM f lam := by
  simp only [analyticContinuation_def]
  have hsub :
      (⟨cCoeff Mz L M hM lam (c • f), cCoeff_mem_ker h.left_inv M hM lam (c • f)⟩ :
        LinearMap.ker (L : B →ₗ[ℂ] B)) =
      c • ⟨cCoeff Mz L M hM lam f, cCoeff_mem_ker h.left_inv M hM lam f⟩ :=
    Subtype.ext (cCoeff_smul Mz L M hM lam c f)
  rw [hsub, map_smul, Pi.smul_apply]

/-- `analyticContinuation` vanishes at `0 : M`. -/
@[simp]
theorem analyticContinuation_zero {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M) (lam : ℂ) :
    analyticContinuation h M hM 0 lam = 0 := by
  simp only [analyticContinuation_def]
  have hsub :
      (⟨cCoeff Mz L M hM lam 0, cCoeff_mem_ker h.left_inv M hM lam 0⟩ :
        LinearMap.ker (L : B →ₗ[ℂ] B)) = 0 :=
    Subtype.ext (cCoeff_zero Mz L M hM lam)
  rw [hsub, map_zero, Pi.zero_apply]

/-- At any `lam ∈ Ω` for which `1 - lam • (L|_M)` is invertible, `analyticContinuation h M hM f lam`
agrees with `toFun (f : B) ⟨lam, hlam⟩`. -/
theorem analyticContinuation_eq_toFun_of_isUnit {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM : ∀ f ∈ M, L f ∈ M)
    (f : M) {lam : ℂ} (hlam : lam ∈ Ω)
    (hunit : IsUnit (1 - lam • restrictInvariant L M hM)) :
    analyticContinuation h M hM f lam = toFun (f : B) ⟨lam, hlam⟩ := by
  rw [analyticContinuation_def, kerAnalyticExt_eq_toFun h _ ⟨lam, hlam⟩]
  by_cases h0 : lam = 0
  · subst h0
    have hR0 : leftInvResolvent (restrictInvariant L M hM) 0 = 1 := by
      simp [leftInvResolvent_def]
    change toFun (cCoeff Mz L M hM 0 f) ⟨0, hlam⟩ = toFun (f : B) ⟨0, hlam⟩
    rw [cCoeff_def, hR0, one_apply_eq_self]
    simp only [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_sub]
    have hMz : toFun (Mz (L (f : B))) ⟨0, hlam⟩ = (0 : ℂ) • toFun (L (f : B)) ⟨0, hlam⟩ :=
      h.isMultiplicationOp (L (f : B)) ⟨0, hlam⟩
    simp [hMz]
  · have hEq := sub_smul_leftInvResolvent_eq (Mz := Mz) hM hunit f
    set g : B := (leftInvResolvent (restrictInvariant L M hM) lam f : B)
    have h_app := congrFun (congrArg toFun hEq) ⟨lam, hlam⟩
    have h_lhs : toFun ((Mz - lam • (1 : B →L[ℂ] B)) g) ⟨lam, hlam⟩ = 0 := by
      change toFun (Mz g - lam • g) ⟨lam, hlam⟩ = 0
      rw [map_sub, map_smul]
      change toFun (Mz g) ⟨lam, hlam⟩ - lam • toFun g ⟨lam, hlam⟩ = 0
      rw [h.isMultiplicationOp g ⟨lam, hlam⟩, sub_self]
    have h_rhs : toFun (Mz (f : B) - lam • cCoeff Mz L M hM lam f) ⟨lam, hlam⟩ =
        lam • toFun (f : B) ⟨lam, hlam⟩ -
          lam • toFun (cCoeff Mz L M hM lam f) ⟨lam, hlam⟩ := by
      rw [map_sub, map_smul]
      change toFun (Mz (f : B)) ⟨lam, hlam⟩ -
        lam • toFun (cCoeff Mz L M hM lam f) ⟨lam, hlam⟩ = _
      rw [h.isMultiplicationOp (f : B) ⟨lam, hlam⟩]
    rw [h_lhs, h_rhs] at h_app
    have h_smul : lam • toFun (cCoeff Mz L M hM lam f) ⟨lam, hlam⟩ =
        lam • toFun (f : B) ⟨lam, hlam⟩ :=
      (sub_eq_zero.mp h_app.symm).symm
    exact smul_right_injective E h0 h_smul

/-- In a complete Section 2 space, `analyticContinuation h M hM f` agrees with `toFun f`
everywhere on `Ω` for any closed `L`-invariant subspace `M`. -/
theorem analyticContinuation_eq_toFun_of_mem [CompleteSpace B] {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M)
    (f : M) {lam : ℂ} (hlam : lam ∈ Ω) :
    analyticContinuation h M hM f lam = toFun (f : B) ⟨lam, hlam⟩ :=
  analyticContinuation_eq_toFun_of_isUnit h hM f hlam
    (h.forall_isUnit_one_sub_smul_restrictInvariant hM_closed hM lam hlam)

/-- The restricted resolvent `lam ↦ (1 - lam • L|_M)⁻¹ʳ` is complex-analytic on the open set of
parameters `lam` where `1 - lam • (L|_M)` is invertible. -/
theorem analyticOnNhd_leftInvResolvent [CompleteSpace B]
    {L : B →L[ℂ] B} {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B))
    (hM : ∀ f ∈ M, L f ∈ M) :
    AnalyticOnNhd ℂ (fun lam ↦ leftInvResolvent (restrictInvariant L M hM) lam)
      {lam | IsUnit (1 - lam • restrictInvariant L M hM)} := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hlin : AnalyticOnNhd ℂ (fun lam : ℂ ↦ (1 - lam • restrictInvariant L M hM : M →L[ℂ] M))
      {lam | IsUnit (1 - lam • restrictInvariant L M hM)} :=
    analyticOnNhd_const.sub (analyticOnNhd_id.smul analyticOnNhd_const)
  simp_rw [leftInvResolvent_def]
  exact (analyticOnNhd_inverse (𝕜 := ℂ) (A := M →L[ℂ] M)).comp hlin fun _ h ↦ h

/-- For every `f : M`, `analyticContinuation h M hM f` is complex-analytic on
`{lam | IsUnit (1 - lam • L|_M)} ∩ kerAnalyticNbhd h`. -/
theorem analyticOnNhd_analyticContinuation [CompleteSpace B] {n : ℕ} {Ω : Set ℂ}
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M)
    (f : M) :
    AnalyticOnNhd ℂ (analyticContinuation h M hM f)
      ({lam | IsUnit (1 - lam • restrictInvariant L M hM)} ∩ kerAnalyticNbhd h) := by
  have hfin : FiniteDimensional ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)) := h.finiteDimensional_ker
  let b := Module.finBasis ℂ (LinearMap.ker (L : B →ₗ[ℂ] B))
  let projKer : B →L[ℂ] LinearMap.ker (L : B →ₗ[ℂ] B) :=
    (1 - Mz ∘L L).codRestrict (LinearMap.ker (L : B →ₗ[ℂ] B)) fun x ↦ by
      rw [LinearMap.mem_ker]
      change L ((1 - Mz ∘L L) x) = 0
      have hLM : L ((1 - Mz ∘L L) x) = L x - (L ∘L Mz) (L x) := by
        simp [ContinuousLinearMap.comp_apply]
      rw [hLM, h.left_inv, one_apply_eq_self, sub_self]
  let coeffCLM : Fin (Module.finrank ℂ (LinearMap.ker (L : B →ₗ[ℂ] B))) → (B →L[ℂ] ℂ) :=
    fun i ↦
      ({ toLinearMap := b.coord i
         cont := (b.coord i).continuous_of_finiteDimensional } :
          LinearMap.ker (L : B →ₗ[ℂ] B) →L[ℂ] ℂ).comp projKer
  have h_eq : (analyticContinuation h M hM f) = fun lam ↦
      ∑ i, coeffCLM i (cCoeff Mz L M hM lam f) • kerAnalyticExt h (b i) lam := by
    ext lam
    rw [analyticContinuation_def]
    set v : LinearMap.ker (L : B →ₗ[ℂ] B) :=
      ⟨cCoeff Mz L M hM lam f, cCoeff_mem_ker h.left_inv M hM lam f⟩
    have hv : v = ∑ i, coeffCLM i (cCoeff Mz L M hM lam f) • b i := by
      have hproj : projKer v.1 = v := by
        ext
        change ((1 - Mz ∘L L) v.1) = v.1
        have hLv : L v.1 = 0 := v.2
        simp [ContinuousLinearMap.comp_apply, hLv]
      have hsum := (b.sum_equivFun v).symm
      refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      congr 1
      change b.coord i v = coeffCLM i v.1
      simp [coeffCLM, hproj]
    calc kerAnalyticExt h v lam
        = kerAnalyticExt h (∑ i, coeffCLM i (cCoeff Mz L M hM lam f) • b i) lam := by
            conv_lhs => rw [hv]
      _ = ∑ i, coeffCLM i (cCoeff Mz L M hM lam f) • kerAnalyticExt h (b i) lam := by
            simp [map_sum, map_smul, Finset.sum_apply]
  rw [h_eq]
  set S : Set ℂ := {lam | IsUnit (1 - lam • restrictInvariant L M hM)}
  have hres : AnalyticOnNhd ℂ (fun lam ↦ leftInvResolvent (restrictInvariant L M hM) lam) S :=
    analyticOnNhd_leftInvResolvent hM_closed hM
  have hcCoeff_an : AnalyticOnNhd ℂ (fun lam ↦ cCoeff Mz L M hM lam f) S := by
    intro lam hlam
    have h1 : AnalyticAt ℂ (fun μ ↦ leftInvResolvent (restrictInvariant L M hM) μ f) lam :=
      ((ContinuousLinearMap.apply ℂ M f).analyticAt _).comp (hres lam hlam)
    have h2 : AnalyticAt ℂ
        (fun μ ↦ (leftInvResolvent (restrictInvariant L M hM) μ f : B)) lam :=
      (M.subtypeL.analyticAt _).comp h1
    exact ((1 - Mz ∘L L).analyticAt _).comp h2
  refine Finset.analyticOnNhd_fun_sum Finset.univ fun i _ ↦ ?_
  have hscalar : AnalyticOnNhd ℂ (fun lam ↦ coeffCLM i (cCoeff Mz L M hM lam f))
      (S ∩ kerAnalyticNbhd h) :=
    fun lam hlam ↦ ((coeffCLM i).analyticAt _).comp (hcCoeff_an lam hlam.1)
  have hvec : AnalyticOnNhd ℂ (kerAnalyticExt h (b i)) (S ∩ kerAnalyticNbhd h) :=
    (analyticOnNhd_kerAnalyticExt h (b i)).mono inter_subset_right
  exact hscalar.smul hvec

end KerAnalyticExtension

/-! ### Forward boundary extension and repaired boundary spectral theorem -/

section BoundarySpectrum

variable {E B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Forward boundary analytic extension: if `ξ ∈ frontier (spectrum ℂ Mz)` is nonzero and
`ξ⁻¹ ∉ spectrum ℂ (L|_M)`, then every `f : M` admits a single analytic extension `F` on an
open set `W` containing `Ω` and `ξ`. -/
theorem exists_analyticOnNhd_of_inv_notMem_spectrum [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M)
    {ξ : ℂ} (hξ_fr : ξ ∈ frontier (spectrum ℂ Mz)) (hξ0 : ξ ≠ 0)
    (hξ_spec : ξ⁻¹ ∉ spectrum ℂ (restrictInvariant L M hM)) (f : M) :
    ∃ W : Set ℂ, IsOpen W ∧ Ω ⊆ W ∧ ξ ∈ W ∧
      ∃ F : ℂ → E, AnalyticOnNhd ℂ F W ∧ ∀ z : ↥Ω, F z.1 = toFun (f : B) z := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  set S : Set ℂ := {lam | IsUnit (1 - lam • restrictInvariant L M hM)}
  have hS_open : IsOpen S :=
    Units.isOpen.preimage (by fun_prop : Continuous fun lam : ℂ ↦
      (1 - lam • restrictInvariant L M hM : M →L[ℂ] M))
  have hΩ_sub : Ω ⊆ S := h.forall_isUnit_one_sub_smul_restrictInvariant hM_closed hM
  have hξ_S : ξ ∈ S := (isUnit_one_sub_smul_iff_inv_notMem_spectrum _ hξ0).mpr hξ_spec
  have hξ_cl : ξ ∈ closure Ω := by
    rw [h.spectrum_eq] at hξ_fr
    exact (frontier_subset_closure : frontier (closure Ω) ⊆ closure (closure Ω)).trans
      (by rw [closure_closure]) hξ_fr
  refine ⟨S ∩ kerAnalyticNbhd h, hS_open.inter (isOpen_kerAnalyticNbhd h),
    subset_inter hΩ_sub (subset_kerAnalyticNbhd h),
    ⟨hξ_S, closure_subset_kerAnalyticNbhd h hξ_cl⟩,
    analyticContinuation h M hM f,
    analyticOnNhd_analyticContinuation h hM_closed hM f,
    fun z ↦ analyticContinuation_eq_toFun_of_mem h hM_closed hM f z.2⟩

/-- Repaired boundary theorem (positive complement form): under the norm-convergence hypothesis
on approximating resolvents, a nonzero boundary point `ξ ∈ frontier (spectrum ℂ Mz)` satisfies
`ξ⁻¹ ∉ spectrum ℂ (L|_M)` if and only if every `f ∈ M` extends analytically to an open
neighborhood of `ξ`. -/
theorem inv_notMem_spectrum_iff_forall_analytic_at_frontier [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M)
    {ξ : ℂ} (hξ_fr : ξ ∈ frontier (spectrum ℂ Mz)) (hξ0 : ξ ≠ 0)
    (hconv : ∀ (f : B) (hf : f ∈ M),
      (∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧ ∃ F : ℂ → E,
        AnalyticOnNhd ℂ F V ∧ ∀ z : ↥Ω, z.1 ∈ V → F z.1 = toFun f z) →
      ∃ (u : ℕ → ℂ) (hlim : B), (∀ k, u k ∈ Ω) ∧ Tendsto u atTop (𝓝 ξ) ∧
        Tendsto (fun k ↦ (leftInvResolvent (restrictInvariant L M hM) (u k) ⟨f, hf⟩ : B))
          atTop (𝓝 hlim)) :
    ξ⁻¹ ∉ spectrum ℂ (restrictInvariant L M hM) ↔
      ∀ f ∈ M, ∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧
        ∃ F : ℂ → E, AnalyticOnNhd ℂ F V ∧ ∀ z : ↥Ω, z.1 ∈ V → F z.1 = toFun f z := by
  constructor
  · intro hξ_spec f hf
    obtain ⟨W, hWo, _, hξW, F, hFan, hFeq⟩ :=
      exists_analyticOnNhd_of_inv_notMem_spectrum h hM_closed hM hξ_fr hξ0 hξ_spec ⟨f, hf⟩
    exact ⟨W, hWo, hξW, F, hFan, fun z _ ↦ hFeq z⟩
  · intro h_all
    have : CompleteSpace M := hM_closed.completeSpace_coe
    rw [← isUnit_one_sub_smul_iff_inv_notMem_spectrum _ hξ0,
      ContinuousLinearMap.isUnit_iff_bijective]
    constructor
    · refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr ?_)
      intro g hg
      rw [LinearMap.mem_ker] at hg
      set T_M : M →L[ℂ] M := restrictInvariant L M hM
      have hg0 : g - ξ • T_M g = 0 := by
        simpa [T_M, sub_apply, smul_apply] using hg
      have hT_M_g : T_M g = ξ⁻¹ • g := by
        have hξg : ξ • T_M g = g := (sub_eq_zero.mp hg0).symm
        calc T_M g = ξ⁻¹ • (ξ • T_M g) := (inv_smul_smul₀ hξ0 (T_M g)).symm
          _ = ξ⁻¹ • g := by rw [hξg]
      obtain ⟨u, hlim, huΩ, hu_tend, hR_tend⟩ := hconv g.1 g.2 (h_all g.1 g.2)
      have h_eq_k : ∀ k : ℕ,
          (g : B) = (1 - u k * ξ⁻¹) • (leftInvResolvent T_M (u k) ⟨g.1, g.2⟩ : B) := by
        intro k
        have hunit_k : IsUnit (1 - u k • T_M) :=
          h.forall_isUnit_one_sub_smul_restrictInvariant hM_closed hM (u k) (huΩ k)
        have h_eval : (1 - u k • T_M) g = (1 - u k * ξ⁻¹) • g := by
          calc (1 - u k • T_M) g = g - u k • (T_M g) := by simp
            _ = g - u k • (ξ⁻¹ • g) := by rw [hT_M_g]
            _ = (1 - u k * ξ⁻¹) • g := by rw [smul_smul, sub_smul, one_smul]
        have h_res : (1 - u k * ξ⁻¹) • leftInvResolvent T_M (u k) g = g := by
          calc (1 - u k * ξ⁻¹) • leftInvResolvent T_M (u k) g
              = leftInvResolvent T_M (u k) ((1 - u k * ξ⁻¹) • g) := (map_smul _ _ _).symm
            _ = leftInvResolvent T_M (u k) ((1 - u k • T_M) g) := by rw [h_eval]
            _ = g := leftInvResolvent_one_sub_smul_apply hunit_k g
        have hcoe := congrArg Subtype.val h_res.symm
        simpa [T_M, SetLike.val_smul] using hcoe
      have h_coeff_tend : Tendsto (fun k ↦ 1 - u k * ξ⁻¹) atTop (𝓝 (0 : ℂ)) := by
        have h1 : Tendsto (fun k ↦ 1 - u k * ξ⁻¹) atTop (𝓝 (1 - ξ * ξ⁻¹)) :=
          tendsto_const_nhds.sub (hu_tend.mul_const ξ⁻¹)
        simpa [mul_inv_cancel₀ hξ0] using h1
      have h_prod_tend :
          Tendsto (fun k ↦ (1 - u k * ξ⁻¹) • (leftInvResolvent T_M (u k) ⟨g.1, g.2⟩ : B))
            atTop (𝓝 (0 : B)) := by
        simpa [zero_smul] using h_coeff_tend.smul hR_tend
      have hg_zero : (g : B) = 0 :=
        tendsto_nhds_unique tendsto_const_nhds (h_prod_tend.congr fun k ↦ (h_eq_k k).symm)
      exact Subtype.ext hg_zero
    · intro f
      obtain ⟨u, hlim, huΩ, hu_tend, hR_tend⟩ := hconv f.1 f.2 (h_all f.1 f.2)
      have hR_mem : ∀ k, (leftInvResolvent (restrictInvariant L M hM) (u k) f : B) ∈ M :=
        fun k ↦ (leftInvResolvent (restrictInvariant L M hM) (u k) f).2
      have hlim_mem : hlim ∈ M :=
        hM_closed.mem_of_tendsto hR_tend (Eventually.of_forall hR_mem)
      refine ⟨⟨hlim, hlim_mem⟩, Subtype.ext ?_⟩
      have h_id : ∀ k, (leftInvResolvent (restrictInvariant L M hM) (u k) f : B) -
          u k • L (leftInvResolvent (restrictInvariant L M hM) (u k) f : B) = f.1 := by
        intro k
        have hunit := h.forall_isUnit_one_sub_smul_restrictInvariant hM_closed hM (u k) (huΩ k)
        have h1 := one_sub_smul_leftInvResolvent_apply hunit f
        have hcoe := congrArg Subtype.val h1
        simpa [restrictInvariant_apply] using hcoe
      have h_lhs_tend : Tendsto
          (fun k ↦ (leftInvResolvent (restrictInvariant L M hM) (u k) f : B) -
            u k • L (leftInvResolvent (restrictInvariant L M hM) (u k) f : B))
          atTop (𝓝 (hlim - ξ • L hlim)) :=
        hR_tend.sub (hu_tend.smul (L.continuous.tendsto _ |>.comp hR_tend))
      have h_lim_eq : hlim - ξ • L hlim = f.1 :=
        tendsto_nhds_unique h_lhs_tend (tendsto_const_nhds.congr'
          (Eventually.of_forall fun k ↦ (h_id k).symm))
      simpa [restrictInvariant_apply] using h_lim_eq

/-- Repaired boundary theorem (`inv_mem_spectrum` form): under the norm-convergence hypothesis
on approximating resolvents, a nonzero boundary point `ξ ∈ frontier (spectrum ℂ Mz)` satisfies
`ξ⁻¹ ∈ spectrum ℂ (L|_M)` if and only if not every `f ∈ M` extends analytically to an open
neighborhood of `ξ`. -/
theorem inv_mem_spectrum_iff_not_forall_analytic_at_frontier [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M)
    {ξ : ℂ} (hξ_fr : ξ ∈ frontier (spectrum ℂ Mz)) (hξ0 : ξ ≠ 0)
    (hconv : ∀ (f : B) (hf : f ∈ M),
      (∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧ ∃ F : ℂ → E,
        AnalyticOnNhd ℂ F V ∧ ∀ z : ↥Ω, z.1 ∈ V → F z.1 = toFun f z) →
      ∃ (u : ℕ → ℂ) (hlim : B), (∀ k, u k ∈ Ω) ∧ Tendsto u atTop (𝓝 ξ) ∧
        Tendsto (fun k ↦ (leftInvResolvent (restrictInvariant L M hM) (u k) ⟨f, hf⟩ : B))
          atTop (𝓝 hlim)) :
    ξ⁻¹ ∈ spectrum ℂ (restrictInvariant L M hM) ↔
      ¬ ∀ f ∈ M, ∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧
        ∃ F : ℂ → E, AnalyticOnNhd ℂ F V ∧ ∀ z : ↥Ω, z.1 ∈ V → F z.1 = toFun f z := by
  simpa only [not_not] using
    (inv_notMem_spectrum_iff_forall_analytic_at_frontier h hM_closed hM hξ_fr hξ0 hconv).not

/-- Boundary set-equality form of the repaired boundary theorem: intersecting
`spectrum ℂ (L|_M)` with the inverted nonzero boundary `(frontier (spectrum ℂ Mz) \ {0})⁻¹`
removes precisely the reciprocals `ξ⁻¹` of points `ξ` near which every `f ∈ M` extends
analytically. -/
theorem spectrum_inter_inv_frontier_eq [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M)
    (hconv : ∀ ξ ∈ frontier (spectrum ℂ Mz), ξ ≠ 0 →
      ∀ (f : B) (hf : f ∈ M),
        (∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧ ∃ F : ℂ → E,
          AnalyticOnNhd ℂ F V ∧ ∀ z : ↥Ω, z.1 ∈ V → F z.1 = toFun f z) →
        ∃ (u : ℕ → ℂ) (hlim : B), (∀ k, u k ∈ Ω) ∧ Tendsto u atTop (𝓝 ξ) ∧
          Tendsto (fun k ↦ (leftInvResolvent (restrictInvariant L M hM) (u k) ⟨f, hf⟩ : B))
            atTop (𝓝 hlim)) :
    spectrum ℂ (restrictInvariant L M hM) ∩
        ((fun ξ : ℂ ↦ ξ⁻¹) '' (frontier (spectrum ℂ Mz) \ {0})) =
      ((fun ξ : ℂ ↦ ξ⁻¹) '' (frontier (spectrum ℂ Mz) \ {0})) \
        ((fun ξ : ℂ ↦ ξ⁻¹) '' {ξ : ℂ | ξ ≠ 0 ∧ ∀ f ∈ M, ∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧
          ∃ F : ℂ → E, AnalyticOnNhd ℂ F V ∧ ∀ z : ↥Ω, z.1 ∈ V → F z.1 = toFun f z}) := by
  ext w
  simp only [mem_inter_iff, Set.mem_sdiff, mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw_spec, ξ, ⟨hξ_fr, hξ0⟩, rfl⟩
    refine ⟨⟨ξ, ⟨hξ_fr, hξ0⟩, rfl⟩, ?_⟩
    rintro ⟨η, ⟨hη0, hη_all⟩, hη_eq⟩
    have hηξ : η = ξ := inv_injective hη_eq
    rw [hηξ] at hη_all
    exact (inv_mem_spectrum_iff_not_forall_analytic_at_frontier h hM_closed hM hξ_fr hξ0
      (hconv ξ hξ_fr hξ0)).mp hw_spec hη_all
  · rintro ⟨⟨ξ, ⟨hξ_fr, hξ0⟩, rfl⟩, hnot⟩
    refine ⟨?_, ⟨ξ, ⟨hξ_fr, hξ0⟩, rfl⟩⟩
    refine (inv_mem_spectrum_iff_not_forall_analytic_at_frontier h hM_closed hM hξ_fr hξ0
      (hconv ξ hξ_fr hξ0)).mpr ?_
    intro h_all
    exact hnot ⟨ξ, ⟨hξ0, h_all⟩, rfl⟩

/-- Boundary set-equality specialization when `frontier (spectrum ℂ Mz)` avoids `0` and is
invariant under inversion (e.g., the unit circle). -/
theorem spectrum_inter_frontier_eq_of_inv_frontier [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M)
    (hinv : ∀ ξ ∈ frontier (spectrum ℂ Mz), ξ ≠ 0 ∧ ξ⁻¹ ∈ frontier (spectrum ℂ Mz))
    (hconv : ∀ ξ ∈ frontier (spectrum ℂ Mz), ξ ≠ 0 →
      ∀ (f : B) (hf : f ∈ M),
        (∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧ ∃ F : ℂ → E,
          AnalyticOnNhd ℂ F V ∧ ∀ z : ↥Ω, z.1 ∈ V → F z.1 = toFun f z) →
        ∃ (u : ℕ → ℂ) (hlim : B), (∀ k, u k ∈ Ω) ∧ Tendsto u atTop (𝓝 ξ) ∧
          Tendsto (fun k ↦ (leftInvResolvent (restrictInvariant L M hM) (u k) ⟨f, hf⟩ : B))
            atTop (𝓝 hlim)) :
    spectrum ℂ (restrictInvariant L M hM) ∩ frontier (spectrum ℂ Mz) =
      frontier (spectrum ℂ Mz) \
        ((fun ξ : ℂ ↦ ξ⁻¹) '' {ξ : ℂ | ξ ≠ 0 ∧ ∀ f ∈ M, ∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧
          ∃ F : ℂ → E, AnalyticOnNhd ℂ F V ∧ ∀ z : ↥Ω, z.1 ∈ V → F z.1 = toFun f z}) := by
  have hfr_eq : (fun ξ : ℂ ↦ ξ⁻¹) '' (frontier (spectrum ℂ Mz) \ {0}) =
      frontier (spectrum ℂ Mz) := by
    ext w
    simp only [mem_image, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨ξ, ⟨hξ_fr, _⟩, rfl⟩
      exact (hinv ξ hξ_fr).2
    · intro hw
      obtain ⟨hw0, hw_inv⟩ := hinv w hw
      exact ⟨w⁻¹, ⟨hw_inv, inv_ne_zero hw0⟩, inv_inv w⟩
  simpa only [hfr_eq] using spectrum_inter_inv_frontier_eq h hM_closed hM hconv

end BoundarySpectrum

end Papers.arxiv_2505_05649

end
