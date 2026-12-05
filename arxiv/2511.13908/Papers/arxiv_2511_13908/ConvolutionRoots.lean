module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mita D. Ramabulana, "Delsarte-type extremal
   problems and convolution roots on homogeneous spaces", arXiv:2511.13908 (v1),
   https://arxiv.org/abs/2511.13908, DOI: https://doi.org/10.1007/s00041-026-10251-5. Original
   paper copyright (c) 2025 Mita D. Ramabulana, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13908.GelfandConvolution

import PaperLib.RepresentationTheory.PositiveDefinite.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Theorem 21: `L²` Integrally Positive-Definite Convolution Square Roots on Compact Gelfand Pairs

This module formalizes **Theorem 21** (`main.tex:770-772`) of Ramabulana (`arXiv:2511.13908`) in
its sharp `L²` integrally positive-definite form (see `ConvolutionRootCounterexamples.lean` for
`Errata #5`, showing that pointwise positive definiteness fails in general):

* `exists_L2_biInvariant_conv_root`: for every compact Gelfand pair `(G, K)` and every
  `f ∈ P_GK G K`, there exists a Borel-measurable, everywhere `K`-bi-invariant, symmetric
  (`g(x⁻¹) = g(x)`) real function `g : G → ℝ` in `L²(haarProb G)` that is integrally positive
  definite (`IsIntegrallyPDGroup`), has a Borel-measurable quotient kernel on `(G ⧸ K) × (G ⧸ K)`,
  and satisfies `f(x) = groupConvReal (haarProb G) g g x` for every `x ∈ G`.
* `exists_L2_biInvariant_conv_root_complex`: complex-valued restatement producing `g : G → ℂ`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped ComplexOrder ENNReal InnerProductSpace

namespace Papers.arxiv_2511_13908

section RepairedTheorem21

private lemma bochnerTerm_isIntegrallyPDGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (m : IrrepModel ℂ G)
    {T : EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)}
    (hT : T.IsPositive) :
    IsIntegrallyPDGroup (haarProb G) (bochnerTerm m T) := by
  rw [isIntegrallyPDGroup_iff]
  intro φ
  let hTsym : T.toLinearMap.IsSymmetric := hT.isSymmetric
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin m.dim)) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin m.dim)) := rfl
  let b := hTsym.eigenvectorBasis hfin
  let lam := hTsym.eigenvalues hfin
  have hlam_nn : ∀ a, 0 ≤ lam a := hT.toLinearMap.nonneg_eigenvalues hfin
  have hbt_pd : Group.IsPositiveType (bochnerTerm m T) := by
    have htr : ∀ x : G, bochnerTerm m T x =
        ∑ a, (((m.dim : ℝ) * lam a : ℝ) : ℂ) * ⟪b a, m.rep x (b a)⟫_ℂ := fun x ↦ by
      rw [bochnerTerm_apply, LinearMap.trace_eq_sum_inner _ b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hb : T (b a) = (lam a : ℂ) • b a := hTsym.apply_eigenvectorBasis hfin a
      change (m.dim : ℂ) * ⟪b a, m.rep x (T (b a))⟫_ℂ = _
      rw [hb, map_smul, inner_smul_right]
      push_cast; ring
    have hfun : (bochnerTerm m T : G → ℂ) =
        ∑ a, ((m.dim : ℝ) * lam a) • fun x : G ↦ ⟪b a, m.rep x (b a)⟫_ℂ := by
      ext x; rw [htr x]; simp [Complex.real_smul]
    rw [hfun]
    exact Group.IsPositiveType.sum Finset.univ fun a _ ↦
      (m.isUnitary.isPositiveType_inner (b a)).smul_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hlam_nn a))
  obtain ⟨H, _, _, _, σ, ξ, hσ, hξ⟩ := Group.isPositiveType_iff_exists_isUnitary.mp hbt_pd
  have horb_cont : Continuous fun x : G ↦ σ x ξ := by
    rw [continuous_iff_continuousAt]; intro y₀
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hδ : 0 < ε ^ 2 / 2 := by positivity
    have hcomp : Continuous fun y : G ↦ bochnerTerm m T (y₀⁻¹ * y) :=
      (bochnerTerm m T).continuous.comp (continuous_const.mul continuous_id)
    have h1 : Tendsto (fun y : G ↦ bochnerTerm m T (y₀⁻¹ * y)) (𝓝 y₀)
        (𝓝 (bochnerTerm m T 1)) := by simpa [inv_mul_cancel] using hcomp.tendsto y₀
    filter_upwards [(Metric.tendsto_nhds.mp h1) (ε ^ 2 / 2) hδ] with y hy
    rw [dist_eq_norm] at hy ⊢
    have hnorm_sq : ‖σ y ξ - σ y₀ ξ‖ ^ 2 =
        2 * ((bochnerTerm m T 1).re - (bochnerTerm m T (y₀⁻¹ * y)).re) := by
      rw [@norm_sub_sq ℂ, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        hσ.inner_map_map, hσ.inner_map_map, ← hσ.inner_map_inv_mul,
        show ⟪ξ, ξ⟫_ℂ = bochnerTerm m T 1 by simpa using (hξ 1).symm, ← hξ (y⁻¹ * y₀),
        show RCLike.re (bochnerTerm m T 1) = (bochnerTerm m T 1).re from rfl,
        show RCLike.re (bochnerTerm m T (y⁻¹ * y₀)) = (bochnerTerm m T (y⁻¹ * y₀)).re from rfl,
        show y⁻¹ * y₀ = (y₀⁻¹ * y)⁻¹ by group, hbt_pd.re_map_inv]
      ring
    have hle : (bochnerTerm m T 1).re - (bochnerTerm m T (y₀⁻¹ * y)).re ≤
        ‖bochnerTerm m T (y₀⁻¹ * y) - bochnerTerm m T 1‖ := by
      rw [norm_sub_rev, ← Complex.sub_re]; exact Complex.re_le_norm _
    have hsq : ‖σ y ξ - σ y₀ ξ‖ ^ 2 < ε ^ 2 := by linarith [hle.trans_lt hy]
    nlinarith [norm_nonneg (σ y ξ - σ y₀ ξ)]
  let ψH : C(G, H) := ⟨fun x ↦ φ x • σ x ξ, φ.continuous.smul horb_cont⟩
  have hint_ψ : Integrable ψH (haarProb G) := integrable_continuousMap G ψH
  let ζ : H := ∫ x : G, ψH x ∂haarProb G
  have heq : ∫ y, ∫ x, star (φ y) * φ x * bochnerTerm m T (y⁻¹ * x) ∂haarProb G ∂haarProb G =
      ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ((‖ζ‖ ^ 2 : ℝ) : ℂ) = ⟪ζ, ζ⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
    have hout : ⟪ζ, ζ⟫_ℂ = ∫ y, ⟪ψH y, ζ⟫_ℂ ∂haarProb G := by
      calc ⟪ζ, ζ⟫_ℂ = (starRingEnd ℂ) ⟪ζ, ζ⟫_ℂ := (inner_conj_symm _ _).symm
        _ = ∫ y, (starRingEnd ℂ) ⟪ζ, ψH y⟫_ℂ ∂haarProb G := by
            rw [← integral_inner hint_ψ ζ, ← integral_conj]
        _ = ∫ y, ⟪ψH y, ζ⟫_ℂ ∂haarProb G :=
            integral_congr_ae (.of_forall fun _ ↦ inner_conj_symm _ _)
    rw [hsq, hout]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hin : ⟪ψH y, ζ⟫_ℂ = ∫ x, ⟪ψH y, ψH x⟫_ℂ ∂haarProb G := by
      simpa [ζ] using ((innerSL ℂ (ψH y)).integral_comp_comm hint_ψ).symm
    rw [hin]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [ψH, ContinuousMap.coe_mk]
    rw [inner_smul_left, inner_smul_right, ← hσ.inner_map_inv_mul, ← hξ, RCLike.star_def]
    ring
  rw [heq]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg ‖ζ‖)

private lemma isPositive_fourierOp_of_isIntegrallyPDGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {g : G → ℂ}
    (hg_l2 : MemLp g 2 (haarProb G)) (hg_pd : IsIntegrallyPDGroup (haarProb G) g)
    (m : IrrepModel ℂ G) :
    (m.fourierOp g).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have hsum :
      ((∑ k : Fin m.dim,
          ∫ y, ∫ x,
            star ⟪m.rep y v, m.basis k⟫_ℂ * ⟪m.rep x v, m.basis k⟫_ℂ * g (y⁻¹ * x)
            ∂haarProb G ∂haarProb G)) =
        ⟪v, m.fourierOp g v⟫_ℂ := by
    have hparseval : ∀ y x : G,
        (∑ k : Fin m.dim,
          star ⟪m.rep y v, m.basis k⟫_ℂ * ⟪m.rep x v, m.basis k⟫_ℂ * g (y⁻¹ * x)) =
        g (y⁻¹ * x) * ⟪m.rep x v, m.rep y v⟫_ℂ := fun y x ↦ by
      rw [← Finset.sum_mul, mul_comm _ (g (y⁻¹ * x))]; congr 1
      rw [← m.basis.repr.inner_map_map (m.rep x v) (m.rep y v),
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Pi.star_apply, RCLike.star_def, m.basis.repr_apply_apply, m.basis.repr_apply_apply,
        ← inner_conj_symm (m.rep y v) (m.basis k), ← inner_conj_symm (m.rep x v) (m.basis k),
        RCLike.conj_conj]
    have hint_in (k : Fin m.dim) (y : G) :
        Integrable (fun x : G ↦
          star ⟪m.rep y v, m.basis k⟫_ℂ * ⟪m.rep x v, m.basis k⟫_ℂ * g (y⁻¹ * x))
          (haarProb G) := by
      let φk : C(G, ℂ) := ⟨fun x ↦ ⟪m.rep x v, m.basis k⟫_ℂ,
        (m.continuous_rep.clm_apply continuous_const).inner continuous_const⟩
      have hφk : MemLp φk 2 (haarProb G) := memLp_two_continuousMap φk
      have hg_inv : MemLp (fun z ↦ g z⁻¹) 2 (haarProb G) :=
        hg_l2.comp_measurePreserving (measurePreserving_inv (haarProb G))
      have hi := (integrable_mul_inv_mul_of_memLp_two hφk hg_inv y).const_mul
        (star ⟪m.rep y v, m.basis k⟫_ℂ)
      exact hi.congr (.of_forall fun x ↦ by
        dsimp only [φk, ContinuousMap.coe_mk]
        rw [show (x⁻¹ * y)⁻¹ = y⁻¹ * x by group]; ring)
    have hint_out (k : Fin m.dim) :
        Integrable (fun y : G ↦
          ∫ x : G, star ⟪m.rep y v, m.basis k⟫_ℂ * ⟪m.rep x v, m.basis k⟫_ℂ * g (y⁻¹ * x)
            ∂haarProb G) (haarProb G) := by
      let φk : C(G, ℂ) := ⟨fun x ↦ ⟪m.rep x v, m.basis k⟫_ℂ,
        (m.continuous_rep.clm_apply continuous_const).inner continuous_const⟩
      have hφk : MemLp φk 2 (haarProb G) := memLp_two_continuousMap φk
      have hg_inv : MemLp (fun z ↦ g z⁻¹) 2 (haarProb G) :=
        hg_l2.comp_measurePreserving (measurePreserving_inv (haarProb G))
      have hcont_conv : Continuous fun y : G ↦
          groupConv (haarProb G) φk (fun z ↦ g z⁻¹) y :=
        (continuous_and_fourierOp_groupConv_of_memLp_two hφk hg_inv).1
      have hcont_y : Continuous fun y : G ↦
          star (φk y) * groupConv (haarProb G) φk (fun z ↦ g z⁻¹) y :=
        φk.continuous.star.mul hcont_conv
      refine (hcont_y.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).congr (.of_forall fun y ↦ ?_)
      dsimp only
      rw [groupConv_apply, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [φk, ContinuousMap.coe_mk]
        rw [show (x⁻¹ * y)⁻¹ = y⁻¹ * x by group]; ring)
    rw [← integral_finsetSum _ fun k _ ↦ hint_out k,
      m.inner_fourierOp_right (hg_l2.integrable one_le_two) v v]
    have hinner_const : ∀ y : G,
        (∑ k : Fin m.dim,
          ∫ x : G, star ⟪m.rep y v, m.basis k⟫_ℂ * ⟪m.rep x v, m.basis k⟫_ℂ * g (y⁻¹ * x)
            ∂haarProb G) =
        ∫ z : G, g z * ⟪m.rep z v, v⟫_ℂ ∂haarProb G := fun y ↦ by
      rw [← integral_finsetSum _ fun k _ ↦ hint_in k y]
      simp_rw [hparseval y]
      rw [← integral_mul_left_eq_self (μ := haarProb G)
        (fun x ↦ g (y⁻¹ * x) * ⟪m.rep x v, m.rep y v⟫_ℂ) y]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [inv_mul_cancel_left, map_mul, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, m.isUnitary.inner_map_map]
    rw [integral_congr_ae (.of_forall hinner_const), integral_const, probReal_univ, one_smul]
  have hsum_nn : (0 : ℂ) ≤ ∑ k : Fin m.dim,
      ∫ y, ∫ x, star ⟪m.rep y v, m.basis k⟫_ℂ * ⟪m.rep x v, m.basis k⟫_ℂ * g (y⁻¹ * x)
        ∂haarProb G ∂haarProb G := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    let φk : C(G, ℂ) := ⟨fun x ↦ ⟪m.rep x v, m.basis k⟫_ℂ,
      (m.continuous_rep.clm_apply continuous_const).inner continuous_const⟩
    exact (isIntegrallyPDGroup_iff _).mp hg_pd φk
  rw [hsum] at hsum_nn
  have hconj_nn := Complex.nonneg_iff.mp hsum_nn
  have hval : ⟪m.fourierOp g v, v⟫_ℂ = ((⟪v, m.fourierOp g v⟫_ℂ).re : ℂ) := by
    rw [← inner_conj_symm (m.fourierOp g v) v]
    apply Complex.ext
    · rw [Complex.conj_re, Complex.ofReal_re]
    · rw [Complex.conj_im, Complex.ofReal_im, ← hconj_nn.2, neg_zero]
  rw [hval]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨trivial, hconj_nn.1⟩

private lemma measurable_finsetSum_prod {α β : Type*} [MeasurableSpace α] [AddCommMonoid β]
    [MeasurableSpace β] [MeasurableAdd₂ β] {ι : Type*} (S : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable (fun a : α ↦ ∑ i ∈ S, f i a) := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma measurable_uncurry_kernelOfBiInvariant_bochnerTerm {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (K : Subgroup G) [CompactSpace K]
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    (m : IrrepModel ℂ G)
    {T : EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)}
    (hT : T = (ContRepresentation.subgroupProjector K m.rep m.continuous_rep).comp
      (T.comp (ContRepresentation.subgroupProjector K m.rep m.continuous_rep))) :
    Measurable (Function.uncurry
      (kernelOfBiInvariant K (bochnerTerm m T) (isBiInvariant_bochnerTerm K m hT))) := by
  let P := ContRepresentation.subgroupProjector K m.rep m.continuous_rep
  have hP_sa : P.adjoint = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (ContRepresentation.isSelfAdjoint_subgroupProjector K m.rep m.continuous_rep
      m.isUnitary).star_eq
  let liftP (w : EuclideanSpace ℂ (Fin m.dim)) (c : Fin m.dim) : (G ⧸ K) → ℂ :=
    Quotient.lift (fun x : G ↦ ⟪m.basis c, m.rep x (P w)⟫_ℂ) fun x₁ x₂ hrel ↦ by
      have hk : x₁⁻¹ * x₂ ∈ K := QuotientGroup.leftRel_apply.mp hrel
      let k : K := ⟨x₁⁻¹ * x₂, hk⟩
      have hx₂ : x₂ = x₁ * (k : G) := by simp [k]
      have hPk : m.rep (k : G) (P w) = P w := by
        simpa only [P, ContinuousLinearMap.comp_apply] using
          congrArg (fun L : _ →L[ℂ] _ ↦ L w)
            (ContRepresentation.comp_subgroupProjector K m.rep m.continuous_rep k)
      rw [hx₂, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPk]
  have hlift_meas (w : EuclideanSpace ℂ (Fin m.dim)) (c : Fin m.dim) :
      Measurable (liftP w c) :=
    (Continuous.quotient_lift
      (continuous_const.inner (m.continuous_rep.clm_apply continuous_const)) _).measurable
  have hfn_eq : Function.uncurry
        (kernelOfBiInvariant K (bochnerTerm m T) (isBiInvariant_bochnerTerm K m hT)) =
      fun pq : (G ⧸ K) × (G ⧸ K) ↦ (m.dim : ℂ) *
        ∑ a : Fin m.dim, ∑ c : Fin m.dim,
          star (liftP (m.basis a) c pq.1) * liftP (T (m.basis a)) c pq.2 := by
    ext ⟨p, q⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    dsimp only [Function.uncurry_apply_pair]
    rw [kernelOfBiInvariant_mk, bochnerTerm_apply]
    congr 1
    have hcomp_eq : ((m.rep (x⁻¹ * y)).comp T).toLinearMap =
        ((m.rep (x⁻¹ * y)).comp (P.comp T)).toLinearMap.comp P.toLinearMap := by
      refine LinearMap.ext fun v ↦ ?_
      change m.rep (x⁻¹ * y) (T v) = m.rep (x⁻¹ * y) (P (T (P v)))
      exact congrArg (m.rep (x⁻¹ * y)) (congrArg (fun L : _ →L[ℂ] _ ↦ L v) hT)
    rw [hcomp_eq, LinearMap.trace_comp_comm',
      ← ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_eq_sum_inner _ m.basis]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ⟪m.basis a, P (m.rep (x⁻¹ * y) (P (T (m.basis a))))⟫_ℂ = _
    have hxy : m.rep x (m.rep (x⁻¹ * y) (P (T (m.basis a)))) =
        m.rep y (P (T (m.basis a))) := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        ← map_mul, mul_inv_cancel_left]
    rw [← ContinuousLinearMap.adjoint_inner_left, hP_sa,
      ← m.isUnitary.inner_map_map x, hxy,
      ← m.basis.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Pi.star_apply, m.basis.repr_apply_apply, m.basis.repr_apply_apply]
    exact mul_comm _ _
  rw [hfn_eq]
  refine measurable_const.mul (measurable_finsetSum_prod Finset.univ fun a _ ↦
    measurable_finsetSum_prod Finset.univ fun c _ ↦ ?_)
  exact (continuous_star.measurable.comp ((hlift_meas (m.basis a) c).comp measurable_fst)).mul
    ((hlift_meas (T (m.basis a)) c).comp measurable_snd)

/-- **Theorem 21, sharp real-valued `L²` integrally-PD form (`exists_L2_biInvariant_conv_root`,
`main.tex:770-772`)**: for any compact Gelfand pair `(G, K)` (`CompactSpace G`, `CompactSpace K`,
`IsGelfandPair (haarProb G) K`) and any `f ∈ P_GK G K`, there exists a Borel-measurable,
everywhere `K`-bi-invariant, symmetric (`g(x⁻¹) = g(x)`) real function `g : G → ℝ` in `L²(G)` that
is integrally positive definite and satisfies `f(x) = (g * g)(x)` for every `x ∈ G`
(together with `Measurable (Function.uncurry (kernelOfBiInvariant K g _))` on `(G ⧸ K) × (G ⧸ K)`).
-/
theorem exists_L2_biInvariant_conv_root {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (K : Subgroup G) [CompactSpace K] (hgelf : IsGelfandPair (haarProb G) K)
    {f : G → ℝ} (hf : f ∈ P_GK G K) :
    ∃ (g : G → ℝ) (hg_bi : TauCeti.IsBiInvariant K g),
      Measurable g ∧
      (∀ x : G, g x⁻¹ = g x) ∧
      (∀ [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)],
        Measurable (Function.uncurry (kernelOfBiInvariant K g hg_bi))) ∧
      MemLp g 2 (haarProb G) ∧
      IsIntegrallyPDGroup (haarProb G) (fun x ↦ (g x : ℂ)) ∧
      ∀ x : G, f x = groupConvReal (haarProb G) g g x := by
  have hgelf_c : TauCeti.IsCompactGelfandPair G K :=
    (isGelfandPair_haarProb_iff_isCompactGelfandPair K).mp hgelf
  obtain ⟨hf_cont, hf_pd, hf_bi⟩ := mem_P_GK_iff.mp hf
  let fC : C(G, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp hf_cont⟩
  have hfC_pd : Group.IsPositiveType fC := isRealPositiveDefinite_iff.mp hf_pd
  have hfC_bi : TauCeti.IsBiInvariant K fC := by
    rw [TauCeti.isBiInvariant_iff]
    exact fun x k₁ k₂ ↦ congrArg Complex.ofReal (hf_bi.apply x k₁ k₂)
  let h := TauCeti.isIrrepSkeleton_model ℂ G
  let models := TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)
  have hB_f := TauCeti.isBochnerPositiveFamily_iff.mp
    ((TauCeti.isPositiveType_iff_isBochnerPositiveFamily h fC).mp hfC_pd)
  have hmult := (h.isCompactGelfandPair_iff K).mp hgelf_c
  let P : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim) :=
    fun i ↦ ContRepresentation.subgroupProjector K (models i).rep (models i).continuous_rep
  have hP_sa : ∀ i, (P i).adjoint = P i := fun i ↦ by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (ContRepresentation.isSelfAdjoint_subgroupProjector K (models i).rep
      (models i).continuous_rep (models i).isUnitary).star_eq
  have hP_idem : ∀ i, (P i).comp (P i) = P i := fun i ↦
    ContRepresentation.subgroupProjector_comp_self K (models i).rep (models i).continuous_rep
  have hex_r : ∀ i, ∃ r : ℝ, 0 ≤ r ∧
      (models i).fourierOp fC = ((r ^ 2 : ℝ) : ℂ) • P i ∧
      ((r : ℂ) • P i).IsPositive := fun i ↦ by
    let S_inv := ((models i).rep.restrict K.subtype).invariants
    rcases Nat.eq_zero_or_pos (Module.finrank ℂ S_inv) with h0 | hpos
    · have hS0 : S_inv = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hP0 : P i = 0 := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have hm : P i v ∈ S_inv := ContRepresentation.subgroupProjector_mem_invariants K
          (models i).rep (models i).continuous_rep v
        rwa [hS0, Submodule.mem_bot] at hm
      refine ⟨0, le_rfl, ?_, by rw [hP0, smul_zero]; exact ContinuousLinearMap.isPositive_zero⟩
      rw [(models i).fourierOp_eq_subgroupProjector_comp_of_isBiInvariant K hfC_bi,
        show ContRepresentation.subgroupProjector K (models i).rep (models i).continuous_rep =
          P i from rfl, hP0]
      simp
    · obtain ⟨c, hc⟩ := TauCeti.eq_smul_of_compressed_finrank_le_one (P i)
        (ContRepresentation.subgroupProjector_mem_invariants K _ _)
        (fun v hv ↦ ContRepresentation.subgroupProjector_eq_self_of_mem K _ _ hv)
        (hmult i)
        ((models i).fourierOp_eq_subgroupProjector_comp_of_isBiInvariant K hfC_bi)
      let bS := stdOrthonormalBasis ℂ S_inv
      let u0 : EuclideanSpace ℂ (Fin (models i).dim) := (bS ⟨0, hpos⟩ : S_inv)
      have hu0_mem : u0 ∈ S_inv := (bS ⟨0, hpos⟩).2
      have hu0_norm : ‖u0‖ = 1 := by
        change ‖((bS ⟨0, hpos⟩ : S_inv) : EuclideanSpace ℂ (Fin (models i).dim))‖ = 1
        rw [Submodule.norm_coe]; exact bS.orthonormal.1 _
      have hPu0 : P i u0 = u0 :=
        ContRepresentation.subgroupProjector_eq_self_of_mem K _ _ hu0_mem
      have hpos_op := (ContinuousLinearMap.isPositive_iff_complex _).mp (hB_f.1 i) u0
      rw [hc, smul_apply, hPu0, inner_smul_left,
        inner_self_eq_norm_sq_to_K, hu0_norm, RCLike.ofReal_one, one_pow, mul_one] at hpos_op
      have hc_nn : 0 ≤ c.re := by
        have h2 := hpos_op.2
        simpa [Complex.conj_re] using h2
      have hc_im : c.im = 0 := by
        have h1 := congrArg Complex.im hpos_op.1
        simp only [Complex.ofReal_im, Complex.conj_im] at h1
        linarith
      have hc_eq : c = (c.re : ℂ) := by
        apply Complex.ext
        · rfl
        · rw [Complex.ofReal_im]; exact hc_im
      have hPv : ∀ v, ⟪P i v, v⟫_ℂ = ((‖P i v‖ ^ 2 : ℝ) : ℂ) := fun v ↦ by
        calc ⟪P i v, v⟫_ℂ
            = ⟪(P i).comp (P i) v, v⟫_ℂ := by rw [hP_idem i]
          _ = ⟪P i v, (P i).adjoint v⟫_ℂ := by
              rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
          _ = ((‖P i v‖ ^ 2 : ℝ) : ℂ) := by
              rw [hP_sa i, inner_self_eq_norm_sq_to_K]; push_cast; rfl
      refine ⟨Real.sqrt c.re, Real.sqrt_nonneg _, ?_, ?_⟩
      · rw [Real.sq_sqrt hc_nn, ← hc_eq, hc]
      · rw [ContinuousLinearMap.isPositive_iff_complex]
        intro v
        rw [smul_apply, inner_smul_left, Complex.conj_ofReal, hPv v, ← Complex.ofReal_mul]
        simp only [RCLike.re_to_complex, Complex.ofReal_re]
        exact ⟨trivial, by positivity⟩
  choose r hr_nn hr_sq hr_pos using hex_r
  let B : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim) := fun i ↦ (r i : ℂ) • P i
  have hB_sa : ∀ i, (B i).adjoint = B i := fun i ↦ by
    dsimp only [B]
    rw [map_smulₛₗ, Complex.conj_ofReal, hP_sa i]
  have hB_comp : ∀ i, (B i).comp (B i) = (models i).fourierOp fC := fun i ↦ by
    dsimp only [B]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, map_smul, smul_apply,
      ← ContinuousLinearMap.comp_apply (P i) (P i), hP_idem i, hr_sq i, smul_smul]
    push_cast; rw [← sq]
  have hB_bi : ∀ i, B i = (P i).comp ((B i).comp (P i)) := fun i ↦ by
    dsimp only [B]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, map_smul, smul_apply,
      ← ContinuousLinearMap.comp_apply (P i) (P i), hP_idem i]
  let a_vec : ∀ i, EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim) := fun i ↦
    WithLp.toLp 2 fun p ↦
      (Real.sqrt (models i).dim : ℂ) *
        ⟪(models i).basis p.1, B i ((models i).basis p.2)⟫_ℂ
  have ha_norm_sq : ∀ i, ‖a_vec i‖ ^ 2 =
      ((models i).dim : ℝ) *
        (LinearMap.trace ℂ _ ((models i).fourierOp fC).toLinearMap).re := fun i ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hpull : (∑ j : Fin (models i).dim, ∑ k : Fin (models i).dim,
          ‖(a_vec i).ofLp (j, k)‖ ^ 2) =
        ((models i).dim : ℝ) * ∑ k : Fin (models i).dim,
          ∑ j : Fin (models i).dim,
            ‖⟪(models i).basis j, B i ((models i).basis k)⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [a_vec]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hpull]
    congr 1
    rw [LinearMap.trace_eq_sum_inner _ (models i).basis, ← Complex.reCLM_apply, _root_.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hparseval : (∑ j : Fin (models i).dim,
          ‖⟪(models i).basis j, B i ((models i).basis k)⟫_ℂ‖ ^ 2) =
        ‖B i ((models i).basis k)‖ ^ 2 := by
      rw [← ((models i).basis.repr).norm_map (B i ((models i).basis k)),
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [OrthonormalBasis.repr_apply_apply]
    have hnorm_inner : ‖B i ((models i).basis k)‖ ^ 2 =
        (⟪(models i).basis k, ((models i).fourierOp fC) ((models i).basis k)⟫_ℂ).re := by
      rw [← hB_comp i, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
        hB_sa i]
      have := inner_self_eq_norm_sq (𝕜 := ℂ) (B i ((models i).basis k))
      simpa using this.symm
    rw [hparseval, hnorm_inner]; rfl
  have ha_mem : Memℓp a_vec 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ha_norm_sq] using hB_f.2
  let ftEquiv := (invLpₗᵢ (G := G) (p := 2) (μ := haarProb G) ℂ).trans (peterWeylTraceEquiv h)
  let g_lp : Lp ℂ 2 (haarProb G) := ftEquiv.symm ⟨a_vec, ha_mem⟩
  have hg_lp_four : ∀ i, (models i).fourierOp g_lp = B i := fun i ↦ by
    have hcoord : ∀ j k : Fin (models i).dim,
        ⟪(models i).basis j, (models i).fourierOp g_lp ((models i).basis k)⟫_ℂ =
          ⟪(models i).basis j, B i ((models i).basis k)⟫_ℂ := fun j k ↦ by
      have hd : (0 : ℝ) < (models i).dim := Nat.cast_pos.mpr (models i).dim_pos
      have hsqrt_ne : (Real.sqrt (models i).dim : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
      have heq := peterWeylTraceEquiv_invLp_apply_eq_fourierOp h g_lp i j k
      have happ : peterWeylTraceEquiv h (invLpₗᵢ ℂ g_lp) = ⟨a_vec, ha_mem⟩ :=
        ftEquiv.apply_symm_apply ⟨a_vec, ha_mem⟩
      have heq' : (Real.sqrt (models i).dim : ℂ) *
          ⟪(models i).basis j, B i ((models i).basis k)⟫_ℂ =
        (Real.sqrt (models i).dim : ℂ) *
          ⟪(models i).basis j, (models i).fourierOp g_lp ((models i).basis k)⟫_ℂ := by
        rw [← heq, happ]
      exact mul_left_cancel₀ hsqrt_ne heq'.symm
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun w ↦ ?_
    rw [← ((models i).basis).sum_repr w, ← ((models i).basis).sum_repr v,
      _root_.map_sum, _root_.map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_left, inner_sum, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, inner_smul_right, inner_smul_right, hcoord j k]
  have hg_S_lim : Tendsto
      (fun S : Finset (TauCeti.IrrepClass ℂ G) ↦
        ContinuousMap.toLp 2 (haarProb G) ℂ (fourierSynthesis models S B))
      atTop (𝓝 g_lp) := by
    classical
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_diff : ∀ S : Finset (TauCeti.IrrepClass ℂ G),
        ‖ContinuousMap.toLp 2 (haarProb G) ℂ (fourierSynthesis models S B) - g_lp‖ ^ 2 =
          (∑' i, ‖a_vec i‖ ^ 2) - ∑ i ∈ S, ‖a_vec i‖ ^ 2 := fun S ↦ by
      let d_S := ContinuousMap.toLp 2 (haarProb G) ℂ (fourierSynthesis models S B) - g_lp
      rw [← tsum_hilbertSchmidtNorm_sq_fourierOp h d_S]
      have hterm_d : ∀ i,
          ((models i).dim : ℝ) * ((models i).fourierOp d_S).hilbertSchmidtNorm ^ 2 =
            if i ∈ S then 0 else ‖a_vec i‖ ^ 2 := fun i ↦ by
        have hfour_d : (models i).fourierOp d_S = if i ∈ S then 0 else -B i := by
          rw [(models i).fourierOp_congr_ae (Lp.coeFn_sub _ _),
            (models i).fourierOp_sub
              ((Lp.memLp _).integrable one_le_two) ((Lp.memLp g_lp).integrable one_le_two),
            (models i).fourierOp_congr_ae
              (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) _),
            fourierOp_fourierSynthesis h S B i, hg_lp_four i]
          by_cases hi : i ∈ S <;> simp [hi]
        rw [hfour_d]
        by_cases hi : i ∈ S
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          rw [(-B i).sq_hilbertSchmidtNorm ((models i).basis).toHilbertBasis,
            ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius,
            TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq
              (models i).basis (models i).basis,
            ENNReal.toReal_ofReal
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [a_vec]
          simp only [ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply,
            ContinuousLinearMap.coe_coe, inner_neg_right, norm_neg]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [tsum_congr hterm_d]
      have hsum_sq : Summable fun i ↦ ‖a_vec i‖ ^ 2 := by
        simpa [ha_norm_sq] using hB_f.2
      have hsplit : ∀ b, (if b ∈ S then ‖a_vec b‖ ^ 2 else 0) +
          (if b ∈ S then 0 else ‖a_vec b‖ ^ 2) = ‖a_vec b‖ ^ 2 := fun b ↦ by
        by_cases hb : b ∈ S <;> simp [hb]
      have hs1 : Summable (fun i ↦ if i ∈ S then ‖a_vec i‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := S) fun i hi ↦ by simp [hi]
      have hs2 : Summable (fun i ↦ if i ∈ S then 0 else ‖a_vec i‖ ^ 2) :=
        hsum_sq.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
          fun i ↦ by split_ifs <;> linarith [sq_nonneg ‖a_vec i‖]
      have hts := hs1.tsum_add hs2
      have hts1 : (∑' b, if b ∈ S then ‖a_vec b‖ ^ 2 else 0) = ∑ i ∈ S, ‖a_vec i‖ ^ 2 :=
        (tsum_eq_sum (s := S) fun i hi ↦ by simp [hi]).trans
          (Finset.sum_congr rfl fun i hi ↦ by simp [hi])
      rw [tsum_congr hsplit, hts1] at hts
      linarith
    have hsum_sq : Summable fun i ↦ ‖a_vec i‖ ^ 2 := by simpa [ha_norm_sq] using hB_f.2
    have hsq_lim : Tendsto
        (fun S : Finset (TauCeti.IrrepClass ℂ G) ↦
          ‖ContinuousMap.toLp 2 (haarProb G) ℂ (fourierSynthesis models S B) - g_lp‖ ^ 2)
        atTop (𝓝 0) := by
      simp_rw [hnorm_diff]
      have hts : Tendsto
          (fun S : Finset (TauCeti.IrrepClass ℂ G) ↦ ∑ i ∈ S, ‖a_vec i‖ ^ 2)
          atTop (𝓝 (∑' i, ‖a_vec i‖ ^ 2)) := hsum_sq.hasSum
      rw [← sub_self (∑' i, ‖a_vec i‖ ^ 2)]
      exact (tendsto_const_nhds (x := ∑' i, ‖a_vec i‖ ^ 2)).sub hts
    have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs] using hsqrt_lim
  have hex_T : ∀ k : ℕ, ∃ T : Finset (TauCeti.IrrepClass ℂ G),
      ∀ S, T ≤ S →
        ‖ContinuousMap.toLp 2 (haarProb G) ℂ (fourierSynthesis models S B) - g_lp‖ <
          (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have hev := (Metric.tendsto_nhds.mp hg_S_lim) ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
    exact ⟨T, fun S hTS ↦ by simpa [dist_eq_norm] using hT S hTS⟩
  choose T_set hT_set using hex_T
  let S_seq : ℕ → Finset (TauCeti.IrrepClass ℂ G) := by
    classical
    exact Nat.rec (T_set 0) fun k Sk ↦ Sk ∪ T_set (k + 1)
  have hT_le_S : ∀ k : ℕ, T_set k ≤ S_seq k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k' => classical exact Finset.subset_union_right
  let φ_seq : ℕ → C(G, ℂ) := fun k ↦ fourierSynthesis models (S_seq k) B
  have hφ_norm : ∀ k : ℕ,
      ‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k) - g_lp‖ < (1 / 2 : ℝ) ^ (k + 1) :=
    fun k ↦ hT_set k (S_seq k) (hT_le_S k)
  have hφ_bi : ∀ k : ℕ, TauCeti.IsBiInvariant K (φ_seq k) := fun k ↦ by
    have heq : φ_seq k = ∑ i ∈ S_seq k, bochnerTerm (models i) (B i) := by
      ext x; rw [ContinuousMap.sum_apply, fourierSynthesis_apply]
      exact Finset.sum_congr rfl fun i _ ↦ (bochnerTerm_apply (models i) (B i) x).symm
    rw [heq, TauCeti.isBiInvariant_iff]
    intro x k₁ k₂
    rw [ContinuousMap.sum_apply, ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      (isBiInvariant_bochnerTerm K (models i) (hB_bi i)).apply x k₁ k₂
  have hg_lp_ipd : IsIntegrallyPDGroup (haarProb G) g_lp := by
    rw [isIntegrallyPDGroup_iff]
    intro ψ
    have hseq_nn : ∀ k : ℕ,
        0 ≤ ∫ y, ∫ x, star (ψ y) * ψ x * φ_seq k (y⁻¹ * x) ∂haarProb G ∂haarProb G := fun k ↦ by
      have heq_sum : ∀ y x : G, φ_seq k (y⁻¹ * x) =
          ∑ i ∈ S_seq k, bochnerTerm (models i) (B i) (y⁻¹ * x) := fun y x ↦ by
        rw [fourierSynthesis_apply]
        exact Finset.sum_congr rfl fun i _ ↦ (bochnerTerm_apply (models i) (B i) (y⁻¹ * x)).symm
      have hint_in (i : TauCeti.IrrepClass ℂ G) (y : G) :
          Integrable (fun x : G ↦ star (ψ y) * ψ x * bochnerTerm (models i) (B i) (y⁻¹ * x))
            (haarProb G) :=
        integrable_continuousMap G ⟨_, (continuous_const.mul ψ.continuous).mul
          ((bochnerTerm (models i) (B i)).continuous.comp (continuous_const.mul continuous_id))⟩
      have hint_out (i : TauCeti.IrrepClass ℂ G) :
          Integrable (fun y : G ↦
            ∫ x : G, star (ψ y) * ψ x * bochnerTerm (models i) (B i) (y⁻¹ * x) ∂haarProb G)
            (haarProb G) := by
        let F_cur : C(G, C(G, ℂ)) := ContinuousMap.curry
          ⟨fun p : G × G ↦ star (ψ p.1) * ψ p.2 * bochnerTerm (models i) (B i) (p.1⁻¹ * p.2),
            by fun_prop⟩
        let gCM : C(G, ℂ) := ⟨fun y ↦ haarAverage G (𝕜 := ℂ) (F_cur y),
          (haarAverage G (𝕜 := ℂ)).continuous.comp F_cur.continuous⟩
        exact (integrable_continuousMap G gCM).congr
          (.of_forall fun y ↦ haarAverage_apply G (F_cur y))
      have hrew : (∫ y, ∫ x, star (ψ y) * ψ x * φ_seq k (y⁻¹ * x) ∂haarProb G ∂haarProb G) =
          ∑ i ∈ S_seq k, ∫ y, ∫ x,
            star (ψ y) * ψ x * bochnerTerm (models i) (B i) (y⁻¹ * x) ∂haarProb G ∂haarProb G := by
        simp_rw [heq_sum, Finset.mul_sum]
        rw [← integral_finsetSum _ fun i _ ↦ hint_out i]
        exact integral_congr_ae (.of_forall fun y ↦
          integral_finsetSum _ fun i _ ↦ hint_in i y)
      rw [hrew]
      exact Finset.sum_nonneg fun i _ ↦
        (isIntegrallyPDGroup_iff _).mp (bochnerTerm_isIntegrallyPDGroup (models i) (hr_pos i)) ψ
    have hlim_dbl : Tendsto (fun k : ℕ ↦
        ∫ y, ∫ x, star (ψ y) * ψ x * φ_seq k (y⁻¹ * x) ∂haarProb G ∂haarProb G) atTop
        (𝓝 (∫ y, ∫ x, star (ψ y) * ψ x * g_lp (y⁻¹ * x) ∂haarProb G ∂haarProb G)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hgeom :
          Tendsto (fun k : ℕ ↦ ‖ψ‖ ^ 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
        simpa using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by positivity) (by norm_num)).const_mul (1 / 2 : ℝ)).const_mul (‖ψ‖ ^ 2)
      filter_upwards [(tendsto_order.mp hgeom).2 ε hε] with k hk
      rw [dist_eq_norm]
      have hφ_mem : MemLp (φ_seq k) 2 (haarProb G) := memLp_two_continuousMap (φ_seq k)
      let d_fn : G → ℂ := fun z ↦ φ_seq k z - g_lp z
      have hd_mem : MemLp d_fn 2 (haarProb G) := hφ_mem.sub (Lp.memLp g_lp)
      have hd_lp : hd_mem.toLp d_fn =
          ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k) - g_lp := by
        apply Lp.ext
        filter_upwards [hd_mem.coeFn_toLp,
          Lp.coeFn_sub (ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k)) g_lp,
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) (φ_seq k)] with z h1z h2z h3z
        rw [h1z, h2z, Pi.sub_apply, h3z]
      have hd_l1 : ∫ z : G, ‖d_fn z‖ ∂haarProb G ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        refine (integral_norm_le_norm_toLp_two hd_mem).trans ?_
        rw [hd_lp]; exact (hφ_norm k).le
      have hψ_mem : MemLp ψ 2 (haarProb G) := memLp_two_continuousMap ψ
      have hout_int (w : G → ℂ) (hw : MemLp w 2 (haarProb G)) :
          Integrable (fun y : G ↦ ∫ x : G, star (ψ y) * ψ x * w (y⁻¹ * x) ∂haarProb G)
            (haarProb G) := by
        have hw_inv : MemLp (fun z ↦ w z⁻¹) 2 (haarProb G) :=
          hw.comp_measurePreserving (measurePreserving_inv (haarProb G))
        have hc_conv : Continuous fun y : G ↦
            star (ψ y) * groupConv (haarProb G) ψ (fun z ↦ w z⁻¹) y :=
          ψ.continuous.star.mul
            (continuous_and_fourierOp_groupConv_of_memLp_two hψ_mem hw_inv).1
        refine (hc_conv.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).congr (.of_forall fun y ↦ ?_)
        dsimp only
        rw [groupConv_apply, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only
          rw [show (x⁻¹ * y)⁻¹ = y⁻¹ * x by group]; ring)
      have hin_int (w : G → ℂ) (hw : MemLp w 2 (haarProb G)) (y : G) :
          Integrable (fun x : G ↦ star (ψ y) * ψ x * w (y⁻¹ * x)) (haarProb G) := by
        have hw_y : Integrable (fun x : G ↦ w (y⁻¹ * x)) (haarProb G) :=
          (hw.comp_measurePreserving (measurePreserving_mul_left (haarProb G) y⁻¹)).integrable
            one_le_two
        refine (hw_y.norm.const_mul (‖ψ‖ ^ 2)).mono'
          (((continuous_const.mul ψ.continuous).aestronglyMeasurable).mul hw_y.1)
          (.of_forall fun x ↦ ?_)
        rw [norm_mul, norm_mul, norm_star, sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (ψ.norm_coe_le_norm y) (ψ.norm_coe_le_norm x)
            (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      rw [← integral_sub (hout_int _ hφ_mem) (hout_int _ (Lp.memLp g_lp))]
      have hdiff_in : ∀ y : G,
          (∫ x : G, star (ψ y) * ψ x * φ_seq k (y⁻¹ * x) ∂haarProb G) -
            (∫ x : G, star (ψ y) * ψ x * g_lp (y⁻¹ * x) ∂haarProb G) =
          ∫ x : G, star (ψ y) * ψ x * d_fn (y⁻¹ * x) ∂haarProb G := fun y ↦ by
        rw [← integral_sub (hin_int _ hφ_mem y) (hin_int _ (Lp.memLp g_lp) y)]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [d_fn, mul_sub])
      simp_rw [hdiff_in]
      calc ‖∫ y : G, ∫ x : G, star (ψ y) * ψ x * d_fn (y⁻¹ * x) ∂haarProb G ∂haarProb G‖
          ≤ ∫ y : G, (‖ψ‖ ^ 2 * ∫ z : G, ‖d_fn z‖ ∂haarProb G) ∂haarProb G := by
            refine norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun y ↦ ?_)
            have hshift : ∫ x : G, ‖d_fn (y⁻¹ * x)‖ ∂haarProb G =
                ∫ z : G, ‖d_fn z‖ ∂haarProb G :=
              integral_mul_left_eq_self (fun z ↦ ‖d_fn z‖) y⁻¹
            have hd_y : Integrable (fun x : G ↦ d_fn (y⁻¹ * x)) (haarProb G) :=
              (hd_mem.comp_measurePreserving
                (measurePreserving_mul_left (haarProb G) y⁻¹)).integrable one_le_two
            calc ‖∫ x : G, star (ψ y) * ψ x * d_fn (y⁻¹ * x) ∂haarProb G‖
                ≤ ∫ x : G, ‖ψ‖ ^ 2 * ‖d_fn (y⁻¹ * x)‖ ∂haarProb G := by
                  refine norm_integral_le_of_norm_le (hd_y.norm.const_mul (‖ψ‖ ^ 2))
                    (.of_forall fun x ↦ ?_)
                  rw [norm_mul, norm_mul, norm_star, sq]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (ψ.norm_coe_le_norm y) (ψ.norm_coe_le_norm x)
                      (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
              _ = ‖ψ‖ ^ 2 * ∫ z : G, ‖d_fn z‖ ∂haarProb G := by rw [integral_const_mul, hshift]
        _ = ‖ψ‖ ^ 2 * ∫ z : G, ‖d_fn z‖ ∂haarProb G := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ ‖ψ‖ ^ 2 * (1 / 2 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hd_l1 (sq_nonneg _)
        _ < ε := by simpa [pow_succ'] using hk
    have hre := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim_dbl)
      (.of_forall fun k ↦ (Complex.nonneg_iff.mp (hseq_nn k)).1)
    have him := tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hlim_dbl)
      (tendsto_const_nhds.congr fun k ↦ (Complex.nonneg_iff.mp (hseq_nn k)).2)
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
  have hg_lp_conv : ∀ x : G, groupConv (haarProb G) g_lp g_lp x = fC x := by
    have hcont_conv := (continuous_and_fourierOp_groupConv_of_memLp_two
      (Lp.memLp g_lp) (Lp.memLp g_lp)).1
    have hfour_eq : ∀ i,
        (models i).fourierOp (groupConv (haarProb G) g_lp g_lp - fC) = 0 := fun i ↦ by
      rw [(models i).fourierOp_sub
          (hcont_conv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_continuousMap G fC),
        (continuous_and_fourierOp_groupConv_of_memLp_two (Lp.memLp g_lp) (Lp.memLp g_lp)).2
          (models i),
        hg_lp_four i, hB_comp i, sub_self]
    have hae := ae_eq_zero_of_fourierOp_eq_zero h
      ((hcont_conv.sub fC.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hfour_eq
    have heq_fn := (hcont_conv.sub fC.continuous).ae_eq_iff_eq
      (μ := haarProb G) continuous_const |>.mp hae
    intro x
    exact sub_eq_zero.mp (congr_fun heq_fn x)
  have hg_lp_real_ae : (fun x : G ↦ star (g_lp x)) =ᵐ[haarProb G] g_lp := by
    let g_conj : G → ℂ := fun x ↦ star (g_lp x)
    have hgc_mem : MemLp g_conj 2 (haarProb G) := memLp_conj_two (Lp.memLp g_lp)
    have hgc_ipd : IsIntegrallyPDGroup (haarProb G) g_conj := by
      rw [isIntegrallyPDGroup_iff]
      intro ψ
      let ψ_bar : C(G, ℂ) := ⟨fun x ↦ star (ψ x), continuous_star.comp ψ.continuous⟩
      have h0 := (isIntegrallyPDGroup_iff _).mp hg_lp_ipd ψ_bar
      have hconj_int :
          (∫ y, ∫ x, star (ψ y) * ψ x * g_conj (y⁻¹ * x) ∂haarProb G ∂haarProb G) =
            (starRingEnd ℂ) (∫ y, ∫ x, star (ψ_bar y) * ψ_bar x * g_lp (y⁻¹ * x)
              ∂haarProb G ∂haarProb G) := by
        rw [← integral_conj]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [← integral_conj]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [g_conj, ψ_bar, ContinuousMap.coe_mk, RCLike.star_def]
        rw [Complex.conj_conj, map_mul, map_mul, Complex.conj_conj]
      rw [hconj_int]
      have h0' := Complex.nonneg_iff.mp h0
      exact Complex.nonneg_iff.mpr ⟨by rw [Complex.conj_re]; exact h0'.1,
        by rw [Complex.conj_im, ← h0'.2, neg_zero]⟩
    have hgc_conv : groupConv (haarProb G) g_conj g_conj = fC := by
      ext x
      rw [← hg_lp_conv x]
      have hf_real : star (fC x) = fC x := by simp [fC]
      rw [← hg_lp_conv x] at hf_real
      rw [← hf_real, groupConv_apply, groupConv_apply, RCLike.star_def, ← integral_conj]
      exact integral_congr_ae (.of_forall fun y ↦ by simp [g_conj, RCLike.star_def])
    let φ_bar : ℕ → C(G, ℂ) := fun k ↦ star (φ_seq k)
    have hgc_comp : ∀ i,
        (models i).fourierOp g_conj =
          (P i).comp (((models i).fourierOp g_conj).comp (P i)) := fun i ↦ by
      have hlim_conj : Tendsto (fun k : ℕ ↦ (models i).fourierOp (φ_bar k))
          atTop (𝓝 ((models i).fourierOp g_conj)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
          simpa using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
              (by positivity) (by norm_num)).const_mul (1 / 2 : ℝ)
        filter_upwards [(tendsto_order.mp hgeom).2 ε hε] with k hk
        rw [dist_eq_norm, ← (models i).fourierOp_sub
          (integrable_continuousMap G (φ_bar k)) (hgc_mem.integrable one_le_two),
          IrrepModel.fourierOp_def]
        have hφ_mem : MemLp (φ_seq k) 2 (haarProb G) := memLp_two_continuousMap (φ_seq k)
        let d_fn : G → ℂ := fun z ↦ φ_seq k z - g_lp z
        have hd_mem : MemLp d_fn 2 (haarProb G) := hφ_mem.sub (Lp.memLp g_lp)
        have hd_lp : hd_mem.toLp d_fn =
            ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k) - g_lp := by
          apply Lp.ext
          filter_upwards [hd_mem.coeFn_toLp,
            Lp.coeFn_sub (ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k)) g_lp,
            ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) (φ_seq k)] with z h1z h2z h3z
          rw [h1z, h2z, Pi.sub_apply, h3z]
        calc ‖∫ x : G, (φ_bar k x - g_conj x) • ((models i).rep x).adjoint ∂haarProb G‖
            ≤ ∫ x : G, ‖d_fn x‖ ∂haarProb G :=
              norm_integral_le_of_norm_le (hd_mem.integrable one_le_two).norm
                (.of_forall fun x ↦ by
                  rw [norm_smul, (models i).isUnitary.adjoint_eq_inv]
                  have hst : ‖φ_bar k x - g_conj x‖ = ‖d_fn x‖ := by
                    change ‖star (φ_seq k x) - star (g_lp x)‖ = ‖φ_seq k x - g_lp x‖
                    rw [← star_sub, norm_star]
                  rw [hst]
                  exact mul_le_of_le_one_right (norm_nonneg _)
                    ((models i).isUnitary.norm_le_one x⁻¹))
          _ ≤ ‖hd_mem.toLp d_fn‖ := integral_norm_le_norm_toLp_two hd_mem
          _ < ε := by
              rw [hd_lp]
              exact (hφ_norm k).trans (by simpa [pow_succ'] using hk)
      have hcomp_k : ∀ k : ℕ, (models i).fourierOp (φ_bar k) =
          (P i).comp (((models i).fourierOp (φ_bar k)).comp (P i)) := fun k ↦
        (models i).fourierOp_eq_subgroupProjector_comp_of_isBiInvariant K (hφ_bi k).star
      have hlim_rhs : Tendsto (fun k : ℕ ↦
          (P i).comp (((models i).fourierOp (φ_bar k)).comp (P i)))
          atTop (𝓝 ((P i).comp (((models i).fourierOp g_conj).comp (P i)))) :=
        ((continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).tendsto _).comp
          hlim_conj
      exact tendsto_nhds_unique hlim_conj (hlim_rhs.congr fun k ↦ (hcomp_k k).symm)
    have hfour_eq : ∀ i, (models i).fourierOp (g_conj - ⇑g_lp) = 0 := fun i ↦ by
      rw [(models i).fourierOp_sub (hgc_mem.integrable one_le_two)
          ((Lp.memLp g_lp).integrable one_le_two),
        hg_lp_four i]
      let S_inv := ((models i).rep.restrict K.subtype).invariants
      rcases Nat.eq_zero_or_pos (Module.finrank ℂ S_inv) with h0 | hpos
      · have hS0 : S_inv = ⊥ := Submodule.finrank_eq_zero.mp h0
        have hP0 : P i = 0 := by
          refine ContinuousLinearMap.ext fun v ↦ ?_
          have hm : P i v ∈ S_inv := ContRepresentation.subgroupProjector_mem_invariants K
            (models i).rep (models i).continuous_rep v
          rwa [hS0, Submodule.mem_bot] at hm
        rw [hgc_comp i]; dsimp only [B]; rw [hP0]; simp
      · obtain ⟨z, hz⟩ := TauCeti.eq_smul_of_compressed_finrank_le_one (P i)
          (ContRepresentation.subgroupProjector_mem_invariants K _ _)
          (fun v hv ↦ ContRepresentation.subgroupProjector_eq_self_of_mem K _ _ hv)
          (hmult i) (hgc_comp i)
        let bS := stdOrthonormalBasis ℂ S_inv
        let u0 : EuclideanSpace ℂ (Fin (models i).dim) := (bS ⟨0, hpos⟩ : S_inv)
        have hu0_mem : u0 ∈ S_inv := (bS ⟨0, hpos⟩).2
        have hu0_norm : ‖u0‖ = 1 := by
          change ‖((bS ⟨0, hpos⟩ : S_inv) : EuclideanSpace ℂ (Fin (models i).dim))‖ = 1
          rw [Submodule.norm_coe]; exact bS.orthonormal.1 _
        have hPu0 : P i u0 = u0 :=
          ContRepresentation.subgroupProjector_eq_self_of_mem K _ _ hu0_mem
        have hz_pos := (ContinuousLinearMap.isPositive_iff_complex _).mp
          (isPositive_fourierOp_of_isIntegrallyPDGroup hgc_mem hgc_ipd (models i)) u0
        rw [hz, smul_apply, hPu0, inner_smul_left,
          inner_self_eq_norm_sq_to_K, hu0_norm, RCLike.ofReal_one, one_pow, mul_one] at hz_pos
        have hz_nn : 0 ≤ z.re := by
          have h2 := hz_pos.2
          simpa [Complex.conj_re] using h2
        have hz_im : z.im = 0 := by
          have h1 := congrArg Complex.im hz_pos.1
          simp only [Complex.ofReal_im, Complex.conj_im] at h1
          linarith
        have hz_eq : z = (z.re : ℂ) := by
          apply Complex.ext
          · rfl
          · rw [Complex.ofReal_im]; exact hz_im
        have hsq_op := (continuous_and_fourierOp_groupConv_of_memLp_two hgc_mem hgc_mem).2
          (models i)
        rw [hgc_conv, hz] at hsq_op
        have heval := congrArg (fun T : _ →L[ℂ] _ ↦ ⟪u0, T u0⟫_ℂ) hsq_op
        rw [hr_sq i] at heval
        simp only [ContinuousLinearMap.comp_apply, map_smul, smul_apply, hPu0, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hu0_norm, RCLike.ofReal_one, one_pow, mul_one] at heval
        rw [hz_eq] at heval
        have hsq_re : (r i) ^ 2 = (z.re) ^ 2 := by
          have h1 := congrArg Complex.re heval
          simpa [sq] using h1
        have hzr : z.re = r i := (sq_eq_sq₀ hz_nn (hr_nn i)).mp hsq_re.symm
        rw [hz, hz_eq, hzr]; dsimp only [B]; exact sub_self _
    filter_upwards [ae_eq_zero_of_fourierOp_eq_zero h
      ((hgc_mem.sub (Lp.memLp g_lp)).integrable one_le_two) hfour_eq] with x hx
    exact sub_eq_zero.mp hx
  let h_seq : ℕ → G → ℝ := fun k x ↦ ((φ_seq k x).re + (φ_seq k x⁻¹).re) / 2
  have hh_cont : ∀ k : ℕ, Continuous (h_seq k) := fun k ↦
    ((Complex.continuous_re.comp (φ_seq k).continuous).add
      (Complex.continuous_re.comp ((φ_seq k).continuous.comp continuous_inv))).div_const 2
  have hh_bi : ∀ k : ℕ, TauCeti.IsBiInvariant K (h_seq k) := fun k ↦ by
    rw [TauCeti.isBiInvariant_iff]
    intro x k₁ k₂
    dsimp only [h_seq]
    rw [(hφ_bi k).apply x k₁ k₂, (hφ_bi k).comp_inv.apply x k₁ k₂]
  have hh_sym : ∀ (k : ℕ) (x : G), h_seq k x⁻¹ = h_seq k x := fun k x ↦ by
    dsimp only [h_seq]; rw [inv_inv, add_comm]
  have hφ_inv_re : ∀ (k : ℕ) (x : G), (φ_seq k x⁻¹).re = (φ_seq k x).re := fun k x ↦ by
    classical
    have hconv_eq : TauCeti.convInvolution (φ_seq k) = φ_seq k := by
      refine h.eq_of_fourierOp_eq_continuousMap fun i ↦ ?_
      rw [(models i).fourierOp_convInvolution, fourierOp_fourierSynthesis h (S_seq k) B i]
      by_cases hi : i ∈ S_seq k
      · simp [hi, hB_sa i]
      · simp [hi]
    have hx := congrArg (fun F : C(G, ℂ) ↦ (F x).re) hconv_eq
    simpa [TauCeti.convInvolution_apply] using hx
  have hh_eq_re : ∀ (k : ℕ) (x : G), h_seq k x = (φ_seq k x).re := fun k x ↦ by
    dsimp only [h_seq]; rw [hφ_inv_re k x]; ring
  have hae_cauchy : ∀ᵐ x : G ∂haarProb G, CauchySeq (fun k : ℕ ↦ h_seq k x) := by
    have hd_l1 : ∀ k : ℕ,
        ∫ x : G, |h_seq (k + 1) x - h_seq k x| ∂haarProb G ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
      have hφ_diff : ‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq (k + 1)) -
          ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k)‖ ≤ (1 / 2 : ℝ) ^ k := by
        calc ‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq (k + 1)) -
              ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k)‖
            = ‖(ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq (k + 1)) - g_lp) -
                (ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k) - g_lp)‖ := by congr 1; abel
          _ ≤ ‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq (k + 1)) - g_lp‖ +
                ‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k) - g_lp‖ := norm_sub_le _ _
          _ ≤ (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 1) :=
              add_le_add (hφ_norm (k + 1)).le (hφ_norm k).le
          _ ≤ (1 / 2 : ℝ) ^ k := by
              have hp : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
              rw [pow_add, pow_add]; norm_num; linarith
      let δC : C(G, ℂ) := φ_seq (k + 1) - φ_seq k
      have hδ_l1 : ∫ x : G, ‖δC x‖ ∂haarProb G ≤ (1 / 2 : ℝ) ^ k := by
        have hδ_mem : MemLp δC 2 (haarProb G) := memLp_two_continuousMap δC
        have hd_lp : hδ_mem.toLp δC = ContinuousMap.toLp 2 (haarProb G) ℂ δC := by
          apply Lp.ext
          exact hδ_mem.coeFn_toLp.trans
            (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) δC).symm
        refine (integral_norm_le_norm_toLp_two hδ_mem).trans ?_
        rw [hd_lp, map_sub]; exact hφ_diff
      have hpt : ∀ x : G, |h_seq (k + 1) x - h_seq k x| ≤ (‖δC x‖ + ‖δC x⁻¹‖) / 2 := fun x ↦ by
        dsimp only [h_seq, δC, ContinuousMap.sub_apply]
        have h1 : |(φ_seq (k + 1) x - φ_seq k x).re| ≤ ‖φ_seq (k + 1) x - φ_seq k x‖ :=
          Complex.abs_re_le_norm _
        have h2 : |(φ_seq (k + 1) x⁻¹ - φ_seq k x⁻¹).re| ≤ ‖φ_seq (k + 1) x⁻¹ - φ_seq k x⁻¹‖ :=
          Complex.abs_re_le_norm _
        have heq : (φ_seq (k + 1) x).re + (φ_seq (k + 1) x⁻¹).re -
            ((φ_seq k x).re + (φ_seq k x⁻¹).re) =
            (φ_seq (k + 1) x - φ_seq k x).re + (φ_seq (k + 1) x⁻¹ - φ_seq k x⁻¹).re := by
          simp [Complex.sub_re]; ring
        calc |((φ_seq (k + 1) x).re + (φ_seq (k + 1) x⁻¹).re) / 2 -
              ((φ_seq k x).re + (φ_seq k x⁻¹).re) / 2|
            = |((φ_seq (k + 1) x - φ_seq k x).re +
                (φ_seq (k + 1) x⁻¹ - φ_seq k x⁻¹).re)| / 2 := by
              rw [← sub_div, heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (|(φ_seq (k + 1) x - φ_seq k x).re| +
                |(φ_seq (k + 1) x⁻¹ - φ_seq k x⁻¹).re|) / 2 :=
              div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
          _ ≤ (‖φ_seq (k + 1) x - φ_seq k x‖ + ‖φ_seq (k + 1) x⁻¹ - φ_seq k x⁻¹‖) / 2 :=
              div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)
      have hint_lhs : Integrable (fun x : G ↦ |h_seq (k + 1) x - h_seq k x|) (haarProb G) :=
        (((hh_cont (k + 1)).sub (hh_cont k)).abs).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_inv : Integrable (fun x : G ↦ ‖δC x⁻¹‖) (haarProb G) :=
        ((δC.continuous.comp continuous_inv).norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_rhs : Integrable (fun x : G ↦ (‖δC x‖ + ‖δC x⁻¹‖) / 2) (haarProb G) :=
        ((integrable_continuousMap G δC).norm.add hint_inv).div_const 2
      calc ∫ x : G, |h_seq (k + 1) x - h_seq k x| ∂haarProb G
          ≤ ∫ x : G, (‖δC x‖ + ‖δC x⁻¹‖) / 2 ∂haarProb G :=
            integral_mono hint_lhs hint_rhs hpt
        _ = ∫ x : G, ‖δC x‖ ∂haarProb G := by
            simp only [div_eq_mul_inv, integral_mul_const]
            rw [integral_add (integrable_continuousMap G δC).norm hint_inv,
              integral_inv_eq_self (fun x : G ↦ ‖δC x‖) (haarProb G)]
            ring
        _ ≤ (1 / 2 : ℝ) ^ k := hδ_l1
    let e_fn : ℕ → G → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal |h_seq (k + 1) x - h_seq k x|
    have he_meas : ∀ k : ℕ, Measurable (e_fn k) := fun k ↦
      ENNReal.measurable_ofReal.comp (((hh_cont (k + 1)).sub (hh_cont k)).abs.measurable)
    have htsum_lt : (∫⁻ x : G, ∑' k : ℕ, e_fn k x ∂haarProb G) < ⊤ := by
      rw [lintegral_tsum fun k ↦ (he_meas k).aemeasurable]
      have hle_geom : ∀ k : ℕ, (∫⁻ x : G, e_fn k x ∂haarProb G) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
        have hint : Integrable (fun x : G ↦ |h_seq (k + 1) x - h_seq k x|) (haarProb G) :=
          (((hh_cont (k + 1)).sub (hh_cont k)).abs).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hd_l1 k)
      refine lt_of_le_of_lt (tsum_le_tsum hle_geom) ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (by positivity) (by norm_num))]
      exact ENNReal.ofReal_lt_top
    have hae_fin := ae_lt_top (Measurable.tsum he_meas) htsum_lt.ne
    filter_upwards [hae_fin] with x hx
    refine cauchySeq_of_summable_dist ?_
    have hsum_enn : Summable fun k : ℕ ↦ (e_fn k x).toReal :=
      ENNReal.summable_toReal hx.ne
    refine hsum_enn.congr fun k ↦ ?_
    dsimp only [e_fn]
    rw [ENNReal.toReal_ofReal (abs_nonneg _), Real.dist_eq, abs_sub_comm]
  let C_set : Set G := {x : G | CauchySeq (fun k : ℕ ↦ h_seq k x)}
  have hC_meas : MeasurableSet C_set := by
    have heq : C_set = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ i : {n : ℕ // N ≤ n}, ⋂ j : {n : ℕ // N ≤ n},
        {x : G | |h_seq i.1 x - h_seq j.1 x| ≤ ((m : ℝ) + 1)⁻¹} := by
      ext x
      simp only [C_set, mem_ofPred_eq, Metric.cauchySeq_iff, Real.dist_eq,
        mem_iInter, mem_iUnion, Subtype.forall]
      constructor
      · intro hc m
        obtain ⟨N, hN⟩ := hc (((m : ℝ) + 1)⁻¹) (by positivity)
        exact ⟨N, fun i hi j hj ↦ (hN i hi j hj).le⟩
      · intro hall ε hε
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
        obtain ⟨N, hN⟩ := hall m
        refine ⟨N, fun i hi j hj ↦ (hN i hi j hj).trans_lt ?_⟩
        rw [inv_lt_comm₀ (by positivity) hε]
        linarith [show 1 / ε = ε⁻¹ from one_div ε]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        (isClosed_le (((hh_cont i.1).sub (hh_cont j.1)).abs) continuous_const).measurableSet
  have hC_bi : ∀ (x : G) (k₁ k₂ : K), (k₁ : G) * x * (k₂ : G) ∈ C_set ↔ x ∈ C_set := by
    intro x k₁ k₂
    simp only [C_set, mem_ofPred_eq]
    have hfn : (fun k : ℕ ↦ h_seq k ((k₁ : G) * x * (k₂ : G))) = fun k : ℕ ↦ h_seq k x :=
      funext fun k ↦ (hh_bi k).apply x k₁ k₂
    rw [hfn]
  have hC_sym : ∀ x : G, x⁻¹ ∈ C_set ↔ x ∈ C_set := fun x ↦ by
    simp only [C_set, mem_ofPred_eq]
    have hfn : (fun k : ℕ ↦ h_seq k x⁻¹) = fun k : ℕ ↦ h_seq k x :=
      funext fun k ↦ hh_sym k x
    rw [hfn]
  let g_trunc : ℕ → G → ℝ := fun k x ↦ C_set.indicator (h_seq k) x
  let g : G → ℝ := fun x ↦ limUnder atTop (fun k : ℕ ↦ g_trunc k x)
  have hg_tendsto : ∀ x : G, Tendsto (fun k : ℕ ↦ g_trunc k x) atTop (𝓝 (g x)) := fun x ↦ by
    by_cases hx : x ∈ C_set
    · have hfn : (fun k : ℕ ↦ g_trunc k x) = fun k : ℕ ↦ h_seq k x :=
        funext fun k ↦ Set.indicator_of_mem hx _
      dsimp only [g]; rw [hfn]
      exact hx.tendsto_limUnder
    · have hfn : (fun k : ℕ ↦ g_trunc k x) = fun _ : ℕ ↦ (0 : ℝ) :=
        funext fun k ↦ Set.indicator_of_notMem hx _
      dsimp only [g]; rw [hfn, (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq]
      exact tendsto_const_nhds
  have hg_meas : Measurable g :=
    measurable_of_tendsto_metrizable
      (fun k ↦ (hh_cont k).measurable.indicator hC_meas)
      (tendsto_pi_nhds.mpr hg_tendsto)
  have hg_bi : TauCeti.IsBiInvariant K g := by
    rw [TauCeti.isBiInvariant_iff]
    intro x k₁ k₂
    have hfn : (fun k : ℕ ↦ g_trunc k ((k₁ : G) * x * (k₂ : G))) =
        fun k : ℕ ↦ g_trunc k x := funext fun k ↦ by
      dsimp only [g_trunc]
      by_cases hx : x ∈ C_set
      · rw [Set.indicator_of_mem ((hC_bi x k₁ k₂).mpr hx),
          Set.indicator_of_mem hx, (hh_bi k).apply x k₁ k₂]
      · rw [Set.indicator_of_notMem (mt (hC_bi x k₁ k₂).mp hx), Set.indicator_of_notMem hx]
    dsimp only [g]; rw [hfn]
  have hg_sym : ∀ x : G, g x⁻¹ = g x := fun x ↦ by
    have hfn : (fun k : ℕ ↦ g_trunc k x⁻¹) = fun k : ℕ ↦ g_trunc k x := funext fun k ↦ by
      dsimp only [g_trunc]
      by_cases hx : x ∈ C_set
      · rw [Set.indicator_of_mem ((hC_sym x).mpr hx), Set.indicator_of_mem hx, hh_sym k x]
      · rw [Set.indicator_of_notMem (mt (hC_sym x).mp hx), Set.indicator_of_notMem hx]
    dsimp only [g]; rw [hfn]
  have hg_ae_lp : (fun x : G ↦ (g x : ℂ)) =ᵐ[haarProb G] g_lp := by
    have hg_im0 : ∀ᵐ x : G ∂haarProb G, (g_lp x).im = 0 := by
      filter_upwards [hg_lp_real_ae] with x hx
      have hi := congrArg Complex.im hx
      rw [RCLike.star_def, Complex.conj_im] at hi
      linarith
    have hfatou : (∫⁻ x : G, ‖(g x : ℂ) - g_lp x‖ₑ ^ (2 : ℝ) ∂haarProb G) = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      have hae_lim : ∀ᵐ x : G ∂haarProb G,
          ‖(g x : ℂ) - g_lp x‖ₑ ^ (2 : ℝ) ≤
            liminf (fun k : ℕ ↦ ‖φ_seq k x - g_lp x‖ₑ ^ (2 : ℝ)) atTop := by
        filter_upwards [hae_cauchy, hg_im0] with x hx_c hx_im
        have ht_re : Tendsto (fun k : ℕ ↦ (φ_seq k x).re) atTop (𝓝 (g x)) := by
          have ht := hg_tendsto x
          have hfn : (fun k : ℕ ↦ g_trunc k x) = fun k : ℕ ↦ (φ_seq k x).re :=
            funext fun k ↦ by
              dsimp only [g_trunc]
              rw [Set.indicator_of_mem hx_c, hh_eq_re]
          rwa [hfn] at ht
        have hle_k : ∀ k : ℕ,
            ENNReal.ofReal |(φ_seq k x).re - (g_lp x).re| ^ (2 : ℝ) ≤
              ‖φ_seq k x - g_lp x‖ₑ ^ (2 : ℝ) := fun k ↦ by
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (φ_seq k x - g_lp x))
        have ht_enorm : Tendsto
            (fun k : ℕ ↦ ENNReal.ofReal |(φ_seq k x).re - (g_lp x).re| ^ (2 : ℝ))
            atTop (𝓝 (‖(g x : ℂ) - g_lp x‖ₑ ^ (2 : ℝ))) := by
          have hnorm_gx : ‖(g x : ℂ) - g_lp x‖ₑ = ENNReal.ofReal |g x - (g_lp x).re| := by
            have hgx : (g x : ℂ) - g_lp x = ((g x - (g_lp x).re : ℝ) : ℂ) := by
              apply Complex.ext <;> simp [hx_im]
            rw [hgx, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
          rw [hnorm_gx]
          exact (ENNReal.continuous_rpow_const.tendsto _).comp
            (ENNReal.continuous_ofReal.tendsto _ |>.comp ((ht_re.sub_const _).abs))
        rw [← ht_enorm.liminf_eq]
        exact liminf_le_liminf (.of_forall hle_k)
      have hmeas_k : ∀ k : ℕ,
          AEMeasurable (fun x : G ↦ ‖φ_seq k x - g_lp x‖ₑ ^ (2 : ℝ)) (haarProb G) := fun k ↦
        (((φ_seq k).continuous.aestronglyMeasurable.sub
          (Lp.aestronglyMeasurable g_lp)).eNorm.pow_const (2 : ℝ))
      calc ∫⁻ x : G, ‖(g x : ℂ) - g_lp x‖ₑ ^ (2 : ℝ) ∂haarProb G
          ≤ ∫⁻ x : G, liminf (fun k : ℕ ↦ ‖φ_seq k x - g_lp x‖ₑ ^ (2 : ℝ)) atTop ∂haarProb G :=
            lintegral_mono_ae hae_lim
        _ ≤ liminf (fun k : ℕ ↦ ∫⁻ x : G, ‖φ_seq k x - g_lp x‖ₑ ^ (2 : ℝ) ∂haarProb G) atTop :=
            lintegral_liminf_le' hmeas_k
        _ = 0 := by
            have hlim0 : Tendsto
                (fun k : ℕ ↦ ∫⁻ x : G, ‖φ_seq k x - g_lp x‖ₑ ^ (2 : ℝ) ∂haarProb G)
                atTop (𝓝 0) := by
              have heq_k : ∀ k : ℕ,
                  (∫⁻ x : G, ‖φ_seq k x - g_lp x‖ₑ ^ (2 : ℝ) ∂haarProb G) =
                    ENNReal.ofReal
                      (‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k) - g_lp‖ ^ 2) := fun k ↦ by
                let u_k := ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k) - g_lp
                have hae_sub : (fun x : G ↦ φ_seq k x - g_lp x) =ᵐ[haarProb G] u_k := by
                  filter_upwards [Lp.coeFn_sub
                      (ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k)) g_lp,
                    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) (φ_seq k)]
                    with x h1x h2x
                  rw [h1x, Pi.sub_apply, h2x]
                have hae_norm :
                    (fun x : G ↦ ‖φ_seq k x - g_lp x‖ₑ ^ (2 : ℝ)) =ᵐ[haarProb G]
                      fun x : G ↦ ‖u_k x‖ₑ ^ (2 : ℝ) :=
                  hae_sub.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
                have hl := Lp.norm_def u_k
                have heLp := eLpNorm_eq_lintegral_rpow_eNorm_toReal
                  (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
                  (Lp.aestronglyMeasurable u_k)
                simp only [ENNReal.toReal_ofNat, one_div] at heLp
                rw [lintegral_congr_ae hae_norm, ENNReal.ofReal_pow (norm_nonneg u_k), hl,
                  ENNReal.ofReal_toReal (Lp.memLp u_k).ne, heLp,
                  ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
                  inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
              simp_rw [heq_k]
              have hgeom : Tendsto
                  (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) atTop (𝓝 0) := by
                have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
                  simpa using
                    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
                      (by positivity) (by norm_num)).const_mul (1 / 2 : ℝ)
                simpa [pow_succ'] using h1.pow 2
              have hnorm_sq0 : Tendsto
                  (fun k : ℕ ↦ ‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ_seq k) - g_lp‖ ^ 2)
                  atTop (𝓝 0) :=
                tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
                  (fun _ ↦ sq_nonneg _)
                  fun k ↦ pow_le_pow_left₀ (norm_nonneg _) (hφ_norm k).le 2
              simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hnorm_sq0
            exact hlim0.liminf_eq
    have hae0 := (lintegral_eq_zero_iff'
      ((((Complex.continuous_ofReal.measurable.comp hg_meas).aestronglyMeasurable).sub
        (Lp.aestronglyMeasurable g_lp)).eNorm.pow_const (2 : ℝ))).mp hfatou
    filter_upwards [hae0] with x hx
    have he0 : ‖(g x : ℂ) - g_lp x‖ₑ = 0 := by
      by_contra hne
      have hpos : 0 < ‖(g x : ℂ) - g_lp x‖ₑ := pos_iff_ne_zero.mpr hne
      exact (ENNReal.rpow_pos hpos eNorm_ne_top).ne' hx
    exact sub_eq_zero.mp (eNorm_eq_zero.mp he0)
  have hg_mem_c : MemLp (fun x : G ↦ (g x : ℂ)) 2 (haarProb G) :=
    MemLp.ae_eq hg_ae_lp.symm (Lp.memLp g_lp)
  have hg_mem : MemLp g 2 (haarProb G) :=
    hg_mem_c.congr_norm hg_meas.aestronglyMeasurable
      (.of_forall fun x ↦ Complex.norm_real (g x))
  have hg_ipd : IsIntegrallyPDGroup (haarProb G) (fun x ↦ (g x : ℂ)) := by
    rw [isIntegrallyPDGroup_iff]
    intro ψ
    have heq_int : (∫ y, ∫ x, star (ψ y) * ψ x * (g (y⁻¹ * x) : ℂ) ∂haarProb G ∂haarProb G) =
        ∫ y, ∫ x, star (ψ y) * ψ x * g_lp (y⁻¹ * x) ∂haarProb G ∂haarProb G := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      refine integral_congr_ae ?_
      filter_upwards [(measurePreserving_mul_left (haarProb G) y⁻¹).quasiMeasurePreserving.ae
        hg_ae_lp] with x hx
      change (g (y⁻¹ * x) : ℂ) = g_lp (y⁻¹ * x) at hx
      rw [hx]
    rw [heq_int]
    exact (isIntegrallyPDGroup_iff _).mp hg_lp_ipd ψ
  refine ⟨g, hg_bi, hg_meas, hg_sym, ?_, hg_mem, hg_ipd, fun x ↦ ?_⟩
  · intro mQ hB
    let _ : MeasurableSpace (G ⧸ K) := mQ
    have _ : BorelSpace (G ⧸ K) := hB
    let Ψ_seq : ℕ → (G ⧸ K) → (G ⧸ K) → ℝ := fun k ↦
      kernelOfBiInvariant K (h_seq k) (hh_bi k)
    have hΨ_meas : ∀ k : ℕ, Measurable (Function.uncurry (Ψ_seq k)) := fun k ↦ by
      have hfn_k : Function.uncurry (Ψ_seq k) =
          fun pq : (G ⧸ K) × (G ⧸ K) ↦ ∑ i ∈ S_seq k,
            (Function.uncurry (kernelOfBiInvariant K (bochnerTerm (models i) (B i))
              (isBiInvariant_bochnerTerm K (models i) (hB_bi i))) pq).re := by
        ext ⟨p, q⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
        dsimp only [Function.uncurry_apply_pair, Ψ_seq]
        rw [kernelOfBiInvariant_mk, hh_eq_re, fourierSynthesis_apply,
          ← Complex.reCLM_apply, _root_.map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.reCLM_apply, kernelOfBiInvariant_mk, bochnerTerm_apply]
      rw [hfn_k]
      exact measurable_finsetSum_prod (S_seq k) fun i _ ↦
        Complex.continuous_re.measurable.comp
          (measurable_uncurry_kernelOfBiInvariant_bochnerTerm K (models i) (hB_bi i))
    let C_ker : Set ((G ⧸ K) × (G ⧸ K)) :=
      {pq | CauchySeq (fun k : ℕ ↦ Ψ_seq k pq.1 pq.2)}
    have hCker_meas : MeasurableSet C_ker := by
      have heq : C_ker = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ i : {n : ℕ // N ≤ n}, ⋂ j : {n : ℕ // N ≤ n},
          {pq : (G ⧸ K) × (G ⧸ K) |
            |Function.uncurry (Ψ_seq i.1) pq - Function.uncurry (Ψ_seq j.1) pq| ≤
              ((m : ℝ) + 1)⁻¹} := by
        ext pq
        simp only [C_ker, mem_ofPred_eq, Metric.cauchySeq_iff, Real.dist_eq,
          mem_iInter, mem_iUnion, Subtype.forall]
        constructor
        · intro hc m
          obtain ⟨N, hN⟩ := hc (((m : ℝ) + 1)⁻¹) (by positivity)
          exact ⟨N, fun i hi j hj ↦ (hN i hi j hj).le⟩
        · intro hall ε hε
          obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
          obtain ⟨N, hN⟩ := hall m
          refine ⟨N, fun i hi j hj ↦ (hN i hi j hj).trans_lt ?_⟩
          rw [inv_lt_comm₀ (by positivity) hε]
          linarith [show 1 / ε = ε⁻¹ from one_div ε]
      rw [heq]
      exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
        MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          measurableSet_le
            (continuous_abs.measurable.comp ((hΨ_meas i.1).sub (hΨ_meas j.1)))
            measurable_const
    have hker_lim : Tendsto
        (fun (k : ℕ) (pq : (G ⧸ K) × (G ⧸ K)) ↦
          C_ker.indicator (Function.uncurry (Ψ_seq k)) pq)
        atTop (𝓝 (Function.uncurry (kernelOfBiInvariant K g hg_bi))) := by
      rw [tendsto_pi_nhds]
      rintro ⟨p, q⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      dsimp only [Function.uncurry_apply_pair]
      rw [kernelOfBiInvariant_mk]
      have hiff : (QuotientGroup.mk x, QuotientGroup.mk y) ∈ C_ker ↔ x⁻¹ * y ∈ C_set := by
        simp only [C_ker, C_set, mem_ofPred_eq, Ψ_seq, kernelOfBiInvariant_mk]
      have hfn : (fun k : ℕ ↦
            C_ker.indicator (Function.uncurry (Ψ_seq k))
              (QuotientGroup.mk x, QuotientGroup.mk y)) =
          fun k : ℕ ↦ g_trunc k (x⁻¹ * y) := funext fun k ↦ by
        dsimp only [g_trunc]
        by_cases hm : x⁻¹ * y ∈ C_set
        · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]
          dsimp only [Function.uncurry_apply_pair, Ψ_seq]
          rw [kernelOfBiInvariant_mk]
        · rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm]
      rw [hfn]
      exact hg_tendsto (x⁻¹ * y)
    exact measurable_of_tendsto_metrizable
      (fun k ↦ (hΨ_meas k).indicator hCker_meas) hker_lim
  have hc_eq : groupConv (haarProb G) (fun z ↦ (g z : ℂ)) (fun z ↦ (g z : ℂ)) x = (f x : ℂ) :=
    (groupConv_congr_ae hg_ae_lp hg_ae_lp x).trans (hg_lp_conv x)
  have hint_r : Integrable (fun y : G ↦ g y * g (y⁻¹ * x)) (haarProb G) :=
    (Complex.reCLM.integrable_comp
      (integrable_mul_inv_mul_of_memLp_two hg_mem_c hg_mem_c x)).congr
      (.of_forall fun y ↦ by dsimp only [Function.comp_apply, Complex.reCLM_apply]; norm_cast)
  have hc_re := Complex.ofRealCLM.integral_comp_comm hint_r
  have hreal_conv : ((groupConvReal (haarProb G) g g x : ℝ) : ℂ) =
      groupConv (haarProb G) (fun z ↦ (g z : ℂ)) (fun z ↦ (g z : ℂ)) x := by
    simpa [groupConvReal_apply, groupConv_apply, Function.comp_def] using hc_re.symm
  exact Complex.ofReal_injective (hc_eq.symm.trans hreal_conv.symm)

/-- **Theorem 21, complex-valued literal interface (`exists_L2_biInvariant_conv_root_complex`,
`main.tex:770-772`)**: complex-valued restatement producing `g : G → ℂ` in `L²(G)`. -/
theorem exists_L2_biInvariant_conv_root_complex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (K : Subgroup G) [CompactSpace K] (hgelf : IsGelfandPair (haarProb G) K)
    {f : G → ℝ} (hf : f ∈ P_GK G K) :
    ∃ g : G → ℂ,
      TauCeti.IsBiInvariant K g ∧
      MemLp g 2 (haarProb G) ∧
      IsIntegrallyPDGroup (haarProb G) g ∧
      ∀ x : G, (f x : ℂ) = groupConv (haarProb G) g g x := by
  obtain ⟨g₀, hg_bi, _, _, _, hg_l2, hg_ipd, hg_conv⟩ :=
    exists_L2_biInvariant_conv_root K hgelf hf
  let g : G → ℂ := fun x ↦ (g₀ x : ℂ)
  have hg_mem : MemLp g 2 (haarProb G) := memLp_ofReal_two hg_l2
  have hg_bi_c : TauCeti.IsBiInvariant K g := by
    rw [TauCeti.isBiInvariant_iff]
    exact fun x k₁ k₂ ↦ congrArg Complex.ofReal (hg_bi.apply x k₁ k₂)
  refine ⟨g, hg_bi_c, hg_mem, hg_ipd, fun x ↦ ?_⟩
  rw [hg_conv x, groupConvReal_apply, groupConv_apply]
  have hint_r : Integrable (fun y : G ↦ g₀ y * g₀ (y⁻¹ * x)) (haarProb G) :=
    (Complex.reCLM.integrable_comp
      (integrable_mul_inv_mul_of_memLp_two hg_mem hg_mem x)).congr
      (.of_forall fun y ↦ by dsimp only [Function.comp_apply, Complex.reCLM_apply, g]; norm_cast)
  simpa [g, Function.comp_def] using (Complex.ofRealCLM.integral_comp_comm hint_r).symm

end RepairedTheorem21

end Papers.arxiv_2511_13908
