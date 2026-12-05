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

public import Papers.arxiv_2511_13908.ConvolutionRoots
public import Papers.arxiv_2511_13908.ConvolutionRootCounterexamples

/-!
# Homogeneous and Spherical Convolution Square Roots (Corollary 22, `Errata #6`, and Theorem 20)

This module formalizes **Corollary 22** (`main.tex:780-782`), its counterexamples (`Errata #6`),
and **Theorem 20** (Ziegel's spherical convolution-root theorem, `main.tex:732-733`):

* `not_exists_GInvariant_conv_root_without_GInvariance` (`Errata #6a`): on
  `(Multiplicative (AddCircle 1), ⊥)`, a continuous positive definite kernel `Φ` that is not
  `G`-invariant need not admit any `G`-invariant convolution root `Ψ`.
* `not_exists_isPDKernel_L2_GInvariant_conv_root` (`Errata #6b`): even for `Φ ∈ PG_quot G K`,
  pointwise `IsPDKernel` regularity of `Ψ ∈ L²` fails in general.
* `exists_L2_GInvariant_kernel_conv_root` (**Corollary 22, sharp `L²` integrally-PD form**,
  `main.tex:780-782`): every `Φ ∈ PG_quot G K` on a compact Gelfand pair `(G, K)` admits a
  symmetric, `G`-invariant, Borel-measurable, integrally positive definite kernel
  `Ψ ∈ L²((G ⧸ K) × (G ⧸ K))` satisfying `Φ = kernelConv Ψ Ψ` everywhere.
* `ziegel_sphere_conv_root` (**Theorem 20, Ziegel's Theorem 3.2**, `main.tex:732-733`): every
  continuous isotropic positive definite real kernel `Φ : 𝕊^d × 𝕊^d → ℝ` (`d ≥ 0`) admits a
  symmetric isotropic integrally positive definite spherical convolution root
  `Ψ ∈ L²(𝕊^d × 𝕊^d, σ ⊗ σ)` satisfying `Φ = sphereConv Ψ Ψ` everywhere on `𝕊^d × 𝕊^d`.
-/

public section

noncomputable section

open AddCircle Filter InnerProductSpace Matrix.SpecialOrthogonalGroup
open MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2511_13908

/-! ### 1. Corollary 22 and `Errata #6` (`main.tex:780-782`) -/

section Corollary22AndErrata6

local instance instFactZeroLtOneCor22 : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Canonical Borel measurable space on `Multiplicative (AddCircle 1) ⧸ ⊥`. -/
local instance instMeasurableSpaceQuotBotCircle :
    MeasurableSpace (Multiplicative (AddCircle (1 : ℝ)) ⧸
      (⊥ : Subgroup (Multiplicative (AddCircle (1 : ℝ))))) :=
  borel _

/-- `BorelSpace` instance on `Multiplicative (AddCircle 1) ⧸ ⊥`. -/
local instance instBorelSpaceQuotBotCircle :
    BorelSpace (Multiplicative (AddCircle (1 : ℝ)) ⧸
      (⊥ : Subgroup (Multiplicative (AddCircle (1 : ℝ))))) := ⟨rfl⟩

private def quotBotToCircle :
    (Multiplicative (AddCircle (1 : ℝ)) ⧸
      (⊥ : Subgroup (Multiplicative (AddCircle (1 : ℝ))))) →
      Multiplicative (AddCircle (1 : ℝ)) :=
  Quotient.lift id fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ (⊥ : Subgroup (Multiplicative (AddCircle (1 : ℝ)))) :=
      QuotientGroup.leftRel_apply.mp hab
    rw [Subgroup.mem_bot, inv_mul_eq_one] at hmem
    exact hmem

private lemma continuous_quotBotToCircle : Continuous quotBotToCircle :=
  Continuous.quotient_lift continuous_id _

private lemma quotBotToCircle_mk (x : Multiplicative (AddCircle (1 : ℝ))) :
    quotBotToCircle (QuotientGroup.mk x) = x := rfl

/-- **Counterexample to Corollary 22 without `IsGInvariantKernel Φ` (`Errata #6a`,
`main.tex:780-782`)**: on the compact Gelfand pair `(Multiplicative (AddCircle 1), ⊥)`, there
exists a continuous positive definite real kernel `Φ` on `G ⧸ ⊥` that admits **no** `G`-invariant
convolution root `Ψ` with `Φ = kernelConv Ψ Ψ` (not even without `L²` or PD assumptions on `Ψ`). -/
theorem not_exists_GInvariant_conv_root_without_GInvariance :
    let G := Multiplicative (AddCircle (1 : ℝ))
    let K : Subgroup G := ⊥
    IsGelfandPair (haarProb G) K ∧
      ∃ Φ : (G ⧸ K) → (G ⧸ K) → ℝ,
        Continuous (Function.uncurry Φ) ∧
        IsPDKernel (fun p q ↦ (Φ p q : ℂ)) ∧
        ¬ ∃ Ψ : (G ⧸ K) → (G ⧸ K) → ℝ,
          IsGInvariantKernel K Ψ ∧
          Φ = kernelConv (haarProb G) K Ψ Ψ := by
  intro G K
  have hgelf : TauCeti.IsCompactGelfandPair G K :=
    isCompactGelfandPair_of_mul_comm K mul_comm
  let α : (G ⧸ K) → ℝ := fun p ↦ (fourier 1 (Multiplicative.toAdd (quotBotToCircle p))).re
  have hα_cont : Continuous α :=
    Complex.continuous_re.comp ((fourier 1).continuous.comp continuous_quotBotToCircle)
  let Φ : (G ⧸ K) → (G ⧸ K) → ℝ := fun p q ↦ α p * α q
  refine ⟨(isGelfandPair_haarProb_iff_isCompactGelfandPair K).mpr hgelf, Φ,
    (hα_cont.comp continuous_fst).mul (hα_cont.comp continuous_snd), ?_, ?_⟩
  · rw [isPDKernel_iff]
    intro n p a
    have hfact : (∑ i : Fin n, ∑ j : Fin n, (Φ (p i) (p j) : ℂ) * a i * star (a j)) =
        (∑ i : Fin n, (α (p i) : ℂ) * a i) *
          star (∑ j : Fin n, (α (p j) : ℂ) * a j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Φ]
      push_cast; simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]; ring
    rw [hfact, Complex.star_def, Complex.mul_conj]
    exact RCLike.ofReal_nonneg.mpr (Complex.normSq_nonneg _)
  · rintro ⟨Ψ, hΨ_inv, hΦ_eq⟩
    have hconv_inv : IsGInvariantKernel K (kernelConv (haarProb G) K Ψ Ψ) :=
      G_invconv (haarProb G) K hΨ_inv hΨ_inv
    rw [← hΦ_eq] at hconv_inv
    let g_q : G := Multiplicative.ofAdd ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
    have hshift := (isGInvariantKernel_iff.mp hconv_inv) g_q
      (QuotientGroup.mk 1) (QuotientGroup.mk 1)
    have hsmul : g_q • (QuotientGroup.mk 1 : G ⧸ K) = QuotientGroup.mk g_q := by
      change QuotientGroup.mk (g_q * 1) = QuotientGroup.mk g_q; rw [mul_one]
    rw [hsmul] at hshift
    have hΦ1 : Φ (QuotientGroup.mk 1) (QuotientGroup.mk 1) = 1 := by
      dsimp only [Φ, α]
      rw [quotBotToCircle_mk, toAdd_one]
      change (fourier 1 ((0 : ℝ) : AddCircle (1 : ℝ))).re *
        (fourier 1 ((0 : ℝ) : AddCircle (1 : ℝ))).re = 1
      rw [fourier_coe_apply]
      simp
    have hΦq : Φ (QuotientGroup.mk g_q) (QuotientGroup.mk g_q) = 0 := by
      dsimp only [Φ, α, g_q]
      rw [quotBotToCircle_mk, toAdd_ofAdd, fourier_coe_apply]
      have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * (1 : ℤ) * (1 / 4 : ℝ) / (1 : ℝ)) =
          Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Real.cos_pi_div_two]
    linarith

/-- **Counterexample to Pointwise-`IsPDKernel` `L²` Root in Corollary 22 (`Errata #6b`,
`main.tex:780-782`)**: even when `Φ ∈ PG_quot G K`, on `(Multiplicative (AddCircle 1), ⊥)` there
exists `Φ ∈ PG_quot G ⊥` admitting **no** `G`-invariant pointwise-PD (`IsPDKernel`) kernel `Ψ` in
`L²((G ⧸ ⊥) × (G ⧸ ⊥))` with `Φ = kernelConv Ψ Ψ`. -/
theorem not_exists_isPDKernel_L2_GInvariant_conv_root :
    let G := Multiplicative (AddCircle (1 : ℝ))
    let K : Subgroup G := ⊥
    IsGInvariantKernel K
        (correspondence_real K ⟨harmonicCirclePD, harmonicCirclePD_mem_P_GK⟩).1 ∧
      (correspondence_real K ⟨harmonicCirclePD, harmonicCirclePD_mem_P_GK⟩).1 ∈ PG_quot G K ∧
      ¬ ∃ Ψ : (G ⧸ K) → (G ⧸ K) → ℝ,
        IsGInvariantKernel K Ψ ∧
        IsPDKernel (fun p q ↦ (Ψ p q : ℂ)) ∧
        MemLp (Function.uncurry Ψ) 2
          ((quotMeasure (haarProb G) K).prod (quotMeasure (haarProb G) K)) ∧
        (correspondence_real K ⟨harmonicCirclePD, harmonicCirclePD_mem_P_GK⟩).1 =
          kernelConv (haarProb G) K Ψ Ψ := by
  intro G K
  let Φ_sub := correspondence_real K ⟨harmonicCirclePD, harmonicCirclePD_mem_P_GK⟩
  refine ⟨(mem_PG_quot_iff.mp Φ_sub.2).2.2, Φ_sub.2, ?_⟩
  rintro ⟨Ψ, hΨ_inv, hΨ_pd, hΨ_l2, hΨ_conv⟩
  apply not_exists_isPositiveType_L2_conv_root.2.2.2
  let g : G → ℝ := biInvariantOfKernel K Ψ
  have hg_pd : IsRealPositiveDefinite g := by
    rw [isRealPositiveDefinite_iff]
    have hinvℂ : IsGInvariantKernel K (fun p q : G ⧸ K ↦ (Ψ p q : ℂ)) :=
      isGInvariantKernel_iff.mpr fun x p q ↦
        congrArg Complex.ofReal ((isGInvariantKernel_iff.mp hΨ_inv) x p q)
    have heqℂ : (fun x : G ↦ (g x : ℂ)) =
        biInvariantOfKernel K (fun p q : G ⧸ K ↦ (Ψ p q : ℂ)) := by
      ext x; simp [g, biInvariantOfKernel_apply]
    rw [heqℂ]
    exact isPositiveType_biInvariantOfKernel K hΨ_pd hinvℂ
  let qHomeo : G ≃ₜ (G ⧸ K) :=
    { toFun := QuotientGroup.mk
      invFun := quotBotToCircle
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p; rfl
      continuous_toFun := QuotientGroup.continuous_mk
      continuous_invFun := continuous_quotBotToCircle }
  have hq_apply (z : G) : qHomeo z = QuotientGroup.mk z := rfl
  have hmp_q : MeasurePreserving qHomeo (haarProb G) (quotMeasure (haarProb G) K) :=
    ⟨qHomeo.continuous.measurable, (quotMeasure_def (haarProb G) K).symm⟩
  have hmp_prod : MeasurePreserving (Prod.map qHomeo qHomeo)
      ((haarProb G).prod (haarProb G))
      ((quotMeasure (haarProb G) K).prod (quotMeasure (haarProb G) K)) :=
    hmp_q.prod hmp_q
  have hxy_eq : ∀ x y : G, Ψ (qHomeo x) (qHomeo y) = g (x⁻¹ * y) := fun x y ↦ by
    rw [hq_apply, hq_apply]
    dsimp only [g]
    rw [biInvariantOfKernel_apply, ← hΨ_inv.apply_mk_eq_one_inv_mul x y]
  have hg_meas : AEStronglyMeasurable g (haarProb G) := by
    have _ : IsProbabilityMeasure (quotMeasure (haarProb G) K) := by
      rw [quotMeasure_def]
      exact (Measure.isProbabilityMeasure_map_iff
        QuotientGroup.continuous_mk.measurable.aemeasurable).2 inferInstance
    have hpull_int : Integrable (fun xy : G × G ↦ Ψ (qHomeo xy.1) (qHomeo xy.2))
        ((haarProb G).prod (haarProb G)) :=
      (hΨ_l2.comp_measurePreserving hmp_prod).integrable one_le_two
    obtain ⟨x₀, hx₀⟩ := hpull_int.prod_right_ae.exists
    exact (hx₀.1.comp_quasiMeasurePreserving
      (measurePreserving_mul_left (haarProb G) x₀).quasiMeasurePreserving).congr
      (.of_forall fun y ↦ by
        dsimp only [Function.comp_apply]
        rw [hxy_eq x₀ (x₀ * y), inv_mul_cancel_left])
  have hg_l2 : MemLp g 2 (haarProb G) := by
    refine memLp_of_bounded (a := -((g 1) + 1)) (b := (g 1) + 1) ?_ hg_meas 2
    refine .of_forall fun x ↦ ?_
    have hle := hg_pd.abs_le_apply_one x
    have := abs_le.mp hle
    exact ⟨by linarith [hg_pd.nonneg_one], by linarith [hg_pd.nonneg_one]⟩
  refine ⟨g, hg_pd, hg_l2, ?_⟩
  ext x
  have hev := congr_fun (congr_fun hΨ_conv (QuotientGroup.mk 1)) (QuotientGroup.mk x)
  have hlhs : Φ_sub.1 (QuotientGroup.mk 1) (QuotientGroup.mk x) = harmonicCirclePD x := by
    rw [correspondence_real_apply_mk, inv_one, one_mul]
  rw [hlhs, kernelConv_apply] at hev
  rw [hev, groupConvReal_apply]
  have hcomp_int := hmp_q.integral_comp qHomeo.measurableEmbedding
    (fun z : G ⧸ K ↦ Ψ (QuotientGroup.mk 1) z * Ψ z (QuotientGroup.mk x))
  rw [← hcomp_int]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  have h1 : qHomeo 1 = QuotientGroup.mk 1 := rfl
  have hx : qHomeo x = QuotientGroup.mk x := rfl
  rw [← h1, ← hx, hxy_eq 1 y, hxy_eq y x, inv_one, one_mul]

/-- **Corollary 22, sharp `L²` integrally-PD form (`exists_L2_GInvariant_kernel_conv_root`,
`main.tex:780-782`)**: for any compact Gelfand pair `(G, K)` and any `Φ ∈ PG_quot G K`, there
exists an everywhere `G`-invariant, symmetric (`Ψ(p, q) = Ψ(q, p)`), Borel-measurable real kernel
`Ψ : (G ⧸ K) → (G ⧸ K) → ℝ` in `L²((G ⧸ K) × (G ⧸ K))` that is integrally positive definite and
satisfies `Φ(p, q) = (Ψ * Ψ)(p, q)` for all `p, q ∈ G ⧸ K`. -/
theorem exists_L2_GInvariant_kernel_conv_root {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (K : Subgroup G) [CompactSpace K]
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    (hgelf : IsGelfandPair (haarProb G) K)
    {Φ : (G ⧸ K) → (G ⧸ K) → ℝ} (hΦ : Φ ∈ PG_quot G K) :
    ∃ Ψ : (G ⧸ K) → (G ⧸ K) → ℝ,
      IsGInvariantKernel K Ψ ∧
      (∀ p q : G ⧸ K, Ψ p q = Ψ q p) ∧
      Measurable (Function.uncurry Ψ) ∧
      MemLp (Function.uncurry Ψ) 2
        ((quotMeasure (haarProb G) K).prod (quotMeasure (haarProb G) K)) ∧
      IsIntegrallyPDKernel (quotMeasure (haarProb G) K) (fun p q ↦ (Ψ p q : ℂ)) ∧
      ∀ p q : G ⧸ K, Φ p q = kernelConv (haarProb G) K Ψ Ψ p q := by
  let φ_sub := (correspondence_real K).symm ⟨Φ, hΦ⟩
  obtain ⟨g, hg_bi, _, hg_sym, hker_meas_all, hg_l2, hg_ipd, hg_conv⟩ :=
    exists_L2_biInvariant_conv_root K hgelf φ_sub.2
  let Ψ : (G ⧸ K) → (G ⧸ K) → ℝ := kernelOfBiInvariant K g hg_bi
  have hker_meas : Measurable (Function.uncurry Ψ) := hker_meas_all
  have hΨ_inv : IsGInvariantKernel K Ψ := isGInvariantKernel_kernelOfBiInvariant K g hg_bi
  have hΨ_sym : ∀ p q : G ⧸ K, Ψ p q = Ψ q p := fun p q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    dsimp only [Ψ]
    rw [kernelOfBiInvariant_mk, kernelOfBiInvariant_mk, ← hg_sym (y⁻¹ * x)]
    congr 1; group
  have _ : IsProbabilityMeasure (quotMeasure (haarProb G) K) := by
    rw [quotMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff
      QuotientGroup.continuous_mk.measurable.aemeasurable).2 inferInstance
  have hΨ_l2 : MemLp (Function.uncurry Ψ) 2
      ((quotMeasure (haarProb G) K).prod (quotMeasure (haarProb G) K)) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hker_meas.aestronglyMeasurable, ENNReal.toReal_ofNat,
      lintegral_prod _ (hker_meas.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
    have hslice (p : G ⧸ K) :
        (∫⁻ q : G ⧸ K, ‖Ψ p q‖ₑ ^ (2 : ℝ) ∂quotMeasure (haarProb G) K) =
          ∫⁻ z : G, ‖g z‖ₑ ^ (2 : ℝ) ∂haarProb G := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      have hm_q : AEMeasurable (fun q : G ⧸ K ↦ ‖Ψ (QuotientGroup.mk x) q‖ₑ ^ (2 : ℝ))
          ((haarProb G).map (QuotientGroup.mk : G → G ⧸ K)) := by
        have hcomp : Measurable (fun q : G ⧸ K ↦ Ψ (QuotientGroup.mk x) q) :=
          hker_meas.comp (measurable_const.prodMk measurable_id)
        exact hcomp.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)
      rw [quotMeasure_def,
        lintegral_map' hm_q QuotientGroup.continuous_mk.measurable.aemeasurable]
      simp_rw [Ψ, kernelOfBiInvariant_mk]
      exact lintegral_mul_left_eq_self (fun z : G ↦ ‖g z‖ₑ ^ (2 : ℝ)) x⁻¹
    simp_rw [Function.uncurry_apply_pair, hslice, lintegral_const, measure_univ, mul_one]
    simpa only [ENNReal.toReal_ofNat] using
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hg_l2
  have hΨ_ipd : IsIntegrallyPDKernel (quotMeasure (haarProb G) K) (fun p q ↦ (Ψ p q : ℂ)) := by
    rw [isIntegrallyPDKernel_iff]
    intro η
    let ηG : C(G, ℂ) := ⟨fun x ↦ η (QuotientGroup.mk x),
      η.continuous.comp QuotientGroup.continuous_mk⟩
    have h0 := (isIntegrallyPDGroup_iff _).mp hg_ipd ηG
    have heq_int :
        (∫ q : G ⧸ K, ∫ p : G ⧸ K, star (η q) * η p * (Ψ q p : ℂ)
          ∂quotMeasure (haarProb G) K ∂quotMeasure (haarProb G) K) =
        ∫ y : G, ∫ x : G, star (ηG y) * ηG x * (g (y⁻¹ * x) : ℂ) ∂haarProb G ∂haarProb G := by
      have hin_meas : ∀ q : G ⧸ K,
          AEStronglyMeasurable (fun p : G ⧸ K ↦ star (η q) * η p * (Ψ q p : ℂ))
            (quotMeasure (haarProb G) K) := fun q ↦
        ((continuous_const.mul η.continuous).measurable.aestronglyMeasurable).mul
          ((Complex.continuous_ofReal.measurable.comp
            (hker_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      have hin_eq : ∀ y : G,
          (∫ p : G ⧸ K, star (η (QuotientGroup.mk y)) * η p *
              (Ψ (QuotientGroup.mk y) p : ℂ) ∂quotMeasure (haarProb G) K) =
            ∫ x : G, star (ηG y) * ηG x * (g (y⁻¹ * x) : ℂ) ∂haarProb G := fun y ↦ by
        have hm_y := hin_meas (QuotientGroup.mk y)
        rw [quotMeasure_def] at hm_y ⊢
        rw [integral_map QuotientGroup.continuous_mk.measurable.aemeasurable hm_y]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only [ηG, ContinuousMap.coe_mk, Ψ]; rw [kernelOfBiInvariant_mk])
      have hg_c_mem : MemLp (fun z : G ↦ (g z : ℂ)) 2 (haarProb G) := memLp_ofReal_two hg_l2
      have hηG_mem : MemLp ηG 2 (haarProb G) := memLp_two_continuousMap ηG
      let H_G : G → ℂ := fun y ↦
        star (ηG y) * groupConv (haarProb G) ηG (fun z ↦ (g z : ℂ)) y
      have hHG_cont : Continuous H_G :=
        ηG.continuous.star.mul
          (continuous_and_fourierOp_groupConv_of_memLp_two hηG_mem hg_c_mem).1
      have hHG_eq_in : ∀ y : G,
          (∫ p : G ⧸ K, star (η (QuotientGroup.mk y)) * η p *
            (Ψ (QuotientGroup.mk y) p : ℂ) ∂quotMeasure (haarProb G) K) = H_G y := fun y ↦ by
        rw [hin_eq y]
        dsimp only [H_G]
        rw [groupConv_apply, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only
          rw [show x⁻¹ * y = (y⁻¹ * x)⁻¹ by group, hg_sym (y⁻¹ * x)]; ring)
      let F_quot_fn : (G ⧸ K) → ℂ := fun q ↦
        ∫ p : G ⧸ K, star (η q) * η p * (Ψ q p : ℂ) ∂quotMeasure (haarProb G) K
      have hFq_cont : Continuous F_quot_fn := by
        rw [(QuotientGroup.isOpenQuotientMap_mk (N := K)).isQuotientMap.continuous_iff]
        exact hHG_cont.congr fun y ↦ (hHG_eq_in y).symm
      change ∫ q : G ⧸ K, F_quot_fn q ∂quotMeasure (haarProb G) K = _
      rw [quotMeasure_def, integral_map QuotientGroup.continuous_mk.measurable.aemeasurable
        hFq_cont.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun y ↦ hin_eq y)
    rw [heq_int]
    exact h0
  refine ⟨Ψ, hΨ_inv, hΨ_sym, hker_meas, hΨ_l2, hΨ_ipd, fun p q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  have hΦ_eq_φ : Φ (QuotientGroup.mk x) (QuotientGroup.mk y) = φ_sub.1 (x⁻¹ * y) := by
    dsimp only [φ_sub]
    rw [correspondence_real_symm_apply]
    exact (mem_PG_quot_iff.mp hΦ).2.2.apply_mk_eq_one_inv_mul x y
  rw [hΦ_eq_φ, hg_conv (x⁻¹ * y), kernelConv_apply, quotMeasure_def]
  have hslice_meas : AEStronglyMeasurable
      (fun z : G ⧸ K ↦ Ψ (QuotientGroup.mk x) z * Ψ z (QuotientGroup.mk y))
      ((haarProb G).map (QuotientGroup.mk : G → G ⧸ K)) :=
    ((hker_meas.comp (measurable_const.prodMk measurable_id)).mul
      (hker_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  rw [integral_map QuotientGroup.continuous_mk.measurable.aemeasurable hslice_meas,
    groupConvReal_apply]
  have hrhs :
      (∫ z : G, Ψ (QuotientGroup.mk x) (QuotientGroup.mk z) *
          Ψ (QuotientGroup.mk z) (QuotientGroup.mk y) ∂haarProb G) =
        ∫ w : G, g (x⁻¹ * w) * g (w⁻¹ * y) ∂haarProb G :=
    integral_congr_ae (.of_forall fun w ↦ by
      dsimp only [Ψ]; rw [kernelOfBiInvariant_mk, kernelOfBiInvariant_mk])
  have hshift := integral_mul_left_eq_self (μ := haarProb G)
    (fun w : G ↦ g (x⁻¹ * w) * g (w⁻¹ * y)) x
  rw [hrhs, ← hshift]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [inv_mul_cancel_left]
  have hgrp : (x * u)⁻¹ * y = u⁻¹ * (x⁻¹ * y) := by group
  rw [hgrp]

end Corollary22AndErrata6

/-! ### 2. Theorem 20: Ziegel's Convolution-Root Theorem on `𝕊^d` (`main.tex:732-733`) -/

section ZiegelTheorem20

/-- Canonical Borel measurable space on `SO(d + 1) ⧸ sphereStabilizer d`. -/
local instance instMeasurableSpaceQuotSphereZiegel (d : ℕ) :
    MeasurableSpace (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) :=
  borel (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d)

/-- `BorelSpace` instance on `SO(d + 1) ⧸ sphereStabilizer d`. -/
local instance instBorelSpaceQuotSphereZiegel (d : ℕ) :
    BorelSpace (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) := ⟨rfl⟩

private lemma ziegel_sphere_conv_root_zero {Φ : UnitSphere 0 → UnitSphere 0 → ℝ}
    (hΦ_iso : IsIsotropicKernel Φ) (hΦ_pd : IsPDKernel (fun x y ↦ (Φ x y : ℂ))) :
    ∃ Ψ : UnitSphere 0 → UnitSphere 0 → ℝ,
      IsIsotropicKernel Ψ ∧
      (∀ x y : UnitSphere 0, Ψ x y = Ψ y x) ∧
      Measurable (Function.uncurry Ψ) ∧
      MemLp (Function.uncurry Ψ) 2 ((sphereMeasure 0).prod (sphereMeasure 0)) ∧
      IsIntegrallyPDKernel (sphereMeasure 0) (fun x y ↦ (Ψ x y : ℂ)) ∧
      ∀ x y : UnitSphere 0, Φ x y = sphereConv Ψ Ψ x y := by
  let e_pos : UnitSphere 0 := northPole 1
  let e_neg : UnitSphere 0 := antipodeSphere e_pos
  have he_dichot : ∀ z : UnitSphere 0, z = e_pos ∨ z = e_neg := fun z ↦ by
    have hsq : ((z : EuclideanSpace ℝ (Fin 1)).ofLp 0) ^ 2 = 1 := by
      have h1 : ‖(z : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
        rw [norm_eq_of_mem_sphere z, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · left
      apply Subtype.ext; apply WithLp.ofLp_injective 2; ext i; fin_cases i
      simpa [e_pos, coe_northPole_apply] using hpos
    · right
      apply Subtype.ext; apply WithLp.ofLp_injective 2; ext i; fin_cases i
      simpa [e_neg, e_pos, coe_antipodeSphere, coe_northPole_apply] using hneg
  have he_ne : e_pos ≠ e_neg := fun h ↦ by
    have h0 := congr_fun (congrArg (WithLp.ofLp (p := 2)) (congrArg Subtype.val h)) 0
    simp [e_neg, e_pos, coe_antipodeSphere, coe_northPole_apply] at h0
    norm_num at h0
  have hmeas_half : (sphereMeasure 0).real {e_pos} = 1 / 2 ∧
      (sphereMeasure 0).real {e_neg} = 1 / 2 := by
    have hmp := measurePreserving_antipodeSphere 0
    have hpre : antipodeSphere ⁻¹' ({e_neg} : Set (UnitSphere 0)) = {e_pos} := by
      ext z; simp only [mem_preimage, mem_singleton_iff]
      refine ⟨fun h ↦ by
          have := congrArg antipodeSphere h
          simpa [e_neg, antipodeSphere_antipodeSphere] using this,
        fun h ↦ by subst h; rfl⟩
    have heq_m : sphereMeasure 0 {e_neg} = sphereMeasure 0 {e_pos} := by
      conv_lhs =>
        rw [← hmp.map_eq, Measure.map_apply hmp.measurable (measurableSet_singleton _), hpre]
    have huniv : ({e_pos} : Set (UnitSphere 0)) ∪ {e_neg} = Set.univ := by
      ext z
      simp only [mem_union, mem_singleton_iff, mem_univ, iff_true]
      exact he_dichot z
    have hsum1 : sphereMeasure 0 ({e_pos} ∪ {e_neg}) = 1 := by rw [huniv, measure_univ]
    rw [measure_union (Set.disjoint_singleton.mpr he_ne) (measurableSet_singleton _),
      heq_m] at hsum1
    have hr := congrArg ENNReal.toReal hsum1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hr
    rw [Measure.real_def, Measure.real_def, heq_m]
    exact ⟨by linarith, by linarith⟩
  have hint_two : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : UnitSphere 0 → E),
      ∫ z : UnitSphere 0, f z ∂sphereMeasure 0 = (1 / 2 : ℝ) • (f e_pos + f e_neg) := fun f ↦ by
    have hdecomp : ∀ z : UnitSphere 0, f z = Set.indicator {e_pos} (fun _ ↦ f e_pos) z +
        Set.indicator {e_neg} (fun _ ↦ f e_neg) z := fun z ↦ by
      rcases he_dichot z with rfl | rfl
      · rw [Set.indicator_of_mem (Set.mem_singleton e_pos),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr he_ne), add_zero]
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr he_ne.symm),
          Set.indicator_of_mem (Set.mem_singleton e_neg), zero_add]
    rw [integral_congr_ae (.of_forall hdecomp),
      integral_add
        ((integrable_const _).indicator (measurableSet_singleton _))
        ((integrable_const _).indicator (measurableSet_singleton _)),
      integral_indicator_const _ (measurableSet_singleton _),
      integral_indicator_const _ (measurableSet_singleton _),
      hmeas_half.1, hmeas_half.2, smul_add]
  obtain ⟨φ_prof, hΦ_prof⟩ := isIsotropicKernel_iff.mp hΦ_iso
  set a := φ_prof 0
  set b := φ_prof Real.pi
  have hΦ_val : ∀ x y : UnitSphere 0, Φ x y = if x = y then a else b := fun x y ↦ by
    rw [hΦ_prof]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, greatCircleDist_self]; rfl
    · simp only [hxy, ↓reduceIte]
      rcases he_dichot x with rfl | rfl <;> rcases he_dichot y with rfl | rfl
      · exact (hxy rfl).elim
      · rw [greatCircleDist_antipode_right]
      · rw [greatCircleDist_symm, greatCircleDist_antipode_right]
      · exact (hxy rfl).elim
  have hab_pos : 0 ≤ a + b ∧ 0 ≤ a - b := by
    let pts : Fin 2 → UnitSphere 0 := ![e_pos, e_neg]
    have hp1 := (Complex.nonneg_iff.mp ((isPDKernel_iff.mp hΦ_pd) 2 pts ![1, 1])).1
    have hp2 := (Complex.nonneg_iff.mp ((isPDKernel_iff.mp hΦ_pd) 2 pts ![1, -1])).1
    simp only [Fin.sum_univ_two, Fin.isValue, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      hΦ_val, ↓reduceIte, he_ne, he_ne.symm] at hp1 hp2
    norm_num at hp1 hp2
    exact ⟨by linarith, by linarith⟩
  let u := (Real.sqrt (a + b) + Real.sqrt (a - b)) / Real.sqrt 2
  let v := (Real.sqrt (a + b) - Real.sqrt (a - b)) / Real.sqrt 2
  let ψ_prof : ℝ → ℝ := fun t ↦ ((1 + Real.cos t) / 2) * u + ((1 - Real.cos t) / 2) * v
  let Ψ : UnitSphere 0 → UnitSphere 0 → ℝ := fun x y ↦ ψ_prof (greatCircleDist x y)
  have hΨ_cont : Continuous (Function.uncurry Ψ) :=
    ((((continuous_const.add Real.continuous_cos).div_const 2).mul continuous_const).add
      (((continuous_const.sub Real.continuous_cos).div_const 2).mul continuous_const)).comp
      continuous_greatCircleDist
  have hΨ_val : ∀ x y : UnitSphere 0, Ψ x y = if x = y then u else v := fun x y ↦ by
    dsimp only [Ψ, ψ_prof]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, greatCircleDist_self, Real.cos_zero]
      ring
    · simp only [hxy, ↓reduceIte]
      rcases he_dichot x with rfl | rfl <;> rcases he_dichot y with rfl | rfl
      · exact (hxy rfl).elim
      · rw [greatCircleDist_antipode_right, Real.cos_pi]; ring
      · rw [greatCircleDist_symm, greatCircleDist_antipode_right, Real.cos_pi]; ring
      · exact (hxy rfl).elim
  let Ψ_CM : C(UnitSphere 0 × UnitSphere 0, ℝ) := ⟨Function.uncurry Ψ, hΨ_cont⟩
  have hΨ_l2 : MemLp (Function.uncurry Ψ) 2 ((sphereMeasure 0).prod (sphereMeasure 0)) :=
    MemLp.ae_eq
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
        ((sphereMeasure 0).prod (sphereMeasure 0)) Ψ_CM)
      (Lp.memLp (ContinuousMap.toLp 2 ((sphereMeasure 0).prod (sphereMeasure 0)) ℝ Ψ_CM))
  refine ⟨Ψ, isIsotropicKernel_iff.mpr ⟨ψ_prof, fun _ _ ↦ rfl⟩,
    fun x y ↦ by dsimp only [Ψ]; rw [greatCircleDist_symm],
    hΨ_cont.measurable, hΨ_l2, ?_, fun x y ↦ ?_⟩
  · rw [isIntegrallyPDKernel_iff]
    intro η
    simp_rw [hint_two, Complex.real_smul]
    simp only [hΨ_val, ↓reduceIte, he_ne, he_ne.symm]
    have hquad :
        ((1 / 2 : ℝ) : ℂ) *
          (((1 / 2 : ℝ) : ℂ) * (star (η e_pos) * η e_pos * (u : ℂ) +
              star (η e_pos) * η e_neg * (v : ℂ)) +
            ((1 / 2 : ℝ) : ℂ) * (star (η e_neg) * η e_pos * (v : ℂ) +
              star (η e_neg) * η e_neg * (u : ℂ))) =
        ((Real.sqrt (a + b) / (4 * Real.sqrt 2) : ℝ) : ℂ) *
          ((η e_pos + η e_neg) * star (η e_pos + η e_neg)) +
        ((Real.sqrt (a - b) / (4 * Real.sqrt 2) : ℝ) : ℂ) *
          ((η e_pos - η e_neg) * star (η e_pos - η e_neg)) := by
      dsimp only [u, v]
      push_cast; simp only [star_add, star_sub]; ring
    rw [hquad]
    have hzz (z : ℂ) : (0 : ℂ) ≤ z * star z := by
      rw [Complex.star_def, Complex.mul_conj]
      exact RCLike.ofReal_nonneg.mpr (Complex.normSq_nonneg _)
    have hden_pos : (0 : ℝ) ≤ 4 * Real.sqrt 2 := mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)
    exact add_nonneg
      (mul_nonneg (RCLike.ofReal_nonneg.mpr (div_nonneg (Real.sqrt_nonneg _) hden_pos)) (hzz _))
      (mul_nonneg (RCLike.ofReal_nonneg.mpr (div_nonneg (Real.sqrt_nonneg _) hden_pos)) (hzz _))
  · rw [sphereConv_apply, hint_two (fun z ↦ Ψ x z * Ψ z y)]
    simp only [hΦ_val, hΨ_val, smul_eq_mul]
    have hu_sq_add_v_sq : (1 / 2 : ℝ) * (u * u + v * v) = a := by
      have h1 : u * u + v * v = ((Real.sqrt (a + b)) ^ 2 + (Real.sqrt (a - b)) ^ 2) := by
        dsimp only [u, v]
        have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc ((Real.sqrt (a + b) + Real.sqrt (a - b)) / Real.sqrt 2) *
              ((Real.sqrt (a + b) + Real.sqrt (a - b)) / Real.sqrt 2) +
            ((Real.sqrt (a + b) - Real.sqrt (a - b)) / Real.sqrt 2) *
              ((Real.sqrt (a + b) - Real.sqrt (a - b)) / Real.sqrt 2)
            = ((Real.sqrt (a + b)) ^ 2 + (Real.sqrt (a - b)) ^ 2) * 2 / (Real.sqrt 2) ^ 2 := by
              ring
          _ = (Real.sqrt (a + b)) ^ 2 + (Real.sqrt (a - b)) ^ 2 := by rw [hs2]; ring
      rw [h1, Real.sq_sqrt hab_pos.1, Real.sq_sqrt hab_pos.2]; ring
    have huv : (1 / 2 : ℝ) * (u * v + v * u) = b := by
      have h1 : u * v + v * u = ((Real.sqrt (a + b)) ^ 2 - (Real.sqrt (a - b)) ^ 2) := by
        dsimp only [u, v]
        have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc ((Real.sqrt (a + b) + Real.sqrt (a - b)) / Real.sqrt 2) *
              ((Real.sqrt (a + b) - Real.sqrt (a - b)) / Real.sqrt 2) +
            ((Real.sqrt (a + b) - Real.sqrt (a - b)) / Real.sqrt 2) *
              ((Real.sqrt (a + b) + Real.sqrt (a - b)) / Real.sqrt 2)
            = ((Real.sqrt (a + b)) ^ 2 - (Real.sqrt (a - b)) ^ 2) * 2 / (Real.sqrt 2) ^ 2 := by
              ring
          _ = (Real.sqrt (a + b)) ^ 2 - (Real.sqrt (a - b)) ^ 2 := by rw [hs2]; ring
      rw [h1, Real.sq_sqrt hab_pos.1, Real.sq_sqrt hab_pos.2]; ring
    rcases he_dichot x with rfl | rfl <;> rcases he_dichot y with rfl | rfl
    · simp only [↓reduceIte, he_ne, he_ne.symm]
      linarith [hu_sq_add_v_sq]
    · simp only [↓reduceIte, he_ne]
      linarith [huv]
    · simp only [↓reduceIte, he_ne.symm]
      rw [← huv]; ring
    · simp only [↓reduceIte, he_ne, he_ne.symm]
      rw [← hu_sq_add_v_sq]; ring

/-- **Theorem 20 (`ziegel_sphere_conv_root`, Ziegel Theorem 3.2, `main.tex:732-733`)**: any
continuous isotropic positive definite real kernel `Φ : 𝕊^d × 𝕊^d → ℝ` admits a symmetric isotropic
integrally positive definite spherical convolution root `Ψ ∈ L²(𝕊^d × 𝕊^d, σ ⊗ σ)` satisfying
`Φ(x, y) = (Ψ * Ψ)(x, y)` for all `x, y ∈ 𝕊^d`. -/
theorem ziegel_sphere_conv_root {d : ℕ} {Φ : UnitSphere d → UnitSphere d → ℝ}
    (hΦ_cont : Continuous (Function.uncurry Φ))
    (hΦ_iso : IsIsotropicKernel Φ)
    (hΦ_pd : IsPDKernel (fun x y ↦ (Φ x y : ℂ))) :
    ∃ Ψ : UnitSphere d → UnitSphere d → ℝ,
      IsIsotropicKernel Ψ ∧
      (∀ x y : UnitSphere d, Ψ x y = Ψ y x) ∧
      Measurable (Function.uncurry Ψ) ∧
      MemLp (Function.uncurry Ψ) 2 ((sphereMeasure d).prod (sphereMeasure d)) ∧
      IsIntegrallyPDKernel (sphereMeasure d) (fun x y ↦ (Ψ x y : ℂ)) ∧
      ∀ x y : UnitSphere d, Φ x y = sphereConv Ψ Ψ x y := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact ziegel_sphere_conv_root_zero hΦ_iso hΦ_pd
  · have hd : 1 ≤ d := hd_pos
    let G := Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ
    let K := sphereStabilizer d
    let eQ := quotEquivSphere d hd
    let Φ_Q : (G ⧸ K) → (G ⧸ K) → ℝ := fun p q ↦ Φ (eQ p) (eQ q)
    have hΦQ_mem : Φ_Q ∈ PG_quot G K := by
      rw [mem_PG_quot_iff]
      refine ⟨hΦ_cont.comp (eQ.continuous.prodMap eQ.continuous), ?_, ?_⟩
      · rw [isPDKernel_iff] at hΦ_pd ⊢
        intro n p a
        exact hΦ_pd n (fun i ↦ eQ (p i)) a
      · obtain ⟨φ_prof, hΦ_prof⟩ := isIsotropicKernel_iff.mp hΦ_iso
        rw [isGInvariantKernel_iff]
        intro g p q
        dsimp only [Φ_Q]
        rw [quotEquivSphere_smul, quotEquivSphere_smul, hΦ_prof, hΦ_prof,
          greatCircleDist_actSphere]
    obtain ⟨Ψ_Q, hΨQ_inv, hΨQ_sym, hΨQ_meas, hΨQ_l2, hΨQ_ipd, hΨQ_conv⟩ :=
      exists_L2_GInvariant_kernel_conv_root K
        (isGelfandPair_specialOrthogonal_sphereStabilizer d) hΦQ_mem
    let Ψ : UnitSphere d → UnitSphere d → ℝ := fun x y ↦ Ψ_Q (eQ.symm x) (eQ.symm y)
    have hΨ_sym : ∀ x y : UnitSphere d, Ψ x y = Ψ y x := fun x y ↦ hΨQ_sym _ _
    have hΨ_act : ∀ (g : G) (x y : UnitSphere d),
        Ψ (actSphere g x) (actSphere g y) = Ψ x y := fun g x y ↦ by
      have hsymm_smul (z : UnitSphere d) : eQ.symm (actSphere g z) = g • eQ.symm z := by
        apply eQ.injective
        rw [eQ.apply_symm_apply, quotEquivSphere_smul, eQ.apply_symm_apply]
      dsimp only [Ψ]
      rw [hsymm_smul x, hsymm_smul y, isGInvariantKernel_iff.mp hΨQ_inv]
    have hΨ_iso : IsIsotropicKernel Ψ :=
      isIsotropicKernel_of_symm_actSphere_invariant hd hΨ_sym hΨ_act
    have hΨ_meas : Measurable (Function.uncurry Ψ) :=
      hΨQ_meas.comp (eQ.symm.continuous.prodMap eQ.symm.continuous).measurable
    have hmp_fwd : MeasurePreserving eQ (quotMeasure (haarProb G) K) (sphereMeasure d) :=
      ⟨eQ.continuous.measurable, map_quotEquivSphere_quotMeasure d hd⟩
    have hmp_eQ : MeasurePreserving eQ.symm (sphereMeasure d) (quotMeasure (haarProb G) K) :=
      hmp_fwd.symm eQ.toMeasurableEquiv
    have hΨ_l2 : MemLp (Function.uncurry Ψ) 2 ((sphereMeasure d).prod (sphereMeasure d)) :=
      hΨQ_l2.comp_measurePreserving (hmp_eQ.prod hmp_eQ)
    have hΨ_ipd : IsIntegrallyPDKernel (sphereMeasure d) (fun x y ↦ (Ψ x y : ℂ)) := by
      rw [isIntegrallyPDKernel_iff]
      intro η
      let ηQ : C(G ⧸ K, ℂ) := ⟨fun p ↦ η (eQ p), η.continuous.comp eQ.continuous⟩
      have h0 := (isIntegrallyPDKernel_iff _).mp hΨQ_ipd ηQ
      have heq_int :
          (∫ y : UnitSphere d, ∫ x : UnitSphere d,
            star (η y) * η x * (Ψ y x : ℂ) ∂sphereMeasure d ∂sphereMeasure d) =
          ∫ q : G ⧸ K, ∫ p : G ⧸ K,
            star (ηQ q) * ηQ p * (Ψ_Q q p : ℂ)
              ∂quotMeasure (haarProb G) K ∂quotMeasure (haarProb G) K := by
        have hin_eq : ∀ q : G ⧸ K,
            (∫ x : UnitSphere d, star (η (eQ q)) * η x * (Ψ (eQ q) x : ℂ) ∂sphereMeasure d) =
              ∫ p : G ⧸ K, star (ηQ q) * ηQ p * (Ψ_Q q p : ℂ) ∂quotMeasure (haarProb G) K :=
          fun q ↦ by
            have hcomp := hmp_fwd.integral_comp eQ.measurableEmbedding
              (fun x : UnitSphere d ↦ star (η (eQ q)) * η x * (Ψ (eQ q) x : ℂ))
            rw [← hcomp]
            exact integral_congr_ae (.of_forall fun p ↦ by
              dsimp only [Function.comp_apply, ηQ, ContinuousMap.coe_mk, Ψ]
              rw [eQ.symm_apply_apply, eQ.symm_apply_apply])
        have hout_comp := hmp_fwd.integral_comp eQ.measurableEmbedding
          (fun y : UnitSphere d ↦
            ∫ x : UnitSphere d, star (η y) * η x * (Ψ y x : ℂ) ∂sphereMeasure d)
        rw [← hout_comp]
        exact integral_congr_ae (.of_forall fun q ↦ hin_eq q)
      rw [heq_int]
      exact h0
    refine ⟨Ψ, hΨ_iso, hΨ_sym, hΨ_meas, hΨ_l2, hΨ_ipd, fun x y ↦ ?_⟩
    have hc := hΨQ_conv (eQ.symm x) (eQ.symm y)
    dsimp only [Φ_Q] at hc
    rw [eQ.apply_symm_apply, eQ.apply_symm_apply] at hc
    rw [hc, kernelConv_apply, sphereConv_apply]
    have hcomp := hmp_fwd.integral_comp eQ.measurableEmbedding
      (fun z : UnitSphere d ↦ Ψ x z * Ψ z y)
    rw [← hcomp]
    exact integral_congr_ae (.of_forall fun r ↦ by
      dsimp only [Function.comp_apply, Ψ]
      rw [eQ.symm_apply_apply])

end ZiegelTheorem20

end Papers.arxiv_2511_13908
