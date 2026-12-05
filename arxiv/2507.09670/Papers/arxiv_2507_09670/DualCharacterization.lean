module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, Evgenii Reznichenko,
   "Functions on products $X \times Y$ with applications to Ascoli spaces,
   $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces", arXiv:2507.09670,
   https://arxiv.org/abs/2507.09670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2507_09670.CompactlySupportedMeasures
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.TietzeExtension

import Mathlib.Topology.UrysohnsLemma

/-!
# Dual Characterization of Tychonoff $k_{\mathbb{R}}$-Spaces (Section 5)

This module formalizes Section 5 (`\label{sec:k-R-spaces}`, Theorem `\label{t:lcs-Z-kR}`) of
Gabriyelyan and Reznichenko (*Functions on products $X \times Y$ with applications to Ascoli spaces,
$k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces*, `arXiv:2507.09670`), working unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2507_09670.rieszDualCkEquiv`: Riesz--Markov--Kakutani linear isomorphism
  identifying the topological dual $C_k(Z)'$ of $C(Z, \mathbb{R})$ (with the compact-open topology)
  with $M_c(Z)$ for every Tychonoff space $Z$.
- `Papers.arxiv_2507_09670.isCompact_compactUnitBall` and
  `Papers.arxiv_2507_09670.polar_compactOpenBall_eq`: weak$^*$ compactness of $B_{C(K)^*}$ and
  exact identification of the polar $[K; \varepsilon]^\circ$ with
  $\{\mu \in M_c(Z) : \mathrm{supp}(\mu) \subseteq K \text{ and } \|\mu\| \le 1/\varepsilon\}$.
- `Papers.arxiv_2507_09670.IsGammaContinuous` and
  `Papers.arxiv_2507_09670.isGammaContinuous_iff_continuousOn_compactUnitBall`: equivalence of
  $\gamma$-continuity on $M_c(Z)$ with weak$^*$-continuity on each $B_{C(K)^*}$.
- `Papers.arxiv_2507_09670.grothendieck_completeness_ck`: Grothendieck's completeness theorem for
  $C_k(Z)$.
- `Papers.arxiv_2507_09670.t_lcs_Z_kR` and
  `Papers.arxiv_2507_09670.t_lcs_Z_kR_real`: dual characterization of Tychonoff
  $k_{\mathbb{R}}$-spaces and concrete instantiation on $\mathbb{R}$.
-/

public section

namespace Papers.arxiv_2507_09670

universe u

open TopologicalSpace Filter Topology Set MeasureTheory
open scoped ENNReal NNReal Pointwise ZeroAtInfty

attribute [local instance] weakStarTopology

private theorem continuous_eval_weakStar {Z : Type*} [TopologicalSpace Z] (f : C(Z, ℝ)) :
    Continuous (fun μ : CompactlySupportedRadonMeasure Z ↦ measurePairing μ f) :=
  (continuous_apply f).comp
    (@continuous_induced_dom (CompactlySupportedRadonMeasure Z) (C(Z, ℝ) → ℝ)
      (fun μ g ↦ measurePairing μ g) Pi.topologicalSpace)

noncomputable section

/-! ### 1. Riesz–Markov–Kakutani representation of $C_k(Z)'$, weak$^*$ compactness of
$B_{C(K)^*}$, and polar identity -/

section RieszDualityAndPolars

/-- The continuous dual $C_k(Z)'$ of $C(Z, \mathbb{R})$ equipped with the compact-open
topology. -/
abbrev CkDual (Z : Type*) [TopologicalSpace Z] :=
  let _ : TopologicalSpace C(Z, ℝ) := ContinuousMap.compactOpen
  C(Z, ℝ) →L[ℝ] ℝ

/-- The compact-open basic neighborhood $[K; \varepsilon] = \{f \in C(Z, \mathbb{R}) :
\forall x \in K,\, |f(x)| < \varepsilon\}$. -/
def compactOpenBall (Z : Type*) [TopologicalSpace Z] (K : Set Z) (ε : ℝ) : Set C(Z, ℝ) :=
  {f : C(Z, ℝ) | ∀ x ∈ K, |f x| < ε}

/-- The weak$^*$ compact unit ball $B_{C(K)^*} = \{\mu \in M_c(Z) :
\mathrm{supp}(\mu) \subseteq K \text{ and } \|\mu\| \le 1\}$. -/
def compactUnitBall (Z : Type*) [TopologicalSpace Z] (K : Set Z) :
    Set (CompactlySupportedRadonMeasure Z) :=
  {μ | SupportedIn μ K ∧ tvNorm μ ≤ 1}

@[simp] theorem mem_compactUnitBall_iff {Z : Type*} [TopologicalSpace Z] {K : Set Z}
    {μ : CompactlySupportedRadonMeasure Z} :
    μ ∈ compactUnitBall Z K ↔ SupportedIn μ K ∧ tvNorm μ ≤ 1 := Iff.rfl

variable {Z : Type*} [TopologicalSpace Z]

theorem compactOpenBall_mem_nhds_zero {K : Set Z} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    compactOpenBall Z K ε ∈ @nhds C(Z, ℝ) ContinuousMap.compactOpen 0 := by
  have heq : compactOpenBall Z K ε = {f : C(Z, ℝ) | Set.MapsTo f K (Metric.ball 0 ε)} := by
    ext f; simp [compactOpenBall, Set.MapsTo]
  rw [heq]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hK Metric.isOpen_ball).mem_nhds
    fun _ _ ↦ Metric.mem_ball_self hε

theorem exists_compactOpenBall_subset_nhds_zero {U : Set C(Z, ℝ)}
    (hU : U ∈ @nhds C(Z, ℝ) ContinuousMap.compactOpen 0) :
    ∃ (K : Set Z) (_ : IsCompact K) (ε : ℝ), 0 < ε ∧ compactOpenBall Z K ε ⊆ U := by
  rw [ContinuousMap.nhds_compactOpen_eq_iInf_nhds_induced (0 : C(Z, ℝ)), iInf_subtype'] at hU
  have hdir : Directed (· ≥ ·)
      (fun s : {s : Set Z // IsCompact s} ↦
        (𝓝 ((0 : C(Z, ℝ)).restrict s.1)).comap (ContinuousMap.restrict s.1)) := by
    intro s₁ s₂
    let s : Set Z := s₁.1 ∪ s₂.1
    refine ⟨⟨s, s₁.2.union s₂.2⟩, ?_, ?_⟩
    · intro W hW; rw [Filter.mem_comap] at hW ⊢; obtain ⟨V, hV, hVW⟩ := hW
      let ι₁ : C(s, ℝ) → C(s₁.1, ℝ) :=
        fun g ↦ g.comp ⟨Set.inclusion subset_union_left, continuous_inclusion _⟩
      refine ⟨ι₁ ⁻¹' V,
        (ContinuousMap.continuous_precomp ⟨Set.inclusion subset_union_left,
          continuous_inclusion _⟩).continuousAt.preimage_mem_nhds hV,
        fun f hf ↦ hVW hf⟩
    · intro W hW; rw [Filter.mem_comap] at hW ⊢; obtain ⟨V, hV, hVW⟩ := hW
      let ι₂ : C(s, ℝ) → C(s₂.1, ℝ) :=
        fun g ↦ g.comp ⟨Set.inclusion subset_union_right, continuous_inclusion _⟩
      refine ⟨ι₂ ⁻¹' V,
        (ContinuousMap.continuous_precomp ⟨Set.inclusion subset_union_right,
          continuous_inclusion _⟩).continuousAt.preimage_mem_nhds hV,
        fun f hf ↦ hVW hf⟩
  have : Nonempty {s : Set Z // IsCompact s} := ⟨⟨∅, isCompact_empty⟩⟩
  obtain ⟨⟨K, hK⟩, hKU⟩ := (Filter.mem_iInf_of_directed hdir U).mp hU
  rw [Filter.mem_comap] at hKU
  obtain ⟨V, hV, hVU⟩ := hKU
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
  refine ⟨K, hK, ε, hε, fun f hf ↦ hVU (hball ?_)⟩
  change ContinuousMap.restrict K f ∈ Metric.ball 0 ε
  rw [mem_ball_zero_iff, ContinuousMap.norm_lt_iff _ hε]
  intro x; rw [Real.norm_eq_abs]; exact hf x.1 x.2

/-- Tietze extension of any continuous real-valued function on a compact subset $K \subseteq Z$
of a Tychonoff space $Z$ via the Stone–Čech compactification $\beta Z$. -/
private theorem exists_stoneCech_extension [T35Space Z] {K : Set Z} (hK : IsCompact K)
    (g : C(K, ℝ)) : ∃ f : C(Z, ℝ), f.restrict K = g := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K → StoneCech Z := fun k ↦ stoneCechUnit k.1
  have he_closed : IsClosedEmbedding e :=
    (continuous_stoneCechUnit.comp continuous_subtype_val).isClosedEmbedding
      (injective_stoneCechUnit_of_t35Space.comp Subtype.val_injective)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' he_closed g
  exact ⟨G.comp ⟨stoneCechUnit, continuous_stoneCechUnit⟩,
    ContinuousMap.ext fun k ↦ congrFun hG k⟩

/-- Urysohn separation of two disjoint compact subsets of a Tychonoff space $Z$ via $\beta Z$. -/
private theorem exists_stoneCech_urysohn [T35Space Z] {C₁ C₂ : Set Z}
    (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) (hdisj : Disjoint C₁ C₂) :
    ∃ f : C(Z, ℝ), (∀ x ∈ C₁, f x = 0) ∧ (∀ x ∈ C₂, f x = 1) ∧ ∀ x : Z, f x ∈ Icc (0 : ℝ) 1 := by
  have hK₁ : IsCompact (stoneCechUnit '' C₁) := hC₁.image continuous_stoneCechUnit
  have hK₂ : IsCompact (stoneCechUnit '' C₂) := hC₂.image continuous_stoneCechUnit
  obtain ⟨G, hG0, hG1, hG01⟩ := exists_continuous_zero_one_of_isClosed hK₁.isClosed hK₂.isClosed
    (hdisj.image injective_stoneCechUnit_of_t35Space.injOn (subset_univ C₁) (subset_univ C₂))
  refine ⟨G.comp ⟨stoneCechUnit, continuous_stoneCechUnit⟩,
    fun x hx ↦ hG0 (mem_image_of_mem stoneCechUnit hx),
    fun x hx ↦ hG1 (mem_image_of_mem stoneCechUnit hx),
    fun x ↦ hG01 (stoneCechUnit x)⟩

/-- Convert $\mu \in M_c(Z)$ into a continuous linear functional on $C_k(Z)$. -/
private def toCkDual [T2Space Z] (μ : CompactlySupportedRadonMeasure Z) : CkDual Z where
  toFun f := measurePairing μ f
  map_add' := measurePairing_add_right μ
  map_smul' := measurePairing_smul_right μ
  cont := by
    let _ : TopologicalSpace C(Z, ℝ) := ContinuousMap.compactOpen
    obtain ⟨K, hK, hsupp⟩ := μ.exists_supportedIn
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hcont0 : ContinuousAt (fun f : C(Z, ℝ) ↦ measurePairing μ f) 0 := by
      rw [Metric.continuousAt_iff']
      intro ε hε
      have h0 : measurePairing μ 0 = 0 := by simpa using measurePairing_smul_right μ 0 0
      rw [h0]
      let C : ℝ := tvNorm μ + 1
      have hC_pos : 0 < C := by linarith [tvNorm_nonneg μ]
      have hδ_pos : 0 < ε / C := div_pos hε hC_pos
      filter_upwards [compactOpenBall_mem_nhds_zero hK hδ_pos] with f hf
      rw [Real.dist_eq, sub_zero]
      have hfnorm : ‖f.restrict K‖ ≤ ε / C := by
        rw [ContinuousMap.norm_le _ hδ_pos.le]
        intro k; rw [Real.norm_eq_abs]; exact (hf k.1 k.2).le
      calc |measurePairing μ f| ≤ tvNorm μ * ‖f.restrict K‖ := abs_measurePairing_le hK hsupp f
        _ ≤ tvNorm μ * (ε / C) := mul_le_mul_of_nonneg_left hfnorm (tvNorm_nonneg μ)
        _ < C * (ε / C) := mul_lt_mul_of_pos_right (by linarith [tvNorm_nonneg μ]) hδ_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    rw [continuous_iff_continuousAt]; intro f₀
    have hshift :
        @Continuous C(Z, ℝ) C(Z, ℝ) ContinuousMap.compactOpen ContinuousMap.compactOpen
          (fun f : C(Z, ℝ) ↦ f - f₀) :=
      continuous_id.sub continuous_const
    have hcont_sub : ContinuousAt (fun f : C(Z, ℝ) ↦ measurePairing μ f) (f₀ - f₀) :=
      (sub_self f₀).symm ▸ hcont0
    have hcomp : ContinuousAt ((fun f : C(Z, ℝ) ↦ measurePairing μ f) ∘ (fun f ↦ f - f₀)) f₀ :=
      ContinuousAt.comp (f := fun f : C(Z, ℝ) ↦ f - f₀) hcont_sub hshift.continuousAt
    have heq2 : (fun f : C(Z, ℝ) ↦ measurePairing μ f) =
        fun f : C(Z, ℝ) ↦ measurePairing μ (f - f₀) + measurePairing μ f₀ := by
      ext f
      have h1 := measurePairing_add_right μ (f - f₀) f₀
      rwa [sub_add_cancel] at h1
    rw [heq2]; exact hcomp.add continuousAt_const

@[simp] private theorem toCkDual_apply [T2Space Z] (μ : CompactlySupportedRadonMeasure Z)
    (f : C(Z, ℝ)) : toCkDual μ f = measurePairing μ f := rfl

private theorem exists_compact_radon_of_bound [T35Space Z] {K : Set Z} (hK : IsCompact K)
    {C : ℝ} (hC : 0 ≤ C) (ψ : C(Z, ℝ) →ₗ[ℝ] ℝ)
    (hbound :
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∀ f : C(Z, ℝ), |ψ f| ≤ C * ‖f.restrict K‖) :
    ∃ (ν : @RadonSignedMeasure K (borelSub Z K))
      (hν : @IsRegularSignedMeasure K _ (borelSub Z K)
        (@RadonSignedMeasure.toSignedMeasure K (borelSub Z K) ν)),
      ‖ν‖ ≤ C ∧
        ∀ f : C(Z, ℝ),
          measurePairing (CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν) f = ψ f := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : MeasurableSpace Z := borel Z
  have hBorelK : @BorelSpace K _ (borelSub Z K) := ⟨borel_comap.symm⟩
  let extFn : C(K, ℝ) → C(Z, ℝ) := fun g ↦ Classical.choose (exists_stoneCech_extension hK g)
  have hextFn (g : C(K, ℝ)) : (extFn g).restrict K = g :=
    Classical.choose_spec (exists_stoneCech_extension hK g)
  have hwell : ∀ f₁ f₂ : C(Z, ℝ), f₁.restrict K = f₂.restrict K → ψ f₁ = ψ f₂ := by
    intro f₁ f₂ hres
    have hsub : (f₁ - f₂).restrict K = 0 := by
      ext k; exact sub_eq_zero.mpr (congrFun (congrArg DFunLike.coe hres) k)
    have h1 := hbound (f₁ - f₂)
    rw [hsub, norm_zero, mul_zero] at h1
    exact sub_eq_zero.mp (map_sub ψ f₁ f₂ ▸ abs_nonpos_iff.mp h1)
  let φK_lin : C(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ψ (extFn g)
      map_add' := fun g₁ g₂ ↦ by
        have hres : (extFn (g₁ + g₂)).restrict K = (extFn g₁ + extFn g₂).restrict K := by
          ext k
          change (extFn (g₁ + g₂)).restrict K k = (extFn g₁).restrict K k + (extFn g₂).restrict K k
          rw [hextFn, hextFn, hextFn]; rfl
        rw [hwell _ _ hres, map_add]
      map_smul' := fun c g ↦ by
        have hres : (extFn (c • g)).restrict K = (c • extFn g).restrict K := by
          ext k
          change (extFn (c • g)).restrict K k = c * (extFn g).restrict K k
          rw [hextFn, hextFn]; rfl
        rw [hwell _ _ hres, map_smul, RingHom.id_apply] }
  let φK : StrongDual ℝ C(K, ℝ) :=
    φK_lin.mkContinuous C fun g ↦ by
      rw [Real.norm_eq_abs]
      calc |ψ (extFn g)| ≤ C * ‖(extFn g).restrict K‖ := hbound (extFn g)
        _ = C * ‖g‖ := by rw [hextFn]
  obtain ⟨ν, hν, hpair, hnorm⟩ := exists_regular_radonSignedMeasure_eq φK
  refine ⟨ν, hν, hnorm ▸ LinearMap.mkContinuous_norm_le _ hC _, fun f ↦ ?_⟩
  have hres_f : ∀ k : K, (f.restrict K) k = f k.1 := fun _ ↦ rfl
  rw [measurePairing_ofCompactRadon]
  simp_rw [← hres_f]
  rw [hpair (f.restrict K)]
  exact hwell _ _ (hextFn (f.restrict K))

private theorem c0_dual_bound_of_compactOpenBall {K : Set Z} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (Λ : CkDual Z)
    (hball : ∀ f ∈ compactOpenBall Z K ε, |Λ f| ≤ 1) (f : C(Z, ℝ)) :
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    |Λ f| ≤ (1 / ε) * ‖f.restrict K‖ := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let R : ℝ := ‖f.restrict K‖ + δ * ε
  have hR : 0 < R := by linarith [norm_nonneg (f.restrict K), mul_pos hδ hε]
  let c : ℝ := ε / R
  have hc : 0 < c := div_pos hε hR
  have hmem : c • f ∈ compactOpenBall Z K ε := by
    intro x hx
    simp only [ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    have hfx : |f x| ≤ ‖f.restrict K‖ := by
      simpa [Real.norm_eq_abs] using (f.restrict K).norm_coe_le_norm ⟨x, hx⟩
    calc ε / R * |f x| ≤ ε / R * ‖f.restrict K‖ := mul_le_mul_of_nonneg_left hfx hc.le
      _ < ε / R * R := mul_lt_mul_of_pos_left (by linarith [mul_pos hδ hε]) hc
      _ = ε := div_mul_cancel₀ ε hR.ne'
  have h1 := hball (c • f) hmem
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hc] at h1
  calc |Λ f| = (R * ε⁻¹) * (c * |Λ f|) := by dsimp only [c]; field_simp [hR.ne', hε.ne']
    _ ≤ (R * ε⁻¹) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / ε * ‖f.restrict K‖ + δ := by dsimp [R]; field_simp [hε.ne']

private theorem toCkDual_injective [T35Space Z] : Function.Injective (toCkDual (Z := Z)) := by
  intro μ₁ μ₂ h
  obtain ⟨K₁, hK₁, hsupp₁⟩ := μ₁.exists_supportedIn
  obtain ⟨K₂, hK₂, hsupp₂⟩ := μ₂.exists_supportedIn
  let K := K₁ ∪ K₂
  have hK : IsCompact K := hK₁.union hK₂
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : MeasurableSpace Z := borel Z
  have hBorelK : @BorelSpace K _ (borelSub Z K) := ⟨borel_comap.symm⟩
  have hsupp : SupportedIn (μ₁ - μ₂) K :=
    (SupportedIn.mono hsupp₁ subset_union_left).add (SupportedIn.mono hsupp₂ subset_union_right).neg
  obtain ⟨ν, hν, hμ_eq⟩ := (supportedIn_iff_exists_ofCompactRadon hK).mp hsupp
  have hν_zero : ν.toSignedMeasure.toC0DualCLM = 0 := by
    ext g
    obtain ⟨f, hf⟩ := exists_stoneCech_extension hK g.toContinuousMap
    have hf' : ∀ k : K, f k.1 = g k := fun k ↦ congrFun (congrArg DFunLike.coe hf) k
    have h1 : measurePairing (μ₁ - μ₂) f = 0 := by
      rw [sub_eq_add_neg, measurePairing_add_left,
        show measurePairing (-μ₂) f = -measurePairing μ₂ f by
          simpa using measurePairing_smul_left (-1) μ₂ f]
      have hΛ := congrArg (fun L : CkDual Z ↦ L f) h
      change measurePairing μ₁ f = measurePairing μ₂ f at hΛ; linarith
    rw [hμ_eq, measurePairing_ofCompactRadon] at h1
    simp_rw [hf'] at h1
    simpa [SignedMeasure.toC0DualCLM_apply] using h1
  have hp : ν.toSignedMeasure.toJordanDecomposition.posPart.InnerRegularCompactLTTop := hν.1
  have hn : ν.toSignedMeasure.toJordanDecomposition.negPart.InnerRegularCompactLTTop := hν.2
  have hp0 : (0 : SignedMeasure K).toJordanDecomposition.posPart.InnerRegularCompactLTTop := by
    simp only [SignedMeasure.toJordanDecomposition_zero, JordanDecomposition.zero_posPart]
    infer_instance
  have hn0 : (0 : SignedMeasure K).toJordanDecomposition.negPart.InnerRegularCompactLTTop := by
    simp only [SignedMeasure.toJordanDecomposition_zero, JordanDecomposition.zero_negPart]
    infer_instance
  have h0_clm : SignedMeasure.toC0DualCLM (0 : RadonSignedMeasure K).toSignedMeasure = 0 := by
    ext g; simp
  have hν0 : ν = 0 :=
    RadonSignedMeasure.ext (SignedMeasure.toC0DualCLM_injective (hν_zero.trans h0_clm.symm))
  subst hν0
  exact sub_eq_zero.mp (by
    rw [hμ_eq]
    refine CompactlySupportedRadonMeasure.ext ?_
    rw [CompactlySupportedRadonMeasure.ofCompactRadon_toSignedMeasure, toSignedMeasure_zero]
    exact VectorMeasure.map_zero _)

private def fromCkDualSpec [T35Space Z] (Λ : CkDual Z) :
    {μ : CompactlySupportedRadonMeasure Z // ∀ f : C(Z, ℝ), measurePairing μ f = Λ f} :=
  have hcont0 : ContinuousAt Λ (0 : C(Z, ℝ)) := Λ.continuous.continuousAt
  have hnhds : {f : C(Z, ℝ) | |Λ f| < 1} ∈ @nhds C(Z, ℝ) ContinuousMap.compactOpen 0 := by
    filter_upwards [hcont0.preimage_mem_nhds (Metric.ball_mem_nhds (Λ 0) zero_lt_one)] with f hf
    simpa [Real.dist_eq] using hf
  have hex := exists_compactOpenBall_subset_nhds_zero hnhds
  let K := Classical.choose hex
  have hK : IsCompact K := (Classical.choose_spec hex).1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ε := Classical.choose (Classical.choose_spec hex).2
  have hε : 0 < ε := (Classical.choose_spec (Classical.choose_spec hex).2).1
  have hsub := (Classical.choose_spec (Classical.choose_spec hex).2).2
  have hbnd : ∀ f : C(Z, ℝ), |Λ f| ≤ (1 / ε) * ‖f.restrict K‖ :=
    c0_dual_bound_of_compactOpenBall hK hε Λ fun f hf ↦ (hsub hf).le
  have hex_rad := exists_compact_radon_of_bound hK (by positivity) Λ.toLinearMap hbnd
  ⟨CompactlySupportedRadonMeasure.ofCompactRadon hK
      (Classical.choose hex_rad) (Classical.choose_spec hex_rad).1,
    (Classical.choose_spec hex_rad).2.2⟩

private def fromCkDual [T35Space Z] (Λ : CkDual Z) : CompactlySupportedRadonMeasure Z :=
  (fromCkDualSpec Λ).1

private theorem measurePairing_fromCkDual [T35Space Z] (Λ : CkDual Z) (f : C(Z, ℝ)) :
    measurePairing (fromCkDual Λ) f = Λ f :=
  (fromCkDualSpec Λ).2 f

/-- **Riesz–Markov–Kakutani representation of $C_k(Z)'$** (Jarchow Cor. 7.6.5(a)): for every
Tychonoff space $Z$, the continuous dual $C_k(Z)'$ is linearly isomorphic to $M_c(Z)$. -/
def rieszDualCkEquiv [T35Space Z] : CkDual Z ≃ₗ[ℝ] CompactlySupportedRadonMeasure Z :=
  LinearEquiv.ofBijective
    { toFun := fromCkDual
      map_add' := fun Λ₁ Λ₂ ↦ toCkDual_injective (ContinuousLinearMap.ext fun f ↦ by
        simp only [toCkDual_apply, measurePairing_fromCkDual, measurePairing_add_left]
        rfl)
      map_smul' := fun c Λ ↦ toCkDual_injective (ContinuousLinearMap.ext fun f ↦ by
        simp only [toCkDual_apply, measurePairing_fromCkDual, measurePairing_smul_left,
          RingHom.id_apply]
        rfl) }
    ⟨fun Λ₁ Λ₂ h ↦ ContinuousLinearMap.ext fun f ↦ by
        have h1 := congrArg (fun μ : CompactlySupportedRadonMeasure Z ↦ measurePairing μ f) h
        simp only [LinearMap.coe_mk, AddHom.coe_mk, measurePairing_fromCkDual] at h1
        exact h1,
      fun μ ↦ ⟨toCkDual μ, toCkDual_injective (ContinuousLinearMap.ext fun f ↦ by
        simp only [toCkDual_apply, LinearMap.coe_mk, AddHom.coe_mk, measurePairing_fromCkDual])⟩⟩

@[simp] theorem rieszDualCkEquiv_apply_measurePairing [T35Space Z] (Λ : CkDual Z) (f : C(Z, ℝ)) :
    measurePairing (rieszDualCkEquiv Λ) f = Λ f := measurePairing_fromCkDual Λ f

@[simp] theorem rieszDualCkEquiv_symm_apply [T35Space Z]
    (μ : CompactlySupportedRadonMeasure Z) (f : C(Z, ℝ)) :
    rieszDualCkEquiv.symm μ f = measurePairing μ f := by
  conv_rhs => rw [← (rieszDualCkEquiv (Z := Z)).apply_symm_apply μ]
  exact (rieszDualCkEquiv_apply_measurePairing (rieszDualCkEquiv.symm μ) f).symm

/-- The canonical evaluation map $M_c(Z) \to \mathbb{R}^{C(Z, \mathbb{R})}$ is a topological
embedding for the weak$^*$ topology on any Tychonoff space $Z$. -/
theorem weakStar_isEmbedding [T35Space Z] :
    IsEmbedding (fun μ : CompactlySupportedRadonMeasure Z ↦ fun f : C(Z, ℝ) ↦
      measurePairing μ f) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ toCkDual_injective (ContinuousLinearMap.ext fun f ↦ congrFun h f)⟩

/-- **Weak$^*$ compactness of $B_{C(K)^*}$** (Banach–Alaoglu): for every compact subset
$K \subseteq Z$ of a Tychonoff space $Z$, the set
$B_{C(K)^*} = \{\mu \in M_c(Z) : \mathrm{supp}(\mu) \subseteq K \text{ and } \|\mu\| \le 1\}$
is compact in the weak$^*$ topology. -/
theorem isCompact_compactUnitBall [T35Space Z] {K : Set Z} (hK : IsCompact K) :
    IsCompact (compactUnitBall Z K) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Φ : CompactlySupportedRadonMeasure Z → (C(Z, ℝ) → ℝ) := fun μ f ↦ measurePairing μ f
  rw [(weakStar_isEmbedding (Z := Z)).isCompact_iff]
  let B : Set (C(Z, ℝ) → ℝ) :=
    Set.pi Set.univ fun f : C(Z, ℝ) ↦ Set.Icc (-‖f.restrict K‖) ‖f.restrict K‖
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : Φ '' compactUnitBall Z K ⊆ B := by
    rintro _ ⟨μ, ⟨hsupp, hnorm⟩, rfl⟩ f _
    exact abs_le.mp ((abs_measurePairing_le hK hsupp f).trans
      (mul_le_of_le_one_left (norm_nonneg _) hnorm))
  have hclosed : IsClosed (Φ '' compactUnitBall Z K) := by
    rw [← closure_eq_iff_isClosed]
    refine subset_antisymm (fun ψ hψ ↦ ?_) subset_closure
    have hmemB : ψ ∈ B := hB_comp.isClosed.closure_subset_iff.mpr hsub hψ
    let ψ_lin : C(Z, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := ψ
        map_add' := fun f₁ f₂ ↦ (isClosed_eq (continuous_apply (f₁ + f₂))
          ((continuous_apply f₁).add (continuous_apply f₂))).closure_subset_iff.mpr
          (by rintro _ ⟨μ, _, rfl⟩; exact measurePairing_add_right μ f₁ f₂) hψ
        map_smul' := fun c f ↦ (isClosed_eq (continuous_apply (c • f))
          (continuous_const.mul (continuous_apply f))).closure_subset_iff.mpr
          (by rintro _ ⟨μ, _, rfl⟩; exact measurePairing_smul_right μ c f) hψ }
    have hbound : ∀ f : C(Z, ℝ), |ψ_lin f| ≤ 1 * ‖f.restrict K‖ := fun f ↦ by
      rw [one_mul, abs_le]; exact hmemB f (mem_univ f)
    obtain ⟨ν, hν, hνnorm, hνpair⟩ := exists_compact_radon_of_bound hK zero_le_one ψ_lin hbound
    refine ⟨CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν,
      ⟨supportedIn_ofCompactRadon hK ν hν, ?_⟩, funext fun f ↦ hνpair f⟩
    rwa [tvNorm_ofCompactRadon]
  exact hB_comp.of_isClosed_subset hclosed hsub

/-- **Polar identity** (`\label{t:lcs-Z-kR}`, equation after `\label{equ:p:lcs-Z-kR-1}`): for every
compact subset $K \subseteq Z$ of a Tychonoff space $Z$ and $\varepsilon > 0$, the polar
$[K; \varepsilon]^\circ$ in $M_c(Z)$ coincides with
$\{\mu \in M_c(Z) : \mathrm{supp}(\mu) \subseteq K \text{ and } \|\mu\| \le 1/\varepsilon\}$. -/
theorem polar_compactOpenBall_eq [T35Space Z] {K : Set Z} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    {μ : CompactlySupportedRadonMeasure Z |
        ∀ f ∈ compactOpenBall Z K ε, |measurePairing μ f| ≤ 1} =
      {μ : CompactlySupportedRadonMeasure Z | SupportedIn μ K ∧ tvNorm μ ≤ 1 / ε} := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  ext μ; simp only [mem_ofPred_eq]; constructor
  · intro hpol
    have hsupp : SupportedIn μ K := by
      let _ : MeasurableSpace Z := borel Z
      have hBorelZ : BorelSpace Z := ⟨rfl⟩
      let posZ := μ.toSignedMeasure.toJordanDecomposition.posPart
      let negZ := μ.toSignedMeasure.toJordanDecomposition.negPart
      obtain ⟨I, hI, hIpos, hIneg⟩ := μ.toSignedMeasure.toJordanDecomposition.mutuallySingular
      have hKc : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
      have hex_half (ρ : Measure Z) [IsFiniteMeasure ρ] (hρ : ρ.InnerRegularCompactLTTop)
          (A : Set Z) (hA : MeasurableSet A) :
          ∃ C : Set Z, C ⊆ A ∧ IsCompact C ∧ (ρ.real A = 0 ∨ ρ.real A < 2 * ρ.real C) := by
        by_cases h0 : ρ A = 0
        · exact ⟨∅, empty_subset _, isCompact_empty, Or.inl (by simp [measureReal_def, h0])⟩
        · have hlt : ρ A < ⊤ := measure_lt_top ρ A
          obtain ⟨C, hCA, hCc, hCm⟩ :=
            hρ.innerRegular ⟨hA, hlt.ne⟩ (ρ A / 2) (ENNReal.half_lt_self h0 hlt.ne)
          refine ⟨C, hCA, hCc, Or.inr ?_⟩
          have h1 : (ρ A / 2).toReal < ρ.real C :=
            (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top hlt.ne (by norm_num))
              (measure_ne_top ρ C)).mpr hCm
          rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ← measureReal_def] at h1; linarith
      let A₁ : Set Z := Kᶜ ∩ Iᶜ
      let A₂ : Set Z := Kᶜ ∩ I
      obtain ⟨C₁, hC₁A, hC₁c, hC₁_half⟩ := hex_half posZ μ.isRegular.1 A₁ (hKc.inter hI.compl)
      obtain ⟨C₂, hC₂A, hC₂c, hC₂_half⟩ := hex_half negZ μ.isRegular.2 A₂ (hKc.inter hI)
      have hC₁K : Disjoint C₁ K := disjoint_compl_left.mono_left (hC₁A.trans inter_subset_left)
      have hC₂K : Disjoint C₂ K := disjoint_compl_left.mono_left (hC₂A.trans inter_subset_left)
      have hC₁₂ : Disjoint C₁ C₂ :=
        disjoint_compl_left.mono (hC₁A.trans inter_subset_right) (hC₂A.trans inter_subset_right)
      obtain ⟨f₁, hf₁K, hf₁C₁, hf₁01⟩ := exists_stoneCech_urysohn (hK.union hC₂c) hC₁c
        (disjoint_union_left.mpr ⟨hC₁K.symm, hC₁₂.symm⟩)
      obtain ⟨f₂, hf₂K, hf₂C₂, hf₂01⟩ := exists_stoneCech_urysohn (hK.union hC₁c) hC₂c
        (disjoint_union_left.mpr ⟨hC₂K.symm, hC₁₂⟩)
      let f : C(Z, ℝ) := f₁ - f₂
      have hfK : ∀ x ∈ K, f x = 0 := fun x hx ↦ by
        simp [f, hf₁K x (Or.inl hx), hf₂K x (Or.inl hx)]
      have hpair0 : measurePairing μ f = 0 := by
        refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _))
        let M : ℝ := δ⁻¹ + 1
        have hM : 0 < M := by positivity
        have h1 := hpol (M • f) fun x hx ↦ by
          simp [ContinuousMap.smul_apply, smul_eq_mul, hfK x hx, hε]
        rw [measurePairing_smul_right, abs_mul, abs_of_pos hM] at h1
        have hle1 : |measurePairing μ f| ≤ M⁻¹ := by
          rw [← mul_one M⁻¹]
          calc |measurePairing μ f| = M⁻¹ * (M * |measurePairing μ f|) := by field_simp [hM.ne']
            _ ≤ M⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM.le)
        linarith [(inv_le_comm₀ hM hδ).mpr (by linarith : δ⁻¹ ≤ M)]
      have hint (ρ : Measure Z) [IsFiniteMeasure ρ] : Integrable f ρ :=
        Integrable.of_bound f.continuous.borel_measurable.aestronglyMeasurable 2
          (.of_forall fun x ↦ by
            have h1 := hf₁01 x; have h2 := hf₂01 x
            simp only [f, ContinuousMap.sub_apply, Real.norm_eq_abs, abs_le]
            constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
      have hp_lb : 2 * posZ.real C₁ - posZ.real A₁ ≤ ∫ x, f x ∂posZ := by
        have hA₁_eq : ∫ x in A₁, f x ∂posZ = ∫ x, f x ∂posZ := by
          refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
          have hcompl : A₁ᶜ = K ∪ I := by dsimp only [A₁]; simp
          filter_upwards [compl_mem_ae_iff.mpr hIpos] with x hxI hxnotA₁
          have hxKI : x ∈ K ∪ I := by rw [← hcompl]; exact hxnotA₁
          rcases hxKI with hxK | hxI'
          · exact hfK x hxK
          · exact False.elim (hxI hxI')
        have hsplit_int : ∫ x in A₁, f x ∂posZ =
            ∫ x in C₁, f x ∂posZ + ∫ x in A₁ \ C₁, f x ∂posZ := by
          rw [setIntegral_sdiff hC₁c.isClosed.measurableSet (hint posZ).integrableOn hC₁A]; ring
        rw [← hA₁_eq, hsplit_int]
        have hC₁_val : ∫ x in C₁, f x ∂posZ = posZ.real C₁ := by
          rw [setIntegral_congr_fun (f := ⇑f) (g := fun _ ↦ (1 : ℝ))
            hC₁c.isClosed.measurableSet fun x hx ↦ by
              simp [f, hf₁C₁ x hx, hf₂K x (Or.inr hx)],
            setIntegral_const, smul_eq_mul, mul_one]
        have hdiff_val : -(posZ.real (A₁ \ C₁)) ≤ ∫ x in A₁ \ C₁, f x ∂posZ := by
          have hle : ∫ x in A₁ \ C₁, (-1 : ℝ) ∂posZ ≤ ∫ x in A₁ \ C₁, f x ∂posZ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top posZ _))
              (hint posZ).integrableOn ((hKc.inter hI.compl).diff hC₁c.isClosed.measurableSet)
              fun x _ ↦ by
                simp only [f, ContinuousMap.sub_apply]; linarith [(hf₁01 x).1, (hf₂01 x).2]
          rwa [setIntegral_const, smul_eq_mul, mul_neg_one] at hle
        have hsplit_r : posZ.real A₁ = posZ.real C₁ + posZ.real (A₁ \ C₁) := by
          have hu := measureReal_union (μ := posZ) (s₁ := A₁ \ C₁) (s₂ := C₁)
            disjoint_sdiff_self_left hC₁c.isClosed.measurableSet
          rwa [sdiff_union_of_subset hC₁A, add_comm] at hu
        linarith
      have hn_ub : ∫ x, f x ∂negZ ≤ negZ.real A₂ - 2 * negZ.real C₂ := by
        have hA₂_eq : ∫ x in A₂, f x ∂negZ = ∫ x, f x ∂negZ := by
          refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
          have hcompl : A₂ᶜ = K ∪ Iᶜ := by dsimp only [A₂]; simp
          filter_upwards [compl_mem_ae_iff.mpr hIneg] with x hxIc hxnotA₂
          have hxKIc : x ∈ K ∪ Iᶜ := by rw [← hcompl]; exact hxnotA₂
          rcases hxKIc with hxK | hxIc'
          · exact hfK x hxK
          · exact False.elim (hxIc hxIc')
        have hsplit_int : ∫ x in A₂, f x ∂negZ =
            ∫ x in C₂, f x ∂negZ + ∫ x in A₂ \ C₂, f x ∂negZ := by
          rw [setIntegral_sdiff hC₂c.isClosed.measurableSet (hint negZ).integrableOn hC₂A]; ring
        rw [← hA₂_eq, hsplit_int]
        have hC₂_val : ∫ x in C₂, f x ∂negZ = -negZ.real C₂ := by
          rw [setIntegral_congr_fun (f := ⇑f) (g := fun _ ↦ (-1 : ℝ))
            hC₂c.isClosed.measurableSet fun x hx ↦ by
              simp [f, hf₁K x (Or.inr hx), hf₂C₂ x hx],
            setIntegral_const, smul_eq_mul, mul_neg_one]
        have hdiff_val : ∫ x in A₂ \ C₂, f x ∂negZ ≤ negZ.real (A₂ \ C₂) := by
          have hle : ∫ x in A₂ \ C₂, f x ∂negZ ≤ ∫ x in A₂ \ C₂, (1 : ℝ) ∂negZ :=
            setIntegral_mono_on (hint negZ).integrableOn
              (integrableOn_const (hs := measure_ne_top negZ _))
              ((hKc.inter hI).diff hC₂c.isClosed.measurableSet)
              fun x _ ↦ by
                simp only [f, ContinuousMap.sub_apply]; linarith [(hf₁01 x).2, (hf₂01 x).1]
          rwa [setIntegral_const, smul_eq_mul, mul_one] at hle
        have hsplit_r : negZ.real A₂ = negZ.real C₂ + negZ.real (A₂ \ C₂) := by
          have hu := measureReal_union (μ := negZ) (s₁ := A₂ \ C₂) (s₂ := C₂)
            disjoint_sdiff_self_left hC₂c.isClosed.measurableSet
          rwa [sdiff_union_of_subset hC₂A, add_comm] at hu
        linarith
      rw [measurePairing_def] at hpair0
      dsimp only at hpair0
      change ∫ x, f x ∂posZ - ∫ x, f x ∂negZ = 0 at hpair0
      have hC₁_le : posZ.real A₁ ≤ 2 * posZ.real C₁ :=
        hC₁_half.elim (fun h0 ↦ by simp [h0, measureReal_nonneg]) le_of_lt
      have hC₂_le : negZ.real A₂ ≤ 2 * negZ.real C₂ :=
        hC₂_half.elim (fun h0 ↦ by simp [h0, measureReal_nonneg]) le_of_lt
      have hA₁_zero : posZ A₁ = 0 := by
        rw [← measureReal_eq_zero_iff (measure_ne_top posZ A₁)]
        rcases hC₁_half with h0 | hlt
        · exact h0
        · exfalso; linarith
      have hA₂_zero : negZ A₂ = 0 := by
        rw [← measureReal_eq_zero_iff (measure_ne_top negZ A₂)]
        rcases hC₂_half with h0 | hlt
        · exact h0
        · exfalso; linarith
      have hposKc : posZ Kᶜ = 0 := by
        rw [← inter_union_compl Kᶜ I,
          measure_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
            (hKc.inter hI.compl), measure_mono_null inter_subset_right hIpos, hA₁_zero, zero_add]
      have hnegKc : negZ Kᶜ = 0 := by
        rw [← inter_union_compl Kᶜ I,
          measure_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
            (hKc.inter hI.compl), hA₂_zero, measure_mono_null inter_subset_right hIneg, zero_add]
      rw [supportedIn_iff]
      intro S hS hdisj
      rw [← μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition]
      change (posZ.toSignedMeasure - negZ.toSignedMeasure) S = 0
      rw [sub_apply, Measure.toSignedMeasure_apply_measurable hS,
        Measure.toSignedMeasure_apply_measurable hS, measureReal_def, measureReal_def,
        measure_mono_null hdisj.subset_compl_right hposKc,
        measure_mono_null hdisj.subset_compl_right hnegKc]
      simp
    refine ⟨hsupp, ?_⟩
    obtain ⟨ν, hν, rfl⟩ := (supportedIn_iff_exists_ofCompactRadon hK).mp hsupp
    rw [tvNorm_ofCompactRadon]
    let _ : MeasurableSpace Z := borel Z
    have hBorelK : @BorelSpace K _ (borelSub Z K) := ⟨borel_comap.symm⟩
    have hp : ν.toSignedMeasure.toJordanDecomposition.posPart.InnerRegularCompactLTTop := hν.1
    have hn : ν.toSignedMeasure.toJordanDecomposition.negPart.InnerRegularCompactLTTop := hν.2
    rw [RadonSignedMeasure.norm_def, ← ν.toSignedMeasure.norm_toC0DualCLM]
    let emb : C(K, ℝ) ≃ₗᵢ[ℝ] C₀(K, ℝ) :=
      { toFun := fun g ↦ ⟨g, (HasCompactSupport.of_compactSpace g).is_zero_at_infty⟩
        invFun := fun g ↦ g.toContinuousMap
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun g ↦ by rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; rfl }
    rw [← ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ emb]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
    obtain ⟨f, hf⟩ := exists_stoneCech_extension hK g
    have hf' : ∀ k : K, f k.1 = g k := fun k ↦ congrFun (congrArg DFunLike.coe hf) k
    have hpair : (ν.toSignedMeasure.toC0DualCLM.comp (emb : C(K, ℝ) →L[ℝ] C₀(K, ℝ))) g =
        measurePairing (CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν) f := by
      rw [measurePairing_ofCompactRadon]; simp_rw [hf']; rfl
    rw [Real.norm_eq_abs, hpair]
    simpa [hf, toCkDual_apply] using
      c0_dual_bound_of_compactOpenBall hK hε (toCkDual _) (fun f' hf' ↦ hpol f' hf') f
  · rintro ⟨hsupp, hnorm⟩ f hf
    have hfnorm : ‖f.restrict K‖ ≤ ε := by
      rw [ContinuousMap.norm_le _ hε.le]
      intro k; rw [Real.norm_eq_abs]; exact (hf k.1 k.2).le
    calc |measurePairing μ f| ≤ tvNorm μ * ‖f.restrict K‖ := abs_measurePairing_le hK hsupp f
      _ ≤ (1 / ε) * ε := mul_le_mul hnorm hfnorm (norm_nonneg _) (by positivity)
      _ = 1 := one_div_mul_cancel hε.ne'

/-- Polar identity on $C_k(Z)'$ via `rieszDualCkEquiv`. -/
theorem polar_compactOpenBall_ckDual_eq [T35Space Z] {K : Set Z} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    {Λ : CkDual Z | ∀ f ∈ compactOpenBall Z K ε, |Λ f| ≤ 1} =
      rieszDualCkEquiv ⁻¹'
        {μ : CompactlySupportedRadonMeasure Z | SupportedIn μ K ∧ tvNorm μ ≤ 1 / ε} := by
  ext Λ
  simp only [mem_ofPred_eq, mem_preimage, ← polar_compactOpenBall_eq hK hε,
    rieszDualCkEquiv_apply_measurePairing]

end RieszDualityAndPolars

/-! ### 2. $\gamma$-Continuity, Grothendieck's Completeness Theorem, and Theorem `t_lcs_Z_kR` -/

section GammaContinuityAndMainTheorem

variable {Z : Type*} [TopologicalSpace Z]

/-- An equicontinuous weak$^*$-closed disk $D \subseteq M_c(Z)$ with respect to the dual pair
$(C_k(Z), M_c(Z))$. -/
def IsEquicontinuousWeakStarClosedDisk [T2Space Z] (D : Set (CompactlySupportedRadonMeasure Z)) :
    Prop :=
  (∃ U ∈ @nhds C(Z, ℝ) ContinuousMap.compactOpen 0,
    ∀ μ ∈ D, ∀ f ∈ U, |measurePairing μ f| ≤ 1) ∧
  IsClosed D ∧ Convex ℝ D ∧ Balanced ℝ D

/-- A linear form $\chi : M_c(Z) \to_{\mathbb{R}} \mathbb{R}$ is *$\gamma$-continuous* if its
restriction $\chi|_D$ to every equicontinuous weak$^*$-closed disk $D \subseteq M_c(Z)$ is
weak$^*$-continuous. -/
def IsGammaContinuous [T2Space Z] (χ : CompactlySupportedRadonMeasure Z →ₗ[ℝ] ℝ) : Prop :=
  ∀ D : Set (CompactlySupportedRadonMeasure Z),
    IsEquicontinuousWeakStarClosedDisk D → ContinuousOn χ D

/-- Equivalence between $\gamma$-continuity of $\chi$ on $M_c(Z)$ and weak$^*$-continuity of
$\chi|_{B_{C(K)^*}}$ for every compact $K \subseteq Z$ (proof of `\label{t:lcs-Z-kR}`). -/
theorem isGammaContinuous_iff_continuousOn_compactUnitBall [T35Space Z]
    (χ : CompactlySupportedRadonMeasure Z →ₗ[ℝ] ℝ) :
    IsGammaContinuous χ ↔
      ∀ K : Set Z, IsCompact K → ContinuousOn χ (compactUnitBall Z K) := by
  constructor
  · intro hγ K hK
    refine hγ (compactUnitBall Z K) ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨compactOpenBall Z K 1, compactOpenBall_mem_nhds_zero hK zero_lt_one, ?_⟩
      intro μ hμ f hf
      have hpol : μ ∈ {ν : CompactlySupportedRadonMeasure Z |
          ∀ g ∈ compactOpenBall Z K 1, |measurePairing ν g| ≤ 1} := by
        rw [polar_compactOpenBall_eq hK zero_lt_one]; simpa [compactUnitBall] using hμ
      exact hpol f hf
    · have : T2Space (CompactlySupportedRadonMeasure Z) := (weakStar_isEmbedding (Z := Z)).t2Space
      exact (isCompact_compactUnitBall hK).isClosed
    · intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
      refine ⟨(hμ₁.1.smul a).add (hμ₂.1.smul b), ?_⟩
      calc tvNorm (a • μ₁ + b • μ₂) ≤ tvNorm (a • μ₁) + tvNorm (b • μ₂) := tvNorm_add_le _ _
        _ = |a| * tvNorm μ₁ + |b| * tvNorm μ₂ := by rw [tvNorm_smul, tvNorm_smul]
        _ = a * tvNorm μ₁ + b * tvNorm μ₂ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hμ₁.2 ha)
            (mul_le_mul_of_nonneg_left hμ₂.2 hb)
        _ = 1 := by linarith
    · rintro a ha _ ⟨μ, hμ, rfl⟩
      refine ⟨hμ.1.smul a, ?_⟩
      rw [tvNorm_smul]
      calc ‖a‖ * tvNorm μ ≤ 1 * 1 := mul_le_mul ha hμ.2 (tvNorm_nonneg μ) zero_le_one
        _ = 1 := mul_one 1
  · intro hunit D ⟨⟨U, hU, hD_pol⟩, _, _, _⟩
    obtain ⟨K, hK, ε, hε, hball⟩ := exists_compactOpenBall_subset_nhds_zero hU
    have hD_sub : D ⊆ {μ : CompactlySupportedRadonMeasure Z |
        SupportedIn μ K ∧ tvNorm μ ≤ 1 / ε} := by
      rw [← polar_compactOpenBall_eq hK hε]
      exact fun μ hμ f hf ↦ hD_pol μ hμ f (hball hf)
    have hscale_cont : Continuous (fun μ : CompactlySupportedRadonMeasure Z ↦ ε • μ) := by
      rw [weakStarTopology, continuous_induced_rng]
      refine continuous_pi_iff.mpr fun f ↦ ?_
      have heq : (fun a : CompactlySupportedRadonMeasure Z ↦
          ((fun μ g ↦ measurePairing μ g) ∘ fun μ ↦ ε • μ) a f) =
          fun μ ↦ ε * measurePairing μ f := funext fun μ ↦ measurePairing_smul_left ε μ f
      rw [heq]; exact continuous_const.mul (continuous_eval_weakStar f)
    have hmaps : MapsTo (fun μ : CompactlySupportedRadonMeasure Z ↦ ε • μ) D
        (compactUnitBall Z K) := by
      intro μ hμ; obtain ⟨hsupp, hnorm⟩ := hD_sub hμ
      refine ⟨hsupp.smul ε, ?_⟩
      rw [tvNorm_smul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left hnorm hε.le).trans_eq (mul_one_div_cancel hε.ne')
    exact (continuousOn_const.mul ((hunit K hK).comp hscale_cont.continuousOn hmaps)).congr
      fun μ _ ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, map_smul, smul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

/-- Every continuous linear functional on $\mathbb{R}^\iota$ is a finite linear combination of
coordinate evaluations. -/
private theorem strongDual_pi_real_representation {ι : Type*} [DecidableEq ι]
    (Λ : StrongDual ℝ (ι → ℝ)) :
    ∃ F : Finset ι, ∀ ψ : ι → ℝ, Λ ψ = ∑ i ∈ F, ψ i * Λ (Pi.single i 1) := by
  have hcont0 : ContinuousAt Λ (0 : ι → ℝ) := Λ.continuous.continuousAt
  have hnhds : {ψ : ι → ℝ | |Λ ψ| < 1} ∈ 𝓝 (0 : ι → ℝ) := by
    filter_upwards [hcont0.preimage_mem_nhds (Metric.ball_mem_nhds (Λ 0) zero_lt_one)] with ψ hψ
    simpa [Real.dist_eq] using hψ
  rw [nhds_pi, Filter.mem_pi] at hnhds
  obtain ⟨I, hIfin, t, ht_nhds, ht_sub⟩ := hnhds
  let F : Finset ι := hIfin.toFinset
  refine ⟨F, fun ψ ↦ ?_⟩
  let r : ι → ℝ := ψ - ∑ i ∈ F, Pi.single i (ψ i)
  have hΛr : Λ r = 0 := by
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _))
    let M : ℝ := δ⁻¹ + 1
    have hM : 0 < M := by positivity
    have hmem : M • r ∈ {φ : ι → ℝ | |Λ φ| < 1} := ht_sub fun i hi ↦ by
      have hiF : i ∈ F := hIfin.mem_toFinset.mpr hi
      have hri : (M • r) i = 0 := by simp [r, Finset.sum_apply, Pi.single_apply, hiF]
      rw [hri]; exact mem_of_mem_nhds (ht_nhds i)
    have h1 : |Λ (M • r)| ≤ 1 := (show |Λ (M • r)| < 1 from hmem).le
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hM] at h1
    have hle1 : |Λ r| ≤ M⁻¹ := by
      rw [← mul_one M⁻¹]
      calc |Λ r| = M⁻¹ * (M * |Λ r|) := by field_simp [hM.ne']
        _ ≤ M⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM.le)
    linarith [(inv_le_comm₀ hM hδ).mpr (by linarith : δ⁻¹ ≤ M)]
  conv_lhs => rw [show ψ = r + ∑ i ∈ F, Pi.single i (ψ i) from (sub_add_cancel _ _).symm]
  rw [map_add, hΛr, zero_add, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsingle : Pi.single i (ψ i) = ψ i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  rw [hsingle, map_smul, smul_eq_mul]

/-- Any linear form on $M_c(Z)$ ($Z$ Tychonoff $k_{\mathbb{R}}$-space) that is weak$^*$-continuous
on every $B_{C(K)^*}$ is represented by a continuous function $f \in C(Z, \mathbb{R})$. -/
theorem exists_measurePairing_eq_of_isKRSpace [T35Space Z] (hZ : IsKRSpace Z)
    (χ : CompactlySupportedRadonMeasure Z →ₗ[ℝ] ℝ)
    (hχ : ∀ K : Set Z, IsCompact K → ContinuousOn χ (compactUnitBall Z K)) :
    ∃ f : C(Z, ℝ), ∀ μ : CompactlySupportedRadonMeasure Z, χ μ = measurePairing μ f := by
  classical
  let f_raw : Z → ℝ := fun x ↦ χ (diracCompact x)
  have hf_kcont : IsKContinuous f_raw := by
    rw [isKContinuous_iff_continuous_domRestrict]
    intro K hK
    let δK : K → CompactlySupportedRadonMeasure Z := fun k ↦ diracCompact k.1
    have hδK_cont : Continuous δK := by
      rw [weakStarTopology, continuous_induced_rng]
      refine continuous_pi_iff.mpr fun g ↦ ?_
      have heq : (fun a : K ↦ ((fun μ f ↦ measurePairing μ f) ∘ δK) a g) = fun k : K ↦ g k.1 :=
        funext fun k ↦ measurePairing_diracCompact k.1 g
      rw [heq]; exact g.continuous.comp continuous_subtype_val
    have hδK_maps : MapsTo δK univ (compactUnitBall Z K) := fun k _ ↦ by
      refine ⟨(supportedIn_diracCompact_singleton k.1).mono (singleton_subset_iff.mpr k.2), ?_⟩
      rw [tvNorm_diracCompact]
    exact (hχ K hK).comp_continuous hδK_cont fun k ↦ hδK_maps (mem_univ k)
  let f₀ : C(Z, ℝ) := ⟨f_raw, hZ.continuous_of_isKContinuous hf_kcont⟩
  refine ⟨f₀, fun μ ↦ ?_⟩
  let χ₀ : CompactlySupportedRadonMeasure Z →ₗ[ℝ] ℝ :=
    χ - { toFun := fun ν ↦ measurePairing ν f₀
          map_add' := fun ν₁ ν₂ ↦ measurePairing_add_left ν₁ ν₂ f₀
          map_smul' := fun c ν ↦ by simpa [RingHom.id_apply] using measurePairing_smul_left c ν f₀ }
  suffices hzero : χ₀ μ = 0 from sub_eq_zero.mp hzero
  have hχ₀_dirac : ∀ x : Z, χ₀ (diracCompact x) = 0 := fun x ↦ by
    change χ (diracCompact x) - measurePairing (diracCompact x) f₀ = 0
    rw [measurePairing_diracCompact]; exact sub_self _
  have hχ₀_unit : ∀ K : Set Z, IsCompact K → ContinuousOn χ₀ (compactUnitBall Z K) := fun K hK ↦
    (hχ K hK).sub (continuous_eval_weakStar f₀).continuousOn
  obtain ⟨K, hK, hsupp⟩ := μ.exists_supportedIn
  let r : ℝ := max (tvNorm μ) 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let μ' : CompactlySupportedRadonMeasure Z := r⁻¹ • μ
  have hμ'_mem : μ' ∈ compactUnitBall Z K := by
    refine ⟨hsupp.smul r⁻¹, ?_⟩
    rw [tvNorm_smul, abs_of_pos (inv_pos.mpr hr_pos)]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans_eq
      (inv_mul_cancel₀ hr_pos.ne')
  suffices hμ'_zero : χ₀ μ' = 0 by
    rw [show μ = r • μ' by simp [μ', smul_smul, mul_inv_cancel₀ hr_pos.ne'], map_smul,
      hμ'_zero, smul_zero]
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let E := C(Z, ℝ) → ℝ
  let Φ : CompactlySupportedRadonMeasure Z →ₗ[ℝ] E :=
    { toFun := fun ν g ↦ measurePairing ν g
      map_add' := fun ν₁ ν₂ ↦ funext fun g ↦ measurePairing_add_left ν₁ ν₂ g
      map_smul' := fun c ν ↦ funext fun g ↦ measurePairing_smul_left c ν g }
  let B_img : Set E := Φ '' compactUnitBall Z K
  have hB_closed : IsClosed B_img := by
    have h := isCompact_compactUnitBall (Z := Z) hK
    rw [(weakStar_isEmbedding (Z := Z)).isCompact_iff] at h
    exact h.isClosed
  let ψ_val : E → ℝ := fun ψ ↦
    if h : ∃ ν ∈ compactUnitBall Z K, Φ ν = ψ then χ₀ (Classical.choose h) else 0
  have hψ_val_eq : ∀ ν ∈ compactUnitBall Z K, ψ_val (Φ ν) = χ₀ ν := fun ν hν ↦ by
    have hex : ∃ ν' ∈ compactUnitBall Z K, Φ ν' = Φ ν := ⟨ν, hν, rfl⟩
    dsimp only [ψ_val]; simp only [hex, ↓reduceDIte]
    exact congrArg χ₀ ((weakStar_isEmbedding (Z := Z)).injective (Classical.choose_spec hex).2)
  have hψ_cont : ContinuousOn ψ_val B_img := by
    have hemb : IsEmbedding Φ := weakStar_isEmbedding (Z := Z)
    let e : compactUnitBall Z K → B_img := fun ν ↦ ⟨Φ ν.1, mem_image_of_mem Φ ν.2⟩
    have he_ind : IsInducing e :=
      IsInducing.subtypeVal.of_comp_iff.mp (hemb.isInducing.comp IsInducing.subtypeVal)
    have hsurj : Function.Surjective e := fun ⟨_, ν, hν, rfl⟩ ↦ ⟨⟨ν, hν⟩, rfl⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp_eq : B_img.domRestrict ψ_val ∘ e = (compactUnitBall Z K).domRestrict χ₀ :=
      funext fun ν ↦ hψ_val_eq ν.1 ν.2
    have h1 : Continuous (B_img.domRestrict ψ_val ∘ e) := by
      rw [hcomp_eq]; exact continuousOn_iff_continuous_domRestrict.mp (hχ₀_unit K hK)
    refine continuous_def.mpr fun U hU ↦ ?_
    have hpre : IsOpen (e ⁻¹' ((B_img.domRestrict ψ_val) ⁻¹' U)) :=
      h1.isOpen_preimage U hU
    rw [he_ind.eq_induced, isOpen_induced_iff] at hpre
    obtain ⟨V, hV, hVU⟩ := hpre
    have heq : (B_img.domRestrict ψ_val) ⁻¹' U = V := Set.ext fun y ↦
      ⟨fun hy ↦ by
         obtain ⟨x, rfl⟩ := hsurj y
         have hx : x ∈ e ⁻¹' ((B_img.domRestrict ψ_val) ⁻¹' U) := hy
         rw [← hVU] at hx; exact hx,
       fun hyV ↦ by
         obtain ⟨x, rfl⟩ := hsurj y
         have hx : x ∈ e ⁻¹' V := hyV
         rw [hVU] at hx; exact hx⟩
    rwa [heq]
  let Z₀ : Set E := {ψ ∈ B_img | ψ_val ψ = 0}
  have hZ₀_closed : IsClosed Z₀ :=
    hψ_cont.preimage_isClosed_of_isClosed hB_closed isClosed_singleton
  let A : Set E := {ψ : E | ∃ (s : Finset K) (c : K → ℝ),
    (∑ k ∈ s, |c k|) ≤ 1 ∧ ψ = ∑ k ∈ s, c k • Φ (diracCompact k.1)}
  have hA_conv : Convex ℝ A := by
    rintro _ ⟨s₁, c₁, hc₁, rfl⟩ _ ⟨s₂, c₂, hc₂, rfl⟩ a b ha hb hab
    let s := s₁ ∪ s₂
    let c : K → ℝ := fun k ↦
      a * (if k ∈ s₁ then c₁ k else 0) + b * (if k ∈ s₂ then c₂ k else 0)
    have hsum_sub (s' : Finset K) (hsub : s' ⊆ s) (c' : K → ℝ) :
        ∑ k ∈ s, |if k ∈ s' then c' k else 0| = ∑ k ∈ s', |c' k| := by
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      · intro k _ hk; simp [hk]
    have hvec_sub (s' : Finset K) (hsub : s' ⊆ s) (c' : K → ℝ) :
        ∑ k ∈ s, (if k ∈ s' then c' k else 0) • Φ (diracCompact k.1) =
          ∑ k ∈ s', c' k • Φ (diracCompact k.1) := by
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      · intro k _ hk; simp [hk]
    refine ⟨s, c, ?_, ?_⟩
    · calc ∑ k ∈ s, |c k| ≤ ∑ k ∈ s,
            (a * |if k ∈ s₁ then c₁ k else 0| + b * |if k ∈ s₂ then c₂ k else 0|) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              calc |c k| ≤ |a * (if k ∈ s₁ then c₁ k else 0)| +
                      |b * (if k ∈ s₂ then c₂ k else 0)| := abs_add_le _ _
                _ = a * |if k ∈ s₁ then c₁ k else 0| +
                      b * |if k ∈ s₂ then c₂ k else 0| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ = a * (∑ k ∈ s₁, |c₁ k|) + b * (∑ k ∈ s₂, |c₂ k|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              hsum_sub s₁ Finset.subset_union_left c₁, hsum_sub s₂ Finset.subset_union_right c₂]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hc₁ ha)
            (mul_le_mul_of_nonneg_left hc₂ hb)
        _ = 1 := by linarith
    · simp only [c, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        hvec_sub s₁ Finset.subset_union_left c₁, hvec_sub s₂ Finset.subset_union_right c₂]
  have hA_sub_Z₀ : A ⊆ Z₀ := by
    rintro _ ⟨s, c, hc, rfl⟩
    let η : CompactlySupportedRadonMeasure Z := ∑ k ∈ s, c k • diracCompact k.1
    have hη_mem : η ∈ compactUnitBall Z K := by
      refine ⟨?_, ?_⟩
      · have hsupp_sum : SupportedIn (∑ k ∈ s, c k • diracCompact k.1) K := by
          clear hc
          induction s using Finset.induction_on with
          | empty => simp [supportedIn_zero]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact ((supportedIn_diracCompact_singleton a.1).mono
              (singleton_subset_iff.mpr a.2) |>.smul (c a)).add ih
        exact hsupp_sum
      · have hnorm_sum :
            tvNorm (∑ k ∈ s, c k • diracCompact k.1) ≤
              ∑ k ∈ s, tvNorm (c k • diracCompact k.1) := by
          clear hc
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (tvNorm_add_le _ _).trans (add_le_add_right ih _)
        calc tvNorm η ≤ ∑ k ∈ s, tvNorm (c k • diracCompact k.1) := hnorm_sum
          _ = ∑ k ∈ s, |c k| := Finset.sum_congr rfl fun k _ ↦ by
              rw [tvNorm_smul, tvNorm_diracCompact, mul_one]
          _ ≤ 1 := hc
    have hΦη : Φ η = ∑ k ∈ s, c k • Φ (diracCompact k.1) := by
      dsimp only [η]; rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul Φ (c k) (diracCompact k.1)
    refine ⟨⟨η, hη_mem, hΦη⟩, ?_⟩
    rw [← hΦη, hψ_val_eq η hη_mem, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hχ₀_dirac k.1]
  have hμ'_in_cl : Φ μ' ∈ closure A := by
    by_contra hnotmem
    obtain ⟨Λ, u, hΛ_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point hA_conv.closure isClosed_closure hnotmem
    have hu_pos : 0 < u := by
      have h0 := hΛ_lt 0 (subset_closure ⟨∅, 0, by simp, by simp⟩); rwa [map_zero] at h0
    obtain ⟨F, hΛ_rep⟩ := strongDual_pi_real_representation Λ
    let h : C(Z, ℝ) := ∑ g ∈ F, (Λ (Pi.single g 1)) • g
    have hΛ_Φ (ν : CompactlySupportedRadonMeasure Z) : Λ (Φ ν) = measurePairing ν h := by
      rw [hΛ_rep (Φ ν)]; dsimp only [h]; clear hΛ_rep
      induction F using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; simpa using (measurePairing_smul_right ν 0 0).symm
      | insert g F hg ih =>
        rw [Finset.sum_insert hg, Finset.sum_insert hg, measurePairing_add_right,
          measurePairing_smul_right, ih]
        change measurePairing ν g * Λ (Pi.single g 1) + _ =
          Λ (Pi.single g 1) * measurePairing ν g + _; ring
    have hh_bound : ∀ x ∈ K, |h x| ≤ u := fun x hx ↦ by
      let k : K := ⟨x, hx⟩
      have h1 : h x < u := by
        have hmem1 : Φ (diracCompact x) ∈ A :=
          ⟨({k} : Finset K), (fun _ : K ↦ (1 : ℝ)), by simp, by simp [k]⟩
        have := hΛ_lt _ (subset_closure hmem1)
        rwa [hΛ_Φ, measurePairing_diracCompact] at this
      have h2 : -h x < u := by
        have hmem2 : -Φ (diracCompact x) ∈ A :=
          ⟨({k} : Finset K), (fun _ : K ↦ (-1 : ℝ)), by simp, by simp [k]⟩
        have := hΛ_lt _ (subset_closure hmem2)
        rw [map_neg, hΛ_Φ, measurePairing_diracCompact] at this; exact this
      rw [abs_le]; exact ⟨by linarith, h1.le⟩
    have hhnorm : ‖h.restrict K‖ ≤ u := by
      rw [ContinuousMap.norm_le _ hu_pos.le]
      intro k; rw [Real.norm_eq_abs]; exact hh_bound k.1 k.2
    have hcontra : Λ (Φ μ') ≤ u := by
      rw [hΛ_Φ]
      calc measurePairing μ' h ≤ |measurePairing μ' h| := le_abs_self _
        _ ≤ tvNorm μ' * ‖h.restrict K‖ := abs_measurePairing_le hK hμ'_mem.1 h
        _ ≤ 1 * u := mul_le_mul hμ'_mem.2 hhnorm (norm_nonneg _) zero_le_one
        _ = u := one_mul u
    linarith
  rw [← hψ_val_eq μ' hμ'_mem]
  exact (hZ₀_closed.closure_subset_iff.mpr hA_sub_Z₀ hμ'_in_cl).2

/-- **Grothendieck's Completeness Theorem for $C_k(Z)$** (Jarchow Thm. 9.2.2): if $Z$ is Tychonoff
and $C_k(Z)$ is complete, then every $\gamma$-continuous linear form on $M_c(Z) = C_k(Z)'$ is
weak$^*$-continuous (i.e. given by pairing with a function $f \in C(Z, \mathbb{R})$). -/
theorem grothendieck_completeness_ck [T35Space Z]
    (hcomp : CompleteSpace C(Z, ℝ))
    (χ : CompactlySupportedRadonMeasure Z →ₗ[ℝ] ℝ)
    (hχ : IsGammaContinuous χ) :
    ∃ f : C(Z, ℝ), ∀ μ : CompactlySupportedRadonMeasure Z, χ μ = measurePairing μ f :=
  exists_measurePairing_eq_of_isKRSpace
    (isKRSpace_iff_completeSpace_compactOpen.mpr hcomp)
    χ ((isGammaContinuous_iff_continuousOn_compactUnitBall χ).mp hχ)

/-- **Theorem `\label{t:lcs-Z-kR}`**: for a Tychonoff space $Z$, the following are equivalent:
1. $Z$ is a $k_{\mathbb{R}}$-space;
2. every linear form $\chi$ on $M_c(Z)$ whose restriction to each weak$^*$ compact subset
   $B_{C(K)^*} = \{\mu \in M_c(Z) : \mathrm{supp}(\mu) \subseteq K \text{ and } \|\mu\| \le 1\}$
   ($K \subseteq Z$ compact) is weak$^*$-continuous is given by pairing with some
   $f \in C(Z, \mathbb{R})$. -/
theorem t_lcs_Z_kR [T35Space Z] :
    IsKRSpace Z ↔
      ∀ (χ : CompactlySupportedRadonMeasure Z →ₗ[ℝ] ℝ),
        (∀ K : Set Z, IsCompact K → ContinuousOn χ (compactUnitBall Z K)) →
        ∃ f : C(Z, ℝ), ∀ μ : CompactlySupportedRadonMeasure Z, χ μ = measurePairing μ f := by
  rw [isKRSpace_iff]
  refine ⟨fun hZ χ hχ ↦ exists_measurePairing_eq_of_isKRSpace (isKRSpace_iff.mpr hZ) χ hχ,
    fun hdual g hg ↦ ?_⟩
  let K_of (μ : CompactlySupportedRadonMeasure Z) : Set Z := Classical.choose μ.exists_compact_radon
  have hK_of (μ : CompactlySupportedRadonMeasure Z) : IsCompact (K_of μ) :=
    (Classical.choose_spec μ.exists_compact_radon).1
  let ν_of (μ : CompactlySupportedRadonMeasure Z) :
      @RadonSignedMeasure (K_of μ) (borelSub Z (K_of μ)) :=
    Classical.choose (Classical.choose_spec μ.exists_compact_radon).2
  have hν_of (μ : CompactlySupportedRadonMeasure Z) :=
    (Classical.choose_spec (Classical.choose_spec μ.exists_compact_radon).2).1
  have hmap_of (μ : CompactlySupportedRadonMeasure Z) :=
    (Classical.choose_spec (Classical.choose_spec μ.exists_compact_radon).2).2
  let gK (K : Set Z) (hK : IsCompact K) : C(K, ℝ) :=
    ⟨K.domRestrict g, isKContinuous_iff_continuous_domRestrict.mp hg K hK⟩
  let χ_fun (μ : CompactlySupportedRadonMeasure Z) : ℝ :=
    let _ : MeasurableSpace Z := borel Z
    ∫ k : K_of μ, gK (K_of μ) (hK_of μ) k ∂
        (ν_of μ).toSignedMeasure.toJordanDecomposition.posPart -
      ∫ k : K_of μ, gK (K_of μ) (hK_of μ) k ∂
        (ν_of μ).toSignedMeasure.toJordanDecomposition.negPart
  have hχ_eq_of_supp : ∀ (μ : CompactlySupportedRadonMeasure Z) (K : Set Z) (hK : IsCompact K),
      SupportedIn μ K →
      ∀ G : C(Z, ℝ), G.restrict K = gK K hK → χ_fun μ = measurePairing μ G := by
    intro μ K hK hsupp G hG
    let K' := K_of μ ∪ K
    have hK' : IsCompact K' := (hK_of μ).union hK
    let _ : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
    obtain ⟨G', hG'⟩ := exists_stoneCech_extension hK' (gK K' hK')
    have hG_agree : measurePairing μ G' = measurePairing μ G := by
      obtain ⟨ν', hν', rfl⟩ := (supportedIn_iff_exists_ofCompactRadon hK).mp hsupp
      rw [measurePairing_ofCompactRadon, measurePairing_ofCompactRadon]
      have hres_eq : ∀ k : K, G' k.1 = G k.1 := fun k ↦
        (congrFun (congrArg DFunLike.coe hG') ⟨k.1, Or.inr k.2⟩).trans
          (congrFun (congrArg DFunLike.coe hG) k).symm
      simp_rw [hres_eq]
    have hG'_agree : χ_fun μ = measurePairing μ G' := by
      have hμ_eq : μ = CompactlySupportedRadonMeasure.ofCompactRadon (hK_of μ) (ν_of μ) (hν_of μ) :=
        CompactlySupportedRadonMeasure.ext
          ((hmap_of μ).trans (CompactlySupportedRadonMeasure.ofCompactRadon_toSignedMeasure
            (hK_of μ) (ν_of μ) (hν_of μ)).symm)
      conv_rhs => rw [hμ_eq, measurePairing_ofCompactRadon]
      have hres_eq : ∀ k : K_of μ, G' k.1 = gK (K_of μ) (hK_of μ) k := fun k ↦
        congrFun (congrArg DFunLike.coe hG') ⟨k.1, Or.inl k.2⟩
      dsimp only [χ_fun]; simp_rw [hres_eq]
    exact hG'_agree.trans hG_agree
  let χ : CompactlySupportedRadonMeasure Z →ₗ[ℝ] ℝ :=
    { toFun := χ_fun
      map_add' := fun μ₁ μ₂ ↦ by
        obtain ⟨K₁, hK₁, hsupp₁⟩ := μ₁.exists_supportedIn
        obtain ⟨K₂, hK₂, hsupp₂⟩ := μ₂.exists_supportedIn
        obtain ⟨G, hG⟩ := exists_stoneCech_extension (hK₁.union hK₂) (gK _ (hK₁.union hK₂))
        rw [hχ_eq_of_supp (μ₁ + μ₂) _ (hK₁.union hK₂)
              ((hsupp₁.mono subset_union_left).add (hsupp₂.mono subset_union_right)) G hG,
            hχ_eq_of_supp μ₁ _ (hK₁.union hK₂) (hsupp₁.mono subset_union_left) G hG,
            hχ_eq_of_supp μ₂ _ (hK₁.union hK₂) (hsupp₂.mono subset_union_right) G hG,
            measurePairing_add_left]
      map_smul' := fun c μ ↦ by
        obtain ⟨K, hK, hsupp⟩ := μ.exists_supportedIn
        obtain ⟨G, hG⟩ := exists_stoneCech_extension hK (gK K hK)
        rw [RingHom.id_apply, hχ_eq_of_supp (c • μ) K hK (hsupp.smul c) G hG,
          hχ_eq_of_supp μ K hK hsupp G hG, measurePairing_smul_left]; rfl }
  obtain ⟨f, hf⟩ := hdual χ fun K hK ↦ by
    obtain ⟨G, hG⟩ := exists_stoneCech_extension hK (gK K hK)
    exact (continuous_eval_weakStar G).continuousOn.congr fun μ hμ ↦ by
      rw [mem_compactUnitBall_iff] at hμ
      exact hχ_eq_of_supp μ K hK hμ.1 G hG
  have hg_eq : g = ⇑f := by
    ext x
    obtain ⟨G, hG⟩ := exists_stoneCech_extension
      (@isCompact_singleton Z _ x) (gK ({x} : Set Z) (@isCompact_singleton Z _ x))
    have h1 : χ (diracCompact x) = g x := by
      change χ_fun (diracCompact x) = g x
      rw [hχ_eq_of_supp (diracCompact x) ({x} : Set Z) (@isCompact_singleton Z _ x)
        (supportedIn_diracCompact_singleton x) G hG, measurePairing_diracCompact x G]
      exact congrFun (congrArg DFunLike.coe hG) ⟨x, mem_singleton x⟩
    have h2 := hf (diracCompact x)
    rw [h1, measurePairing_diracCompact x f] at h2; exact h2
  exact hg_eq ▸ f.continuous

/-- Equivalent formulation of Theorem `\label{t:lcs-Z-kR}` in terms of weak$^*$-continuity of
$\chi : M_c(Z) \to \mathbb{R}$. -/
theorem t_lcs_Z_kR_iff_continuous [T35Space Z] :
    IsKRSpace Z ↔
      ∀ (χ : CompactlySupportedRadonMeasure Z →ₗ[ℝ] ℝ),
        (∀ K : Set Z, IsCompact K → ContinuousOn χ (compactUnitBall Z K)) →
        Continuous χ := by
  classical
  rw [t_lcs_Z_kR]
  refine ⟨fun h χ hχ ↦ ?_, fun h χ hχ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h χ hχ
    rw [show (⇑χ : CompactlySupportedRadonMeasure Z → ℝ) = fun μ ↦ measurePairing μ f from
      funext hf]
    exact continuous_eval_weakStar f
  · have hcont0 : ContinuousAt χ 0 := (h χ hχ).continuousAt
    have hnhds : {μ : CompactlySupportedRadonMeasure Z | |χ μ| < 1} ∈ 𝓝 (0 : _) := by
      filter_upwards [hcont0.preimage_mem_nhds (Metric.ball_mem_nhds (χ 0) zero_lt_one)] with μ hμ
      rw [map_zero] at hμ; simpa [Real.dist_eq] using hμ
    rw [weakStarTopology, nhds_induced, Filter.mem_comap] at hnhds
    obtain ⟨V, hV, hVsub⟩ := hnhds
    rw [nhds_pi, Filter.mem_pi] at hV
    obtain ⟨I, hIfin, t, ht_nhds, ht_sub⟩ := hV
    let F : Finset C(Z, ℝ) := hIfin.toFinset
    let T : CompactlySupportedRadonMeasure Z →ₗ[ℝ] (F → ℝ) :=
      { toFun := fun μ g ↦ measurePairing μ g.1
        map_add' := fun μ₁ μ₂ ↦ funext fun g ↦ measurePairing_add_left μ₁ μ₂ g.1
        map_smul' := fun c μ ↦ funext fun g ↦ by
          simpa [RingHom.id_apply] using measurePairing_smul_left c μ g.1 }
    have hker : LinearMap.ker T ≤ LinearMap.ker χ := by
      intro μ hμ
      rw [LinearMap.mem_ker] at hμ ⊢
      refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _))
      let M : ℝ := δ⁻¹ + 1
      have hM : 0 < M := by positivity
      have hmem : M • μ ∈ {ν : CompactlySupportedRadonMeasure Z | |χ ν| < 1} :=
        hVsub (ht_sub fun g hg ↦ by
          have hgF : g ∈ F := hIfin.mem_toFinset.mpr hg
          have hμg : measurePairing μ g = 0 := by
            change T μ ⟨g, hgF⟩ = 0; rw [hμ]; rfl
          have h0 : (fun ν f ↦ measurePairing ν f) (M • μ) g = 0 := by
            change measurePairing (M • μ) g = 0
            rw [measurePairing_smul_left, hμg, mul_zero]
          have h0g : measurePairing (0 : CompactlySupportedRadonMeasure Z) g = 0 := by
            simpa using measurePairing_smul_left (0 : ℝ) 0 g
          rw [h0]; have htg := ht_nhds g; rw [h0g] at htg; exact mem_of_mem_nhds htg)
      have h1 : |χ (M • μ)| ≤ 1 := (show |χ (M • μ)| < 1 from hmem).le
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hM] at h1
      have hle1 : |χ μ| ≤ M⁻¹ := by
        rw [← mul_one M⁻¹]
        calc |χ μ| = M⁻¹ * (M * |χ μ|) := by field_simp [hM.ne']
          _ ≤ M⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM.le)
      linarith [(inv_le_comm₀ hM hδ).mpr (by linarith : δ⁻¹ ≤ M)]
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
      ((LinearMap.ker T).liftQ χ hker ∘ₗ T.quotKerEquivRange.symm.toLinearMap)
    refine ⟨∑ g : F, (ψ (Pi.single g 1)) • g.1, fun μ ↦ ?_⟩
    have h1 : χ μ = ψ (T μ) := by
      have h2 := LinearMap.congr_fun hψ ⟨T μ, LinearMap.mem_range_self T μ⟩
      simpa [LinearMap.quotKerEquivRange_symm_apply_image] using h2.symm
    rw [h1]
    have hT_decomp : T μ = ∑ g : F, (measurePairing μ g.1) • Pi.single g (1 : ℝ) := by
      ext g'; simp [T, Finset.sum_apply, Pi.single_apply]
    rw [hT_decomp, map_sum]
    have hlin : ∀ s : Finset F,
        (∑ g ∈ s, ψ (measurePairing μ g.1 • Pi.single g (1 : ℝ))) =
          measurePairing μ (∑ g ∈ s, (ψ (Pi.single g 1)) • g.1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp; simpa using (measurePairing_smul_right μ 0 0).symm
      | insert g s hg ih =>
        rw [Finset.sum_insert hg, Finset.sum_insert hg, map_smul, smul_eq_mul,
          measurePairing_add_right, measurePairing_smul_right, ih]
        ring
    exact hlin F.attach

/-- Non-vacuity instantiation of Theorem `\label{t:lcs-Z-kR}` on $Z = \mathbb{R}$: since
$\mathbb{R}$ is a $k_{\mathbb{R}}$-space (`Real.isKRSpace`), every linear form on $M_c(\mathbb{R})$
weak$^*$-continuous on each $B_{C(K)^*}$ ($K \subseteq \mathbb{R}$ compact) is represented by a
continuous function $f \in C(\mathbb{R}, \mathbb{R})$. -/
theorem t_lcs_Z_kR_real :
    ∀ (χ : CompactlySupportedRadonMeasure ℝ →ₗ[ℝ] ℝ),
      (∀ K : Set ℝ, IsCompact K →
        @ContinuousOn (CompactlySupportedRadonMeasure ℝ) ℝ
          (@weakStarTopology ℝ _) _ χ (compactUnitBall ℝ K)) →
      ∃ f : C(ℝ, ℝ), ∀ μ : CompactlySupportedRadonMeasure ℝ, χ μ = measurePairing μ f :=
  t_lcs_Z_kR.mp Real.isKRSpace

end GammaContinuityAndMainTheorem

end

end Papers.arxiv_2507_09670
