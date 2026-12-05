module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jocelyn Nembé, "Spectral Equivariance and
   Geometric Transport in Reproducing Kernel Hilbert Spaces: A Unified Framework for Orthogonal
   Polynomial and Kernel Estimation", arXiv:2512.13073 (v1), https://arxiv.org/abs/2512.13073.
   Original paper copyright (c) 2025 Jocelyn Nembé, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import Papers.arxiv_2512_13073.FanoLowerBound

/-!
# Minimax Risk Equivalence and Optimal Rates in Twin Kernel Spaces

This module formalizes Section 10 of Jocelyn Nembé,
*Spectral Equivariance and Geometric Transport in Reproducing Kernel Hilbert Spaces: A Unified
Framework for Orthogonal Polynomial and Kernel Estimation* (`arXiv:2512.13073v1`):

1. **Exact Minimax Risk Equivalence (`\label{sec:minimax}`, `\label{thm:minimax}`, Section 10.1)**:
   - Transported basis characterization `mem_twinSpectralEllipsoid_iff` showing
     $h \in \mathcal{F}_t^{(g)}(R)$ if and only if
     $\sum'_{k \ge 0} \langle P_k^{(g)}, h\rangle^2 \lambda_k^{-t} \le R^2$.
   - Exact minimax risk equivalence `twin_minimax_risk_image_eq`, `twin_minimax_risk_eq`, and
     `twin_minimax_density_risk_eq` showing that for every $g \in G$,
     $\inf_{\tilde{f}} \sup_{h \in \mathcal{F}_t^{(g)}(R)}
     \mathbb{E}_h\|\tilde{f} - h\|_{L^2(\mu)}^2 =
     \inf_{\hat{f}} \sup_{f \in \mathcal{F}_t(R)} \mathbb{E}_f\|\hat{f} - f\|_{L^2(\mu)}^2$.
2. **Geometry-Invariant Minimax Rate Theorem (`\label{thm:minimax}`, Theorem 10.1)**:
   - `twin_minimax_rate_equiv` establishes exact group-transport invariance together with
     two-sided non-asymptotic bounds $C_{\mathrm{low}} n^{-2 t / (2 t + 1)} \le \mathcal{R}_n
     \le C_{\mathrm{up}} n^{-2 t / (2 t + 1)}$ over $\mathcal{F}_t^{+,(g)}(R)$ for every $g \in G$,
     combining the Fano lower bound `fano_spectralEllipsoid_minimax_risk_ge` with the optimal
     truncated projection estimator at $N \asymp n^{1 / (2 t + 1)}$.
   - `exists_equivariant_density_channel` and `twin_minimax_rate_equiv_nonvacuity_witness`
     provide explicit unconditional non-vacuity witnesses on `(ℝ, unitIntervalVolume)` with the
     Walsh orthonormal basis `walshHilbertBasis` and the reflection group `UnitIntervalFlip`.

## Main declarations

* `Papers.«arxiv-2512.13073».mem_twinSpectralEllipsoid_iff`,
  `Papers.«arxiv-2512.13073».twin_minimax_risk_image_eq`,
  `Papers.«arxiv-2512.13073».twin_minimax_risk_eq`,
  `Papers.«arxiv-2512.13073».twin_minimax_density_risk_eq`,
  `Papers.«arxiv-2512.13073».twin_minimax_rate_equiv`,
  `Papers.«arxiv-2512.13073».exists_equivariant_density_channel`,
  `Papers.«arxiv-2512.13073».UnitIntervalFlip`,
  `Papers.«arxiv-2512.13073».twin_minimax_rate_equiv_nonvacuity_witness`.

## Source correspondence

* `\label{sec:minimax}`, `\label{thm:minimax}` (Section 10, minimax risk equivalence and
  $n^{-2t/(2t+1)}$ rate): `mem_twinSpectralEllipsoid_iff`, `twin_minimax_risk_image_eq`,
  `twin_minimax_risk_eq`, `twin_minimax_density_risk_eq`, `twin_minimax_rate_equiv`,
  `exists_equivariant_density_channel`, `UnitIntervalFlip`, and
  `twin_minimax_rate_equiv_nonvacuity_witness`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Submodule
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2512_13073

/-! ### Section 1: Exact Minimax Risk Equivalence (`\label{sec:minimax}`, `\label{thm:minimax}`) -/

section MinimaxEquivalence

/-- **Characterization of $\mathcal{F}_t^{(g)}(R)$ in the transported basis $P_k^{(g)} = U_g P_k$**:
$h \in \mathcal{F}_t^{(g)}(R)$ if and only if
$\sum'_{k \ge 0} \langle P_k^{(g)}, h\rangle^2 \lambda_k^{-t} \le R^2$. -/
theorem mem_twinSpectralEllipsoid_iff {G E : Type*} [Group G] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ]
    [IsSMulQuasiInvariant G E μ] (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ)
    (g : G) (h : Lp ℝ 2 μ) :
    h ∈ twinSpectralEllipsoid P lam t R g ↔
      h ∈ spectralEllipsoid (transportedBasis P g) lam t R := by
  have hcoeff : ∀ f : Lp ℝ 2 μ, ∀ k : ℕ,
      ⟪transportedBasis P g k, twinTransportOp μ g f⟫_ℝ = ⟪P k, f⟫_ℝ := fun f k ↦ by
    rw [transportedBasis_apply, inner_twinTransportOp]
  rw [twinSpectralEllipsoid_def]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [mem_spectralEllipsoid_iff] at hf ⊢
    simpa only [hcoeff f] using hf
  · intro hh
    refine ⟨(twinTransportOp μ g).symm h, ?_, LinearIsometryEquiv.apply_symm_apply _ h⟩
    have hback : ∀ k : ℕ, ⟪P k, (twinTransportOp μ g).symm h⟫_ℝ = ⟪transportedBasis P g k, h⟫_ℝ :=
      fun k ↦ by
        rw [← hcoeff ((twinTransportOp μ g).symm h) k, LinearIsometryEquiv.apply_symm_apply]
    rw [mem_spectralEllipsoid_iff] at hh ⊢
    simpa only [hback] using hh

/-- **Exact Minimax Risk Equivalence on arbitrary subsets $\mathcal{F} \subseteq L^2(\mu)$
(`\label{thm:minimax}`, Theorem 10.1, equality part)**: for every $g \in G$ and any class
$\mathcal{F} \subseteq L^2(\mu)$, if $\tilde{\nu}_{U_g f} = (\Phi_g)_* \nu_f$ for all
$f \in \mathcal{F}$, then
$$\mathrm{twinMinimaxRisk}(U_g(\mathcal{F}), \nu_g) =
  \mathrm{twinMinimaxRisk}(\mathcal{F}, \nu).$$ -/
theorem twin_minimax_risk_image_eq {G 𝒳 E : Type*} [Group G] [MeasurableSpace 𝒳]
    [MeasurableSpace E] [MulAction G E] [MeasurableConstSMul G E] {μ : Measure E}
    [SigmaFinite μ] [IsSMulQuasiInvariant G E μ] (𝓕 : Set (Lp ℝ 2 μ))
    (g : G) (ν : Lp ℝ 2 μ → Measure 𝒳) (ν_g : Lp ℝ 2 μ → Measure 𝒳)
    (Φ_g : 𝒳 ≃ᵐ 𝒳) (hν_g : ∀ f ∈ 𝓕, ν_g (twinTransportOp μ g f) = (ν f).map Φ_g) :
    twinMinimaxRisk ((twinTransportOp μ g) '' 𝓕) ν_g = twinMinimaxRisk 𝓕 ν := by
  let mLp : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)
  let U := twinTransportOp μ g
  let eF : 𝓕 ≃ ((twinTransportOp μ g) '' 𝓕) :=
    { toFun := fun f ↦ ⟨U f.1, ⟨f.1, f.2, rfl⟩⟩
      invFun := fun h ↦ ⟨U.symm h.1, by
        rcases h.2 with ⟨f, hf, hfeq⟩
        dsimp only [U]
        rw [← hfeq, LinearIsometryEquiv.symm_apply_apply]
        exact hf⟩
      left_inv := fun f ↦ Subtype.ext (LinearIsometryEquiv.symm_apply_apply U f.1)
      right_inv := fun h ↦ Subtype.ext (LinearIsometryEquiv.apply_symm_apply U h.1) }
  have heF_val : ∀ f : 𝓕, (eF f).1 = U f.1 := fun _ ↦ rfl
  have hnorm_U : ∀ a b : Lp ℝ 2 μ, ‖(twinTransportOp μ g) a - (twinTransportOp μ g) b‖ = ‖a - b‖ :=
    fun a b ↦ by
      rw [← map_sub (twinTransportOp μ g) a b, LinearIsometryEquiv.norm_map]
  have hmap_symm : ∀ μ₀ : Measure 𝒳, (μ₀.map Φ_g).map Φ_g.symm = μ₀ := fun μ₀ ↦ by
    rw [Measure.map_map Φ_g.symm.measurable Φ_g.measurable, MeasurableEquiv.symm_comp_self,
      Measure.map_id]
  have hrisk_pair : ∀ (est : 𝒳 → Lp ℝ 2 μ) (f : 𝓕),
      AEStronglyMeasurable (fun x ↦ est x - f.1) (ν f.1) →
      ∫ y, ‖U (est (Φ_g.symm y)) - (eF f).1‖ ^ 2 ∂(ν_g (eF f).1) =
        ∫ x, ‖est x - f.1‖ ^ 2 ∂(ν f.1) := fun est f hmes ↦ by
    have hmap : ν_g (eF f).1 = (ν f.1).map Φ_g := hν_g f.1 f.2
    have hcomp_eq : (fun y ↦ ‖U (est (Φ_g.symm y)) - (eF f).1‖ ^ 2) =
        (fun x ↦ ‖est x - f.1‖ ^ 2) ∘ Φ_g.symm := funext fun y ↦ by
      rw [Function.comp_apply, heF_val]
      exact congrArg (· ^ 2) (hnorm_U (est (Φ_g.symm y)) f.1)
    have hasm_map : AEStronglyMeasurable
        (fun y ↦ ‖U (est (Φ_g.symm y)) - (eF f).1‖ ^ 2) ((ν f.1).map Φ_g) := by
      rw [hcomp_eq]
      have hmes' : AEStronglyMeasurable (fun x ↦ ‖est x - f.1‖ ^ 2)
          (((ν f.1).map Φ_g).map Φ_g.symm) := by
        rw [hmap_symm]; exact hmes.norm.pow 2
      exact hmes'.comp_measurable Φ_g.symm.measurable
    rw [hmap, integral_map Φ_g.measurable.aemeasurable hasm_map]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [heF_val, MeasurableEquiv.symm_apply_apply]
    exact congrArg (· ^ 2) (hnorm_U (est x) f.1)
  have hrisk_pair_inv : ∀ (est_g : 𝒳 → Lp ℝ 2 μ) (f : 𝓕),
      AEStronglyMeasurable (fun y ↦ est_g y - (eF f).1) (ν_g (eF f).1) →
      ∫ x, ‖U.symm (est_g (Φ_g x)) - f.1‖ ^ 2 ∂(ν f.1) =
        ∫ y, ‖est_g y - (eF f).1‖ ^ 2 ∂(ν_g (eF f).1) := fun est_g f hmes_g ↦ by
    have hmes_pull : AEStronglyMeasurable
        (fun x ↦ U.symm (est_g (Φ_g x)) - f.1) (ν f.1) := by
      have hmap : ν_g (eF f).1 = (ν f.1).map Φ_g := hν_g f.1 f.2
      rw [hmap] at hmes_g
      have hcomp_g := hmes_g.comp_measurable Φ_g.measurable
      have heq : (fun x ↦ U.symm (est_g (Φ_g x)) - f.1) =
          U.symm ∘ ((fun y ↦ est_g y - (eF f).1) ∘ Φ_g) := funext fun x ↦ by
        rw [Function.comp_apply, Function.comp_apply, heF_val, map_sub,
          LinearIsometryEquiv.symm_apply_apply]
      rw [heq]
      exact U.symm.continuous.comp_aestronglyMeasurable hcomp_g
    have h := hrisk_pair (fun x ↦ U.symm (est_g (Φ_g x))) f hmes_pull
    have hsimp : (fun y ↦ ‖U (U.symm (est_g (Φ_g (Φ_g.symm y)))) - (eF f).1‖ ^ 2) =
        fun y ↦ ‖est_g y - (eF f).1‖ ^ 2 := funext fun y ↦ by
      rw [MeasurableEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hsimp] at h
    exact h.symm
  rw [twinMinimaxRisk_def, twinMinimaxRisk_def]
  dsimp only
  congr 1
  ext M
  constructor
  · rintro ⟨est_g, hest_g, hmem_g, hbdd_g, rfl⟩
    have hmem_pull : ∀ f ∈ 𝓕,
        MemLp (fun x ↦ U.symm (est_g (Φ_g x)) - f) 2 (ν f) := fun f hf ↦ by
      have hmap : ν_g (U f) = (ν f).map Φ_g := hν_g f hf
      have hlp := hmem_g (U f) ⟨f, hf, rfl⟩
      rw [hmap, memLp_map_measure_iff hlp.aestronglyMeasurable Φ_g.measurable.aemeasurable] at hlp
      have hasm : AEStronglyMeasurable (fun x ↦ U.symm (est_g (Φ_g x)) - f) (ν f) := by
        have heq : (fun x ↦ U.symm (est_g (Φ_g x)) - f) =
            U.symm ∘ ((fun y ↦ est_g y - U f) ∘ Φ_g) := funext fun x ↦ by
          dsimp only [Function.comp_apply]
          rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
        rw [heq]
        exact U.symm.continuous.comp_aestronglyMeasurable hlp.aestronglyMeasurable
      refine hlp.congr_norm hasm (ae_of_all _ fun x ↦ ?_)
      dsimp only [Function.comp_apply, U]
      rw [← hnorm_U ((twinTransportOp μ g).symm (est_g (Φ_g x))) f,
        LinearIsometryEquiv.apply_symm_apply]
    refine ⟨fun x ↦ U.symm (est_g (Φ_g x)),
      U.symm.continuous.borel_measurable.comp (hest_g.comp Φ_g.measurable), hmem_pull, ?_, ?_⟩
    · have hrng : Set.range (fun f : 𝓕 ↦
          ∫ x, ‖U.symm (est_g (Φ_g x)) - f.1‖ ^ 2 ∂(ν f.1)) =
          Set.range (fun h : ((twinTransportOp μ g) '' 𝓕) ↦
            ∫ y, ‖est_g y - h.1‖ ^ 2 ∂(ν_g h.1)) := by
        ext v; constructor
        · rintro ⟨f, rfl⟩
          exact ⟨eF f,
            (hrisk_pair_inv est_g f (hmem_g (eF f).1 (eF f).2).aestronglyMeasurable).symm⟩
        · rintro ⟨h, rfl⟩
          refine ⟨eF.symm h, ?_⟩
          have h1 := hrisk_pair_inv est_g (eF.symm h)
            (hmem_g (eF (eF.symm h)).1 (eF (eF.symm h)).2).aestronglyMeasurable
          simpa only [Equiv.apply_symm_apply] using h1
      rwa [hrng]
    · exact (eF.iSup_congr
        (g := fun h : ((twinTransportOp μ g) '' 𝓕) ↦ ∫ y, ‖est_g y - h.1‖ ^ 2 ∂(ν_g h.1))
        fun f ↦ (hrisk_pair_inv est_g f (hmem_g (eF f).1 (eF f).2).aestronglyMeasurable).symm).symm
  · rintro ⟨est, hest, hmem, hbdd, rfl⟩
    have hmem_push : ∀ h ∈ ((twinTransportOp μ g) '' 𝓕),
        MemLp (fun y ↦ U (est (Φ_g.symm y)) - h) 2 (ν_g h) := by
      rintro h ⟨f, hf, rfl⟩
      rw [hν_g f hf]
      have hlp := hmem f hf
      have hasm_comp : AEStronglyMeasurable
          ((fun y ↦ U (est (Φ_g.symm y)) - U f) ∘ Φ_g) (ν f) := by
        have heq : ((fun y ↦ U (est (Φ_g.symm y)) - U f) ∘ Φ_g) =
            U ∘ (fun x ↦ est x - f) := funext fun x ↦ by
          dsimp only [Function.comp_apply]
          rw [MeasurableEquiv.symm_apply_apply, map_sub]
        rw [heq]
        exact U.continuous.comp_aestronglyMeasurable hlp.aestronglyMeasurable
      have hasm_map : AEStronglyMeasurable
          (fun y ↦ U (est (Φ_g.symm y)) - U f) ((ν f).map Φ_g) := by
        have h1 : AEStronglyMeasurable
            ((fun y ↦ U (est (Φ_g.symm y)) - U f) ∘ Φ_g) (((ν f).map Φ_g).map Φ_g.symm) := by
          rw [hmap_symm]; exact hasm_comp
        have h2 := h1.comp_measurable Φ_g.symm.measurable
        have hid : (((fun y ↦ U (est (Φ_g.symm y)) - U f) ∘ Φ_g) ∘ Φ_g.symm) =
            fun y ↦ U (est (Φ_g.symm y)) - U f := funext fun y ↦ by simp
        rwa [hid] at h2
      rw [memLp_map_measure_iff hasm_map Φ_g.measurable.aemeasurable]
      refine hlp.congr_norm hasm_comp (ae_of_all _ fun x ↦ ?_)
      dsimp only [Function.comp_apply, U]
      rw [MeasurableEquiv.symm_apply_apply, hnorm_U]
    refine ⟨fun y ↦ U (est (Φ_g.symm y)),
      U.continuous.borel_measurable.comp (hest.comp Φ_g.symm.measurable), hmem_push, ?_, ?_⟩
    · have hrng : Set.range (fun h : ((twinTransportOp μ g) '' 𝓕) ↦
          ∫ y, ‖U (est (Φ_g.symm y)) - h.1‖ ^ 2 ∂(ν_g h.1)) =
          Set.range (fun f : 𝓕 ↦
            ∫ x, ‖est x - f.1‖ ^ 2 ∂(ν f.1)) := by
        ext v; constructor
        · rintro ⟨h, rfl⟩
          refine ⟨eF.symm h, ?_⟩
          have h1 := hrisk_pair est (eF.symm h)
            (hmem (eF.symm h).1 (eF.symm h).2).aestronglyMeasurable
          simpa only [Equiv.apply_symm_apply] using h1.symm
        · rintro ⟨f, rfl⟩
          exact ⟨eF f, hrisk_pair est f (hmem f.1 f.2).aestronglyMeasurable⟩
      rwa [hrng]
    · exact eF.iSup_congr fun f ↦ hrisk_pair est f (hmem f.1 f.2).aestronglyMeasurable

/-- **Exact Minimax Risk Equivalence on $\mathcal{F}_t(R)$ (`\label{thm:minimax}`, Theorem 10.1,
equality part)**. -/
theorem twin_minimax_risk_eq {G 𝒳 E : Type*} [Group G] [MeasurableSpace 𝒳] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ]
    [IsSMulQuasiInvariant G E μ] (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ)
    (g : G) (ν : Lp ℝ 2 μ → Measure 𝒳) (ν_g : Lp ℝ 2 μ → Measure 𝒳)
    (Φ_g : 𝒳 ≃ᵐ 𝒳) (hν_g : ∀ f ∈ spectralEllipsoid P lam t R,
      ν_g (twinTransportOp μ g f) = (ν f).map Φ_g) :
    twinMinimaxRisk (twinSpectralEllipsoid P lam t R g) ν_g =
      twinMinimaxRisk (spectralEllipsoid P lam t R) ν :=
  twin_minimax_risk_image_eq (spectralEllipsoid P lam t R) g ν ν_g Φ_g hν_g

/-- **Exact Minimax Risk Equivalence on probability-density ellipsoids $\mathcal{F}_t^+(R)$
(`\label{thm:minimax}`, Theorem 10.1, equality part)**. -/
theorem twin_minimax_density_risk_eq {G 𝒳 E : Type*} [Group G] [MeasurableSpace 𝒳]
    [MeasurableSpace E] [MulAction G E] [MeasurableConstSMul G E] {μ : Measure E}
    [SigmaFinite μ] [IsSMulQuasiInvariant G E μ] (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (lam : ℕ → ℝ) (t R : ℝ) (g : G) (ν : Lp ℝ 2 μ → Measure 𝒳) (ν_g : Lp ℝ 2 μ → Measure 𝒳)
    (Φ_g : 𝒳 ≃ᵐ 𝒳) (hν_g : ∀ f ∈ spectralDensityEllipsoid P lam t R,
      ν_g (twinTransportOp μ g f) = (ν f).map Φ_g) :
    twinMinimaxRisk (twinSpectralDensityEllipsoid P lam t R g) ν_g =
      twinMinimaxRisk (spectralDensityEllipsoid P lam t R) ν :=
  twin_minimax_risk_image_eq (spectralDensityEllipsoid P lam t R) g ν ν_g Φ_g hν_g

end MinimaxEquivalence

/-! ### Section 2: Geometry-Invariant Minimax Rate Theorem (`\label{thm:minimax}`) -/

section MinimaxRateEquivalence

/-- **Geometry-Invariant Minimax Rate Equivalence (`\label{thm:minimax}`, Theorem 10.1)**:
for every $g \in G$, smoothness $t > 1/2$, and ellipsoid radius $R$ with $\lambda_0^{-t} < R^2$,
there exist positive constants $C_{\mathrm{low}}, C_{\mathrm{up}} > 0$ and threshold
$N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and all equivariant density-estimation
observation channels $(\nu, \nu_g)$ on $\mathcal{F}_t^+(R)$:
1. $\mathrm{twinMinimaxRisk}(\mathcal{F}_t^{+,(g)}(R), \nu_g) =
   \mathrm{twinMinimaxRisk}(\mathcal{F}_t^+(R), \nu)$ (exact geometric invariance);
2. $C_{\mathrm{low}} \, n^{-2 t / (2 t + 1)} \le
   \mathrm{twinMinimaxRisk}(\mathcal{F}_t^{+,(g)}(R), \nu_g) \le
   C_{\mathrm{up}} \, n^{-2 t / (2 t + 1)}$ (optimal minimax rate). -/
theorem twin_minimax_rate_equiv {G E : Type*} [Group G] [MeasurableSpace E] [MulAction G E]
    [MeasurableConstSMul G E] {μ : Measure E} [IsProbabilityMeasure μ]
    [IsSMulQuasiInvariant G E μ] (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → E → ℝ}
    (hP_coe : ∀ k : ℕ, (P k : E → ℝ) =ᵐ[μ] φ k)
    (hφ_meas : ∀ k : ℕ, Measurable (φ k))
    (hφ0 : ∀ x : E, φ 0 x = 1)
    (horth : ∀ N : ℕ, MeasureTheory.IsL2OrthonormalOn φ (Finset.range N) μ)
    {B : ℝ} (hB : 0 < B) (hbound : ∀ k : ℕ, ∀ x : E, |φ k x| ≤ B)
    {lam : ℕ → ℝ} {c₁ c₂ t R : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ht : 1 / 2 < t) (hR : 0 < R)
    (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_anti : ∀ k : ℕ, lam k ≤ lam 0)
    (hlam_ge : ∀ k : ℕ, c₁ * ((k : ℝ) + 1) ^ (-2 : ℝ) ≤ lam k)
    (hlam_le : ∀ k : ℕ, lam k ≤ c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hR_int : lam 0 ^ (-t) < R ^ 2) (g : G) :
    ∃ (C_low C_up : ℝ) (N₀ : ℕ), 0 < C_low ∧ 0 < C_up ∧
      ∀ (n : ℕ), N₀ ≤ n →
        ∀ (ν ν_g : Lp ℝ 2 μ → Measure (Fin n → E))
          (Φ_g : (Fin n → E) ≃ᵐ (Fin n → E)),
          (∀ f ∈ spectralDensityEllipsoid P lam t R,
            ν_g (twinTransportOp μ g f) = (ν f).map Φ_g) →
          (∀ f ∈ spectralDensityEllipsoid P lam t R, ∃ g_f : E → ℝ,
            Measurable g_f ∧ (∀ y, 0 ≤ g_f y) ∧ (f : E → ℝ) =ᵐ[μ] g_f ∧
              ν f = Measure.pi fun _ : Fin n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (g_f y))) →
          twinMinimaxRisk (twinSpectralDensityEllipsoid P lam t R g) ν_g =
            twinMinimaxRisk (spectralDensityEllipsoid P lam t R) ν ∧
          C_low * ((n : ℝ) ^ (-2 * t / (2 * t + 1))) ≤
            twinMinimaxRisk (twinSpectralDensityEllipsoid P lam t R g) ν_g ∧
          twinMinimaxRisk (twinSpectralDensityEllipsoid P lam t R g) ν_g ≤
            C_up * ((n : ℝ) ^ (-2 * t / (2 * t + 1))) := by
  have ht_pos : 0 < t := by linarith
  have hΔ : 0 < R ^ 2 - lam 0 ^ (-t) := sub_pos.mpr hR_int
  let A : ℝ := 16 * (c₁ ^ (-t) * ((33 : ℝ) ^ (2 * t)))
  have hA_pos : 0 < A := by positivity
  let cδ : ℝ := min (1 / (32 * B)) (min (Real.sqrt ((R ^ 2 - lam 0 ^ (-t)) / A))
    (Real.sqrt (2 * Real.log 2) / 4))
  have hcδ_pos : 0 < cδ := by
    refine lt_min (by positivity) (lt_min (Real.sqrt_pos.mpr (div_pos hΔ hA_pos)) ?_)
    exact div_pos (Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos (by norm_num)))) (by norm_num)
  refine ⟨(1 / 8 : ℝ) * cδ ^ 2, c₂ ^ t * R ^ 2 + 2 * B ^ 2,
    max 1 (Nat.ceil ((2 : ℝ) ^ (2 * t + 1))), by positivity, by positivity, ?_⟩
  intro n hn ν ν_g Φ_g hν_g hν_rep
  let mLp : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)
  have h_opens : @OpensMeasurableSpace (Lp ℝ 2 μ) _ mLp := ⟨le_rfl⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have heq_risk : twinMinimaxRisk (twinSpectralDensityEllipsoid P lam t R g) ν_g =
      twinMinimaxRisk (spectralDensityEllipsoid P lam t R) ν :=
    twin_minimax_density_risk_eq P lam t R g ν ν_g Φ_g hν_g
  refine ⟨heq_risk, ?_, ?_⟩
  · -- Lower bound via Fano inequality on Gilbert–Varshamov packing
    rw [heq_risk]
    let m : ℕ := Nat.floor ((n : ℝ) ^ (1 / (2 * t + 1)))
    have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * t + 1)) :=
      Real.one_le_rpow hn_ge1 (by positivity)
    have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hrpow_ge1)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hm_le_rpow : (m : ℝ) ≤ (n : ℝ) ^ (1 / (2 * t + 1)) :=
      Nat.floor_le (by positivity)
    let δ : ℝ := cδ * ((n : ℝ) ^ (-(1 / 2 : ℝ)))
    have hδ_pos : 0 < δ := mul_pos hcδ_pos (Real.rpow_pos_of_pos hn_pos _)
    have hδ_sq : δ ^ 2 = cδ ^ 2 * (n : ℝ)⁻¹ := by
      dsimp only [δ]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul hn_pos.le]
      norm_num [Real.rpow_neg_one]
    have hν_prob_dens : ∀ f : spectralDensityEllipsoid P lam t R, IsProbabilityMeasure (ν f.1) := by
      rintro ⟨f, hf_mem⟩
      obtain ⟨g_f, hg_meas, hg_nn, hfg, hνf⟩ := hν_rep f hf_mem
      obtain ⟨g₀, _, _, hint0, hfg₀⟩ := hf_mem.2
      have hint_gf : ∫ y, g_f y ∂μ = 1 := by
        rw [← hint0]
        exact integral_congr_ae (hfg.symm.trans hfg₀)
      have hQf_prob : IsProbabilityMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (g_f y))) := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal
            (((Lp.memLp f).ae_eq hfg).integrable one_le_two) (ae_of_all μ hg_nn),
          hint_gf, ENNReal.ofReal_one]
      rw [hνf]
      infer_instance
    have hν_dens : ∀ (f : Lp ℝ 2 μ) (g_f : E → ℝ), f ∈ spectralDensityEllipsoid P lam t R →
        Measurable g_f → (∀ y, 0 ≤ g_f y) → (∫ y, g_f y ∂μ = 1) → (f : E → ℝ) =ᵐ[μ] g_f →
          ν f = Measure.pi fun _ : Fin n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (g_f y)) := by
      intro f g_f hf_mem _ _ _ hfg
      obtain ⟨g₀, _, _, hfg₀, hν₀⟩ := hν_rep f hf_mem
      rw [hν₀]
      congr 1; funext _
      refine withDensity_congr_ae ?_
      filter_upwards [hfg₀, hfg] with y hy0 hy1
      rw [← hy0, hy1]
    have hδ_dens : (16 * (m : ℝ)) * δ * B ≤ 1 / 2 := by
      have hexp_le : 1 / (2 * t + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hmn_le1 : (m : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 := by
        calc (m : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))
            ≤ ((n : ℝ) ^ (1 / (2 * t + 1))) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right hm_le_rpow (Real.rpow_nonneg hn_pos.le _)
          _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le)
                (Real.rpow_nonneg hn_pos.le _)
          _ = 1 := by rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      have hcδ_1 : cδ ≤ 1 / (32 * B) := min_le_left _ _
      calc (16 * (m : ℝ)) * δ * B
          = (16 * cδ * B) * ((m : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))) := by dsimp only [δ]; ring
        _ ≤ (16 * cδ * B) * 1 := mul_le_mul_of_nonneg_left hmn_le1 (by positivity)
        _ ≤ (16 * (1 / (32 * B)) * B) * 1 := by gcongr
        _ = 1 / 2 := by field_simp [hB.ne']; ring
    have hδ_ellip : lam 0 ^ (-t) +
        (16 * (m : ℝ)) * δ ^ 2 * (c₁ ^ (-t) * ((32 * (m : ℝ) + 1) ^ (2 * t))) ≤ R ^ 2 := by
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have h32_le : 32 * (m : ℝ) + 1 ≤ 33 * (m : ℝ) := by linarith
      have hpow32 : (32 * (m : ℝ) + 1) ^ (2 * t) ≤ ((33 : ℝ) ^ (2 * t)) * ((m : ℝ) ^ (2 * t)) := by
        calc (32 * (m : ℝ) + 1) ^ (2 * t)
            ≤ (33 * (m : ℝ)) ^ (2 * t) := Real.rpow_le_rpow (by positivity) h32_le (by positivity)
          _ = ((33 : ℝ) ^ (2 * t)) * ((m : ℝ) ^ (2 * t)) :=
              Real.mul_rpow (by norm_num) hm_pos.le
      have hm_2t1 : (m : ℝ) * ((m : ℝ) ^ (2 * t)) ≤ (n : ℝ) := by
        have h1 : (m : ℝ) * ((m : ℝ) ^ (2 * t)) = (m : ℝ) ^ (2 * t + 1) := by
          nth_rw 1 [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hm_pos, add_comm]
        rw [h1]
        calc (m : ℝ) ^ (2 * t + 1)
            ≤ ((n : ℝ) ^ (1 / (2 * t + 1))) ^ (2 * t + 1) :=
              Real.rpow_le_rpow hm_pos.le hm_le_rpow (by positivity)
          _ = n := by
              rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
      have hcδ_2 : cδ ≤ Real.sqrt ((R ^ 2 - lam 0 ^ (-t)) / A) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hcδ_sq2 : cδ ^ 2 ≤ (R ^ 2 - lam 0 ^ (-t)) / A := by
        calc cδ ^ 2 ≤ (Real.sqrt ((R ^ 2 - lam 0 ^ (-t)) / A)) ^ 2 :=
              pow_le_pow_left₀ hcδ_pos.le hcδ_2 2
          _ = (R ^ 2 - lam 0 ^ (-t)) / A := Real.sq_sqrt (div_nonneg hΔ.le hA_pos.le)
      have hprod_le : (16 * (m : ℝ)) * δ ^ 2 * (c₁ ^ (-t) * ((32 * (m : ℝ) + 1) ^ (2 * t))) ≤
          R ^ 2 - lam 0 ^ (-t) := by
        calc (16 * (m : ℝ)) * δ ^ 2 * (c₁ ^ (-t) * ((32 * (m : ℝ) + 1) ^ (2 * t)))
            ≤ (16 * (m : ℝ)) * (cδ ^ 2 * (n : ℝ)⁻¹) *
                (c₁ ^ (-t) * (((33 : ℝ) ^ (2 * t)) * ((m : ℝ) ^ (2 * t)))) := by
              rw [hδ_sq]; gcongr
          _ = A * cδ ^ 2 * (((m : ℝ) * ((m : ℝ) ^ (2 * t))) * (n : ℝ)⁻¹) := by
              dsimp only [A]; ring
          _ ≤ A * cδ ^ 2 * ((n : ℝ) * (n : ℝ)⁻¹) := by gcongr
          _ = A * cδ ^ 2 := by rw [mul_inv_cancel₀ hn_pos.ne', mul_one]
          _ ≤ A * ((R ^ 2 - lam 0 ^ (-t)) / A) := by gcongr
          _ = R ^ 2 - lam 0 ^ (-t) := mul_div_cancel₀ _ hA_pos.ne'
      linarith
    have hδ_kl : (n : ℝ) * ((16 * (m : ℝ)) * δ ^ 2) ≤ 2 * (m : ℝ) * Real.log 2 := by
      have hcδ_3 : cδ ≤ Real.sqrt (2 * Real.log 2) / 4 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hcδ_sq3 : 16 * cδ ^ 2 ≤ 2 * Real.log 2 := by
        have h1 : cδ ^ 2 ≤ (Real.sqrt (2 * Real.log 2) / 4) ^ 2 :=
          pow_le_pow_left₀ hcδ_pos.le hcδ_3 2
        rw [div_pow, Real.sq_sqrt (by positivity)] at h1
        linarith
      calc (n : ℝ) * ((16 * (m : ℝ)) * δ ^ 2)
          = (m : ℝ) * (16 * cδ ^ 2) * ((n : ℝ) * (n : ℝ)⁻¹) := by rw [hδ_sq]; ring
        _ = (m : ℝ) * (16 * cδ ^ 2) := by rw [mul_inv_cancel₀ hn_pos.ne', mul_one]
        _ ≤ (m : ℝ) * (2 * Real.log 2) := mul_le_mul_of_nonneg_left hcδ_sq3 hm_pos.le
        _ = 2 * (m : ℝ) * Real.log 2 := by ring
    have hfano := fano_spectralEllipsoid_minimax_risk_ge P hP_coe hφ_meas hφ0 hbound hc₁
      ht_pos hlam_pos hlam_anti hlam_ge ν hν_dens hm1 hδ_pos hδ_dens hδ_ellip hδ_kl
    have hn_ge_pow2 : (2 : ℝ) ^ (2 * t + 1) ≤ (n : ℝ) :=
      (Nat.ceil_le).mp (le_trans (le_max_right _ _) hn)
    have hrpow_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * t + 1)) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (2 * t + 1)) ^ (1 / (2 * t + 1)) := by
            rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by linarith), Real.rpow_one]
        _ ≤ (n : ℝ) ^ (1 / (2 * t + 1)) :=
            Real.rpow_le_rpow (by positivity) hn_ge_pow2 (by positivity)
    have hm_ge_half : (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / (2 * t + 1))) ≤ (m : ℝ) := by
      have hlt : (n : ℝ) ^ (1 / (2 * t + 1)) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hrate_low : (1 / 8 : ℝ) * cδ ^ 2 * ((n : ℝ) ^ (-2 * t / (2 * t + 1))) ≤
        (1 / 4 : ℝ) * ((m : ℝ) * δ ^ 2) := by
      have hexp_eq : 1 / (2 * t + 1) + (-1 : ℝ) = -2 * t / (2 * t + 1) := by
        field_simp [show 2 * t + 1 ≠ 0 by linarith]; ring
      have hrpow_split : (n : ℝ) ^ (-2 * t / (2 * t + 1)) =
          ((n : ℝ) ^ (1 / (2 * t + 1))) * ((n : ℝ) ^ (-1 : ℝ)) := by
        rw [← Real.rpow_add hn_pos, hexp_eq]
      calc (1 / 8 : ℝ) * cδ ^ 2 * ((n : ℝ) ^ (-2 * t / (2 * t + 1)))
          = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ((n : ℝ) ^ (1 / (2 * t + 1)))) *
              (cδ ^ 2 * (n : ℝ)⁻¹) := by
            rw [hrpow_split, Real.rpow_neg_one]; ring
        _ ≤ (1 / 4 : ℝ) * (m : ℝ) * (cδ ^ 2 * (n : ℝ)⁻¹) := by gcongr
        _ = (1 / 4 : ℝ) * ((m : ℝ) * δ ^ 2) := by rw [hδ_sq]; ring
    exact hrate_low.trans hfano
  · -- Upper bound via optimal truncated projection estimator
    rw [heq_risk]
    let N : ℕ := Nat.ceil ((n : ℝ) ^ (1 / (2 * t + 1)))
    have hN_pos : 0 < N := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)
    let est_N : (Fin n → E) → Lp ℝ 2 μ := fun x ↦
      ∑ k ∈ Finset.range N, (MeasureTheory.empiricalFourierCoeff φ x k) • P k
    have hest_meas : @Measurable (Fin n → E) (Lp ℝ 2 μ) _ mLp est_N := by
      have hc_meas : ∀ k : ℕ, Measurable fun x : Fin n → E ↦
          MeasureTheory.empiricalFourierCoeff φ x k := fun k ↦ by
          simp_rw [MeasureTheory.empiricalFourierCoeff_apply]
          exact (Finset.measurable_sum Finset.univ fun i _ ↦
            (hφ_meas k).comp (measurable_pi_apply i)).const_mul _
      let L : (Fin N → ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
        { toFun := fun v ↦ ∑ k : Fin N, v k • P k.1
          map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by simp [smul_smul, Finset.smul_sum] }
      have hL_meas : @Measurable (Fin N → ℝ) (Lp ℝ 2 μ) inferInstance mLp L := by
        have hborel_eq : (inferInstance : MeasurableSpace (Fin N → ℝ)) = borel (Fin N → ℝ) :=
          BorelSpace.measurable_eq
        rw [hborel_eq]
        exact L.continuous_of_finiteDimensional.borel_measurable
      have hv_meas : Measurable (fun (x : Fin n → E) (k : Fin N) ↦
          MeasureTheory.empiricalFourierCoeff φ x k.1) :=
        Measurable.of_eval fun k : Fin N ↦ hc_meas k.1
      have hest_eq : est_N = L ∘ (fun (x : Fin n → E) (k : Fin N) ↦
          MeasureTheory.empiricalFourierCoeff φ x k.1) := funext fun x ↦ by
        simp only [Function.comp_apply, est_N, L, LinearMap.coe_mk, AddHom.coe_mk,
          Finset.sum_range]
      rw [hest_eq]
      exact hL_meas.comp hv_meas
    have hP0_mem : P 0 ∈ spectralDensityEllipsoid P lam t R := by
      have hP_ortho : ∀ {i j : ℕ}, i ≠ j → ⟪P i, P j⟫_ℝ = 0 :=
        fun hne ↦ P.orthonormal.inner_eq_zero hne
      have hP_self : ∀ i : ℕ, ⟪P i, P i⟫_ℝ = 1 := fun i ↦ by
        rw [real_inner_self_eq_norm_sq, P.orthonormal.1 i]; norm_num
      have hzero : ∀ k : ℕ, 1 ≤ k → ⟪P k, P 0⟫_ℝ ^ 2 * lam k ^ (-t) = 0 := fun k hk ↦ by
        rw [hP_ortho (by omega)]; simp
      refine ⟨⟨summable_of_ne_finset_zero (s := Finset.range 1) fun k hk ↦
        hzero k (not_lt.mp (Finset.mem_range.not.mp hk)), ?_⟩,
        ⟨φ 0, hφ_meas 0, fun x ↦ by rw [hφ0]; exact zero_le_one,
          by simp [hφ0], hP_coe 0⟩⟩
      rw [tsum_eq_sum (s := Finset.range 1) fun k hk ↦
        hzero k (not_lt.mp (Finset.mem_range.not.mp hk))]
      rw [Finset.range_one, Finset.sum_singleton, hP_self 0, one_pow, one_mul]
      exact hR_int.le
    have hrate_f : ∀ f ∈ spectralDensityEllipsoid P lam t R,
        MemLp (fun x ↦ est_N x - f) 2 (ν f) ∧
        ∫ x, ‖est_N x - f‖ ^ 2 ∂(ν f) ≤
          (c₂ ^ t * R ^ 2 + 2 * B ^ 2) * ((n : ℝ) ^ (-2 * t / (2 * t + 1))) := by
      intro f hf_mem
      obtain ⟨g_f, hg_meas, hg_nn, hfg, hνf⟩ := hν_rep f hf_mem
      obtain ⟨g₀, _, _, hint0, hfg₀⟩ := hf_mem.2
      have hint_gf : ∫ y, g_f y ∂μ = 1 := by
        rw [← hint0]
        exact integral_congr_ae (hfg.symm.trans hfg₀)
      have hQf_prob : IsProbabilityMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (g_f y))) := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal
            (((Lp.memLp f).ae_eq hfg).integrable one_le_two) (ae_of_all μ hg_nn),
          hint_gf, ENNReal.ofReal_one]
      have hprob_f : IsProbabilityMeasure (ν f) := by
        rw [hνf]
        infer_instance
      have hg_lp : MemLp g_f 2 μ := (Lp.memLp f).ae_eq hfg
      have hest_ae : ∀ x : Fin n → E, (est_N x - f : E → ℝ) =ᵐ[μ]
          fun y ↦ MeasureTheory.projectionEstimator φ (Finset.range N) x y - g_f y := fun x ↦ by
        have hsum_ae : ((∑ k ∈ Finset.range N,
            (MeasureTheory.empiricalFourierCoeff φ x k) • P k : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ]
            fun y ↦ MeasureTheory.projectionEstimator φ (Finset.range N) x y := by
          induction (Finset.range N) using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y hy
            rw [Finset.sum_empty, hy, Pi.zero_apply,
              MeasureTheory.projectionEstimator_apply, Finset.sum_empty]
          | insert k s hk ih =>
            rw [Finset.sum_insert hk]
            filter_upwards [Lp.coeFn_add ((MeasureTheory.empiricalFourierCoeff φ x k) • P k) _,
              Lp.coeFn_smul (MeasureTheory.empiricalFourierCoeff φ x k) (P k),
              hP_coe k, ih] with y hy1 hy2 hyP hyS
            rw [hy1, Pi.add_apply, hy2, Pi.smul_apply, smul_eq_mul, hyP, hyS,
              MeasureTheory.projectionEstimator_apply, MeasureTheory.projectionEstimator_apply,
              Finset.sum_insert hk]
        filter_upwards [hsum_ae, hfg] with y hyS hyg
        rw [Pi.sub_apply, hyS, hyg]
      have hnorm_sq_eq : ∀ x : Fin n → E, ‖est_N x - f‖ ^ 2 =
          ∫ y, (MeasureTheory.projectionEstimator φ (Finset.range N) x y - g_f y) ^ 2 ∂μ :=
        fun x ↦ by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (est_N x) f, hest_ae x] with y hysub hy
          rw [hysub, hy]; simp [sq]
      have hnorm_bdd : ∀ x : Fin n → E, ‖est_N x - f‖ ≤ (N : ℝ) * B + ‖f‖ := fun x ↦ by
        have h1 : ‖est_N x‖ ≤ (N : ℝ) * B := by
          calc ‖∑ k ∈ Finset.range N, (MeasureTheory.empiricalFourierCoeff φ x k) • P k‖
              ≤ ∑ k ∈ Finset.range N, ‖(MeasureTheory.empiricalFourierCoeff φ x k) • P k‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _k ∈ Finset.range N, B := Finset.sum_le_sum fun k _ ↦ by
                rw [norm_smul, Real.norm_eq_abs, P.orthonormal.1 k, mul_one,
                  MeasureTheory.empiricalFourierCoeff_apply, abs_mul,
                  abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
                calc (Fintype.card (Fin n) : ℝ)⁻¹ * |∑ i : Fin n, φ k (x i)|
                    ≤ (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, |φ k (x i)| :=
                      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
                        (inv_nonneg.mpr (Nat.cast_nonneg _))
                  _ ≤ (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ _i : Fin n, B :=
                      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbound k (x i))
                        (inv_nonneg.mpr (Nat.cast_nonneg _))
                  _ = B := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                      rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
            _ = (N : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        have htri := norm_sub_le (est_N x) f
        linarith
      have hsub_aem : AEStronglyMeasurable (fun x ↦ est_N x - f) (ν f) := by
        have hc_meas : ∀ k : ℕ, Measurable fun x : Fin n → E ↦
            MeasureTheory.empiricalFourierCoeff φ x k := fun k ↦ by
          simp_rw [MeasureTheory.empiricalFourierCoeff_apply]
          exact (Finset.measurable_sum Finset.univ fun i _ ↦
            (hφ_meas k).comp (measurable_pi_apply i)).const_mul _
        have hsum_aem : AEStronglyMeasurable est_N (ν f) := by
          have h1 : AEStronglyMeasurable
              (∑ k ∈ Finset.range N, fun x : Fin n → E ↦
                (MeasureTheory.empiricalFourierCoeff φ x k) • P k) (ν f) :=
            Finset.aestronglyMeasurable_sum (Finset.range N) fun k _ ↦
              ((continuous_id.smul (continuous_const : Continuous fun _ : ℝ ↦ P k))
                |>.comp_aestronglyMeasurable (hc_meas k).aestronglyMeasurable)
          have heq : (∑ k ∈ Finset.range N, fun x : Fin n → E ↦
              (MeasureTheory.empiricalFourierCoeff φ x k) • P k) = est_N :=
            funext fun x ↦ Finset.sum_apply x (Finset.range N) _
          rwa [heq] at h1
        exact hsum_aem.sub aestronglyMeasurable_const
      refine ⟨MemLp.of_bound hsub_aem ((N : ℝ) * B + ‖f‖) (ae_of_all (ν f) hnorm_bdd), ?_⟩
      simp_rw [hnorm_sq_eq]
      have hcoeff_eq : ∀ k : ℕ, ∫ y, g_f y * φ k y ∂μ = ⟪P k, f⟫_ℝ := fun k ↦ by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hP_coe k, hfg] with y hyP hyg
        rw [hyP, hyg]; simp [RCLike.inner_apply, mul_comm]
      have hparseval_g : HasSum (fun k : ℕ ↦ (∫ y, g_f y * φ k y ∂μ) ^ 2) (∫ y, g_f y ^ 2 ∂μ) := by
        have hfnorm : ‖f‖ ^ 2 = ∫ y, g_f y ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hfg] with y hyg
          rw [hyg]; simp [sq]
        have h1 : HasSum (fun k : ℕ ↦ ⟪P k, f⟫_ℝ • P k) f := by
          simpa only [P.repr_apply_apply] using P.hasSum_repr f
        have h2 := h1.map (innerSL ℝ f) (innerSL ℝ f).continuous
        have hfun : ((innerSL ℝ f) ∘ fun k : ℕ ↦ ⟪P k, f⟫_ℝ • P k) = fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2 :=
          funext fun k ↦ by
            simp only [Function.comp_apply, innerSL_apply_apply, real_inner_smul_right,
              real_inner_comm f (P k), sq]
        rw [hfun, innerSL_apply_apply, real_inner_self_eq_norm_sq] at h2
        simpa only [hcoeff_eq, hfnorm] using h2
      have hsob_term : ∀ k : ℕ,
          (((k : ℝ) + 1) ^ t) ^ 2 * ⟪P k, f⟫_ℝ ^ 2 ≤ c₂ ^ t * (⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t)) :=
        fun k ↦ by
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hrpow_mono : (c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ)) ^ (-t) ≤ lam k ^ (-t) :=
            Real.rpow_le_rpow_of_nonpos (hlam_pos k) (hlam_le k) (by linarith)
          have hrpow_id : (c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ)) ^ (-t) =
              c₂ ^ (-t) * ((k : ℝ) + 1) ^ (2 * t) := by
            rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg hk_pos.le _), ← Real.rpow_mul hk_pos.le]
            ring_nf
          have hsq_rpow : (((k : ℝ) + 1) ^ t) ^ 2 = ((k : ℝ) + 1) ^ (2 * t) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; ring_nf
          have hc_inv : c₂ ^ t * c₂ ^ (-t) = 1 := by
            rw [← Real.rpow_add hc₂, add_neg_cancel, Real.rpow_zero]
          calc (((k : ℝ) + 1) ^ t) ^ 2 * ⟪P k, f⟫_ℝ ^ 2
              = c₂ ^ t * (c₂ ^ (-t) * ((k : ℝ) + 1) ^ (2 * t)) * ⟪P k, f⟫_ℝ ^ 2 := by
                rw [hsq_rpow, ← mul_assoc, hc_inv, one_mul]
            _ ≤ c₂ ^ t * lam k ^ (-t) * ⟪P k, f⟫_ℝ ^ 2 := by rw [← hrpow_id]; gcongr
            _ = c₂ ^ t * (⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t)) := by ring
      have hsob_summ : Summable
          (fun k : ℕ ↦ (((k : ℝ) + 1) ^ t) ^ 2 * (∫ y, g_f y * φ k y ∂μ) ^ 2) := by
        simp_rw [hcoeff_eq]
        exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          hsob_term (hf_mem.1.1.mul_left (c₂ ^ t))
      have hsob_ellip : ∑' k : ℕ, (((k : ℝ) + 1) ^ t) ^ 2 * (∫ y, g_f y * φ k y ∂μ) ^ 2 ≤
          c₂ ^ t * R ^ 2 := by
        have hsum_le := hsob_summ.tsum_le_tsum
          (fun k ↦ by simp_rw [hcoeff_eq]; exact hsob_term k) (hf_mem.1.1.mul_left (c₂ ^ t))
        rw [tsum_mul_left] at hsum_le
        exact hsum_le.trans (mul_le_mul_of_nonneg_left hf_mem.1.2 (by positivity))
      have hindep : Pairwise fun i i' : Fin n ↦
          IndepFun (fun x : Fin n → E ↦ x i) (fun x : Fin n → E ↦ x i') (ν f) := by
        rw [hνf]
        have hi : ProbabilityTheory.iIndepFun (fun i (x : Fin n → E) ↦ x i)
            (Measure.pi fun _ : Fin n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (g_f y))) :=
          ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
        intro i i' hne
        exact hi.indepFun hne
      have hmap : ∀ i : Fin n, (ν f).map (fun x : Fin n → E ↦ x i) =
          μ.withDensity (fun y ↦ ENNReal.ofReal (g_f y)) := fun i ↦ by
        rw [hνf]
        have h1 := Measure.pi_map_eval
          (fun _ : Fin n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (g_f y))) i
        rw [hQf_prob.measure_univ, Finset.prod_const_one, one_smul] at h1
        exact h1
      simpa only [Fintype.card_fin] using
        MeasureTheory.integral_projectionEstimator_mise_le_rpow_of_sobolev (P := ν f)
          (X := fun (i : Fin n) (x : Fin n → E) ↦ x i) horth hg_meas.aemeasurable
          (ae_of_all μ hg_nn) hg_lp hparseval_g ht_pos (by positivity) hsob_summ hsob_ellip
          hbound (fun i ↦ (measurable_pi_apply i).aemeasurable) hindep hmap
    have hbdd_sup : BddAbove (Set.range fun f : spectralDensityEllipsoid P lam t R ↦
        ∫ x, ‖est_N x - f.1‖ ^ 2 ∂(ν f.1)) := by
      refine ⟨(c₂ ^ t * R ^ 2 + 2 * B ^ 2) * ((n : ℝ) ^ (-2 * t / (2 * t + 1))), ?_⟩
      rintro _ ⟨f, rfl⟩
      exact (hrate_f f.1 f.2).2
    have hsup_le : (⨆ f : spectralDensityEllipsoid P lam t R,
        ∫ x, ‖est_N x - f.1‖ ^ 2 ∂(ν f.1)) ≤
        (c₂ ^ t * R ^ 2 + 2 * B ^ 2) * ((n : ℝ) ^ (-2 * t / (2 * t + 1))) := by
      have : Nonempty (spectralDensityEllipsoid P lam t R) := ⟨⟨P 0, hP0_mem⟩⟩
      exact ciSup_le fun f ↦ (hrate_f f.1 f.2).2
    rw [twinMinimaxRisk_def]
    refine (csInf_le ⟨0, ?_⟩ ?_).trans hsup_le
    · rintro M ⟨est, -, -, hbdd, rfl⟩
      have : Nonempty (spectralDensityEllipsoid P lam t R) := ⟨⟨P 0, hP0_mem⟩⟩
      exact le_ciSup_of_le hbdd ⟨P 0, hP0_mem⟩ (integral_nonneg fun _ ↦ sq_nonneg _)
    · exact ⟨est_N, hest_meas, fun f hf ↦ (hrate_f f hf).1, hbdd_sup, rfl⟩

/-- **Non-vacuity witness for `twin_minimax_rate_equiv`**: for every sample size `n`, group
element `g`, and measurable sample transport equivalence `Φ_g`, there exist explicit equivariant
density-estimation observation channels `(ν, ν_g)` satisfying every hypothesis of
`twin_minimax_rate_equiv`. -/
theorem exists_equivariant_density_channel {G E : Type*} [Group G] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] {μ : Measure E} [IsProbabilityMeasure μ]
    [IsSMulQuasiInvariant G E μ] (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ)
    (g : G) (n : ℕ) (Φ_g : (Fin n → E) ≃ᵐ (Fin n → E)) :
    ∃ (ν ν_g : Lp ℝ 2 μ → Measure (Fin n → E)),
      (∀ f ∈ spectralDensityEllipsoid P lam t R,
        ν_g (twinTransportOp μ g f) = (ν f).map Φ_g) ∧
      (∀ f ∈ spectralDensityEllipsoid P lam t R, ∃ g_f : E → ℝ,
        Measurable g_f ∧ (∀ y, 0 ≤ g_f y) ∧ (f : E → ℝ) =ᵐ[μ] g_f ∧
          ν f = Measure.pi fun _ : Fin n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (g_f y))) := by
  classical
  let ν : Lp ℝ 2 μ → Measure (Fin n → E) := fun f ↦
    if hf : f ∈ spectralDensityEllipsoid P lam t R then
      Measure.pi fun _ : Fin n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (Classical.choose hf.2 y))
    else 0
  let ν_g : Lp ℝ 2 μ → Measure (Fin n → E) := fun h ↦
    (ν ((twinTransportOp μ g).symm h)).map Φ_g
  refine ⟨ν, ν_g, ?_, ?_⟩
  · intro _ _
    dsimp only [ν_g]
    rw [LinearIsometryEquiv.symm_apply_apply]
  · intro f hf
    obtain ⟨hg_meas, hg_nn, _, hfg⟩ := Classical.choose_spec hf.2
    exact ⟨Classical.choose hf.2, hg_meas, hg_nn, hfg, dite_eq_left hf⟩

/-- Two-element reflection group `ℤ / 2ℤ` acting on `ℝ` by `id • x = x` and `flip • x = 1 - x`,
preserving `MeasureTheory.unitIntervalVolume`. -/
inductive UnitIntervalFlip : Type
  | id
  | flip
  deriving DecidableEq

namespace UnitIntervalFlip

instance instOne : One UnitIntervalFlip where
  one := .id

instance instMul : Mul UnitIntervalFlip where
  mul
    | .id, g => g
    | g, .id => g
    | .flip, .flip => .id

instance instInv : Inv UnitIntervalFlip where
  inv g := g

@[simp, grind =] theorem one_def : (1 : UnitIntervalFlip) = .id := rfl
@[simp, grind =] theorem mul_id (g : UnitIntervalFlip) : g * .id = g := by cases g <;> rfl
@[simp, grind =] theorem id_mul (g : UnitIntervalFlip) : .id * g = g := by cases g <;> rfl
@[simp, grind =] theorem flip_mul_flip : UnitIntervalFlip.flip * .flip = .id := rfl
@[simp, grind =] theorem inv_eq (g : UnitIntervalFlip) : g⁻¹ = g := rfl

instance instGroup : Group UnitIntervalFlip where
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

instance instSMulReal : SMul UnitIntervalFlip ℝ where
  smul
    | .id, x => x
    | .flip, x => 1 - x

@[simp, grind =] theorem smul_id (x : ℝ) : (UnitIntervalFlip.id : UnitIntervalFlip) • x = x := rfl
@[simp, grind =] theorem smul_flip (x : ℝ) :
    (UnitIntervalFlip.flip : UnitIntervalFlip) • x = 1 - x := rfl

instance instMulActionReal : MulAction UnitIntervalFlip ℝ where
  one_smul x := rfl
  mul_smul a b x := by
    cases a <;> cases b <;> simp [smul_id, smul_flip]

instance instMeasurableConstSMulReal : MeasurableConstSMul UnitIntervalFlip ℝ where
  measurable_const_smul g := by
    cases g
    · change Measurable fun x : ℝ ↦ x
      exact measurable_id
    · change Measurable fun x : ℝ ↦ (1 : ℝ) - x
      exact measurable_const.sub measurable_id

theorem flip_ne_one : (UnitIntervalFlip.flip : UnitIntervalFlip) ≠ 1 := by
  decide

private lemma map_const_sub_volume (c : ℝ) :
    Measure.map (fun x : ℝ ↦ c - x) (volume : Measure ℝ) = volume := by
  have hcomp : (fun x : ℝ ↦ c - x) = (fun y : ℝ ↦ y + c) ∘ (fun x : ℝ ↦ -x) :=
    funext fun x ↦ by simp [sub_eq_add_neg, add_comm]
  rw [hcomp, ← Measure.map_map (measurable_add_const c) measurable_neg,
    Measure.map_neg_eq_self (volume : Measure ℝ), map_add_right_eq_self]

instance instSMulInvariantMeasureUnitIntervalVolume :
    SMulInvariantMeasure UnitIntervalFlip ℝ MeasureTheory.unitIntervalVolume where
  measure_preimage_smul g s hs := by
    cases g
    · simp [smul_id]
    · have himg : (fun x : ℝ ↦ (1 : ℝ) - x) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith
      have h1 : (fun x : ℝ ↦ (UnitIntervalFlip.flip : UnitIntervalFlip) • x) =
          fun x : ℝ ↦ (1 : ℝ) - x := funext smul_flip
      have hemb : MeasurableEmbedding (fun x : ℝ ↦ (1 : ℝ) - x) :=
        (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
      rw [MeasureTheory.unitIntervalVolume_def,
        ← Measure.map_apply (measurable_const_smul UnitIntervalFlip.flip) hs, h1]
      conv_lhs => rw [← himg]
      rw [← hemb.restrict_map, map_const_sub_volume 1]

end UnitIntervalFlip

/-- **Unconditional non-degenerate concrete witness for `twin_minimax_rate_equiv`**:
on `(ℝ, MeasureTheory.unitIntervalVolume)` with the Walsh orthonormal basis
`P := MeasureTheory.walshHilbertBasis`, `φ := MeasureTheory.walshFun`, `B := 1`,
`lam := fun k ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)`, `c₁ := 1`, `c₂ := 1`, `t := 1`, `R := 2`, and the
nontrivial reflection group `UnitIntervalFlip` (`g := UnitIntervalFlip.flip ≠ 1` acting by
`flip • x = 1 - x`), every hypothesis and the full conclusion of `twin_minimax_rate_equiv`
hold unconditionally, together with explicit equivariant observation channels `(ν, ν_g)` via
`exists_equivariant_density_channel`. -/
theorem twin_minimax_rate_equiv_nonvacuity_witness :
    let μ : Measure ℝ := MeasureTheory.unitIntervalVolume
    let P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ) := MeasureTheory.walshHilbertBasis
    let φ : ℕ → ℝ → ℝ := MeasureTheory.walshFun
    let B : ℝ := 1
    let lam : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)
    let c₁ : ℝ := 1
    let c₂ : ℝ := 1
    let t : ℝ := 1
    let R : ℝ := 2
    let g : UnitIntervalFlip := UnitIntervalFlip.flip
    g ≠ 1 ∧
    (∀ x : ℝ, g • x = 1 - x) ∧
    (∀ k : ℕ, (P k : ℝ → ℝ) =ᵐ[μ] φ k) ∧
    (∀ k : ℕ, Measurable (φ k)) ∧
    (∀ x : ℝ, φ 0 x = 1) ∧
    (∀ N : ℕ, MeasureTheory.IsL2OrthonormalOn φ (Finset.range N) μ) ∧
    0 < B ∧
    (∀ k : ℕ, ∀ x : ℝ, |φ k x| ≤ B) ∧
    0 < c₁ ∧ 0 < c₂ ∧ (1 / 2 : ℝ) < t ∧ 0 < R ∧
    (∀ k : ℕ, 0 < lam k) ∧
    (∀ k : ℕ, lam k ≤ lam 0) ∧
    (∀ k : ℕ, c₁ * ((k : ℝ) + 1) ^ (-2 : ℝ) ≤ lam k) ∧
    (∀ k : ℕ, lam k ≤ c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ)) ∧
    lam 0 ^ (-t) < R ^ 2 ∧
    ∃ (C_low C_up : ℝ) (N₀ : ℕ), 0 < C_low ∧ 0 < C_up ∧
      ∀ (n : ℕ), N₀ ≤ n →
        (∃ (ν ν_g : Lp ℝ 2 μ → Measure (Fin n → ℝ))
          (Φ_g : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ)),
          (∀ f ∈ spectralDensityEllipsoid P lam t R,
            ν_g (twinTransportOp μ g f) = (ν f).map Φ_g) ∧
          (∀ f ∈ spectralDensityEllipsoid P lam t R, ∃ g_f : ℝ → ℝ,
            Measurable g_f ∧ (∀ y, 0 ≤ g_f y) ∧ (f : ℝ → ℝ) =ᵐ[μ] g_f ∧
              ν f = Measure.pi fun _ : Fin n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (g_f y)))) ∧
        ∀ (ν ν_g : Lp ℝ 2 μ → Measure (Fin n → ℝ))
          (Φ_g : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ)),
          (∀ f ∈ spectralDensityEllipsoid P lam t R,
            ν_g (twinTransportOp μ g f) = (ν f).map Φ_g) →
          (∀ f ∈ spectralDensityEllipsoid P lam t R, ∃ g_f : ℝ → ℝ,
            Measurable g_f ∧ (∀ y, 0 ≤ g_f y) ∧ (f : ℝ → ℝ) =ᵐ[μ] g_f ∧
              ν f = Measure.pi fun _ : Fin n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (g_f y))) →
          twinMinimaxRisk (twinSpectralDensityEllipsoid P lam t R g) ν_g =
            twinMinimaxRisk (spectralDensityEllipsoid P lam t R) ν ∧
          C_low * ((n : ℝ) ^ (-2 * t / (2 * t + 1))) ≤
            twinMinimaxRisk (twinSpectralDensityEllipsoid P lam t R g) ν_g ∧
          twinMinimaxRisk (twinSpectralDensityEllipsoid P lam t R g) ν_g ≤
            C_up * ((n : ℝ) ^ (-2 * t / (2 * t + 1))) := by
  intro μ P φ B lam c₁ c₂ t R g
  have hP_coe : ∀ k : ℕ, (P k : ℝ → ℝ) =ᵐ[μ] φ k := fun k ↦ by
    change (⇑(MeasureTheory.walshHilbertBasis k) : ℝ → ℝ) =ᵐ[MeasureTheory.unitIntervalVolume]
      MeasureTheory.walshFun k
    rw [MeasureTheory.coe_walshHilbertBasis]
    exact MeasureTheory.coeFn_walshL2 k
  have hφ_meas : ∀ k : ℕ, Measurable (φ k) := MeasureTheory.measurable_walshFun
  have hφ0 : ∀ x : ℝ, φ 0 x = 1 := MeasureTheory.walshFun_zero
  have horth : ∀ N : ℕ, MeasureTheory.IsL2OrthonormalOn φ (Finset.range N) μ := fun N ↦ by
    rw [MeasureTheory.isL2OrthonormalOn_iff]
    refine ⟨fun j _ ↦ MeasureTheory.memLp_walshFun j, fun j _ ↦ ?_, fun j _ k _ hjk ↦ ?_⟩
    · have hinner : ∫ y, φ j y ^ 2 ∂μ = ⟪MeasureTheory.walshL2 j, MeasureTheory.walshL2 j⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MeasureTheory.coeFn_walshL2 j] with y hy
        dsimp only [φ]
        simp only [hy, RCLike.inner_apply, conj_trivial, ← sq]
      rw [hinner, MeasureTheory.inner_walshL2, ite_eq_left rfl]
    · have hinner : ∫ y, φ j y * φ k y ∂μ =
          ⟪MeasureTheory.walshL2 j, MeasureTheory.walshL2 k⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MeasureTheory.coeFn_walshL2 j, MeasureTheory.coeFn_walshL2 k] with y hyj hyk
        dsimp only [φ]
        simp [hyj, hyk, mul_comm]
      rw [hinner, MeasureTheory.inner_walshL2, ite_eq_right hjk]
  have hB : 0 < B := by norm_num [B]
  have hbound : ∀ k : ℕ, ∀ x : ℝ, |φ k x| ≤ B := fun k x ↦ by
    simp [φ, B, MeasureTheory.abs_walshFun]
  have hc₁ : 0 < c₁ := by norm_num [c₁]
  have hc₂ : 0 < c₂ := by norm_num [c₂]
  have ht : (1 / 2 : ℝ) < t := by norm_num [t]
  have hR : 0 < R := by norm_num [R]
  have hlam_pos : ∀ k : ℕ, 0 < lam k := fun k ↦
    Real.rpow_pos_of_pos (by positivity) _
  have hlam_anti : ∀ k : ℕ, lam k ≤ lam 0 := fun k ↦ by
    dsimp only [lam]
    have h01 : (0 : ℝ) < (0 : ℕ) + 1 := by norm_num
    have h1k : ((0 : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      simp
    exact Real.rpow_le_rpow_of_nonpos h01 h1k (by norm_num)
  have hlam_ge : ∀ k : ℕ, c₁ * ((k : ℝ) + 1) ^ (-2 : ℝ) ≤ lam k := fun k ↦ by
    simp [c₁, lam]
  have hlam_le : ∀ k : ℕ, lam k ≤ c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ) := fun k ↦ by
    simp [c₂, lam]
  have hR_int : lam 0 ^ (-t) < R ^ 2 := by
    norm_num [lam, t, R]
  obtain ⟨C_low, C_up, N₀, hC_low, hC_up, hrate⟩ :=
    twin_minimax_rate_equiv P hP_coe hφ_meas hφ0 horth hB hbound hc₁ hc₂ ht hR
      hlam_pos hlam_anti hlam_ge hlam_le hR_int g
  refine ⟨UnitIntervalFlip.flip_ne_one, UnitIntervalFlip.smul_flip,
    hP_coe, hφ_meas, hφ0, horth, hB, hbound, hc₁, hc₂, ht, hR,
    hlam_pos, hlam_anti, hlam_ge, hlam_le, hR_int,
    C_low, C_up, N₀, hC_low, hC_up, fun n hn ↦ ?_⟩
  refine ⟨?_, fun ν ν_g Φ_g hν_g hν_rep ↦ hrate n hn ν ν_g Φ_g hν_g hν_rep⟩
  let Φ_g : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrRight fun _ ↦ twinActionEquiv g
  obtain ⟨ν, ν_g, h1, h2⟩ := exists_equivariant_density_channel P lam t R g n Φ_g
  exact ⟨ν, ν_g, Φ_g, h1, h2⟩

end MinimaxRateEquivalence

end Papers.arxiv_2512_13073

end
