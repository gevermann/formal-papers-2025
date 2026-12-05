module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.Defs

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Conformal.InnerProduct
import TauCeti.Analysis.Calculus.Conformal.Liouville
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Higher-Dimensional Conformal $C^3$ Regularity ($N \ge 3$)

This helper module establishes higher-dimensional conformal $C^3$ interior regularity for
$C^2$ orientation-preserving conformal mappings in dimension $N \ge 3$, supporting the
three-dimensional and higher-dimensional Liouville rigidity proof in
`Papers/arxiv-2504.09600/ConformalRigidity.lean`.

## Main declarations

- `Papers.«arxiv-2504.09600».orthPos_mulVec_inner`: isometric action of $SO(N)$ matrices on
  $\mathbb{R}^N$.
- `Papers.«arxiv-2504.09600».contDiffOn_three_of_conformal`: every $C^2$ orientation-preserving
conformal
  map on an open subset of $\mathbb{R}^N$ ($N \ge 3$) is $C^3$ on that open set, obtained by
  showing $\rho^{1 - N/2}$ is weakly harmonic and applying Weyl's lemma together with the
  Koszul formula.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 5 (`\label{s5}`), Lemma `\label{l9}` (interior $C^3$ regularity step for $N \ge 3$).
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace MeasureTheory Metric Set Topology TopologicalSpace
open scoped Matrix ContDiff ENNReal RealInnerProductSpace Gradient Distributions Convolution

lemma orthPos_mulVec_inner {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R ∈ orthPos N)
    (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪R.toEuclideanLin u, R.toEuclideanLin v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have horth := (mem_orthPos_iff.mp hR).1
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  change ⟪u, (Rᵀ.toEuclideanLin.comp R.toEuclideanLin) v⟫_ℝ = ⟪u, v⟫_ℝ
  have hcomp : Rᵀ.toEuclideanLin.comp R.toEuclideanLin = (Rᵀ * R).toEuclideanLin := by
    ext w i
    change (Rᵀ *ᵥ (R *ᵥ w.ofLp)) i = ((Rᵀ * R) *ᵥ w.ofLp) i
    rw [Matrix.mulVec_mulVec]
  rw [hcomp, horth]
  simp

private lemma cofactorMatrix_eq_of_mem_conformalSet {N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F ∈ conformalSet N) :
    ∃ δ > 0, ∃ R ∈ orthPos N,
      F = δ • R ∧ F.det = δ ^ N ∧ cofactorMatrix F = (δ ^ (N - 1)) • R := by
  obtain ⟨δ, hδ, R, hR, rfl⟩ := mem_conformalSet_iff.mp hF
  obtain ⟨horth, hdetR⟩ := mem_orthPos_iff.mp hR
  have hdetF : (δ • R).det = δ ^ N := by
    rw [Matrix.det_smul, Fintype.card_fin, hdetR, mul_one]
  refine ⟨δ, hδ, R, hR, rfl, hdetF, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · ext i; exact Fin.elim0 i
  · have hmul : (δ • R)ᵀ * cofactorMatrix (δ • R) = (δ • R).det • 1 := by
      rw [cofactorMatrix_def]
      calc (δ • R)ᵀ * (δ • R).adjugateᵀ
          = ((δ • R).adjugate * (δ • R))ᵀ := (Matrix.transpose_mul _ _).symm
        _ = ((δ • R).det • 1)ᵀ := by rw [Matrix.adjugate_mul]
        _ = (δ • R).det • 1 := by simp
    have hmul2 : R * ((δ • R)ᵀ * cofactorMatrix (δ • R)) = R * ((δ • R).det • 1) :=
      congrArg (R * ·) hmul
    have hRmul : R * Rᵀ = 1 := mul_eq_one_comm.mp horth
    rw [Matrix.transpose_smul, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_assoc, hRmul,
      one_mul, Matrix.mul_smul, mul_one, hdetF] at hmul2
    have hpow : δ ^ N = δ * δ ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN_pos, pow_succ']
    rw [hpow, mul_smul] at hmul2
    exact smul_right_injective _ hδ.ne' hmul2

private lemma rpow_det_identity_of_mem_conformalSet {N : ℕ} (hN : 1 ≤ N)
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : F ∈ conformalSet N) :
    let δ := F.det ^ (1 / (N : ℝ))
    0 < F.det ∧
      (∀ u v : EuclideanSpace ℝ (Fin N),
        (δ⁻¹) ^ 2 * ⟪F.toEuclideanLin u, F.toEuclideanLin v⟫_ℝ = ⟪u, v⟫_ℝ) := by
  obtain ⟨δ₀, hδ₀, R, hR, hFR, hdetF, _⟩ := cofactorMatrix_eq_of_mem_conformalSet hF
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdet_pos : 0 < F.det := hdetF ▸ pow_pos hδ₀ N
  have hδ_eq : F.det ^ (1 / (N : ℝ)) = δ₀ := by
    rw [hdetF, ← Real.rpow_natCast δ₀ N, ← Real.rpow_mul hδ₀.le, mul_one_div_cancel hN_ne,
      Real.rpow_one]
  refine ⟨hdet_pos, fun u v ↦ ?_⟩
  rw [hδ_eq, hFR, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
    real_inner_smul_right, orthPos_mulVec_inner hR, inv_pow]
  have hδ₀2 : δ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hδ₀.ne'
  field_simp

private def christoffelVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g a b : E) : E :=
  ⟪a, b⟫_ℝ • g - ⟪g, a⟫_ℝ • b - ⟪g, b⟫_ℝ • a

private lemma conformal_integral_symm {N : ℕ} (hN : 3 ≤ N)
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiffOn ℝ 2 f U)
    (hρ : ∀ x ∈ (U : Set _), ∀ u v, ρ x ^ 2 * ⟪fderiv ℝ f x u, fderiv ℝ f x v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hρ0 : ∀ x ∈ (U : Set _), 0 < ρ x)
    (hρc1 : ContDiffOn ℝ 1 ρ U)
    (hD2_cont : ∀ u v : EuclideanSpace ℝ (Fin N),
      ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ f) x u v) U)
    (φ : 𝓓(U, ℝ)) (u v w z : EuclideanSpace ℝ (Fin N)) :
    let α : ℝ := -(N : ℝ) / 2
    ∫ x, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x w) *
        (ρ x ^ α * ⟪christoffelVec (∇ ρ x) u v, z⟫_ℝ) +
      (φ : EuclideanSpace ℝ (Fin N) → ℝ) x * (ρ x ^ (α - 1) *
        ((3 + α) * ⟪∇ ρ x, w⟫_ℝ * ⟪christoffelVec (∇ ρ x) u v, z⟫_ℝ +
          ⟪christoffelVec (∇ ρ x) w z, christoffelVec (∇ ρ x) u v⟫_ℝ)) =
    ∫ x, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x u) *
        (ρ x ^ α * ⟪christoffelVec (∇ ρ x) w v, z⟫_ℝ) +
      (φ : EuclideanSpace ℝ (Fin N) → ℝ) x * (ρ x ^ (α - 1) *
        ((3 + α) * ⟪∇ ρ x, u⟫_ℝ * ⟪christoffelVec (∇ ρ x) w v, z⟫_ℝ +
          ⟪christoffelVec (∇ ρ x) u z, christoffelVec (∇ ρ x) w v⟫_ℝ)) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hfin : 3 ≤ Module.finrank ℝ E := by simpa [E, finrank_euclideanSpace_fin] using hN
  have hfin_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hfin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
  have hKoszul : ∀ x ∈ (U : Set E), ∀ a b,
      ρ x • fderiv ℝ (fderiv ℝ f) x a b = fderiv ℝ f x (christoffelVec (∇ ρ x) a b) :=
    fun x hx a b ↦ TauCeti.smul_fderiv_fderiv_apply_eq_of_inner_fderiv rfl hf U.isOpen hρ hρ0 hx a b
  let α : ℝ := -(N : ℝ) / 2
  dsimp only
  let K : Set E := tsupport (φ : E → ℝ)
  have hKc : IsCompact K := φ.hasCompactSupport.isCompact
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_supp, hχ_U⟩ :=
    hKc.exists_contDiff_cutoff U.isOpen φ.tsupport_subset
  let g₀ : E → E := fun x ↦ ρ x ^ (3 + α) • fderiv ℝ f x z
  let g : E → E := fun x ↦ χ x • g₀ x
  have hρpow_cd : ContDiffOn ℝ 1 (fun x ↦ ρ x ^ (3 + α)) U :=
    hρc1.rpow contDiffOn_const fun x hx ↦ (hρ0 x hx).ne'
  have hfz_cd : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ f x z) U :=
    (hf.fderiv_of_isOpen U.isOpen (by norm_num)).clm_apply contDiffOn_const
  have hg₀_cd : ContDiffOn ℝ 1 g₀ U := hρpow_cd.smul hfz_cd
  have hg_cd : ContDiff ℝ 1 g := by
    refine contDiff_of_contDiffOn_union_of_isOpen (s := U) (t := (tsupport χ)ᶜ)
      ((hχ_cd.contDiffOn.of_le (by simp)).smul hg₀_cd) ?_ ?_
      U.isOpen (isClosed_tsupport χ).isOpen_compl
    · refine (contDiffOn_const (c := (0 : E)) (n := 1) (s := (tsupport χ)ᶜ)).congr_mono
        (fun x hx ↦ ?_) subset_rfl
      have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [g, h0]
    · ext x
      simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hx : x ∈ tsupport χ
      · exact Or.inl (hχ_U hx)
      · exact Or.inr hx
  have hg_supp : HasCompactSupport g := hχ_supp.smul_right
  have hg_cont : Continuous g := hg_cd.continuous
  have hg_eqOn_K : ∀ x ∈ K, χ x = 1 ∧ fderiv ℝ χ x = 0 := fun x hx ↦ by
    have hx_int : x ∈ interior (χ ⁻¹' {1}) := hχ_one hx
    have hev : χ =ᶠ[𝓝 x] (1 : E → ℝ) :=
      eventually_of_mem (isOpen_interior.mem_nhds hx_int) fun y hy ↦
        (interior_subset hy : χ y = 1)
    exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; simp⟩
  have hg_K : ∀ x ∈ K, g x = g₀ x := fun x hx ↦ by
    simp [g, (hg_eqOn_K x hx).1]
  have hdg_K : ∀ x ∈ K, ∀ d : E, fderiv ℝ g x d = fderiv ℝ g₀ x d := fun x hx d ↦ by
    have hx_int : x ∈ interior (χ ⁻¹' {1}) := hχ_one hx
    have hev : g =ᶠ[𝓝 x] g₀ := by
      filter_upwards [isOpen_interior.mem_nhds hx_int] with y hy
      have h1 : χ y = 1 := interior_subset hy
      simp [g, h1]
    rw [hev.fderiv_eq]
  have hdg₀_K : ∀ x ∈ K, ∀ d : E, fderiv ℝ g₀ x d =
      ((3 + α) * ρ x ^ (2 + α) * ⟪∇ ρ x, d⟫_ℝ) • fderiv ℝ f x z +
        (ρ x ^ (3 + α)) • fderiv ℝ (fderiv ℝ f) x d z := fun x hx d ↦ by
    have hxU : x ∈ (U : Set E) := φ.tsupport_subset hx
    have hρx : ContDiffAt ℝ 1 ρ x := hρc1.contDiffAt (U.isOpen.mem_nhds hxU)
    have hρd : HasFDerivAt ρ (InnerProductSpace.toDual ℝ E (∇ ρ x)) x :=
      hasGradientAt_iff_hasFDerivAt.1 (hρx.differentiableAt one_ne_zero).hasGradientAt
    have hpow : HasFDerivAt (fun y ↦ ρ y ^ (3 + α))
        (((3 + α) * ρ x ^ (3 + α - 1)) • InnerProductSpace.toDual ℝ E (∇ ρ x)) x :=
      hρd.rpow_const (Or.inl (hρ0 x hxU).ne')
    have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (U.isOpen.mem_nhds hxU)
    have hfdz : HasFDerivAt (fun y ↦ fderiv ℝ f y z)
        ((fderiv ℝ (fderiv ℝ f) x).flip z) x :=
      hfx.hasFDerivAt_fderiv_apply le_rfl z
    have hsm := (hpow.smul hfdz).fderiv
    change fderiv ℝ (fun y ↦ ρ y ^ (3 + α) • fderiv ℝ f y z) x = _ at hsm
    change fderiv ℝ (fun y ↦ ρ y ^ (3 + α) • fderiv ℝ f y z) x d = _
    rw [hsm]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul,
      show (3 + α - 1 : ℝ) = 2 + α by ring]
    rw [InnerProductSpace.toDual_apply_apply, mul_assoc, add_comm]
  let η : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hη_tend : Tendsto (fun n ↦ (η n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  let gn : ℕ → E → E := fun n ↦ (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hgn_cd : ∀ n, ContDiff ℝ ∞ (gn n) := fun n ↦ by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (gn n) :=
      (η n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ((η n).contDiff_normed (n := (⊤ : ℕ∞))) hg_cont.locallyIntegrable
    exact h1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hgn_tend : TendstoUniformly gn g atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution hη_tend
      (hg_supp.uniformContinuous_of_continuous hg_cont)
  have hdg_cont : Continuous (fun x ↦ fderiv ℝ g x) := hg_cd.continuous_fderiv one_ne_zero
  have hconv_eq : ∀ (d : E) (n : ℕ), (fun x ↦ fderiv ℝ (gn n) x d) =
      ((η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y ↦ fderiv ℝ g y d)) := fun d n ↦ funext fun x ↦
    hg_supp.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
      (η n).integrable_normed.locallyIntegrable hg_cd x d
  have hgn_tend_K : TendstoUniformlyOn gn g atTop K := hgn_tend.tendstoUniformlyOn
  have hdgn_tend : ∀ d : E, TendstoUniformlyOn (fun n x ↦ fderiv ℝ (gn n) x d)
      (fun x ↦ fderiv ℝ g x d) atTop K := fun d ↦ by
    have hconv_d : (fun n x ↦ fderiv ℝ (gn n) x d) =
        fun n ↦ ((η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y ↦ fderiv ℝ g y d)) := funext fun n ↦ hconv_eq d n
    rw [hconv_d]
    have hdg_d_cont : Continuous (fun y ↦ fderiv ℝ g y d) :=
      hdg_cont.clm_apply continuous_const
    have hdg_d_supp : HasCompactSupport (fun y ↦ fderiv ℝ g y d) :=
      (hg_supp.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E ↦ A d) (zero_apply d)
    exact (ContDiffBump.tendstoUniformly_normed_convolution hη_tend
      (hdg_d_supp.uniformContinuous_of_continuous hdg_d_cont)).tendstoUniformlyOn
  have hsymm_n : ∀ n : ℕ,
      ∫ x, ⟪fderiv ℝ (fun y ↦ (φ : E → ℝ) y • gn n y) x w,
          fderiv ℝ (fderiv ℝ f) x u v⟫_ℝ =
      ∫ x, ⟪fderiv ℝ (fun y ↦ (φ : E → ℝ) y • gn n y) x u,
          fderiv ℝ (fderiv ℝ f) x w v⟫_ℝ := by
    intro n
    have hcomm : ∀ a b : E,
        ∫ x, ⟪fderiv ℝ (fun y ↦ (φ : E → ℝ) y • gn n y) x a,
            fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ =
        -∫ x, ⟪fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ (φ : E → ℝ) y' • gn n y') y a) x b,
            fderiv ℝ f x v⟫_ℝ := fun a b ↦ by
      let ψn : E → E := fun y ↦ (φ : E → ℝ) y • gn n y
      have hψn_cd : ContDiff ℝ ∞ ψn :=
        (φ.contDiff.of_le (by simp)).smul (hgn_cd n)
      have hψn_supp : HasCompactSupport ψn := φ.hasCompactSupport.smul_right
      have hψn_U : tsupport ψn ⊆ U :=
        (tsupport_smul_subset_left _ _).trans φ.tsupport_subset
      let θ : E → E := fun y ↦ fderiv ℝ ψn y a
      have hθ_cd : ContDiff ℝ ∞ θ :=
        (hψn_cd.fderiv_right (by simp)).clm_apply contDiff_const
      have hθ_supp : HasCompactSupport θ :=
        (hψn_supp.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E ↦ A a) (zero_apply a)
      have hθ_U : tsupport θ ⊆ U := by
        refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans hψn_U
        by_contra hnot
        have h0 : ψn =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hd0 : fderiv ℝ ψn x = 0 := by rw [h0.fderiv_eq]; simp
        exact hx (by simp [θ, hd0])
      have hθ_line : ∀ x, HasLineDerivAt ℝ θ (fderiv ℝ θ x b) x b := fun x ↦
        ((hθ_cd.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt b
      have hfv_line : ∀ x ∈ tsupport θ,
          HasLineDerivAt ℝ (fun y ↦ fderiv ℝ f y v) (fderiv ℝ (fderiv ℝ f) x b v) x b :=
        fun x hx ↦ ((hf.contDiffAt (U.isOpen.mem_nhds (hθ_U hx))).hasFDerivAt_fderiv_apply
          le_rfl v).hasLineDerivAt b
      have hi1 : Integrable (fun x ↦ ⟪fderiv ℝ (fderiv ℝ f) x b v, θ x⟫_ℝ) volume := by
        have hcont_on : ContinuousOn (fun x ↦ ⟪fderiv ℝ (fderiv ℝ f) x b v, θ x⟫_ℝ) U :=
          (hD2_cont b v).inner hθ_cd.continuous.continuousOn
        have heq_ind : (fun x ↦ ⟪fderiv ℝ (fderiv ℝ f) x b v, θ x⟫_ℝ) =
            (tsupport θ).indicator (fun x ↦ ⟪fderiv ℝ (fderiv ℝ f) x b v, θ x⟫_ℝ) := by
          ext x
          by_cases hx : x ∈ tsupport θ
          · simp [hx]
          · simp [hx, image_eq_zero_of_notMem_tsupport hx]
        rw [heq_ind, integrable_indicator_iff (isClosed_tsupport θ).measurableSet]
        exact (hcont_on.mono hθ_U).integrableOn_compact hθ_supp.isCompact
      have hi2 : Integrable (fun x ↦ ⟪fderiv ℝ f x v, fderiv ℝ θ x b⟫_ℝ) volume := by
        have hθ'_supp : HasCompactSupport (fun x ↦ fderiv ℝ θ x b) :=
          (hθ_supp.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E ↦ A b) (zero_apply b)
        have hθ'_U : tsupport (fun x ↦ fderiv ℝ θ x b) ⊆ U := by
          refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans hθ_U
          by_contra hnot
          have h0 : θ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          have hd0 : fderiv ℝ θ x = 0 := by rw [h0.fderiv_eq]; simp
          exact hx (by simp [hd0])
        have hcont_on : ContinuousOn (fun x ↦ ⟪fderiv ℝ f x v, fderiv ℝ θ x b⟫_ℝ) U :=
          ((hf.continuousOn_fderiv_of_isOpen U.isOpen (by norm_num)).clm_apply
            continuousOn_const).inner
            ((hθ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        have heq_ind : (fun x ↦ ⟪fderiv ℝ f x v, fderiv ℝ θ x b⟫_ℝ) =
            (tsupport (fun x ↦ fderiv ℝ θ x b)).indicator
              (fun x ↦ ⟪fderiv ℝ f x v, fderiv ℝ θ x b⟫_ℝ) := by
          ext x
          by_cases hx : x ∈ tsupport (fun x ↦ fderiv ℝ θ x b)
          · simp [hx]
          · simp [hx, image_eq_zero_of_notMem_tsupport hx]
        rw [heq_ind, integrable_indicator_iff (isClosed_tsupport _).measurableSet]
        exact (hcont_on.mono hθ'_U).integrableOn_compact hθ'_supp.isCompact
      have hi3 : Integrable (fun x ↦ ⟪fderiv ℝ f x v, θ x⟫_ℝ) volume := by
        have hcont_on : ContinuousOn (fun x ↦ ⟪fderiv ℝ f x v, θ x⟫_ℝ) U :=
          ((hf.continuousOn_fderiv_of_isOpen U.isOpen (by norm_num)).clm_apply
            continuousOn_const).inner hθ_cd.continuous.continuousOn
        have heq_ind : (fun x ↦ ⟪fderiv ℝ f x v, θ x⟫_ℝ) =
            (tsupport θ).indicator (fun x ↦ ⟪fderiv ℝ f x v, θ x⟫_ℝ) := by
          ext x
          by_cases hx : x ∈ tsupport θ
          · simp [hx]
          · simp [hx, image_eq_zero_of_notMem_tsupport hx]
        rw [heq_ind, integrable_indicator_iff (isClosed_tsupport θ).measurableSet]
        exact (hcont_on.mono hθ_U).integrableOn_compact hθ_supp.isCompact
      have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
        (μ := volume) (f := fun y ↦ fderiv ℝ f y v)
        (f' := fun y ↦ fderiv ℝ (fderiv ℝ f) y b v)
        (g := θ) (g' := fun y ↦ fderiv ℝ θ y b) (v := b) (B := innerSL ℝ)
        hi1 hi2 hi3 hfv_line (fun x _ ↦ hθ_line x)
      have hswap1 : ∫ x, ⟪θ x, fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ =
          ∫ x, ⟪fderiv ℝ (fderiv ℝ f) x b v, θ x⟫_ℝ :=
        integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
      have hswap2 : ∫ x, ⟪fderiv ℝ θ x b, fderiv ℝ f x v⟫_ℝ =
          ∫ x, ⟪fderiv ℝ f x v, fderiv ℝ θ x b⟫_ℝ :=
        integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
      rw [hswap1, hswap2]
      have key' : ∫ x, ⟪fderiv ℝ f x v, fderiv ℝ θ x b⟫_ℝ =
          -∫ x, ⟪fderiv ℝ (fderiv ℝ f) x b v, θ x⟫_ℝ := key
      rw [key', neg_neg]
    rw [hcomm w u, hcomm u w]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hψn_cd : ContDiff ℝ ∞ (fun y ↦ (φ : E → ℝ) y • gn n y) :=
      (φ.contDiff.of_le (by simp)).smul (hgn_cd n)
    have hsymm2 : fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ (φ : E → ℝ) y' • gn n y') y w) x u =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ (φ : E → ℝ) y' • gn n y') y u) x w := by
      have hx2 := (hψn_cd.contDiffAt (x := x)).hasFDerivAt_fderiv_apply (by simp)
      rw [(hx2 w).fderiv, (hx2 u).fderiv]
      simp only [ContinuousLinearMap.flip_apply]
      exact ((hψn_cd.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)) u w
    dsimp only
    rw [hsymm2]
  have hexpand_n : ∀ n d x, fderiv ℝ (fun y ↦ (φ : E → ℝ) y • gn n y) x d =
      fderiv ℝ (φ : E → ℝ) x d • gn n x + (φ : E → ℝ) x • fderiv ℝ (gn n) x d := by
    intro n d x
    have h1 := ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.smul
      ((hgn_cd n).differentiable (by simp) x).hasFDerivAt).fderiv
    have h1' : fderiv ℝ (fun y ↦ (φ : E → ℝ) y • gn n y) x =
        (φ : E → ℝ) x • fderiv ℝ (gn n) x +
          (fderiv ℝ (φ : E → ℝ) x).smulRight (gn n x) := h1
    rw [h1']
    simp [add_comm]
  have hlim_side : ∀ a b : E,
      Tendsto (fun n ↦ ∫ x, ⟪fderiv ℝ (fun y ↦ (φ : E → ℝ) y • gn n y) x a,
          fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ)
        atTop
        (𝓝 (∫ x, (fderiv ℝ (φ : E → ℝ) x a) *
            (ρ x ^ α * ⟪christoffelVec (∇ ρ x) b v, z⟫_ℝ) +
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪∇ ρ x, a⟫_ℝ * ⟪christoffelVec (∇ ρ x) b v, z⟫_ℝ +
              ⟪christoffelVec (∇ ρ x) a z, christoffelVec (∇ ρ x) b v⟫_ℝ)))) := fun a b ↦ by
    have h_int_eq : ∀ n,
        (∫ x, ⟪fderiv ℝ (fun y ↦ (φ : E → ℝ) y • gn n y) x a,
            fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ) =
        ∫ x in K, ⟪fderiv ℝ (φ : E → ℝ) x a • gn n x +
            (φ : E → ℝ) x • fderiv ℝ (gn n) x a,
          fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ := fun n ↦ by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [hexpand_n n a x])
      · intro x hx
        have hφ0 : (φ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hφ'0 : fderiv ℝ (φ : E → ℝ) x = 0 := fderiv_of_notMem_tsupport ℝ hx
        simp only [hexpand_n n a x, hφ0, hφ'0, zero_apply, zero_smul, add_zero,
          inner_zero_left]
    simp_rw [h_int_eq]
    have hlim_K : Tendsto
        (fun n ↦ ∫ x in K, ⟪fderiv ℝ (φ : E → ℝ) x a • gn n x +
            (φ : E → ℝ) x • fderiv ℝ (gn n) x a,
          fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ)
        atTop
        (𝓝 (∫ x in K, ⟪fderiv ℝ (φ : E → ℝ) x a • g x +
            (φ : E → ℝ) x • fderiv ℝ g x a,
          fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ)) := by
      have h_unif_bound : ∃ M : ℝ, ∀ n, ∀ x ∈ K,
          ‖⟪fderiv ℝ (φ : E → ℝ) x a • gn n x + (φ : E → ℝ) x • fderiv ℝ (gn n) x a,
            fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ‖ ≤ M := by
        obtain ⟨M₁, hM₁⟩ := hKc.exists_bound_of_continuousOn
          (Continuous.continuousOn (φ.contDiff.continuous_fderiv (by simp) |>.clm_apply
            continuous_const))
        obtain ⟨M₂, hM₂⟩ := hKc.exists_bound_of_continuousOn φ.continuous.continuousOn
        obtain ⟨M₃, hM₃⟩ := hKc.exists_bound_of_continuousOn
          ((hD2_cont b v).mono φ.tsupport_subset)
        obtain ⟨M₄, hM₄⟩ := (hg_supp.isCompact).exists_bound_of_continuousOn
          hg_cont.continuousOn
        have hdg_supp : HasCompactSupport (fun y ↦ fderiv ℝ g y a) :=
          (hg_supp.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E ↦ A a) (zero_apply a)
        obtain ⟨M₅, hM₅⟩ := (hdg_supp.isCompact).exists_bound_of_continuousOn
          (hdg_cont.clm_apply continuous_const).continuousOn
        let C := max M₁ 0 * max M₄ 0 + max M₂ 0 * max M₅ 0
        refine ⟨C * max M₃ 0, fun n x hx ↦ ?_⟩
        have hgn_bd : ‖gn n x‖ ≤ max M₄ 0 :=
          (η n).norm_normed_convolution_le (fun y ↦ by
            by_cases hy : y ∈ tsupport g
            · exact (hM₄ y hy).trans (le_max_left _ _)
            · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
              exact le_max_right _ _) x
        have hdgn_bd : ‖fderiv ℝ (gn n) x a‖ ≤ max M₅ 0 := by
          rw [congrFun (hconv_eq a n) x]
          exact (η n).norm_normed_convolution_le (fun y ↦ by
            by_cases hy : y ∈ tsupport (fun z ↦ fderiv ℝ g z a)
            · exact (hM₅ y hy).trans (le_max_left _ _)
            · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
              exact le_max_right _ _) x
        have hterm : ‖fderiv ℝ (φ : E → ℝ) x a‖ * ‖gn n x‖ +
            ‖(φ : E → ℝ) x‖ * ‖fderiv ℝ (gn n) x a‖ ≤ C := by
          dsimp only [C]
          gcongr
          · exact (hM₁ x hx).trans (le_max_left _ _)
          · exact (hM₂ x hx).trans (le_max_left _ _)
        calc ‖⟪fderiv ℝ (φ : E → ℝ) x a • gn n x + (φ : E → ℝ) x • fderiv ℝ (gn n) x a,
              fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ‖
            ≤ ‖fderiv ℝ (φ : E → ℝ) x a • gn n x + (φ : E → ℝ) x • fderiv ℝ (gn n) x a‖ *
                ‖fderiv ℝ (fderiv ℝ f) x b v‖ := norm_inner_le_norm _ _
          _ ≤ (‖fderiv ℝ (φ : E → ℝ) x a‖ * ‖gn n x‖ +
                ‖(φ : E → ℝ) x‖ * ‖fderiv ℝ (gn n) x a‖) * ‖fderiv ℝ (fderiv ℝ f) x b v‖ := by
              gcongr
              exact (norm_add_le _ _).trans (by simp [norm_smul])
          _ ≤ C * max M₃ 0 := by
              gcongr
              exact (hM₃ x hx).trans (le_max_left _ _)
      obtain ⟨M, hM⟩ := h_unif_bound
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) ?_ ?_ ?_ ?_
      · intro n
        have hc : ContinuousOn (fun x ↦ ⟪fderiv ℝ (φ : E → ℝ) x a • gn n x +
            (φ : E → ℝ) x • fderiv ℝ (gn n) x a, fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ) K := by
          have h1 : Continuous (fun x ↦ fderiv ℝ (φ : E → ℝ) x a • gn n x +
              (φ : E → ℝ) x • fderiv ℝ (gn n) x a) :=
            ((φ.contDiff.continuous_fderiv (by simp) |>.clm_apply continuous_const).smul
              (hgn_cd n).continuous).add
              (φ.continuous.smul (((hgn_cd n).continuous_fderiv (by simp)).clm_apply
                continuous_const))
          exact h1.continuousOn.inner ((hD2_cont b v).mono φ.tsupport_subset)
        exact hc.aestronglyMeasurable hKc.measurableSet
      · exact integrableOn_const (hs := hKc.measure_lt_top.ne)
      · intro n
        filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
        exact hM n x hx
      · filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
        have h1 : Tendsto (fun n ↦ gn n x) atTop (𝓝 (g x)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
            ((Metric.tendstoUniformlyOn_iff.mp hgn_tend_K) ε hε)
          exact ⟨N₀, fun n hn ↦ by simpa [dist_comm] using hN₀ n hn x hx⟩
        have h2 : Tendsto (fun n ↦ fderiv ℝ (gn n) x a) atTop (𝓝 (fderiv ℝ g x a)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
            ((Metric.tendstoUniformlyOn_iff.mp (hdgn_tend a)) ε hε)
          exact ⟨N₀, fun n hn ↦ by simpa [dist_comm] using hN₀ n hn x hx⟩
        exact ((tendsto_const_nhds.smul h1).add (tendsto_const_nhds.smul h2)).inner
          tendsto_const_nhds
    have h_rhs_eq :
        (∫ x in K, ⟪fderiv ℝ (φ : E → ℝ) x a • g x + (φ : E → ℝ) x • fderiv ℝ g x a,
          fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ) =
        ∫ x, (fderiv ℝ (φ : E → ℝ) x a) *
            (ρ x ^ α * ⟪christoffelVec (∇ ρ x) b v, z⟫_ℝ) +
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪∇ ρ x, a⟫_ℝ * ⟪christoffelVec (∇ ρ x) b v, z⟫_ℝ +
              ⟪christoffelVec (∇ ρ x) a z, christoffelVec (∇ ρ x) b v⟫_ℝ)) := by
      have h_set_eq :
          (∫ x in K, ⟪fderiv ℝ (φ : E → ℝ) x a • g x + (φ : E → ℝ) x • fderiv ℝ g x a,
            fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ) =
          ∫ x in K, (fderiv ℝ (φ : E → ℝ) x a) *
              (ρ x ^ α * ⟪christoffelVec (∇ ρ x) b v, z⟫_ℝ) +
            (φ : E → ℝ) x * (ρ x ^ (α - 1) *
              ((3 + α) * ⟪∇ ρ x, a⟫_ℝ * ⟪christoffelVec (∇ ρ x) b v, z⟫_ℝ +
                ⟪christoffelVec (∇ ρ x) a z, christoffelVec (∇ ρ x) b v⟫_ℝ)) := by
        refine setIntegral_congr_fun hKc.measurableSet fun x hx ↦ ?_
        have hxU : x ∈ (U : Set E) := φ.tsupport_subset hx
        have hρpos : 0 < ρ x := hρ0 x hxU
        have hexp : ⟪fderiv ℝ (φ : E → ℝ) x a • g x + (φ : E → ℝ) x • fderiv ℝ g x a,
            fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ =
            ⟪fderiv ℝ (φ : E → ℝ) x a • g₀ x + (φ : E → ℝ) x • fderiv ℝ g₀ x a,
            fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ := by
          rw [hg_K x hx, hdg_K x hx a]
        rw [hexp, hdg₀_K x hx a]
        have h1 : ⟪fderiv ℝ f x z, fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ =
            (ρ x ^ 3)⁻¹ * ⟪christoffelVec (∇ ρ x) b v, z⟫_ℝ := by
          have hK2 := hKoszul x hxU b v
          have hD2 : fderiv ℝ (fderiv ℝ f) x b v =
              (ρ x)⁻¹ • fderiv ℝ f x (christoffelVec (∇ ρ x) b v) := by
            rw [← hK2, inv_smul_smul₀ hρpos.ne']
          rw [hD2, real_inner_smul_right, real_inner_comm]
          have h3 := hρ x hxU (christoffelVec (∇ ρ x) b v) z
          have hρ2 : ρ x ^ 2 ≠ 0 := pow_ne_zero 2 hρpos.ne'
          have hinv : ⟪fderiv ℝ f x (christoffelVec (∇ ρ x) b v), fderiv ℝ f x z⟫_ℝ =
              (ρ x ^ 2)⁻¹ * ⟪christoffelVec (∇ ρ x) b v, z⟫_ℝ := by
            rw [← h3]; field_simp
          rw [hinv]; ring
        have h2 : ⟪fderiv ℝ (fderiv ℝ f) x a z, fderiv ℝ (fderiv ℝ f) x b v⟫_ℝ =
            (ρ x ^ 4)⁻¹ * ⟪christoffelVec (∇ ρ x) a z, christoffelVec (∇ ρ x) b v⟫_ℝ := by
          have hDa : fderiv ℝ (fderiv ℝ f) x a z =
              (ρ x)⁻¹ • fderiv ℝ f x (christoffelVec (∇ ρ x) a z) := by
            rw [← hKoszul x hxU a z, inv_smul_smul₀ hρpos.ne']
          have hDb : fderiv ℝ (fderiv ℝ f) x b v =
              (ρ x)⁻¹ • fderiv ℝ f x (christoffelVec (∇ ρ x) b v) := by
            rw [← hKoszul x hxU b v, inv_smul_smul₀ hρpos.ne']
          rw [hDa, hDb, real_inner_smul_left, real_inner_smul_right]
          have h3 := hρ x hxU (christoffelVec (∇ ρ x) a z) (christoffelVec (∇ ρ x) b v)
          have hρ2 : ρ x ^ 2 ≠ 0 := pow_ne_zero 2 hρpos.ne'
          have hinv : ⟪fderiv ℝ f x (christoffelVec (∇ ρ x) a z),
                fderiv ℝ f x (christoffelVec (∇ ρ x) b v)⟫_ℝ =
              (ρ x ^ 2)⁻¹ * ⟪christoffelVec (∇ ρ x) a z, christoffelVec (∇ ρ x) b v⟫_ℝ := by
            rw [← h3]; field_simp
          rw [hinv]; ring
        dsimp only [g₀]
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
        rw [h1, h2]
        have hr1 : ρ x ^ (3 + α) * (ρ x ^ 3)⁻¹ = ρ x ^ α := by
          rw [Real.rpow_add hρpos, Real.rpow_ofNat, mul_comm (ρ x ^ 3) (ρ x ^ α), mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero 3 hρpos.ne'), mul_one]
        have hr2 : ρ x ^ (2 + α) * (ρ x ^ 3)⁻¹ = ρ x ^ (α - 1) := by
          rw [Real.rpow_add hρpos, Real.rpow_two, Real.rpow_sub hρpos, Real.rpow_one]
          field_simp
        have hr3 : ρ x ^ (3 + α) * (ρ x ^ 4)⁻¹ = ρ x ^ (α - 1) := by
          rw [Real.rpow_add hρpos, Real.rpow_ofNat, Real.rpow_sub hρpos, Real.rpow_one]
          field_simp
        linear_combination
          (fderiv ℝ (φ : E → ℝ) x a * ⟪christoffelVec (∇ ρ x) b v, z⟫_ℝ) * hr1 +
          ((φ : E → ℝ) x * (3 + α) * ⟪∇ ρ x, a⟫_ℝ * ⟪christoffelVec (∇ ρ x) b v, z⟫_ℝ) * hr2 +
          ((φ : E → ℝ) x * ⟪christoffelVec (∇ ρ x) a z, christoffelVec (∇ ρ x) b v⟫_ℝ) * hr3
      rw [h_set_eq, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have hφ0 : (φ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hφ'0 : fderiv ℝ (φ : E → ℝ) x = 0 := fderiv_of_notMem_tsupport ℝ hx
      simp [hφ0, hφ'0]
    exact h_rhs_eq ▸ hlim_K
  exact tendsto_nhds_unique (hlim_side w u)
    ((hlim_side u w).congr fun n ↦ (hsymm_n n).symm)

private lemma conformal_weak_div_rho_pow_eq_zero {N : ℕ} (hN : 3 ≤ N)
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hρ0 : ∀ x ∈ (U : Set _), 0 < ρ x)
    (hρc1 : ContDiffOn ℝ 1 ρ U)
    (hgrad_cont : ContinuousOn (∇ ρ) U)
    (hkey_symm : ∀ (φ : 𝓓(U, ℝ)) (u v w z : EuclideanSpace ℝ (Fin N)),
      let α : ℝ := -(N : ℝ) / 2
      ∫ x, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x w) *
          (ρ x ^ α * ⟪christoffelVec (∇ ρ x) u v, z⟫_ℝ) +
        (φ : EuclideanSpace ℝ (Fin N) → ℝ) x * (ρ x ^ (α - 1) *
          ((3 + α) * ⟪∇ ρ x, w⟫_ℝ * ⟪christoffelVec (∇ ρ x) u v, z⟫_ℝ +
            ⟪christoffelVec (∇ ρ x) w z, christoffelVec (∇ ρ x) u v⟫_ℝ)) =
      ∫ x, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x u) *
          (ρ x ^ α * ⟪christoffelVec (∇ ρ x) w v, z⟫_ℝ) +
        (φ : EuclideanSpace ℝ (Fin N) → ℝ) x * (ρ x ^ (α - 1) *
          ((3 + α) * ⟪∇ ρ x, u⟫_ℝ * ⟪christoffelVec (∇ ρ x) w v, z⟫_ℝ +
            ⟪christoffelVec (∇ ρ x) u z, christoffelVec (∇ ρ x) w v⟫_ℝ)))
    (φ : 𝓓(U, ℝ)) :
    ∫ x, fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x (ρ x ^ (-(N : ℝ) / 2) • ∇ ρ x) = 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  let α : ℝ := -(N : ℝ) / 2
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let K : Set E := tsupport (φ : E → ℝ)
  have hKc : IsCompact K := φ.hasCompactSupport.isCompact
  have hchr_cont : ∀ u v : E, ContinuousOn (fun x ↦ christoffelVec (∇ ρ x) u v) U :=
    fun u v ↦ by
      dsimp only [christoffelVec]
      have h1u : ContinuousOn (fun x ↦ ⟪∇ ρ x, u⟫_ℝ • v) U :=
        ContinuousOn.smul (f := fun x ↦ ⟪∇ ρ x, u⟫_ℝ) (g := fun _ ↦ v)
          (hgrad_cont.inner continuousOn_const) continuousOn_const
      have h1v : ContinuousOn (fun x ↦ ⟪∇ ρ x, v⟫_ℝ • u) U :=
        ContinuousOn.smul (f := fun x ↦ ⟪∇ ρ x, v⟫_ℝ) (g := fun _ ↦ u)
          (hgrad_cont.inner continuousOn_const) continuousOn_const
      exact ((hgrad_cont.const_smul ⟪u, v⟫_ℝ).sub h1u).sub h1v
  have hint_all : ∀ a c₁ c₂ c₃ : E, Integrable
      (fun x ↦ (fderiv ℝ (φ : E → ℝ) x a) * (ρ x ^ α * ⟪christoffelVec (∇ ρ x) c₁ c₂, c₃⟫_ℝ) +
        (φ : E → ℝ) x * (ρ x ^ (α - 1) *
          ((3 + α) * ⟪∇ ρ x, a⟫_ℝ * ⟪christoffelVec (∇ ρ x) c₁ c₂, c₃⟫_ℝ +
            ⟪christoffelVec (∇ ρ x) a c₃, christoffelVec (∇ ρ x) c₁ c₂⟫_ℝ))) volume := by
    intro a c₁ c₂ c₃
    let Ffn : E → ℝ := fun x ↦
      (fderiv ℝ (φ : E → ℝ) x a) * (ρ x ^ α * ⟪christoffelVec (∇ ρ x) c₁ c₂, c₃⟫_ℝ) +
      (φ : E → ℝ) x * (ρ x ^ (α - 1) *
        ((3 + α) * ⟪∇ ρ x, a⟫_ℝ * ⟪christoffelVec (∇ ρ x) c₁ c₂, c₃⟫_ℝ +
          ⟪christoffelVec (∇ ρ x) a c₃, christoffelVec (∇ ρ x) c₁ c₂⟫_ℝ))
    have hF_cont : ContinuousOn Ffn U := by
      have h1 : ContinuousOn (fun x ↦ fderiv ℝ (φ : E → ℝ) x a) U :=
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      have h2 : ContinuousOn (fun x ↦ ρ x ^ α) U :=
        hρc1.continuousOn.rpow continuousOn_const fun x hx ↦ Or.inl (hρ0 x hx).ne'
      have h3 : ContinuousOn (fun x ↦ ρ x ^ (α - 1)) U :=
        hρc1.continuousOn.rpow continuousOn_const fun x hx ↦ Or.inl (hρ0 x hx).ne'
      exact (h1.mul (h2.mul ((hchr_cont c₁ c₂).inner continuousOn_const))).add
        (φ.continuous.continuousOn.mul (h3.mul
          (((continuousOn_const.mul (hgrad_cont.inner continuousOn_const)).mul
            ((hchr_cont c₁ c₂).inner continuousOn_const)).add
            ((hchr_cont a c₃).inner (hchr_cont c₁ c₂)))))
    have hF_ind : Ffn = K.indicator Ffn := by
      ext x
      by_cases hx : x ∈ K
      · simp [hx]
      · have hφ0 : (φ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hφ'0 : fderiv ℝ (φ : E → ℝ) x = 0 := fderiv_of_notMem_tsupport ℝ hx
        simp [Ffn, hx, hφ0, hφ'0]
    change Integrable Ffn volume
    rw [hF_ind, integrable_indicator_iff hKc.measurableSet]
    exact (hF_cont.mono φ.tsupport_subset).integrableOn_compact hKc
  have hsum_eq :
      ∫ x, (∑ j : Fin N, ∑ k : Fin N,
        ((fderiv ℝ (φ : E → ℝ) x (b j)) *
            (ρ x ^ α * ⟪christoffelVec (∇ ρ x) (b k) (b k), b j⟫_ℝ) +
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪∇ ρ x, b j⟫_ℝ * ⟪christoffelVec (∇ ρ x) (b k) (b k), b j⟫_ℝ +
              ⟪christoffelVec (∇ ρ x) (b j) (b j), christoffelVec (∇ ρ x) (b k) (b k)⟫_ℝ)))) =
      ∫ x, (∑ j : Fin N, ∑ k : Fin N,
        ((fderiv ℝ (φ : E → ℝ) x (b k)) *
            (ρ x ^ α * ⟪christoffelVec (∇ ρ x) (b j) (b k), b j⟫_ℝ) +
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪∇ ρ x, b k⟫_ℝ * ⟪christoffelVec (∇ ρ x) (b j) (b k), b j⟫_ℝ +
              ⟪christoffelVec (∇ ρ x) (b k) (b j), christoffelVec (∇ ρ x) (b j) (b k)⟫_ℝ)))) := by
    rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ fun k _ ↦
          hint_all (b j) (b k) (b k) (b j)),
        integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ fun k _ ↦
          hint_all (b k) (b j) (b k) (b j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ (fun k _ ↦ hint_all (b j) (b k) (b k) (b j)),
        integral_finsetSum _ (fun k _ ↦ hint_all (b k) (b j) (b k) (b j))]
    exact Finset.sum_congr rfl fun k _ ↦ hkey_symm φ (b k) (b k) (b j) (b j)
  have hpt : ∀ x : E,
      (∑ j : Fin N, ∑ k : Fin N,
        ((fderiv ℝ (φ : E → ℝ) x (b j)) *
            (ρ x ^ α * ⟪christoffelVec (∇ ρ x) (b k) (b k), b j⟫_ℝ) +
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪∇ ρ x, b j⟫_ℝ * ⟪christoffelVec (∇ ρ x) (b k) (b k), b j⟫_ℝ +
              ⟪christoffelVec (∇ ρ x) (b j) (b j), christoffelVec (∇ ρ x) (b k) (b k)⟫_ℝ)))) -
      (∑ j : Fin N, ∑ k : Fin N,
        ((fderiv ℝ (φ : E → ℝ) x (b k)) *
            (ρ x ^ α * ⟪christoffelVec (∇ ρ x) (b j) (b k), b j⟫_ℝ) +
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪∇ ρ x, b k⟫_ℝ * ⟪christoffelVec (∇ ρ x) (b j) (b k), b j⟫_ℝ +
              ⟪christoffelVec (∇ ρ x) (b k) (b j), christoffelVec (∇ ρ x) (b j) (b k)⟫_ℝ)))) =
      (2 * ((N : ℝ) - 1)) * fderiv ℝ (φ : E → ℝ) x (ρ x ^ α • ∇ ρ x) := fun x ↦ by
    let g := ∇ ρ x
    let Dφ := fderiv ℝ (φ : E → ℝ) x
    have hDφ_sum : Dφ (ρ x ^ α • g) = ρ x ^ α * ∑ j : Fin N, Dφ (b j) * ⟪g, b j⟫_ℝ := by
      rw [map_smul, smul_eq_mul]
      congr 1
      conv_lhs => rw [← b.sum_repr' g]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm, mul_comm]
    have h_chr_kk : ∀ k : Fin N, christoffelVec g (b k) (b k) = g - (2 * ⟪g, b k⟫_ℝ) • b k :=
      fun k ↦ by
        simp only [christoffelVec, b.inner_eq_one k, one_smul]
        rw [two_mul, add_smul, sub_sub]
    have h_sum_kk : ∑ k : Fin N, christoffelVec g (b k) (b k) = ((N : ℝ) - 2) • g := by
      simp_rw [h_chr_kk, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      have hrep : ∑ k : Fin N, (2 * ⟪g, b k⟫_ℝ) • b k = (2 : ℝ) • g := by
        conv_rhs => rw [← b.sum_repr' g]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, real_inner_comm]
      rw [hrep]
      module
    have h_sum_jk : ∀ k : Fin N, ∑ j : Fin N, ⟪christoffelVec g (b j) (b k), b j⟫_ℝ =
        -(N : ℝ) * ⟪g, b k⟫_ℝ := fun k ↦ by
      simp only [christoffelVec, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      have h1 : ∀ j : Fin N,
          ⟪b j, b k⟫_ℝ * ⟪g, b j⟫_ℝ - ⟪g, b j⟫_ℝ * ⟪b k, b j⟫_ℝ - ⟪g, b k⟫_ℝ * ⟪b j, b j⟫_ℝ =
          -⟪g, b k⟫_ℝ := fun j ↦ by
        rw [real_inner_comm (b k) (b j), b.inner_eq_one j, mul_one]
        ring
      rw [Finset.sum_congr rfl fun j _ ↦ h1 j]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h_quad1 : ∑ j : Fin N, ∑ k : Fin N,
        ⟪christoffelVec g (b j) (b j), christoffelVec g (b k) (b k)⟫_ℝ =
        (((N : ℝ) - 2) ^ 2) * ‖g‖ ^ 2 := by
      simp_rw [← inner_sum, ← sum_inner, h_sum_kk,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hsum_g2 : ∑ j : Fin N, ⟪g, b j⟫_ℝ ^ 2 = ‖g‖ ^ 2 := by
      have h := b.sum_inner_mul_inner g g
      rw [real_inner_self_eq_norm_sq] at h
      have h' : ∑ i : Fin N, ⟪g, b i⟫_ℝ * ⟪g, b i⟫_ℝ = ‖g‖ ^ 2 := by
        simpa only [RCLike.conj_to_real, real_inner_comm (b _) g] using h
      simpa only [pow_two] using h'
    have h_quad2 : ∑ j : Fin N, ∑ k : Fin N,
        ⟪christoffelVec g (b k) (b j), christoffelVec g (b j) (b k)⟫_ℝ =
        (3 * (N : ℝ) - 2) * ‖g‖ ^ 2 := by
      have h_exact_jk : ∀ j k : Fin N,
          ⟪christoffelVec g (b k) (b j), christoffelVec g (b j) (b k)⟫_ℝ =
          (if j = k then ‖g‖ ^ 2 - 2 * ⟪g, b j⟫_ℝ ^ 2 else 0) +
            ⟪g, b j⟫_ℝ ^ 2 + ⟪g, b k⟫_ℝ ^ 2 := fun j k ↦ by
        by_cases hjk : j = k
        · subst hjk
          simp only [christoffelVec, b.inner_eq_one j, one_smul, inner_sub_left,
            inner_sub_right, inner_smul_left, inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_comm g (b j), RCLike.conj_to_real, ↓reduceIte]
          ring
        · have h0 : ⟪b j, b k⟫_ℝ = 0 := b.inner_eq_zero hjk
          have h0' : ⟪b k, b j⟫_ℝ = 0 := b.inner_eq_zero (Ne.symm hjk)
          simp only [christoffelVec, h0, h0', zero_smul, zero_sub, inner_neg_left,
            inner_neg_right, inner_sub_left, inner_sub_right, inner_smul_left,
            inner_smul_right, b.inner_eq_one j, b.inner_eq_one k, RCLike.conj_to_real]
          simp [hjk]
          ring
      have hsum_ite : ∑ j : Fin N, ∑ k : Fin N,
          (if j = k then ‖g‖ ^ 2 - 2 * ⟪g, b j⟫_ℝ ^ 2 else 0) =
          (N : ℝ) * ‖g‖ ^ 2 - 2 * ‖g‖ ^ 2 := by
        have h_inner_sum : ∀ j : Fin N,
            ∑ k : Fin N, (if j = k then ‖g‖ ^ 2 - 2 * ⟪g, b j⟫_ℝ ^ 2 else 0) =
            ‖g‖ ^ 2 - 2 * ⟪g, b j⟫_ℝ ^ 2 := fun j ↦ by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        simp_rw [h_inner_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_g2]
      have hsum_const_jk : ∑ j : Fin N, ∑ _k : Fin N, ⟪g, b j⟫_ℝ ^ 2 = (N : ℝ) * ‖g‖ ^ 2 := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, hsum_g2]
      have hsum_const_kj : ∑ _j : Fin N, ∑ k : Fin N, ⟪g, b k⟫_ℝ ^ 2 = (N : ℝ) * ‖g‖ ^ 2 := by
        simp_rw [hsum_g2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [h_exact_jk, Finset.sum_add_distrib, hsum_ite, hsum_const_jk, hsum_const_kj]
      ring
    have h_lin1 : ∑ j : Fin N, ∑ k : Fin N,
        Dφ (b j) * (ρ x ^ α * ⟪christoffelVec g (b k) (b k), b j⟫_ℝ) =
        ((N : ℝ) - 2) * Dφ (ρ x ^ α • g) := by
      simp_rw [← Finset.mul_sum, ← sum_inner, h_sum_kk, real_inner_smul_left]
      rw [hDφ_sum]
      have h2 : ∑ j : Fin N, Dφ (b j) * (ρ x ^ α * (((N : ℝ) - 2) • ⟪g, b j⟫_ℝ)) =
          ((N : ℝ) - 2) * (ρ x ^ α * ∑ j : Fin N, Dφ (b j) * ⟪g, b j⟫_ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [smul_eq_mul]
        ring
      exact h2
    have h_lin2 : ∑ j : Fin N, ∑ k : Fin N,
        Dφ (b k) * (ρ x ^ α * ⟪christoffelVec g (b j) (b k), b j⟫_ℝ) =
        -(N : ℝ) * Dφ (ρ x ^ α • g) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, h_sum_jk]
      rw [hDφ_sum]
      have h2 : ∑ k : Fin N, Dφ (b k) * (ρ x ^ α * (-(N : ℝ) * ⟪g, b k⟫_ℝ)) =
          -(N : ℝ) * (ρ x ^ α * ∑ k : Fin N, Dφ (b k) * ⟪g, b k⟫_ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      exact h2
    have h_t2a : ∑ j : Fin N, ∑ k : Fin N,
        (3 + α) * ⟪g, b j⟫_ℝ * ⟪christoffelVec g (b k) (b k), b j⟫_ℝ =
        (3 + α) * ((N : ℝ) - 2) * ‖g‖ ^ 2 := by
      simp_rw [← Finset.mul_sum, ← sum_inner, h_sum_kk, real_inner_smul_left]
      calc ∑ j : Fin N, (3 + α) * ⟪g, b j⟫_ℝ * (((N : ℝ) - 2) • ⟪g, b j⟫_ℝ)
          = (3 + α) * ((N : ℝ) - 2) * ∑ j : Fin N, ⟪g, b j⟫_ℝ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [smul_eq_mul]
            ring
        _ = (3 + α) * ((N : ℝ) - 2) * ‖g‖ ^ 2 := by rw [hsum_g2]
    have h_t2b : ∑ j : Fin N, ∑ k : Fin N,
        (3 + α) * ⟪g, b k⟫_ℝ * ⟪christoffelVec g (b j) (b k), b j⟫_ℝ =
        -(3 + α) * (N : ℝ) * ‖g‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, h_sum_jk]
      calc ∑ k : Fin N, (3 + α) * ⟪g, b k⟫_ℝ * (-(N : ℝ) * ⟪g, b k⟫_ℝ)
          = -(3 + α) * (N : ℝ) * ∑ k : Fin N, ⟪g, b k⟫_ℝ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ = -(3 + α) * (N : ℝ) * ‖g‖ ^ 2 := by rw [hsum_g2]
    have h_split1 :
        ∑ j : Fin N, ∑ k : Fin N,
          (Dφ (b j) * (ρ x ^ α * ⟪christoffelVec g (b k) (b k), b j⟫_ℝ) +
            (φ : E → ℝ) x * (ρ x ^ (α - 1) *
              ((3 + α) * ⟪g, b j⟫_ℝ * ⟪christoffelVec g (b k) (b k), b j⟫_ℝ +
                ⟪christoffelVec g (b j) (b j), christoffelVec g (b k) (b k)⟫_ℝ))) =
        ((N : ℝ) - 2) * Dφ (ρ x ^ α • g) + (φ : E → ℝ) x * (ρ x ^ (α - 1) *
          ((3 + α) * ((N : ℝ) - 2) * ‖g‖ ^ 2 + ((N : ℝ) - 2) ^ 2 * ‖g‖ ^ 2)) := by
      simp_rw [Finset.sum_add_distrib]
      have hT2a : ∑ j : Fin N, ∑ k : Fin N,
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪g, b j⟫_ℝ * ⟪christoffelVec g (b k) (b k), b j⟫_ℝ)) =
          (φ : E → ℝ) x * (ρ x ^ (α - 1) * ((3 + α) * ((N : ℝ) - 2) * ‖g‖ ^ 2)) := by
        rw [← h_t2a, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      have hQ1 : ∑ j : Fin N, ∑ k : Fin N,
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ⟪christoffelVec g (b j) (b j), christoffelVec g (b k) (b k)⟫_ℝ) =
          (φ : E → ℝ) x * (ρ x ^ (α - 1) * (((N : ℝ) - 2) ^ 2 * ‖g‖ ^ 2)) := by
        rw [← h_quad1, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      have hadd1 : ∀ j k : Fin N,
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪g, b j⟫_ℝ * ⟪christoffelVec g (b k) (b k), b j⟫_ℝ +
              ⟪christoffelVec g (b j) (b j), christoffelVec g (b k) (b k)⟫_ℝ)) =
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪g, b j⟫_ℝ * ⟪christoffelVec g (b k) (b k), b j⟫_ℝ)) +
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ⟪christoffelVec g (b j) (b j), christoffelVec g (b k) (b k)⟫_ℝ) := fun j k ↦ by ring
      simp_rw [hadd1, Finset.sum_add_distrib]
      rw [h_lin1, hT2a, hQ1]
      ring
    have h_split2 :
        ∑ j : Fin N, ∑ k : Fin N,
          (Dφ (b k) * (ρ x ^ α * ⟪christoffelVec g (b j) (b k), b j⟫_ℝ) +
            (φ : E → ℝ) x * (ρ x ^ (α - 1) *
              ((3 + α) * ⟪g, b k⟫_ℝ * ⟪christoffelVec g (b j) (b k), b j⟫_ℝ +
                ⟪christoffelVec g (b k) (b j), christoffelVec g (b j) (b k)⟫_ℝ))) =
        -(N : ℝ) * Dφ (ρ x ^ α • g) + (φ : E → ℝ) x * (ρ x ^ (α - 1) *
          (-(3 + α) * (N : ℝ) * ‖g‖ ^ 2 + (3 * (N : ℝ) - 2) * ‖g‖ ^ 2)) := by
      simp_rw [Finset.sum_add_distrib]
      have hT2b : ∑ j : Fin N, ∑ k : Fin N,
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪g, b k⟫_ℝ * ⟪christoffelVec g (b j) (b k), b j⟫_ℝ)) =
          (φ : E → ℝ) x * (ρ x ^ (α - 1) * (-(3 + α) * (N : ℝ) * ‖g‖ ^ 2)) := by
        rw [← h_t2b, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      have hQ2 : ∑ j : Fin N, ∑ k : Fin N,
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ⟪christoffelVec g (b k) (b j), christoffelVec g (b j) (b k)⟫_ℝ) =
          (φ : E → ℝ) x * (ρ x ^ (α - 1) * ((3 * (N : ℝ) - 2) * ‖g‖ ^ 2)) := by
        rw [← h_quad2, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      have hadd2 : ∀ j k : Fin N,
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪g, b k⟫_ℝ * ⟪christoffelVec g (b j) (b k), b j⟫_ℝ +
              ⟪christoffelVec g (b k) (b j), christoffelVec g (b j) (b k)⟫_ℝ)) =
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ((3 + α) * ⟪g, b k⟫_ℝ * ⟪christoffelVec g (b j) (b k), b j⟫_ℝ)) +
          (φ : E → ℝ) x * (ρ x ^ (α - 1) *
            ⟪christoffelVec g (b k) (b j), christoffelVec g (b j) (b k)⟫_ℝ) := fun j k ↦ by ring
      simp_rw [hadd2, Finset.sum_add_distrib]
      rw [h_lin2, hT2b, hQ2]
      ring
    dsimp only [g, Dφ] at h_split1 h_split2
    rw [h_split1, h_split2]
    dsimp only [α]
    ring
  have hint1 : Integrable (fun x ↦ ∑ j : Fin N, ∑ k : Fin N,
      ((fderiv ℝ (φ : E → ℝ) x (b j)) * (ρ x ^ α * ⟪christoffelVec (∇ ρ x) (b k) (b k), b j⟫_ℝ) +
        (φ : E → ℝ) x * (ρ x ^ (α - 1) *
          ((3 + α) * ⟪∇ ρ x, b j⟫_ℝ * ⟪christoffelVec (∇ ρ x) (b k) (b k), b j⟫_ℝ +
            ⟪christoffelVec (∇ ρ x) (b j) (b j), christoffelVec (∇ ρ x) (b k) (b k)⟫_ℝ))))
      volume :=
    integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hint_all (b j) (b k) (b k) (b j)
  have hint2 : Integrable (fun x ↦ ∑ j : Fin N, ∑ k : Fin N,
      ((fderiv ℝ (φ : E → ℝ) x (b k)) * (ρ x ^ α * ⟪christoffelVec (∇ ρ x) (b j) (b k), b j⟫_ℝ) +
        (φ : E → ℝ) x * (ρ x ^ (α - 1) *
          ((3 + α) * ⟪∇ ρ x, b k⟫_ℝ * ⟪christoffelVec (∇ ρ x) (b j) (b k), b j⟫_ℝ +
            ⟪christoffelVec (∇ ρ x) (b k) (b j), christoffelVec (∇ ρ x) (b j) (b k)⟫_ℝ))))
      volume :=
    integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hint_all (b k) (b j) (b k) (b j)
  have hdiff_zero : ∫ x, (2 * ((N : ℝ) - 1)) * fderiv ℝ (φ : E → ℝ) x (ρ x ^ α • ∇ ρ x) = 0 := by
    rw [← integral_congr_ae (ae_of_all _ hpt), integral_sub hint1 hint2, hsum_eq, sub_self]
  rw [integral_const_mul, mul_eq_zero] at hdiff_zero
  have hN1 : (2 * ((N : ℝ) - 1)) ≠ 0 := by
    have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    linarith
  exact hdiff_zero.resolve_left hN1

private lemma contDiffOn_rho_top_of_inner_fderiv {N : ℕ} (hN : 3 ≤ N)
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiffOn ℝ 2 f U)
    (hρ : ∀ x ∈ (U : Set _), ∀ u v, ρ x ^ 2 * ⟪fderiv ℝ f x u, fderiv ℝ f x v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hρ0 : ∀ x ∈ (U : Set _), 0 < ρ x) :
    ContDiffOn ℝ ∞ ρ U := by
  let E := EuclideanSpace ℝ (Fin N)
  have hfin : 3 ≤ Module.finrank ℝ E := by simpa [E, finrank_euclideanSpace_fin] using hN
  have hfin_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hfin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
  have hρc1 : ContDiffOn ℝ 1 ρ U :=
    TauCeti.contDiffOn_of_inner_fderiv (m := 1) hf U.isOpen hρ hρ0
  have hKoszul : ∀ x ∈ (U : Set E), ∀ u v,
      ρ x • fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ f x (christoffelVec (∇ ρ x) u v) :=
    fun x hx u v ↦ TauCeti.smul_fderiv_fderiv_apply_eq_of_inner_fderiv rfl hf U.isOpen hρ hρ0 hx u v
  have hgrad_cont : ContinuousOn (∇ ρ) U := fun x hx ↦
    ((hρc1.contDiffAt (U.isOpen.mem_nhds hx)).gradient_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hD2_cont : ∀ u v : E, ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ f) x u v) U := fun u v ↦ by
    have hcont : ContinuousOn
        (fun x ↦ (ρ x)⁻¹ • fderiv ℝ f x (christoffelVec (∇ ρ x) u v)) U := by
      have hρinv : ContinuousOn (fun x ↦ (ρ x)⁻¹) U :=
        hρc1.continuousOn.inv₀ fun x hx ↦ (hρ0 x hx).ne'
      have hDf_cont : ContinuousOn (fderiv ℝ f) U :=
        hf.continuousOn_fderiv_of_isOpen U.isOpen (by norm_num)
      have hchr : ContinuousOn (fun x ↦ christoffelVec (∇ ρ x) u v) U := by
        dsimp only [christoffelVec]
        have h1u : ContinuousOn (fun x ↦ ⟪∇ ρ x, u⟫_ℝ • v) U :=
          ContinuousOn.smul (f := fun x ↦ ⟪∇ ρ x, u⟫_ℝ) (g := fun _ ↦ v)
            (hgrad_cont.inner continuousOn_const) continuousOn_const
        have h1v : ContinuousOn (fun x ↦ ⟪∇ ρ x, v⟫_ℝ • u) U :=
          ContinuousOn.smul (f := fun x ↦ ⟪∇ ρ x, v⟫_ℝ) (g := fun _ ↦ u)
            (hgrad_cont.inner continuousOn_const) continuousOn_const
        exact ((hgrad_cont.const_smul ⟪u, v⟫_ℝ).sub h1u).sub h1v
      exact hρinv.smul (hDf_cont.clm_apply hchr)
    exact hcont.congr fun x hx ↦ by
      dsimp only
      rw [← hKoszul x hx u v, inv_smul_smul₀ (hρ0 x hx).ne']
  let α : ℝ := -(N : ℝ) / 2
  have hkey_symm : ∀ (φ : 𝓓(U, ℝ)) (u v w z : E),
      ∫ x, (fderiv ℝ (φ : E → ℝ) x w) * (ρ x ^ α * ⟪christoffelVec (∇ ρ x) u v, z⟫_ℝ) +
        (φ : E → ℝ) x * (ρ x ^ (α - 1) *
          ((3 + α) * ⟪∇ ρ x, w⟫_ℝ * ⟪christoffelVec (∇ ρ x) u v, z⟫_ℝ +
            ⟪christoffelVec (∇ ρ x) w z, christoffelVec (∇ ρ x) u v⟫_ℝ)) =
      ∫ x, (fderiv ℝ (φ : E → ℝ) x u) * (ρ x ^ α * ⟪christoffelVec (∇ ρ x) w v, z⟫_ℝ) +
        (φ : E → ℝ) x * (ρ x ^ (α - 1) *
          ((3 + α) * ⟪∇ ρ x, u⟫_ℝ * ⟪christoffelVec (∇ ρ x) w v, z⟫_ℝ +
            ⟪christoffelVec (∇ ρ x) u z, christoffelVec (∇ ρ x) w v⟫_ℝ)) :=
    conformal_integral_symm hN hf hρ hρ0 hρc1 hD2_cont
  have hweak_harm : ∀ φ : 𝓓(U, ℝ),
      ∫ x, fderiv ℝ (φ : E → ℝ) x (ρ x ^ α • ∇ ρ x) = 0 :=
    conformal_weak_div_rho_pow_eq_zero hN hρ0 hρc1 hgrad_cont hkey_symm
  let q : ℝ := 1 + α
  have hq_ne : q ≠ 0 := by
    dsimp only [q, α]
    have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    linarith
  let v : E → ℝ := fun x ↦ ρ x ^ q
  have hv_cd : ContDiffOn ℝ 1 v U :=
    hρc1.rpow contDiffOn_const fun x hx ↦ (hρ0 x hx).ne'
  have hweak_v : TauCeti.WeaklyHarmonicOn volume U v := by
    rw [TauCeti.weaklyHarmonicOn_iff]
    refine ⟨hv_cd.continuousOn.locallyIntegrableOn U.isOpen.measurableSet, fun φ ↦ ?_⟩
    have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hv_cd
    rw [hw.integral_laplacian_smul_eq_neg_integral_inner φ, neg_eq_zero]
    have hgrad_v : ∀ x ∈ (U : Set E), ∇ v x = q • (ρ x ^ α • ∇ ρ x) := fun x hx ↦ by
      have hρx : ContDiffAt ℝ 1 ρ x := hρc1.contDiffAt (U.isOpen.mem_nhds hx)
      have hρd : HasFDerivAt ρ (InnerProductSpace.toDual ℝ E (∇ ρ x)) x :=
        hasGradientAt_iff_hasFDerivAt.1 (hρx.differentiableAt one_ne_zero).hasGradientAt
      have hvd : HasFDerivAt v
          ((q * ρ x ^ (q - 1)) • InnerProductSpace.toDual ℝ E (∇ ρ x)) x :=
        hρd.rpow_const (Or.inl (hρ0 x hx).ne')
      have hgv : HasGradientAt v (q • (ρ x ^ α • ∇ ρ x)) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hvd using 1
        ext w
        simp only [map_smul, InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul]
        rw [show q - 1 = α by dsimp [q]; ring]
        ring
      exact hgv.gradient
    have heq_int : (fun x ↦ ⟪∇ (φ : E → ℝ) x, ∇ v x⟫_ℝ) =
        fun x ↦ q * fderiv ℝ (φ : E → ℝ) x (ρ x ^ α • ∇ ρ x) := by
      ext x
      by_cases hx : x ∈ (U : Set E)
      · rw [hgrad_v x hx, real_inner_smul_right, real_inner_smul_right,
          inner_gradient_left, map_smul, smul_eq_mul]
      · have hnot : x ∉ tsupport (φ : E → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
        have hφ'0 : fderiv ℝ (φ : E → ℝ) x = 0 := fderiv_of_notMem_tsupport ℝ hnot
        have hgrad_φ0 : ∇ (φ : E → ℝ) x = 0 := by
          simp [gradient, hφ'0]
        simp [hgrad_φ0, hφ'0]
    rw [heq_int, integral_const_mul, hweak_harm φ, mul_zero]
  have hharm_v : InnerProductSpace.HarmonicOnNhd v U :=
    (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := U) hv_cd.continuousOn).mpr
      hweak_v
  have hana_v : AnalyticOnNhd ℝ v U := hharm_v.analyticOnNhd
  have hv_smooth : ContDiffOn ℝ ∞ v U := hana_v.contDiffOn U.isOpen.uniqueDiffOn
  have hv_pos : ∀ x ∈ (U : Set E), 0 < v x := fun x hx ↦ Real.rpow_pos_of_pos (hρ0 x hx) q
  have hρ_eq : EqOn ρ (fun x ↦ v x ^ q⁻¹) U := fun x hx ↦ by
    dsimp only [v]
    rw [← Real.rpow_mul (hρ0 x hx).le, mul_inv_cancel₀ hq_ne, Real.rpow_one]
  exact (hv_smooth.rpow contDiffOn_const fun x hx ↦ (hv_pos x hx).ne').congr hρ_eq

lemma contDiffOn_three_of_conformal {N : ℕ} (hN : 3 ≤ N)
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffOn ℝ 2 f U)
    (hconf : ∀ x ∈ (U : Set _), Matrix.deformationMatrix f x ∈ conformalSet N) :
    ContDiffOn ℝ 3 f U := by
  let E := EuclideanSpace ℝ (Fin N)
  have h1N : 1 ≤ N := by omega
  let ρ : E → ℝ := fun x ↦ ((Matrix.deformationMatrix f x).det ^ (1 / (N : ℝ)))⁻¹
  have hρ : ∀ x ∈ (U : Set E), ∀ u v, ρ x ^ 2 * ⟪fderiv ℝ f x u, fderiv ℝ f x v⟫_ℝ = ⟪u, v⟫_ℝ :=
    fun x hx u v ↦ by
      have := (rpow_det_identity_of_mem_conformalSet h1N (hconf x hx)).2 u v
      simpa only [ρ, Matrix.deformationMatrix_mulVec] using this
  have hρ0 : ∀ x ∈ (U : Set E), 0 < ρ x := fun x hx ↦
    inv_pos.mpr (Real.rpow_pos_of_pos (rpow_det_identity_of_mem_conformalSet h1N (hconf x hx)).1 _)
  have hρ_smooth : ContDiffOn ℝ ∞ ρ U :=
    contDiffOn_rho_top_of_inner_fderiv hN hf hρ hρ0
  rw [U.isOpen.contDiffOn_iff]
  intro x hx
  have hU_nhds : (U : Set E) ∈ 𝓝 x := U.isOpen.mem_nhds hx
  have hfx2 : ContDiffAt ℝ 2 f x := hf.contDiffAt hU_nhds
  have hρx : ContDiffAt ℝ ∞ ρ x := hρ_smooth.contDiffAt hU_nhds
  have hgradx : ContDiffAt ℝ ∞ (∇ ρ) x := hρx.gradient_right (by simp)
  have hDfx1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hfx2.fderiv_right (m := 1) (by norm_num)
  let L_inner : E →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun g ↦ ((ContinuousLinearMap.smulRightL ℝ E E).flip g).comp (innerSL ℝ)
        map_add' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
          simp
        map_smul' := fun r g ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
          simp [smul_smul] }
  let L_diag : E →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun g ↦ (innerSL ℝ g).smulRight (ContinuousLinearMap.id ℝ E)
        map_add' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
          simp [add_smul]
        map_smul' := fun r g ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
          simp [smul_smul] }
  let L_anti : E →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun g ↦ ((innerSL ℝ g).smulRight (ContinuousLinearMap.id ℝ E)).flip
        map_add' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
          simp [add_smul]
        map_smul' := fun r g ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
          simp [smul_smul] }
  let L_chr : E →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun g ↦ L_inner g - L_diag g - L_anti g
        map_add' := fun g₁ g₂ ↦ by simp only [map_add]; abel
        map_smul' := fun r g ↦ by simp only [map_smul, RingHom.id_apply, smul_sub] }
  let compB : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦
          { toFun := fun T ↦ (ContinuousLinearMap.compL ℝ E E E A).comp T
            map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦
              by simp
            map_smul' := fun r T ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦
              by simp }
        map_add' := fun A₁ A₂ ↦ ContinuousLinearMap.ext fun T ↦ ContinuousLinearMap.ext fun u ↦
          ContinuousLinearMap.ext fun v ↦ by simp
        map_smul' := fun r A ↦ ContinuousLinearMap.ext fun T ↦ ContinuousLinearMap.ext fun u ↦
          ContinuousLinearMap.ext fun v ↦ by simp }
  let Ψ : E → (E →L[ℝ] E →L[ℝ] E) := fun y ↦
    (ρ y)⁻¹ • compB (fderiv ℝ f y) (L_chr (∇ ρ y))
  have hΨ_cd1 : ContDiffAt ℝ 1 Ψ x := by
    have hρinv : ContDiffAt ℝ 1 (fun y ↦ (ρ y)⁻¹) x :=
      (hρx.of_le (by simp)).inv (hρ0 x hx).ne'
    have h_chr : ContDiffAt ℝ 1 (fun y ↦ L_chr (∇ ρ y)) x :=
      L_chr.contDiff.contDiffAt.comp x (hgradx.of_le (by simp))
    have h_prod : ContDiffAt ℝ 1 (fun y ↦ compB (fderiv ℝ f y) (L_chr (∇ ρ y))) x :=
      compB.isBoundedBilinearMap.contDiff.contDiffAt.comp x (hDfx1.prodMk h_chr)
    exact hρinv.smul h_prod
  have hΨ_eq : fderiv ℝ (fderiv ℝ f) =ᶠ[𝓝 x] Ψ := by
    filter_upwards [hU_nhds] with y hy
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have hK := TauCeti.smul_fderiv_fderiv_apply_eq_of_inner_fderiv rfl hf U.isOpen hρ hρ0 hy u v
    have h1 : fderiv ℝ (fderiv ℝ f) y u v =
        (ρ y)⁻¹ • fderiv ℝ f y (christoffelVec (∇ ρ y) u v) := by
      have hK' : ρ y • fderiv ℝ (fderiv ℝ f) y u v = fderiv ℝ f y (christoffelVec (∇ ρ y) u v) :=
        hK
      rw [← hK', inv_smul_smul₀ (hρ0 y hy).ne']
    have h_chr_uv : L_chr (∇ ρ y) u v = christoffelVec (∇ ρ y) u v := by
      dsimp only [L_chr]
      simp [L_inner, L_diag, L_anti, christoffelVec]
    have hcomp_uv : compB (fderiv ℝ f y) (L_chr (∇ ρ y)) u v =
        fderiv ℝ f y (christoffelVec (∇ ρ y) u v) := by
      change (fderiv ℝ f y) (L_chr (∇ ρ y) u v) = _
      rw [h_chr_uv]
    simpa [Ψ, hcomp_uv] using h1
  have hD2_cd1 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x :=
    hΨ_cd1.congr_of_eventuallyEq hΨ_eq
  have hDfx2 : ContDiffAt ℝ 2 (fderiv ℝ f) x := by
    change ContDiffAt ℝ ((1 : ℕ) + 1) (fderiv ℝ f) x
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fderiv ℝ (fderiv ℝ f), ⟨(U : Set E), hU_nhds, fun y hy ↦ ?_⟩, hD2_cd1⟩
    exact ((hf.contDiffAt (U.isOpen.mem_nhds hy)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero |>.hasFDerivAt
  change ContDiffAt ℝ ((2 : ℕ) + 1) f x
  rw [contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨fderiv ℝ f, ⟨(U : Set E), hU_nhds, fun y hy ↦
    ((hf.contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt⟩, hDfx2⟩

end Papers.arxiv_2504_09600
