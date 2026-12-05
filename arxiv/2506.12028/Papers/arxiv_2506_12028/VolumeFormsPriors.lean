module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Björn Malte Schäfer, "Rényi-Induced Information Geometry and Hartigan's Prior Family",
   arXiv:2506.12028v1, https://arxiv.org/abs/2506.12028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12028.CanonicalFamilies
public import Papers.arxiv_2506_12028.LaplaceBeltrami

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parallel Volume Forms, Rényi Priors, Hartigan's Prior Family, and Model Witnesses

This module formalizes connection-parallel volume forms (covolumes) `IsParallelCovolume` on
open parameter domains, proves the Riemannian volume-form parallelity and proportional-factor
PDE of Section 4.2 and Appendix A, derives Takeuchi–Amari's `\alpha`-priors and the dual
Rényi priors `{}^{(\rho)}\mathrm{cov}_{e,m}`, `{}^{(\rho^*)}\mathrm{cov}_{e,m}` on exponential
and mixture families `\mathcal{P}_e` and `\mathcal{P}_m` (including the Jeffreys specialization at
`\rho = 1/2`, the Kullback–Leibler limit at `\rho = 1`, exponential–mixture duality, and the
`\rho(\alpha) = (1-\alpha)/2` translation), proves the main theorem that Rényi's prior family
coincides with Hartigan's invariant prior family (`\alpha_H = \rho`) on arbitrary regular
statistical models, and instantiates the main results and errata counterexamples on the
2-dimensional Bernoulli exponential family `bernoulliModel 2` and 2-dimensional categorical
simplex mixture family `categoricalModel 2`.

## Main declarations

- `Papers.arxiv_2506_12028.IsParallelCovolume`,
  `Papers.arxiv_2506_12028.riemannianCovolume`,
  `Papers.arxiv_2506_12028.isParallelCovolume_riemannianCovolume`,
  `Papers.arxiv_2506_12028.isParallelCovolume_mul_riemannian_iff`,
  `Papers.arxiv_2506_12028.appendixA_exp_family_reduction`: Affine volume-form parallelity
  PDE `\partial_i(\log \mathrm{cov}) = \sum_k \Gamma^k_{ki}`, Riemannian volume form
  parallelity, and Appendix A exponential-family reduction.
- `Papers.arxiv_2506_12028.jeffreysPrior`,
  `Papers.arxiv_2506_12028.alphaCovolumeExp`,
  `Papers.arxiv_2506_12028.alphaDualCovolumeExp`,
  `Papers.arxiv_2506_12028.alphaCovolumeMix`,
  `Papers.arxiv_2506_12028.alphaDualCovolumeMix`,
  `Papers.arxiv_2506_12028.isParallelCovolume_alphaExp`,
  `Papers.arxiv_2506_12028.isParallelCovolume_alphaMix`: Jeffreys prior and Takeuchi–Amari
  `\alpha`-priors on `\mathcal{P}_e` and `\mathcal{P}_m`.
- `Papers.arxiv_2506_12028.renyiCovolumeExp`,
  `Papers.arxiv_2506_12028.renyiDualCovolumeExp`,
  `Papers.arxiv_2506_12028.renyiCovolumeMix`,
  `Papers.arxiv_2506_12028.renyiDualCovolumeMix`,
  `Papers.arxiv_2506_12028.isParallelCovolume_renyiExp`,
  `Papers.arxiv_2506_12028.isParallelCovolume_renyiMix`,
  `Papers.arxiv_2506_12028.renyiCovolume_properties`: Dual Rényi priors on `\mathcal{P}_e`
  and `\mathcal{P}_m` and their structural properties.
- `Papers.arxiv_2506_12028.hartiganPriorLogDeriv`,
  `Papers.arxiv_2506_12028.IsHartiganPrior`,
  `Papers.arxiv_2506_12028.renyiParallelCovolume_iff_hartiganPrior`: Main theorem proving
  that Rényi's prior family coincides identically with Hartigan's prior family (`\alpha_H = \rho`)
  for every regular statistical model.
- `Papers.arxiv_2506_12028.bernoulli2_renyi_witness`,
  `Papers.arxiv_2506_12028.erratum1_amari_dual_limit_counterexample`,
  `Papers.arxiv_2506_12028.erratum2_coord_rescaling_counterexample`,
  `Papers.arxiv_2506_12028.erratum3_reparam_sign_counterexample`: Intended-domain
  non-vacuity witnesses and sharp counterexamples on `bernoulliModel 2`.

## Source correspondence

- `renyi_volume_forms.tex`:
  - Section 4.1–4.2: `IsParallelCovolume`,
    `riemannianCovolume`, `isParallelCovolume_riemannianCovolume`.
  - Section 4.3: `jeffreysPrior`, `alphaCovolumeExp`,
    `alphaDualCovolumeExp`, `alphaCovolumeMix`, `alphaDualCovolumeMix`,
    `isParallelCovolume_alphaExp`, `isParallelCovolume_alphaMix`.
  - Section 4.4: `renyiCovolumeExp`,
    `renyiDualCovolumeExp`, `renyiCovolumeMix`, `renyiDualCovolumeMix`,
    `isParallelCovolume_renyiExp`, `isParallelCovolume_renyiMix`,
    `renyiCovolume_properties`, `hartiganPriorLogDeriv`,
    `IsHartiganPrior`, `renyiParallelCovolume_iff_hartiganPrior`.
  - Section 5: `renyiCovolume_properties`.
  - Appendix A: `isParallelCovolume_mul_riemannian_iff`,
    `appendixA_exp_family_reduction`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Matrix

namespace Papers.arxiv_2506_12028

section VolumeFormsPriors

variable {n : ℕ}

private lemma differentiableAt_finset_prod {s : Finset (Fin n)}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) θ) :
    DifferentiableAt ℝ (fun x ↦ ∏ i ∈ s, f i x) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfn : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_matrix_det
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {θ : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i j, DifferentiableAt ℝ (fun x ↦ g x i j) θ) :
    DifferentiableAt ℝ (fun x ↦ (g x).det) θ := by
  have hexp : (fun x ↦ (g x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, g x (σ i) i := by
    funext x; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hexp]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_const _).mul (differentiableAt_finset_prod fun i _ ↦ hg (σ i) i)

private lemma sum_leviCivitaChristoffel2_self_on_open
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg_diff : ∀ θ ∈ U, ∀ a b, DifferentiableAt ℝ (fun x ↦ g x a b) θ)
    (hg_pos : ∀ θ ∈ U, (g θ).PosDef)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U) (i : Fin n) :
    (∑ k : Fin n, leviCivitaChristoffel2 g θ i k k) =
      coordPartial i (fun x ↦ Real.log √((g x).det)) θ := by
  classical
  let g' : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ if hx : x ∈ U then g x else 1
  have hg'_ev : g' =ᶠ[𝓝 θ] g := by
    filter_upwards [hU.mem_nhds hθ] with x hx
    exact dite_eq_left hx
  have hg'_sym : ∀ x, (g' x).IsSymm := fun x ↦ by
    dsimp only [g']
    split_ifs with hx
    · exact (hg_pos x hx).isHermitian
    · exact Matrix.isSymm_one
  have hg'_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ g' x a b) θ := fun a b ↦
    (hg_diff θ hθ a b).congr_of_eventuallyEq (hg'_ev.mono fun _ hx ↦ by simp only [hx])
  have hg'_pos : (g' θ).PosDef := by
    have : g' θ = g θ := dite_eq_left hθ
    rw [this]; exact hg_pos θ hθ
  have hlc_eq : ∀ k, leviCivitaChristoffel2 g θ i k k = leviCivitaChristoffel2 g' θ i k k := by
    intro k
    have hgθ : g' θ = g θ := dite_eq_left hθ
    have hcp : ∀ a b c, coordPartial a (fun x ↦ g' x b c) θ =
        coordPartial a (fun x ↦ g x b c) θ := fun a b c ↦
      coordPartial_congr (hg'_ev.mono fun _ hx ↦ by simp only [hx])
    simp only [leviCivitaChristoffel2_def, raiseChristoffel_def, leviCivitaChristoffel1_def,
      hgθ, hcp]
  have hlog_ev : (fun x ↦ Real.log √((g' x).det)) =ᶠ[𝓝 θ] fun x ↦ Real.log √((g x).det) :=
    hg'_ev.mono fun _ hx ↦ by simp only [hx]
  simp_rw [hlc_eq]
  rw [(sum_leviCivitaChristoffel2_self i hg'_sym hg'_diff hg'_pos).2,
    coordPartial_congr hlog_ev]

/-! ### Parallel Volume Forms (Covolumes) and Appendix A Reduction -/

/-- A positive smooth covolume density `cov : EuclideanSpace ℝ (Fin n) → ℝ` defines a volume
form `\omega = \mathrm{cov}\,\mathrm{d}\theta^1 \wedge \dots \wedge \mathrm{d}\theta^n`
parallel with respect to an affine connection with second-kind Christoffel symbols `\Gamma^k_{ij}`
on an open domain `U` iff
`\partial_i (\log \mathrm{cov}(\theta)) = \sum_k \Gamma^k_{ik}(\theta)` for all
`\theta \in U` and `i : Fin n`. -/
@[expose] def IsParallelCovolume (U : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (cov : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ θ ∈ U, 0 < cov θ) ∧
  (∀ θ ∈ U, ∀ i : Fin n, coordPartial i (fun x ↦ Real.log (cov x)) θ = ∑ k : Fin n, Γ θ i k k)

/-- Riemannian covolume density `\sqrt{\det g(\theta)}`. -/
@[expose] def riemannianCovolume (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (g θ).det

/-- **Parallelity of the Riemannian volume form with respect to the Levi-Civita connection**:
`\nabla^{\mathrm{LC}}\mathrm{d}V =
0`. -/
theorem isParallelCovolume_riemannianCovolume
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun θ ↦ g θ i j) U)
    (hg_pos : ∀ θ ∈ U, (g θ).PosDef) :
    IsParallelCovolume U (leviCivitaChristoffel2 g) (riemannianCovolume g) := by
  refine ⟨fun θ hθ ↦ Real.sqrt_pos.mpr (hg_pos θ hθ).det_pos, fun θ hθ i ↦ ?_⟩
  have hg_diff : ∀ x ∈ U, ∀ a b, DifferentiableAt ℝ (fun z ↦ g z a b) x := fun x hx a b ↦
    ((hg_smooth a b).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  exact (sum_leviCivitaChristoffel2_self_on_open hU hg_diff hg_pos hθ i).symm

/-- **Proportional volume form parallelity PDE** (Appendix A): writing `\omega = f \cdot
\mathrm{d}V_g`
with `f > 0` differentiable on `U`, `\omega` is parallel to `\Gamma` iff
`-\partial_i (\log f(\theta)) = \partial_i (\log \sqrt{\det g(\theta)}) - \sum_k
\Gamma^k_{ik}(\theta)`. -/
theorem isParallelCovolume_mul_riemannian_iff
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun θ ↦ g θ i j) U)
    (hg_pos : ∀ θ ∈ U, (g θ).PosDef)
    {Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_pos : ∀ θ ∈ U, 0 < f θ)
    (hf_diff : ∀ θ ∈ U, DifferentiableAt ℝ f θ) :
    IsParallelCovolume U Γ (fun θ ↦ f θ * riemannianCovolume g θ) ↔
      ∀ θ ∈ U, ∀ i : Fin n,
        -coordPartial i (fun x ↦ Real.log (f x)) θ =
          coordPartial i (fun x ↦ Real.log (riemannianCovolume g x)) θ -
            ∑ k : Fin n, Γ θ i k k := by
  have hg_diff_at : ∀ θ ∈ U, ∀ a b, DifferentiableAt ℝ (fun x ↦ g x a b) θ := fun θ hθ a b ↦
    ((hg_smooth a b).differentiableOn (by simp) θ hθ).differentiableAt (hU.mem_nhds hθ)
  have hsqrt_pos : ∀ θ ∈ U, 0 < riemannianCovolume g θ :=
    fun θ hθ ↦ Real.sqrt_pos.mpr (hg_pos θ hθ).det_pos
  have hsqrt_diff : ∀ θ ∈ U, DifferentiableAt ℝ (riemannianCovolume g) θ := fun θ hθ ↦
    ((Real.hasDerivAt_sqrt (hg_pos θ hθ).det_pos.ne').comp_hasFDerivAt θ
      (differentiableAt_matrix_det (hg_diff_at θ hθ)).hasFDerivAt).differentiableAt
  refine ⟨fun hpar θ hθ i ↦ ?_, fun hpde ↦ ⟨fun θ hθ ↦ mul_pos (hf_pos θ hθ) (hsqrt_pos θ hθ),
      fun θ hθ i ↦ ?_⟩⟩
  · have hev : (fun x ↦ Real.log (f x * riemannianCovolume g x)) =ᶠ[𝓝 θ]
        fun x ↦ Real.log (f x) + Real.log (riemannianCovolume g x) := by
      filter_upwards [hU.mem_nhds hθ] with x hx
      exact Real.log_mul (hf_pos x hx).ne' (hsqrt_pos x hx).ne'
    have hsum := hpar.2 θ hθ i
    rw [coordPartial_congr (i := i) hev,
      coordPartial_add i ((hf_diff θ hθ).log (hf_pos θ hθ).ne')
        ((hsqrt_diff θ hθ).log (hsqrt_pos θ hθ).ne')] at hsum
    linarith
  · have hev : (fun x ↦ Real.log (f x * riemannianCovolume g x)) =ᶠ[𝓝 θ]
        fun x ↦ Real.log (f x) + Real.log (riemannianCovolume g x) := by
      filter_upwards [hU.mem_nhds hθ] with x hx
      exact Real.log_mul (hf_pos x hx).ne' (hsqrt_pos x hx).ne'
    rw [coordPartial_congr (i := i) hev,
      coordPartial_add i ((hf_diff θ hθ).log (hf_pos θ hθ).ne')
        ((hsqrt_diff θ hθ).log (hsqrt_pos θ hθ).ne')]
    linarith [hpde θ hθ i]

/-! ### Jeffreys Prior, Takeuchi–Amari $\alpha$-Priors, and Rényi Priors on $\mathcal{P}_e$ and
$\mathcal{P}_m$ -/

section StatisticalPriors

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
variable (M : RegularStatisticalModel n Y μ)

/-- Flatness of the exponential connection `{}^{(e)}\nabla` in natural coordinates `\theta`
(`{}^{(e)}\Gamma_{ijk}(\theta) = 0`). -/
@[expose] def IsExpFlatCoordinates : Prop :=
  ∀ θ ∈ M.domain, ∀ i j k : Fin n, M.expChristoffel1 θ i j k = 0

/-- Flatness of the mixture connection `{}^{(m)}\nabla` in mixture coordinates `\eta`
(`{}^{(m)}\Gamma_{ijk}(\eta) = 0`). -/
@[expose] def IsMixFlatCoordinates : Prop :=
  ∀ η ∈ M.domain, ∀ i j k : Fin n, M.mixChristoffel1 η i j k = 0

/-- Every `ExponentialFamilyData` is `e`-flat in its natural coordinates. -/
theorem ExponentialFamilyData.isExpFlatCoordinates (E : ExponentialFamilyData n Y μ) :
    IsExpFlatCoordinates E.toRegularStatisticalModel :=
  fun _ hθ i j k ↦ E.expChristoffel1_eq_zero hθ i j k

/-- Every `MixtureFamilyData` is `m`-flat in its mixture coordinates. -/
theorem MixtureFamilyData.isMixFlatCoordinates (F : MixtureFamilyData n Y μ) :
    IsMixFlatCoordinates F.toRegularStatisticalModel :=
  fun _ hη i j k ↦ F.mixChristoffel1_eq_zero hη i j k

/-- **Jeffreys prior**:
`\pi_{\mathrm{J}}(\theta) = \sqrt{\det {}^{\mathrm{F}} g(\theta)}`. -/
@[expose] def jeffreysPrior (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  riemannianCovolume M.fisherMatrix θ

/-- Jeffreys prior defines a volume form parallel to `{}^{\mathrm{LC}}\nabla` on every
regular statistical model. -/
theorem isParallelCovolume_jeffreysPrior :
    IsParallelCovolume M.domain (leviCivitaChristoffel2 M.fisherMatrix) (jeffreysPrior M) :=
  isParallelCovolume_riemannianCovolume M.domain.isOpen
    (fun i j ↦ contDiffOn_pi.mp (contDiffOn_pi.mp M.contDiffOn_fisherMatrix i) j)
    (fun _ hx ↦ M.fisherMatrix_posDef hx)

/-- **Appendix A exponential-family reduction**:
for `\omega^{\rho^*}_e = f_e^{\rho^*} \mathrm{d}V_\rho` on any regular statistical model,
`\partial_i (\log \sqrt{\det {}^{\mathrm{F}}g}) - \sum_k {}^{(\rho^*)}\Gamma^k_{ik} =
2(\rho - 1/2) (\partial_i \log \sqrt{\det {}^{\mathrm{F}}g} - \sum_k {}^{(e)}\Gamma^k_{ik})`. -/
theorem appendixA_exp_family_reduction (ρ : ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i : Fin n) :
    coordPartial i (fun x ↦ Real.log (riemannianCovolume M.fisherMatrix x)) θ -
        ∑ k : Fin n, (M.expChristoffel2 θ k i k + (1 - ρ) * M.amariChentsov2 θ k i k) =
      2 * (ρ - 1 / 2) *
        (coordPartial i (fun x ↦ Real.log (riemannianCovolume M.fisherMatrix x)) θ -
          ∑ k : Fin n, M.expChristoffel2 θ k i k) := by
  have hg_diff : ∀ x ∈ M.domain, ∀ a b, DifferentiableAt ℝ (fun z ↦ M.fisherMatrix z a b) x :=
    fun x hx a b ↦
      ((contDiffOn_pi.mp (contDiffOn_pi.mp M.contDiffOn_fisherMatrix a) b).differentiableOn
        (by simp) x hx).differentiableAt (M.domain.isOpen.mem_nhds hx)
  have hlc_trace := sum_leviCivitaChristoffel2_self_on_open M.domain.isOpen hg_diff
    (fun _ hx ↦ M.fisherMatrix_posDef hx) hθ i
  have hlc_half : ∑ k : Fin n, leviCivitaChristoffel2 M.fisherMatrix θ i k k =
      (∑ k : Fin n, M.expChristoffel2 θ k i k) +
        (1 / 2 : ℝ) * ∑ k : Fin n, M.amariChentsov2 θ k i k := by
    simp only [leviCivitaChristoffel2_def, raiseChristoffel_def,
      RegularStatisticalModel.expChristoffel2_apply, RegularStatisticalModel.amariChentsov2_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(kl_leviCivita_midpoint M hθ i k l).2.2]; ring
  dsimp only [riemannianCovolume]
  rw [← hlc_trace, hlc_half]
  have hsplit : (∑ k : Fin n, (M.expChristoffel2 θ k i k + (1 - ρ) * M.amariChentsov2 θ k i k)) =
      (∑ k : Fin n, M.expChristoffel2 θ k i k) +
        (1 - ρ) * ∑ k : Fin n, M.amariChentsov2 θ k i k := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  ring

private lemma trace_amariChentsov2_eq_two_mul_log_det
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i : Fin n) :
    ∑ k : Fin n, M.amariChentsov2 θ k i k =
      coordPartial i (fun x ↦ Real.log (M.fisherMatrix x).det) θ -
        2 * ∑ k : Fin n, M.expChristoffel2 θ k i k := by
  have hg_diff : ∀ x ∈ M.domain, ∀ a b, DifferentiableAt ℝ (fun z ↦ M.fisherMatrix z a b) x :=
    fun x hx a b ↦
      ((contDiffOn_pi.mp (contDiffOn_pi.mp M.contDiffOn_fisherMatrix a) b).differentiableOn
        (by simp) x hx).differentiableAt (M.domain.isOpen.mem_nhds hx)
  have hlc_trace := sum_leviCivitaChristoffel2_self_on_open M.domain.isOpen hg_diff
    (fun _ hx ↦ M.fisherMatrix_posDef hx) hθ i
  have hlc_half : ∑ k : Fin n, leviCivitaChristoffel2 M.fisherMatrix θ i k k =
      (∑ k : Fin n, M.expChristoffel2 θ k i k) +
        (1 / 2 : ℝ) * ∑ k : Fin n, M.amariChentsov2 θ k i k := by
    simp only [leviCivitaChristoffel2_def, raiseChristoffel_def,
      RegularStatisticalModel.expChristoffel2_apply, RegularStatisticalModel.amariChentsov2_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(kl_leviCivita_midpoint M hθ i k l).2.2]; ring
  have hlog_sqrt := (coordPartial_log_sqrt_det i (hg_diff θ hθ) (M.fisherMatrix_posDef hθ)).2
  linarith

private lemma isParallelCovolume_const_mul_det_rpow
    (c : ℝ) (hc : 0 < c) (p : ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (hΓ : ∀ θ ∈ M.domain, ∀ i : Fin n,
      ∑ k : Fin n, Γ θ i k k =
        p * coordPartial i (fun x ↦ Real.log (M.fisherMatrix x).det) θ) :
    IsParallelCovolume M.domain Γ (fun θ ↦ c * ((M.fisherMatrix θ).det) ^ p) := by
  have hdet_pos : ∀ θ ∈ M.domain, 0 < (M.fisherMatrix θ).det :=
    fun _ hθ ↦ (M.fisherMatrix_posDef hθ).det_pos
  have hdet_diff : ∀ θ ∈ M.domain, DifferentiableAt ℝ (fun x ↦ (M.fisherMatrix x).det) θ :=
    fun θ hθ ↦ differentiableAt_matrix_det fun a b ↦
      ((contDiffOn_pi.mp (contDiffOn_pi.mp M.contDiffOn_fisherMatrix a) b).differentiableOn
        (by simp) θ hθ).differentiableAt (M.domain.isOpen.mem_nhds hθ)
  refine ⟨fun θ hθ ↦ mul_pos hc (Real.rpow_pos_of_pos (hdet_pos θ hθ) p), fun θ hθ i ↦ ?_⟩
  have hev : (fun x ↦ Real.log (c * ((M.fisherMatrix x).det) ^ p)) =ᶠ[𝓝 θ]
      fun x ↦ Real.log c + p * Real.log (M.fisherMatrix x).det := by
    filter_upwards [M.domain.isOpen.mem_nhds hθ] with x hx
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos (hdet_pos x hx) p).ne',
      Real.log_rpow (hdet_pos x hx)]
  have hlog_diff : DifferentiableAt ℝ (fun x ↦ Real.log (M.fisherMatrix x).det) θ :=
    (hdet_diff θ hθ).log (hdet_pos θ hθ).ne'
  rw [coordPartial_congr (i := i) hev,
    coordPartial_add i (differentiableAt_const _) (hlog_diff.const_mul p),
    coordPartial_const, zero_add, coordPartial_smul, hΓ θ hθ i]

/-- Takeuchi–Amari primal `\alpha`-prior covolume on `\mathcal{P}_e`:
`{}^{(\alpha)}\mathrm{cov}_e(\theta) = (\det {}^{\mathrm{F}} g(\theta))^{(1 - \alpha)/2}`. -/
@[expose] def alphaCovolumeExp (α : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((M.fisherMatrix θ).det) ^ ((1 - α) / 2)

/-- Takeuchi–Amari dual `\alpha`-prior covolume on `\mathcal{P}_e`:
`{}^{(\alpha^*)}\mathrm{cov}_e(\theta) = (\det {}^{\mathrm{F}} g(\theta))^{(1 + \alpha)/2}`. -/
@[expose] def alphaDualCovolumeExp (α : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((M.fisherMatrix θ).det) ^ ((1 + α) / 2)

/-- Takeuchi–Amari primal `\alpha`-prior covolume on `\mathcal{P}_m`:
`{}^{(\alpha)}\mathrm{cov}_m(\eta) = (\det {}^{\mathrm{F}} g(\eta))^{(1 + \alpha)/2}`. -/
@[expose] def alphaCovolumeMix (α : ℝ) (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((M.fisherMatrix η).det) ^ ((1 + α) / 2)

/-- Takeuchi–Amari dual `\alpha`-prior covolume on `\mathcal{P}_m`:
`{}^{(\alpha^*)}\mathrm{cov}_m(\eta) = (\det {}^{\mathrm{F}} g(\eta))^{(1 - \alpha)/2}`. -/
@[expose] def alphaDualCovolumeMix (α : ℝ) (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((M.fisherMatrix η).det) ^ ((1 - α) / 2)

/-- **Parallelity of Takeuchi–Amari's `\alpha`-priors on `\mathcal{P}_e`**. -/
theorem isParallelCovolume_alphaExp (hflat : IsExpFlatCoordinates M) (α : ℝ) :
    IsParallelCovolume M.domain
        (fun θ i j k ↦ M.expChristoffel2 θ k i j + ((1 - α) / 2) * M.amariChentsov2 θ k i j)
        (alphaCovolumeExp M α) ∧
    IsParallelCovolume M.domain
        (fun θ i j k ↦ M.expChristoffel2 θ k i j + ((1 + α) / 2) * M.amariChentsov2 θ k i j)
        (alphaDualCovolumeExp M α) := by
  have hexp0 : ∀ θ ∈ M.domain, ∀ i j k : Fin n, M.expChristoffel2 θ k i j = 0 := by
    intro θ hθ i j k
    rw [RegularStatisticalModel.expChristoffel2_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hflat θ hθ i j l, mul_zero]
  refine ⟨?_, ?_⟩
  · have h := isParallelCovolume_const_mul_det_rpow M 1 zero_lt_one ((1 - α) / 2)
      (fun θ i j k ↦ M.expChristoffel2 θ k i j + ((1 - α) / 2) * M.amariChentsov2 θ k i j)
      (fun θ hθ i ↦ by
        simp only [hexp0 θ hθ, zero_add, ← Finset.mul_sum,
          trace_amariChentsov2_eq_two_mul_log_det M hθ i,
          Finset.sum_const_zero, mul_zero, sub_zero])
    convert h using 2
    simp [alphaCovolumeExp]
  · have h := isParallelCovolume_const_mul_det_rpow M 1 zero_lt_one ((1 + α) / 2)
      (fun θ i j k ↦ M.expChristoffel2 θ k i j + ((1 + α) / 2) * M.amariChentsov2 θ k i j)
      (fun θ hθ i ↦ by
        simp only [hexp0 θ hθ, zero_add, ← Finset.mul_sum,
          trace_amariChentsov2_eq_two_mul_log_det M hθ i,
          Finset.sum_const_zero, mul_zero, sub_zero])
    convert h using 2
    simp [alphaDualCovolumeExp]

/-- **Parallelity of Takeuchi–Amari's `\alpha`-priors on `\mathcal{P}_m`**. -/
theorem isParallelCovolume_alphaMix (hflat : IsMixFlatCoordinates M) (α : ℝ) :
    IsParallelCovolume M.domain
        (fun η i j k ↦ M.expChristoffel2 η k i j + ((1 - α) / 2) * M.amariChentsov2 η k i j)
        (alphaCovolumeMix M α) ∧
    IsParallelCovolume M.domain
        (fun η i j k ↦ M.expChristoffel2 η k i j + ((1 + α) / 2) * M.amariChentsov2 η k i j)
        (alphaDualCovolumeMix M α) := by
  have hmix0 : ∀ η ∈ M.domain, ∀ i j k : Fin n, M.mixChristoffel2 η k i j = 0 := by
    intro η hη i j k
    rw [RegularStatisticalModel.mixChristoffel2_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hflat η hη i j l, mul_zero]
  have hC_eq : ∀ η ∈ M.domain, ∀ i j k : Fin n,
      M.amariChentsov2 η k i j = -M.expChristoffel2 η k i j := by
    intro η hη i j k
    have hm := M.mixChristoffel2_sub_expChristoffel2 η k i j
    rw [hmix0 η hη i j k] at hm
    linarith
  have htr : ∀ η ∈ M.domain, ∀ i : Fin n,
      ∑ k : Fin n, M.amariChentsov2 η k i k =
        -coordPartial i (fun x ↦ Real.log (M.fisherMatrix x).det) η := by
    intro η hη i
    have h1 := trace_amariChentsov2_eq_two_mul_log_det M hη i
    have h2 : ∑ k : Fin n, M.expChristoffel2 η k i k =
        -∑ k : Fin n, M.amariChentsov2 η k i k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by linarith [hC_eq η hη i k k]
    linarith
  refine ⟨?_, ?_⟩
  · have h := isParallelCovolume_const_mul_det_rpow M 1 zero_lt_one ((1 + α) / 2)
      (fun η i j k ↦ M.expChristoffel2 η k i j + ((1 - α) / 2) * M.amariChentsov2 η k i j)
      (fun η hη i ↦ by
        have hstep : (∑ k : Fin n,
            (M.expChristoffel2 η k i k + ((1 - α) / 2) * M.amariChentsov2 η k i k)) =
            -((1 + α) / 2) * ∑ k : Fin n, M.amariChentsov2 η k i k := by
          have heq : ∀ k : Fin n,
              M.expChristoffel2 η k i k + ((1 - α) / 2) * M.amariChentsov2 η k i k =
                -((1 + α) / 2) * M.amariChentsov2 η k i k := fun k ↦ by
            have := hC_eq η hη i k k; linarith
          simp_rw [heq, ← Finset.mul_sum]
        rw [hstep, htr η hη i]; ring)
    convert h using 2
    simp [alphaCovolumeMix]
  · have h := isParallelCovolume_const_mul_det_rpow M 1 zero_lt_one ((1 - α) / 2)
      (fun η i j k ↦ M.expChristoffel2 η k i j + ((1 + α) / 2) * M.amariChentsov2 η k i j)
      (fun η hη i ↦ by
        have hstep : (∑ k : Fin n,
            (M.expChristoffel2 η k i k + ((1 + α) / 2) * M.amariChentsov2 η k i k)) =
            -((1 - α) / 2) * ∑ k : Fin n, M.amariChentsov2 η k i k := by
          have heq : ∀ k : Fin n,
              M.expChristoffel2 η k i k + ((1 + α) / 2) * M.amariChentsov2 η k i k =
                -((1 - α) / 2) * M.amariChentsov2 η k i k := fun k ↦ by
            have := hC_eq η hη i k k; linarith
          simp_rw [heq, ← Finset.mul_sum]
        rw [hstep, htr η hη i]; ring)
    convert h using 2
    simp [alphaDualCovolumeMix]

/-- **Rényi primal prior covolume on `\mathcal{P}_e`**:
`{}^{(\rho)}\mathrm{cov}_e(\theta) = \rho^{n/2} \cdot (\det {}^{\mathrm{F}} g(\theta))^\rho`. -/
@[expose] def renyiCovolumeExp (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ρ ^ ((n : ℝ) / 2) * ((M.fisherMatrix θ).det) ^ ρ

/-- **Rényi dual prior covolume on `\mathcal{P}_e`**:
`{}^{(\rho^*)}\mathrm{cov}_e(\theta) =
\rho^{n/2} \cdot (\det {}^{\mathrm{F}} g(\theta))^{1 - \rho}`. -/
@[expose] def renyiDualCovolumeExp (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ρ ^ ((n : ℝ) / 2) * ((M.fisherMatrix θ).det) ^ (1 - ρ)

/-- **Rényi primal prior covolume on `\mathcal{P}_m`**:
`{}^{(\rho)}\mathrm{cov}_m(\eta) = \rho^{n/2} \cdot (\det {}^{\mathrm{F}} g(\eta))^{1 - \rho}`. -/
@[expose] def renyiCovolumeMix (ρ : ℝ) (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ρ ^ ((n : ℝ) / 2) * ((M.fisherMatrix η).det) ^ (1 - ρ)

/-- **Rényi dual prior covolume on `\mathcal{P}_m`**:
`{}^{(\rho^*)}\mathrm{cov}_m(\eta) = \rho^{n/2} \cdot (\det {}^{\mathrm{F}} g(\eta))^\rho`. -/
@[expose] def renyiDualCovolumeMix (ρ : ℝ) (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ρ ^ ((n : ℝ) / 2) * ((M.fisherMatrix η).det) ^ ρ

/-- **Parallelity of the dual Rényi priors on `\mathcal{P}_e`**: for `\rho > 0`,
`{}^{(\rho)}\mathrm{cov}_e`
is `{}^{(\rho)}\nabla`-parallel and `{}^{(\rho^*)}\mathrm{cov}_e` is
`{}^{(\rho^*)}\nabla`-parallel on `M.domain`. -/
theorem isParallelCovolume_renyiExp (hflat : IsExpFlatCoordinates M) {ρ : ℝ} (hρ_pos : 0 < ρ) :
    IsParallelCovolume M.domain
        (fun θ i j k ↦ M.expChristoffel2 θ k i j + ρ * M.amariChentsov2 θ k i j)
        (renyiCovolumeExp M ρ) ∧
    IsParallelCovolume M.domain
        (fun θ i j k ↦ M.expChristoffel2 θ k i j + (1 - ρ) * M.amariChentsov2 θ k i j)
        (renyiDualCovolumeExp M ρ) := by
  have hexp0 : ∀ θ ∈ M.domain, ∀ i j k : Fin n, M.expChristoffel2 θ k i j = 0 := by
    intro θ hθ i j k
    rw [RegularStatisticalModel.expChristoffel2_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hflat θ hθ i j l, mul_zero]
  refine ⟨?_, ?_⟩
  · exact isParallelCovolume_const_mul_det_rpow M (ρ ^ ((n : ℝ) / 2))
      (Real.rpow_pos_of_pos hρ_pos _) ρ
      (fun θ i j k ↦ M.expChristoffel2 θ k i j + ρ * M.amariChentsov2 θ k i j)
      (fun θ hθ i ↦ by
        simp only [hexp0 θ hθ, zero_add, ← Finset.mul_sum,
          trace_amariChentsov2_eq_two_mul_log_det M hθ i,
          Finset.sum_const_zero, mul_zero, sub_zero])
  · exact isParallelCovolume_const_mul_det_rpow M (ρ ^ ((n : ℝ) / 2))
      (Real.rpow_pos_of_pos hρ_pos _) (1 - ρ)
      (fun θ i j k ↦ M.expChristoffel2 θ k i j + (1 - ρ) * M.amariChentsov2 θ k i j)
      (fun θ hθ i ↦ by
        simp only [hexp0 θ hθ, zero_add, ← Finset.mul_sum,
          trace_amariChentsov2_eq_two_mul_log_det M hθ i,
          Finset.sum_const_zero, mul_zero, sub_zero])

/-- **Parallelity of the dual Rényi priors on `\mathcal{P}_m`**: for `\rho > 0`,
`{}^{(\rho)}\mathrm{cov}_m` is
`{}^{(\rho)}\nabla`-parallel and `{}^{(\rho^*)}\mathrm{cov}_m` is
`{}^{(\rho^*)}\nabla`-parallel on `M.domain`. -/
theorem isParallelCovolume_renyiMix (hflat : IsMixFlatCoordinates M) {ρ : ℝ} (hρ_pos : 0 < ρ) :
    IsParallelCovolume M.domain
        (fun η i j k ↦ M.expChristoffel2 η k i j + ρ * M.amariChentsov2 η k i j)
        (renyiCovolumeMix M ρ) ∧
    IsParallelCovolume M.domain
        (fun η i j k ↦ M.expChristoffel2 η k i j + (1 - ρ) * M.amariChentsov2 η k i j)
        (renyiDualCovolumeMix M ρ) := by
  have hmix0 : ∀ η ∈ M.domain, ∀ i j k : Fin n, M.mixChristoffel2 η k i j = 0 := by
    intro η hη i j k
    rw [RegularStatisticalModel.mixChristoffel2_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hflat η hη i j l, mul_zero]
  have hC_eq : ∀ η ∈ M.domain, ∀ i j k : Fin n,
      M.amariChentsov2 η k i j = -M.expChristoffel2 η k i j := by
    intro η hη i j k
    have hm := M.mixChristoffel2_sub_expChristoffel2 η k i j
    rw [hmix0 η hη i j k] at hm
    linarith
  have htr : ∀ η ∈ M.domain, ∀ i : Fin n,
      ∑ k : Fin n, M.amariChentsov2 η k i k =
        -coordPartial i (fun x ↦ Real.log (M.fisherMatrix x).det) η := by
    intro η hη i
    have h1 := trace_amariChentsov2_eq_two_mul_log_det M hη i
    have h2 : ∑ k : Fin n, M.expChristoffel2 η k i k =
        -∑ k : Fin n, M.amariChentsov2 η k i k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by linarith [hC_eq η hη i k k]
    linarith
  refine ⟨?_, ?_⟩
  · exact isParallelCovolume_const_mul_det_rpow M (ρ ^ ((n : ℝ) / 2))
      (Real.rpow_pos_of_pos hρ_pos _) (1 - ρ)
      (fun η i j k ↦ M.expChristoffel2 η k i j + ρ * M.amariChentsov2 η k i j)
      (fun η hη i ↦ by
        have hstep : (∑ k : Fin n,
            (M.expChristoffel2 η k i k + ρ * M.amariChentsov2 η k i k)) =
            -(1 - ρ) * ∑ k : Fin n, M.amariChentsov2 η k i k := by
          have heq : ∀ k : Fin n,
              M.expChristoffel2 η k i k + ρ * M.amariChentsov2 η k i k =
                -(1 - ρ) * M.amariChentsov2 η k i k := fun k ↦ by
            have := hC_eq η hη i k k; linarith
          simp_rw [heq, ← Finset.mul_sum]
        rw [hstep, htr η hη i]; ring)
  · exact isParallelCovolume_const_mul_det_rpow M (ρ ^ ((n : ℝ) / 2))
      (Real.rpow_pos_of_pos hρ_pos _) ρ
      (fun η i j k ↦ M.expChristoffel2 η k i j + (1 - ρ) * M.amariChentsov2 η k i j)
      (fun η hη i ↦ by
        have hstep : (∑ k : Fin n,
            (M.expChristoffel2 η k i k + (1 - ρ) * M.amariChentsov2 η k i k)) =
            -ρ * ∑ k : Fin n, M.amariChentsov2 η k i k := by
          have heq : ∀ k : Fin n,
              M.expChristoffel2 η k i k + (1 - ρ) * M.amariChentsov2 η k i k =
                -ρ * M.amariChentsov2 η k i k := fun k ↦ by
            have := hC_eq η hη i k k; linarith
          simp_rw [heq, ← Finset.mul_sum]
        rw [hstep, htr η hη i]; ring)

/-- **Structural properties of the Rényi priors** (Section 4.4 items 1–5):
1. At `\rho = 1/2`, all four Rényi covolumes coincide with `(1/2)^{n/2} \pi_{\mathrm{J}}`.
2. At `\rho = 1`, `{}^{(1^*)}\mathrm{cov}_e = 1` and
   `{}^{(1)}\mathrm{cov}_e = \det {}^{\mathrm{F}} g`.
3. Exponential–mixture duality: `{}^{(\rho^*)}\mathrm{cov}_e = {}^{(\rho)}\mathrm{cov}_m` and
   `{}^{(\rho)}\mathrm{cov}_e = {}^{(\rho^*)}\mathrm{cov}_m`.
4. Parameter correspondence `\rho(\alpha) = \frac{1 - \alpha}{2}`:
   `{}^{(\rho(\alpha))}\mathrm{cov}_e = ((1 - \alpha)/2)^{n/2} {}^{(\alpha)}\mathrm{cov}_e` and
   `{}^{(\rho(\alpha)^*)}\mathrm{cov}_e = ((1 - \alpha)/2)^{n/2}
   {}^{(\alpha^*)}\mathrm{cov}_e`. -/
theorem renyiCovolume_properties (ρ α : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    (renyiCovolumeExp M (1 / 2) θ = (1 / 2 : ℝ) ^ ((n : ℝ) / 2) * jeffreysPrior M θ ∧
      renyiDualCovolumeExp M (1 / 2) θ = (1 / 2 : ℝ) ^ ((n : ℝ) / 2) * jeffreysPrior M θ ∧
      renyiCovolumeMix M (1 / 2) θ = (1 / 2 : ℝ) ^ ((n : ℝ) / 2) * jeffreysPrior M θ ∧
      renyiDualCovolumeMix M (1 / 2) θ = (1 / 2 : ℝ) ^ ((n : ℝ) / 2) * jeffreysPrior M θ) ∧
    (renyiDualCovolumeExp M 1 θ = 1 ∧ renyiCovolumeExp M 1 θ = (M.fisherMatrix θ).det) ∧
    (renyiDualCovolumeExp M ρ θ = renyiCovolumeMix M ρ θ ∧
      renyiCovolumeExp M ρ θ = renyiDualCovolumeMix M ρ θ) ∧
    (renyiCovolumeExp M ((1 - α) / 2) θ =
        ((1 - α) / 2) ^ ((n : ℝ) / 2) * alphaCovolumeExp M α θ ∧
      renyiDualCovolumeExp M ((1 - α) / 2) θ =
        ((1 - α) / 2) ^ ((n : ℝ) / 2) * alphaDualCovolumeExp M α θ) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨rfl, rfl⟩, ⟨rfl, ?_⟩⟩
  · simp [renyiCovolumeExp, jeffreysPrior, riemannianCovolume, Real.sqrt_eq_rpow]
  · simp only [renyiDualCovolumeExp, jeffreysPrior, riemannianCovolume, Real.sqrt_eq_rpow]
    norm_num
  · simp only [renyiCovolumeMix, jeffreysPrior, riemannianCovolume, Real.sqrt_eq_rpow]
    norm_num
  · simp [renyiDualCovolumeMix, jeffreysPrior, riemannianCovolume, Real.sqrt_eq_rpow]
  · simp [renyiDualCovolumeExp]
  · simp [renyiCovolumeExp]
  · have h : 1 - (1 - α) / 2 = (1 + α) / 2 := by ring
    simp [renyiDualCovolumeExp, alphaDualCovolumeExp, h]

/-! ### Main Theorem: Coincidence of Rényi's Prior Family with Hartigan's Prior Family -/

/-- Logarithmic derivative of Hartigan's invariant prior family `\{\pi_{\alpha_H}\}`:
`({}^{\mathrm{F}} g^{-1})^{jk}(\theta) \, \mathbb{E}_\theta[\alpha_H \, \partial_i \log p_\theta \,
\partial_j \log p_\theta \, \partial_k \log p_\theta + \partial_i \partial_j \log p_\theta \,
\partial_k \log p_\theta]`. -/
@[expose] def hartiganPriorLogDeriv (α_H : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, (M.fisherMatrix θ)⁻¹ j k *
    M.expect θ (fun y ↦ α_H * M.score i θ y * M.score j θ y * M.score k θ y +
      M.logLikHess i j θ y * M.score k θ y)

/-- Predicate stating that a positive prior density `\pi : EuclideanSpace ℝ (Fin n) → ℝ`
belongs to Hartigan's `\alpha_H`-invariant prior family on `M.domain`:
`\partial_i \log \pi(\theta) = \text{hartiganPriorLogDeriv } M\,\alpha_H\,\theta\,i`. -/
@[expose] def IsHartiganPrior (α_H : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ θ ∈ M.domain, 0 < π θ) ∧
  (∀ θ ∈ M.domain, ∀ i : Fin n,
    coordPartial i (fun x ↦ Real.log (π x)) θ = hartiganPriorLogDeriv M α_H θ i)

/-- **Main Theorem: Rényi's prior family coincides identically with Hartigan's prior family
(`\alpha_H = \rho`) on arbitrary regular statistical models**:
for every regular statistical model `M`, every `\rho \in \mathbb{R}`, and every positive smooth
covolume `\mathrm{cov}`, `\mathrm{cov}` is parallel with respect to the Rényi
connection `{}^{(\rho)}\nabla` on `M.domain` if and only if `\mathrm{cov}` satisfies
Hartigan's defining prior PDE with `\alpha_H = \rho`. -/
theorem renyiParallelCovolume_iff_hartiganPrior (ρ : ℝ)
    (cov : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsParallelCovolume M.domain
        (fun θ i j k ↦ M.expChristoffel2 θ k i j + ρ * M.amariChentsov2 θ k i j) cov ↔
      IsHartiganPrior M ρ cov := by
  have htrace_eq : ∀ θ ∈ M.domain, ∀ i : Fin n,
      (∑ k : Fin n, (M.expChristoffel2 θ k i k + ρ * M.amariChentsov2 θ k i k)) =
        hartiganPriorLogDeriv M ρ θ i := by
    intro θ hθ i
    simp only [RegularStatisticalModel.expChristoffel2_apply,
      RegularStatisticalModel.amariChentsov2_apply, hartiganPriorLogDeriv,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, mul_comm ρ, mul_assoc, ← mul_add]
    congr 1
    rw [RegularStatisticalModel.expChristoffel1_apply, RegularStatisticalModel.amariChentsov1_apply,
      RegularStatisticalModel.expect_apply, RegularStatisticalModel.expect_apply,
      RegularStatisticalModel.expect_apply, ← integral_const_mul,
      ← integral_add (M.integrable_expChristoffel1 hθ i j k)
        ((M.integrable_amariChentsov1 hθ i j k).const_mul ρ)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  refine ⟨fun h ↦ ⟨h.1, fun θ hθ i ↦ (h.2 θ hθ i).trans (htrace_eq θ hθ i)⟩,
    fun h ↦ ⟨h.1, fun θ hθ i ↦ (h.2 θ hθ i).trans (htrace_eq θ hθ i).symm⟩⟩

end StatisticalPriors

/-! ### Non-Vacuity Witnesses and Compiling Counterexamples on `bernoulliModel 2` -/

section ModelWitnessesAndErrata

/-- **Intended-domain non-vacuity witness on `bernoulliModel 2`**:
on the 2-dimensional Bernoulli exponential family `bernoulliModel 2`, for every `\rho > 0` with
`\rho \notin \{-1, 1\}`, the Rényi connections satisfy `{}^{(\rho^*)}\nabla \neq
{}^{(-\rho)}\nabla`, the Rényi priors `{}^{(\rho)}\mathrm{cov}_e` and
`{}^{(\rho^*)}\mathrm{cov}_e` are parallel to `{}^{(\rho)}\nabla` and `{}^{(\rho^*)}\nabla`,
and `{}^{(\rho)}\mathrm{cov}_e` satisfies Hartigan's prior PDE with `\alpha_H = \rho`. -/
theorem bernoulli2_renyi_witness {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ1 : ρ ≠ 1) :
    openChristoffelConnection (bernoulliModel 2).domain
        (eguchiDualChristoffel2 (fun q ↦ renyiDivergence (bernoulliModel 2) ρ q.1 q.2)) ≠
      openChristoffelConnection (bernoulliModel 2).domain
        (eguchiPrimalChristoffel2 (fun q ↦ renyiDivergence (bernoulliModel 2) (-ρ) q.1 q.2)) ∧
    IsParallelCovolume (bernoulliModel 2).domain
        (fun θ i j k ↦ (bernoulliModel 2).expChristoffel2 θ k i j +
          ρ * (bernoulliModel 2).amariChentsov2 θ k i j)
        (renyiCovolumeExp (bernoulliModel 2) ρ) ∧
    IsHartiganPrior (bernoulliModel 2) ρ (renyiCovolumeExp (bernoulliModel 2) ρ) := by
  have hflat : IsExpFlatCoordinates (bernoulliModel 2) :=
    (bernoulliExpData 2).isExpFlatCoordinates
  have hpar := (isParallelCovolume_renyiExp (bernoulliModel 2) hflat hρ_pos).1
  refine ⟨?_, hpar, (renyiParallelCovolume_iff_hartiganPrior (bernoulliModel 2) ρ _).mp hpar⟩
  exact renyiDualConnection_ne_neg_param (bernoulliModel 2) hρ_pos.ne' hρ1 (by linarith)
    (bernoulliModel_hasLocalPowerDominant 2 ρ (1 - ρ))
    (bernoulliModel_hasLocalPowerDominant 2 (-ρ) (1 - (-ρ)))
    trivial bernoulli2_amariChentsov1_000_ne_zero

/-- **Intended-domain non-vacuity witness on `categoricalModel 2`**:
on the 2-dimensional categorical simplex mixture family `categoricalModel 2`, for every `\rho > 0`,
the Rényi priors `{}^{(\rho)}\mathrm{cov}_m` and `{}^{(\rho^*)}\mathrm{cov}_m` are parallel to
`{}^{(\rho)}\nabla` and `{}^{(\rho^*)}\nabla`, and `{}^{(\rho)}\mathrm{cov}_m` satisfies
Hartigan's prior PDE with `\alpha_H = \rho`. -/
theorem categorical2_renyi_witness {ρ : ℝ} (hρ_pos : 0 < ρ) :
    IsParallelCovolume (categoricalModel 2).domain
        (fun η i j k ↦ (categoricalModel 2).expChristoffel2 η k i j +
          ρ * (categoricalModel 2).amariChentsov2 η k i j)
        (renyiCovolumeMix (categoricalModel 2) ρ) ∧
    IsParallelCovolume (categoricalModel 2).domain
        (fun η i j k ↦ (categoricalModel 2).expChristoffel2 η k i j +
          (1 - ρ) * (categoricalModel 2).amariChentsov2 η k i j)
        (renyiDualCovolumeMix (categoricalModel 2) ρ) ∧
    IsHartiganPrior (categoricalModel 2) ρ (renyiCovolumeMix (categoricalModel 2) ρ) := by
  have hflat : IsMixFlatCoordinates (categoricalModel 2) :=
    (categoricalMixData 2).isMixFlatCoordinates
  have hpar := isParallelCovolume_renyiMix (categoricalModel 2) hflat hρ_pos
  exact ⟨hpar.1, hpar.2,
    (renyiParallelCovolume_iff_hartiganPrior (categoricalModel 2) ρ _).mp hpar.1⟩

/-- **Compiling Counterexample 1 (`renyi_volume_forms.tex`, Section 2.4 lines 641–645)**:
the text prints `\lim_{\alpha \to -1} {}^{(\alpha^*)}\nabla = {}^{\mathrm{KL}}\nabla` (with a
duplicated dual star), whereas on `bernoulliModel 2` at `\theta = (\log 2, 0)`,
`\lim_{\alpha \to -1} ({}^{(\alpha^*)}\Gamma)_{000}(\theta) = {}^{(e)}\Gamma_{000}(\theta) = 0
\neq -2/27 = {}^{(m)}\Gamma_{000}(\theta) = ({}^{\mathrm{KL}}\Gamma)_{000}(\theta)`. -/
theorem erratum1_amari_dual_limit_counterexample :
    let M := bernoulliModel 2
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 2, 0]
    Tendsto (fun α : ℝ ↦
        eguchiDualChristoffel1 (fun q ↦ amariDivergence M α q.1 q.2) θ 0 0 0)
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ)) (𝓝 (M.expChristoffel1 θ 0 0 0)) ∧
    M.expChristoffel1 θ 0 0 0 ≠
      eguchiPrimalChristoffel1 (fun q ↦ klDivergence M q.1 q.2) θ 0 0 0 := by
  intro M θ
  refine ⟨tendsto_amariDualChristoffel1_neg_one M
    (Eventually.of_forall fun α ↦
      bernoulliModel_hasLocalPowerDominant 2 ((1 - α) / 2) ((1 + α) / 2))
    trivial 0 0 0, ?_⟩
  rw [eguchiPrimalChristoffel1_klDivergence M trivial 0 0 0, M.mixChristoffel1_apply]
  intro h
  have hC : M.amariChentsov1 θ 0 0 0 = 0 := by linarith
  exact bernoulli2_amariChentsov1_000_ne_zero hC

/-- **Compiling Counterexample 2 (`renyi_volume_forms.tex`, Section 2.6 lines 756–760)**:
under the coordinate rescaling `\theta^{i'} = \sqrt{\rho}\,\theta^i`, the text prints
`\rho^{-3/2} {}^{(\rho)}\Gamma_{ijk} = \rho^{-1/2} {}^{(e)}\Gamma_{ijk} +
\frac{1-\rho}{\sqrt{\rho}} C_{ijk}`, which in fact equals `\rho^{-3/2} {}^{(\rho^*)}\Gamma_{ijk}`
and differs from `\rho^{-3/2} {}^{(\rho)}\Gamma_{ijk} = \rho^{-1/2} {}^{(e)}\Gamma_{ijk} +
\sqrt{\rho}\,C_{ijk}` on `bernoulliModel 2` at `\rho = 1/4`, `\theta = (\log 2, 0)`. -/
theorem erratum2_coord_rescaling_counterexample :
    let M := bernoulliModel 2
    let ρ : ℝ := 1 / 4
    let θ' : EuclideanSpace ℝ (Fin 2) := Real.sqrt ρ • WithLp.toLp 2 ![Real.log 2, 0]
    coordRescaleChristoffel1
        (eguchiPrimalChristoffel1 (fun q ↦ renyiDivergence M ρ q.1 q.2)) ρ θ' 0 0 0 ≠
      (1 / Real.sqrt ρ) * M.expChristoffel1 ((1 / Real.sqrt ρ) • θ') 0 0 0 +
        ((1 - ρ) / Real.sqrt ρ) * M.amariChentsov1 ((1 / Real.sqrt ρ) • θ') 0 0 0 := by
  intro M ρ θ'
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; norm_num
  have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
  have hθ_eq : (1 / Real.sqrt ρ) • θ' = WithLp.toLp 2 ![Real.log 2, 0] := by
    dsimp only [θ']
    rw [smul_smul, one_div_mul_cancel hsqrt_pos.ne', one_smul]
  rw [(coordRescale_renyi M hρ_pos (by dsimp only [ρ]; norm_num)
    (bernoulliModel_hasLocalPowerDominant 2 ρ (1 - ρ)) trivial 0 0 0).2, hθ_eq]
  intro h
  have hcoeff : (Real.sqrt ρ - (1 - ρ) / Real.sqrt ρ) *
      M.amariChentsov1 (WithLp.toLp 2 ![Real.log 2, 0]) 0 0 0 = 0 := by linarith
  have hne : Real.sqrt ρ - (1 - ρ) / Real.sqrt ρ ≠ 0 := by
    have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
    intro hz
    have h1 : Real.sqrt ρ * Real.sqrt ρ = 1 - ρ := by
      have := congrArg (fun x ↦ x * Real.sqrt ρ) hz
      simp only [sub_mul, div_mul_cancel₀ _ hsqrt_pos.ne', zero_mul] at this
      linarith
    have h2 : ρ = 1 - ρ := by nlinarith [hsq]
    dsimp only [ρ] at h2
    linarith
  have hC : M.amariChentsov1 (WithLp.toLp 2 ![Real.log 2, 0]) 0 0 0 = 0 :=
    (mul_eq_zero.mp hcoeff).resolve_left hne
  exact bernoulli2_amariChentsov1_000_ne_zero hC

/-- **Compiling Counterexample 3 (`renyi_volume_forms.tex`, Section 5 item 3 line 1080)**:
the conclusion item prints `\rho(\alpha) = (1 + \alpha)/2` instead of `\rho(\alpha) =
(1 - \alpha)/2` (derived in Eqs. (1030)–(1031)); at `\alpha = 1/2` on `bernoulliModel 2` at
`\theta = (\log 2, 0)` (where `\det {}^{\mathrm{F}} g(\theta) = 1/18 \neq 1`),
`((1 - \alpha)/2)^{-1} {}^{(\rho = (1-\alpha)/2)}\mathrm{cov}_e(\theta) =
{}^{(\alpha)}\mathrm{cov}_e(\theta)`, whereas `((1 + \alpha)/2)^{-1}
{}^{(\rho = (1+\alpha)/2)}\mathrm{cov}_e(\theta) \neq {}^{(\alpha)}\mathrm{cov}_e(\theta)`. -/
theorem erratum3_reparam_sign_counterexample :
    let M := bernoulliModel 2
    let α : ℝ := 1 / 2
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 2, 0]
    (M.fisherMatrix θ).det = 1 / 18 ∧
    ((1 / 4 : ℝ)⁻¹ * renyiCovolumeExp M ((1 - α) / 2) θ = alphaCovolumeExp M α θ) ∧
    ((3 / 4 : ℝ)⁻¹ * renyiCovolumeExp M ((1 + α) / 2) θ ≠ alphaCovolumeExp M α θ) := by
  intro M α θ
  have hdet : (M.fisherMatrix θ).det = 1 / 18 := by
    have hhess := (bernoulliExpData 2).fisherMatrix_eq_hessian_cumulant (θ := θ) trivial
    have hcum_deriv : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
        fderiv ℝ (bernoulliExpData 2).cumulant x (EuclideanSpace.single i 1) =
          Real.exp (x i) / (1 + Real.exp (x i)) := by
      intro i x
      have hterm : ∀ j : Fin 2, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
          Real.log (1 + Real.exp (z j)))
          ((Real.exp (x j) / (1 + Real.exp (x j))) •
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
        intro j
        let pj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
        have he : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + Real.exp (z j))
            (Real.exp (x j) • pj) x :=
          (pj.hasFDerivAt.exp).const_add (1 : ℝ)
        have hpos : (1 : ℝ) + Real.exp (x j) ≠ 0 := by positivity
        refine (he.log hpos).congr_fderiv ?_
        ext v
        change (1 + Real.exp (x j))⁻¹ • (Real.exp (x j) • v j) =
          (Real.exp (x j) / (1 + Real.exp (x j))) * v j
        simp only [smul_eq_mul]
        ring
      have hcum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
          ∑ j : Fin 2, Real.log (1 + Real.exp (z j)))
          (∑ j : Fin 2, (Real.exp (x j) / (1 + Real.exp (x j))) •
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
        HasFDerivAt.fun_sum fun j _ ↦ hterm j
      exact (DFunLike.congr_fun hcum.fderiv (EuclideanSpace.single i 1)).trans
        (by fin_cases i <;> simp [EuclideanSpace.proj])
    have h00 : M.fisherMatrix θ 0 0 = 2 / 9 := by
      change (bernoulliExpData 2).toRegularStatisticalModel.fisherMatrix θ 0 0 = 2 / 9
      rw [hhess]
      simp_rw [hcum_deriv 0]
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t))
          (Real.exp (θ 0) / (1 + Real.exp (θ 0)) ^ 2) (θ 0) := by
        have he := Real.hasDerivAt_exp (θ 0)
        convert he.div (he.const_add 1) (by positivity) using 1
        ring
      have hcomp := (hd.comp_hasFDerivAt θ
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).fderiv
      have hval := DFunLike.congr_fun hcomp (EuclideanSpace.single 0 1)
      have h0 : θ 0 = Real.log 2 := rfl
      refine hval.trans ?_
      simp only [smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
        PiLp.single_apply, ↓reduceIte, mul_one, h0, Real.exp_log two_pos]
      norm_num
    have h11 : M.fisherMatrix θ 1 1 = 1 / 4 := by
      change (bernoulliExpData 2).toRegularStatisticalModel.fisherMatrix θ 1 1 = 1 / 4
      rw [hhess]
      simp_rw [hcum_deriv 1]
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t))
          (Real.exp (θ 1) / (1 + Real.exp (θ 1)) ^ 2) (θ 1) := by
        have he := Real.hasDerivAt_exp (θ 1)
        convert he.div (he.const_add 1) (by positivity) using 1
        ring
      have hcomp := (hd.comp_hasFDerivAt θ
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).fderiv
      have hval := DFunLike.congr_fun hcomp (EuclideanSpace.single 1 1)
      have h1_eq : θ 1 = 0 := rfl
      refine hval.trans ?_
      simp only [smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
        PiLp.single_apply, ↓reduceIte, mul_one, h1_eq, Real.exp_zero]
      norm_num
    have h01 : M.fisherMatrix θ 0 1 = 0 := by
      change (bernoulliExpData 2).toRegularStatisticalModel.fisherMatrix θ 0 1 = 0
      rw [hhess]
      simp_rw [hcum_deriv 1]
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t))
          (Real.exp (θ 1) / (1 + Real.exp (θ 1)) ^ 2) (θ 1) := by
        have he := Real.hasDerivAt_exp (θ 1)
        convert he.div (he.const_add 1) (by positivity) using 1
        ring
      have hcomp := (hd.comp_hasFDerivAt θ
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).fderiv
      have hval := DFunLike.congr_fun hcomp (EuclideanSpace.single 0 1)
      refine hval.trans ?_
      simp [EuclideanSpace.proj]
    have h10 : M.fisherMatrix θ 1 0 = 0 := by
      have hsymm := congrFun (congrFun (M.fisherMatrix_posDef (θ := θ) trivial).isHermitian 1) 0
      exact hsymm.symm.trans h01
    rw [Matrix.det_fin_two, h00, h11, h01, h10]
    norm_num
  refine ⟨hdet, ?_, ?_⟩
  · have h1 : (1 - α) / 2 = 1 / 4 := by dsimp only [α]; norm_num
    simp only [renyiCovolumeExp, alphaCovolumeExp, h1]
    norm_num
    ring
  · have h1 : (1 + α) / 2 = 3 / 4 := by dsimp only [α]; norm_num
    have h2 : (1 - α) / 2 = 1 / 4 := by dsimp only [α]; norm_num
    simp only [renyiCovolumeExp, alphaCovolumeExp, h1, h2, hdet]
    norm_num
    intro heq
    have heq' : (1 / 18 : ℝ) ^ (3 / 4 : ℝ) = (1 / 18 : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hpow := congrArg (fun x : ℝ ↦ x ^ (4 : ℕ)) heq'
    rw [← Real.rpow_natCast ((1 / 18 : ℝ) ^ (3 / 4 : ℝ)) 4,
      ← Real.rpow_natCast ((1 / 18 : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow

end ModelWitnessesAndErrata

end VolumeFormsPriors

end Papers.arxiv_2506_12028
