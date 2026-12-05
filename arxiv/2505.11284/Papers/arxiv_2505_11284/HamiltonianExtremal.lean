module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Paddeu, Alessandro Socionovo,
   "Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain",
   arXiv:2505.11284v1, https://arxiv.org/abs/2505.11284v1, DOI: https://doi.org/10.1137/25m1793997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11284.MetricHamiltonian
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Opens
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# Cotangent Hamiltonians, Normal & Abnormal Extremal Curves, and Bracket Non-Degeneracy

Cotangent Hamiltonian mechanics on `T*M`, normal and unsquared support Hamiltonians, normal/abnormal
and strictly abnormal curves, and length-three Lie-bracket non-degeneracy for rank-`2` cylinder
sub-Riemannian structures `(M, 𝒟, g)`:

- `Papers.«arxiv-2505.11284».SolvesHamiltonEquationsOn`,
  `Papers.«arxiv-2505.11284».IsCotangentLiftOn`,
  `Papers.«arxiv-2505.11284».horizCovector`,
  `Papers.«arxiv-2505.11284».normalKineticHamiltonian`,
  `Papers.«arxiv-2505.11284».contMDiff_normalKineticHamiltonian`,
  `Papers.«arxiv-2505.11284».normalKineticHamiltonian_eq_half_sSup_sq`.
- `Papers.«arxiv-2505.11284».unsquaredNormalHamiltonian`,
  `Papers.«arxiv-2505.11284».unsquaredNormalHamiltonian_eq_sqrt`.
- `Papers.«arxiv-2505.11284».IsNormalCurveOn`,
  `Papers.«arxiv-2505.11284».IsAbnormalCurveOn`,
  `Papers.«arxiv-2505.11284».IsStrictlyAbnormalCurveOn`,
  `Papers.«arxiv-2505.11284».IsNonDegenerateAbnormalAt`,
  `Papers.«arxiv-2505.11284».IsNonDegenerateAbnormalLiftAt`.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{eq:non-degenerate-assumption}`, `main.tex:59–62`):
    `Papers.«arxiv-2505.11284».IsNonDegenerateAbnormalAt`,
    `Papers.«arxiv-2505.11284».IsNonDegenerateAbnormalLiftAt`.
  - Section 2 (`\label{eq:ham-equations}`, `\label{eq:ham-vec-field}`,
    `\label{eq:normal_Hamiltonian}`, `main.tex:248–295, 336`):
    `Papers.«arxiv-2505.11284».SolvesHamiltonEquationsOn`,
    `Papers.«arxiv-2505.11284».normalKineticHamiltonian`,
    `Papers.«arxiv-2505.11284».unsquaredNormalHamiltonian`,
    `Papers.«arxiv-2505.11284».IsNormalCurveOn`,
    `Papers.«arxiv-2505.11284».IsAbnormalCurveOn`,
    `Papers.«arxiv-2505.11284».IsStrictlyAbnormalCurveOn`.
-/

public section

noncomputable section

open Bundle Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2505_11284

section HamiltonianAndExtremals
/-- A curve `lam : ℝ → T*U` solves Hamilton's equations for `H : T*U → ℝ` on `I ⊆ ℝ` if `lam`
is an integral curve of `symplecticForm.hamiltonianVectorField H` on `I`. -/
def SolvesHamiltonEquationsOn (U : Opens (ℝ × ℝ × ℝ))
    (H : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ)
    (lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) (I : Set ℝ) : Prop :=
  IsMIntegralCurveOn lam
    ((TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, ℝ × ℝ × ℝ) U).hamiltonianVectorField H) I
theorem solvesHamiltonEquationsOn_def (U : Opens (ℝ × ℝ × ℝ))
    (H : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ)
    (lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) (I : Set ℝ) :
    SolvesHamiltonEquationsOn U H lam I = IsMIntegralCurveOn lam
      ((TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, ℝ × ℝ × ℝ) U).hamiltonianVectorField H) I :=
  by rfl
@[simp, grind =] theorem solvesHamiltonEquationsOn_iff {U : Opens (ℝ × ℝ × ℝ)}
    {H : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ}
    {lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U} {I : Set ℝ} :
    SolvesHamiltonEquationsOn U H lam I ↔ IsMIntegralCurveOn lam
      ((TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, ℝ × ℝ × ℝ) U).hamiltonianVectorField H) I :=
  by rfl

/-- `lam : ℝ → T*U` is a cotangent lift of `η : ℝ → ℝ³` on `I ⊆ ℝ` if `lam(t).proj = η(t)` in
`ℝ × ℝ × ℝ` for every `t ∈ I`. -/
def IsCotangentLiftOn (U : Opens (ℝ × ℝ × ℝ))
    (lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) (η : ℝ → ℝ × ℝ × ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ((lam t).proj : ℝ × ℝ × ℝ) = η t
theorem isCotangentLiftOn_def (U : Opens (ℝ × ℝ × ℝ))
    (lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) (η : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) :
    IsCotangentLiftOn U lam η I = ∀ t ∈ I, ((lam t).proj : ℝ × ℝ × ℝ) = η t := by rfl
@[simp, grind =] theorem isCotangentLiftOn_iff {U : Opens (ℝ × ℝ × ℝ)}
    {lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U} {η : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsCotangentLiftOn U lam η I ↔ ∀ t ∈ I, ((lam t).proj : ℝ × ℝ × ℝ) = η t := by rfl

variable (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
  (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)

omit g in
/-- Ambient horizontal covector `(ξ ∘ horizEmbedCLM ψ x) ∈ (ℝ × ℝ) →L[ℝ] ℝ` induced by
`ξ : T*(cylinderOpens Ω)` on the horizontal frame `(X₁, X₂)`. -/
def horizCovector (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    (ℝ × ℝ) →L[ℝ] ℝ :=
  (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2.comp
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ξ.proj.1).symm.toContinuousLinearMap.comp
      (horizEmbedCLM ψ ξ.proj.1))
omit g in
theorem horizCovector_def (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    horizCovector Ω ψ ξ = (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2.comp
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ξ.proj.1).symm.toContinuousLinearMap.comp
        (horizEmbedCLM ψ ξ.proj.1)) := by rfl
@[simp, grind =] theorem horizCovector_apply (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) (u : ℝ × ℝ) :
    horizCovector Ω ψ ξ u = (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ξ.proj.1).symm (horizEmbedCLM ψ ξ.proj.1 u)) := by rfl

/-- Smooth normal kinetic Hamiltonian `H(ξ) = (1 / 2) * p_H(g_x⁻¹ p_H)` on `T*(cylinderOpens Ω)`. -/
def normalKineticHamiltonian (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    ℝ :=
  (1 / 2 : ℝ) * horizCovector Ω ψ ξ ((g ξ.proj.1).inverse (horizCovector Ω ψ ξ))
theorem normalKineticHamiltonian_def
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    normalKineticHamiltonian Ω ψ g ξ =
      (1 / 2 : ℝ) * horizCovector Ω ψ ξ ((g ξ.proj.1).inverse (horizCovector Ω ψ ξ)) := by rfl
@[simp, grind =] theorem normalKineticHamiltonian_apply (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    normalKineticHamiltonian Ω ψ g ξ =
      (1 / 2 : ℝ) * horizCovector Ω ψ ξ ((g ξ.proj.1).inverse (horizCovector Ω ψ ξ)) := by rfl

omit Ω ψ g in
/-- Smoothness (`C^∞`) of `normalKineticHamiltonian Ω ψ g` on `T*(cylinderOpens Ω)` when `ψ` is
smooth on `cylinderOpens Ω` and `g` is a smooth horizontal metric on `Ω`. -/
theorem contMDiff_normalKineticHamiltonian {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (hg : IsSmoothHorizMetricOn Ω g) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (normalKineticHamiltonian Ω ψ g) := by
  intro ξ
  let U := cylinderOpens Ω
  let IM := 𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
  have hinc : ContMDiffAt IM IM ∞ (TauCeti.CotangentBundle.openInclusion U) ξ :=
    (TauCeti.CotangentBundle.contMDiff_openInclusion U) ξ
  have hprojU : ContMDiffAt IM 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun z : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U ↦ z.proj) ξ :=
    Bundle.contMDiffAt_proj (fun x : U ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x →L[ℝ] ℝ)
  have hproj_base : ContMDiffAt IM 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun z : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U ↦ (z.proj : ℝ × ℝ × ℝ)) ξ :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (U := U) ξ.proj).comp ξ hprojU
  have hψ_at : ContDiffAt ℝ ∞ ψ ξ.proj.1 :=
    (hψ ξ.proj.1 ξ.proj.2).contDiffAt (U.isOpen.mem_nhds ξ.proj.2)
  have hg_at : ContDiffAt ℝ ∞ g ξ.proj.1 :=
    (hg.contDiffOn ξ.proj.1 ξ.proj.2).contDiffAt (U.isOpen.mem_nhds ξ.proj.2)
  have hcov : ContMDiffAt IM 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ) ∞ (horizCovector Ω ψ) ξ := by
    have hsnd : ContMDiffAt IM 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ) ∞
        (fun z : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U ↦
          (TauCeti.CotangentBundle.openInclusion U z).2 ∘L
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj.1).symm.toContinuousLinearMap) ξ := by
      have hinc' : ContMDiffAt IM (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) ∞
          (TauCeti.CotangentBundle.openInclusion U) ξ := hinc
      rw [contMDiffAt_hom_bundle] at hinc'
      refine hinc'.2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
        ContinuousLinearMap.id_apply, TangentBundle.symmL_model_space]; rfl
    have hemb : ContMDiffAt IM 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) ∞
        (fun z : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U ↦ horizEmbedCLM ψ z.proj.1) ξ := by
      let L₀ : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := fun t ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (t • ContinuousLinearMap.snd ℝ ℝ ℝ))
      have hcd : ContDiff ℝ ∞ L₀ := by
        have hlin : L₀ = fun t ↦
            (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) +
            t • ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
              ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) := by
          funext t; refine ContinuousLinearMap.ext fun u ↦ ?_; simp [L₀]
        rw [hlin]
        exact contDiff_const.add (contDiff_id.smul contDiff_const)
      have hψ_cmd : ContMDiffAt IM 𝓘(ℝ) ∞
          (fun z : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U ↦ ψ z.proj.1) ξ :=
        hψ_at.contMDiffAt.comp ξ hproj_base
      have heq_emb :
          (fun z : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U ↦ horizEmbedCLM ψ z.proj.1) =
            L₀ ∘ fun z ↦ ψ z.proj.1 := funext fun z ↦ horizEmbedCLM_def ψ z.proj.1
      rw [heq_emb]
      exact hcd.contDiffAt.contMDiffAt.comp ξ hψ_cmd
    exact hsnd.clm_comp hemb
  have hginv : ContMDiffAt IM 𝓘(ℝ, ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ)) ∞
      (fun z : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U ↦ (g z.proj.1).inverse) ξ :=
    (hg_at.clm_inverse (hg.isInvertible ξ.proj.2)).contMDiffAt.comp ξ hproj_base
  exact (contMDiffAt_const (c := (1 / 2 : ℝ))).mul (hcov.clm_apply (hginv.clm_apply hcov))

omit Ω ψ g in
/-- Nonnegativity of `normalKineticHamiltonian Ω ψ g ξ` when `IsSmoothHorizMetricOn Ω g`. -/
theorem normalKineticHamiltonian_nonneg {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    0 ≤ normalKineticHamiltonian Ω ψ g ξ := by
  have hinv := hg.isInvertible ξ.proj.2
  set p := horizCovector Ω ψ ξ
  set u := (g ξ.proj.1).inverse p
  have hgu : g ξ.proj.1 u = p := hinv.self_apply_inverse p
  have hnonneg : 0 ≤ p u := by rw [← hgu]; exact hg.nonneg ξ.proj.2 u
  exact mul_nonneg (by norm_num) hnonneg

omit Ω ψ g in
private lemma horizCovector_sq_le {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) (u : ℝ × ℝ) :
    (horizCovector Ω ψ ξ u) ^ 2 ≤
      horizCovector Ω ψ ξ ((g ξ.proj.1).inverse (horizCovector Ω ψ ξ)) * g ξ.proj.1 u u := by
  have hinv := hg.isInvertible ξ.proj.2
  let x := ξ.proj.1
  let p := horizCovector Ω ψ ξ
  let u₀ := (g x).inverse p
  have hu₀ : g x u₀ = p := hinv.self_apply_inverse p
  have hpair : ∀ w : ℝ × ℝ, p w = g x u₀ w := fun w ↦ by rw [← hu₀]
  rcases (hg.nonneg ξ.proj.2 u).eq_or_lt with h0 | hpos
  · have hu0 : u = 0 := by by_contra hne; exact (hg.pos ξ.proj.2 hne).ne h0
    subst hu0; change p 0 ^ 2 ≤ p u₀ * g x 0 0; simp
  · have hquad : 0 ≤ g x (u₀ - (p u / g x u u) • u) (u₀ - (p u / g x u u) • u) :=
      hg.nonneg ξ.proj.2 _
    have hsymm_u : g x u u₀ = p u := by rw [hg.symm ξ.proj.2 u u₀, hpair u]
    have hexp : g x (u₀ - (p u / g x u u) • u) (u₀ - (p u / g x u u) • u) =
        p u₀ - (p u) ^ 2 / g x u u := by
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, ← hpair u₀, ← hpair u,
        hsymm_u]
      have hne : g x u u ≠ 0 := hpos.ne'
      field_simp [hne]; ring
    rw [hexp, sub_nonneg, div_le_iff₀ hpos] at hquad
    exact hquad

omit Ω ψ g in
private lemma exists_unit_horiz_witness {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    ∃ v : ℝ × ℝ × ℝ, v ∈ TauCeti.frameDistribution (horizFrame ψ) ξ.proj.1 ∧
      horizMetricEval g ξ.proj.1 v v = 1 ∧
      (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ξ.proj.1).symm v) =
        Real.sqrt (horizCovector Ω ψ ξ ((g ξ.proj.1).inverse (horizCovector Ω ψ ξ))) := by
  let x := ξ.proj.1
  let p := horizCovector Ω ψ ξ
  let u₀ := (g x).inverse p
  have hu₀ : g x u₀ = p := (hg.isInvertible ξ.proj.2).self_apply_inverse p
  have hpu_nonneg : 0 ≤ p u₀ := by
    have h0 : 0 ≤ g x u₀ u₀ := hg.nonneg ξ.proj.2 u₀
    rwa [hu₀] at h0
  rcases hpu_nonneg.eq_or_lt with h0 | hpos
  · let u₁ : ℝ × ℝ := (1 / Real.sqrt (g x (1, 0) (1, 0))) • (1, 0)
    have hg10 : 0 < g x (1, 0) (1, 0) := hg.pos ξ.proj.2 (by simp)
    have hgu₁ : g x u₁ u₁ = 1 := by
      simp only [u₁, map_smul, smul_apply, smul_eq_mul]
      have hsq : Real.sqrt (g x (1, 0) (1, 0)) ^ 2 = g x (1, 0) (1, 0) := Real.sq_sqrt hg10.le
      field_simp [Real.sqrt_ne_zero'.mpr hg10]; nlinarith [hsq]
    have hpu₁ : p u₁ = 0 := by
      have h1 := horizCovector_sq_le (ψ := ψ) hg ξ u₁
      change p u₁ ^ 2 ≤ p u₀ * g x u₁ u₁ at h1
      rw [← h0, zero_mul] at h1
      exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
    refine ⟨horizEmbedCLM ψ x u₁, horizEmbedCLM_mem_frameDistribution ψ x u₁,
      by simpa [horizMetricEval_apply] using hgu₁, ?_⟩
    rw [← h0, Real.sqrt_zero]; exact hpu₁
  · let c := Real.sqrt (p u₀)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
    let u₁ : ℝ × ℝ := c⁻¹ • u₀
    have hgu₁ : g x u₁ u₁ = 1 := by
      simp only [u₁, map_smul, smul_apply, smul_eq_mul]
      rw [hu₀]
      calc c⁻¹ * (c⁻¹ * p u₀) = (c * c)⁻¹ * p u₀ := by ring
        _ = (p u₀)⁻¹ * p u₀ := by rw [Real.mul_self_sqrt hpos.le]
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hpu₁ : p u₁ = c := by
      simp only [u₁, map_smul, smul_eq_mul]
      calc c⁻¹ * p u₀ = c⁻¹ * (c * c) := by rw [Real.mul_self_sqrt hpos.le]
        _ = c := by field_simp [hc_pos.ne']
    refine ⟨horizEmbedCLM ψ x u₁, horizEmbedCLM_mem_frameDistribution ψ x u₁,
      by simpa [horizMetricEval_apply] using hgu₁, hpu₁⟩

omit Ω ψ g in
/-- **Legendre–Fenchel / Cauchy–Schwarz unit-sphere duality** for `normalKineticHamiltonian`. -/
theorem normalKineticHamiltonian_eq_half_sSup_sq {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    (1 / 2 : ℝ) * sSup
      { r : ℝ | ∃ v : ℝ × ℝ × ℝ, v ∈ TauCeti.frameDistribution (horizFrame ψ) ξ.proj.1 ∧
        horizMetricEval g ξ.proj.1 v v = 1 ∧
        r = ((TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ξ.proj.1).symm v)) ^ 2 } =
      normalKineticHamiltonian Ω ψ g ξ := by
  let x := ξ.proj.1
  let p := horizCovector Ω ψ ξ
  let u₀ := (g x).inverse p
  have hbound : ∀ r ∈ { r : ℝ | ∃ v : ℝ × ℝ × ℝ,
      v ∈ TauCeti.frameDistribution (horizFrame ψ) x ∧ horizMetricEval g x v v = 1 ∧
      r = ((TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) ^ 2 }, r ≤ p u₀ := by
    rintro r ⟨v, hvD, hvg, rfl⟩
    have hv_emb : v = horizEmbedCLM ψ x (v.1, v.2.1) := by
      rw [horizEmbedCLM_eq_smul_horizFrame]; exact eq_smul_horizFrame_of_mem_frameDistribution hvD
    have hval : (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) = p (v.1, v.2.1) := by
      dsimp only [p, x]; rw [horizCovector_apply, ← hv_emb]
    rw [hval]
    have hg1 : g x (v.1, v.2.1) (v.1, v.2.1) = 1 := by simpa [horizMetricEval_apply] using hvg
    have hcs := horizCovector_sq_le (ψ := ψ) hg ξ (v.1, v.2.1)
    change p (v.1, v.2.1) ^ 2 ≤ p u₀ * g x (v.1, v.2.1) (v.1, v.2.1) at hcs
    rwa [hg1, mul_one] at hcs
  obtain ⟨v₁, hv₁D, hv₁g, hv₁p⟩ := exists_unit_horiz_witness (ψ := ψ) hg ξ
  have hhu : g x u₀ = p := (hg.isInvertible ξ.proj.2).self_apply_inverse p
  have hpu_nn : 0 ≤ p u₀ := by
    have h0 : 0 ≤ g x u₀ u₀ := hg.nonneg ξ.proj.2 u₀
    rwa [hhu] at h0
  have hmem : p u₀ ∈ { r : ℝ | ∃ v : ℝ × ℝ × ℝ,
      v ∈ TauCeti.frameDistribution (horizFrame ψ) x ∧ horizMetricEval g x v v = 1 ∧
      r = ((TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) ^ 2 } :=
    ⟨v₁, hv₁D, hv₁g, by rw [hv₁p, Real.sq_sqrt hpu_nn]⟩
  rw [le_antisymm (csSup_le ⟨_, hmem⟩ hbound) (le_csSup ⟨p u₀, hbound⟩ hmem),
    normalKineticHamiltonian_apply]

/-- Unsquared normal support Hamiltonian `H₀(ξ) = sSup { ⟨ξ, v⟩ | v ∈ 𝒟_x, g_x(v, v) = 1 }` on
`T*(cylinderOpens Ω)`. -/
def unsquaredNormalHamiltonian (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    ℝ :=
  sSup { r : ℝ | ∃ v : ℝ × ℝ × ℝ, v ∈ TauCeti.frameDistribution (horizFrame ψ) ξ.proj.1 ∧
    horizMetricEval g ξ.proj.1 v v = 1 ∧
    r = (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ξ.proj.1).symm v) }
theorem unsquaredNormalHamiltonian_def
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    unsquaredNormalHamiltonian Ω ψ g ξ =
      sSup { r : ℝ | ∃ v : ℝ × ℝ × ℝ, v ∈ TauCeti.frameDistribution (horizFrame ψ) ξ.proj.1 ∧
        horizMetricEval g ξ.proj.1 v v = 1 ∧
        r = (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ξ.proj.1).symm v) } := by rfl
@[simp, grind =] theorem unsquaredNormalHamiltonian_apply (Ω : Opens (ℝ × ℝ))
    (ψ : (ℝ × ℝ × ℝ) → ℝ) (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    unsquaredNormalHamiltonian Ω ψ g ξ =
      sSup { r : ℝ | ∃ v : ℝ × ℝ × ℝ, v ∈ TauCeti.frameDistribution (horizFrame ψ) ξ.proj.1 ∧
        horizMetricEval g ξ.proj.1 v v = 1 ∧
        r = (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ξ.proj.1).symm v) } := by rfl

omit Ω ψ g in
/-- Exact bridge between the unsquared support Hamiltonian and the smooth quadratic kinetic
Hamiltonian: `unsquaredNormalHamiltonian Ω ψ g ξ = √(2 * H(ξ))`. -/
theorem unsquaredNormalHamiltonian_eq_sqrt {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) :
    unsquaredNormalHamiltonian Ω ψ g ξ = Real.sqrt (2 * normalKineticHamiltonian Ω ψ g ξ) := by
  let x := ξ.proj.1
  let p := horizCovector Ω ψ ξ
  let u₀ := (g x).inverse p
  have hbound : ∀ r ∈ { r : ℝ | ∃ v : ℝ × ℝ × ℝ,
      v ∈ TauCeti.frameDistribution (horizFrame ψ) x ∧ horizMetricEval g x v v = 1 ∧
      r = (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) }, r ≤ Real.sqrt (p u₀) := by
    rintro r ⟨v, hvD, hvg, rfl⟩
    have hv_emb : v = horizEmbedCLM ψ x (v.1, v.2.1) := by
      rw [horizEmbedCLM_eq_smul_horizFrame]; exact eq_smul_horizFrame_of_mem_frameDistribution hvD
    have hval : (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) = p (v.1, v.2.1) := by
      dsimp only [p, x]; rw [horizCovector_apply, ← hv_emb]
    rw [hval]
    have hg1 : g x (v.1, v.2.1) (v.1, v.2.1) = 1 := by simpa [horizMetricEval_apply] using hvg
    have hcs := horizCovector_sq_le (ψ := ψ) hg ξ (v.1, v.2.1)
    change p (v.1, v.2.1) ^ 2 ≤ p u₀ * g x (v.1, v.2.1) (v.1, v.2.1) at hcs
    rw [hg1, mul_one] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  obtain ⟨v₁, hv₁D, hv₁g, hv₁p⟩ := exists_unit_horiz_witness (ψ := ψ) hg ξ
  have hmem : Real.sqrt (p u₀) ∈ { r : ℝ | ∃ v : ℝ × ℝ × ℝ,
      v ∈ TauCeti.frameDistribution (horizFrame ψ) x ∧ horizMetricEval g x v v = 1 ∧
      r = (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) ξ).2
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) } := ⟨v₁, hv₁D, hv₁g, hv₁p.symm⟩
  rw [unsquaredNormalHamiltonian_apply,
    show 2 * normalKineticHamiltonian Ω ψ g ξ = p u₀ by rw [normalKineticHamiltonian_apply]; ring]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbound) (le_csSup ⟨Real.sqrt (p u₀), hbound⟩ hmem)

/-- A curve `η : ℝ → ℝ³` is **normal** on `I ⊆ ℝ` for `(Ω, ψ, g)` if it is horizontal on `I` and
admits a cotangent lift `lam : ℝ → T*(cylinderOpens Ω)` solving Hamilton's equations for
`normalKineticHamiltonian Ω ψ g` on `I`. -/
def IsNormalCurveOn (η : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsHorizontalOnInterval Ω ψ η I ∧
    ∃ lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω),
      IsCotangentLiftOn (cylinderOpens Ω) lam η I ∧
      SolvesHamiltonEquationsOn (cylinderOpens Ω) (normalKineticHamiltonian Ω ψ g) lam I
theorem isNormalCurveOn_def (η : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) :
    IsNormalCurveOn Ω ψ g η I = (IsHorizontalOnInterval Ω ψ η I ∧
      ∃ lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω),
        IsCotangentLiftOn (cylinderOpens Ω) lam η I ∧
        SolvesHamiltonEquationsOn (cylinderOpens Ω) (normalKineticHamiltonian Ω ψ g) lam I) :=
  by rfl
@[simp, grind =] theorem isNormalCurveOn_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {η : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsNormalCurveOn Ω ψ g η I ↔ IsHorizontalOnInterval Ω ψ η I ∧
      ∃ lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω),
        IsCotangentLiftOn (cylinderOpens Ω) lam η I ∧
        SolvesHamiltonEquationsOn (cylinderOpens Ω) (normalKineticHamiltonian Ω ψ g) lam I := by rfl

omit Ω ψ g in
/-- A curve `η : ℝ → ℝ³` is **abnormal** on `I ⊆ ℝ` with respect to `(ψ, ζ)` if it is horizontal
on `I` and remains inside the Martinet surface `martinetSurface ζ` at every time `t ∈ I`. -/
def IsAbnormalCurveOn {Ω : Opens (ℝ × ℝ)} (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1)
    (η : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsHorizontalOnInterval Ω ψ η I ∧
    ∀ (t : ℝ) (_ : t ∈ I) (hx : η t ∈ cylinderOpens Ω), ⟨η t, hx⟩ ∈ martinetSurface ζ
omit Ω ψ g in theorem isAbnormalCurveOn_def {Ω : Opens (ℝ × ℝ)} (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1)
    (η : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) :
    IsAbnormalCurveOn ψ ζ η I = (IsHorizontalOnInterval Ω ψ η I ∧
      ∀ (t : ℝ) (_ : t ∈ I) (hx : η t ∈ cylinderOpens Ω), ⟨η t, hx⟩ ∈ martinetSurface ζ) := by rfl
@[simp, grind =] theorem isAbnormalCurveOn_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1}
    {η : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsAbnormalCurveOn ψ ζ η I ↔ IsHorizontalOnInterval Ω ψ η I ∧
      ∀ (t : ℝ) (_ : t ∈ I) (hx : η t ∈ cylinderOpens Ω), ⟨η t, hx⟩ ∈ martinetSurface ζ := by rfl

omit Ω ψ g in
/-- A curve `η : ℝ → ℝ³` is **strictly abnormal** on `I ⊆ ℝ` if it is abnormal and not normal on
`I`. -/
def IsStrictlyAbnormalCurveOn {Ω : Opens (ℝ × ℝ)} (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1)
    (η : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsAbnormalCurveOn ψ ζ η I ∧ ¬ IsNormalCurveOn Ω ψ g η I
omit Ω ψ g in theorem isStrictlyAbnormalCurveOn_def {Ω : Opens (ℝ × ℝ)} (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1)
    (η : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) :
    IsStrictlyAbnormalCurveOn ψ g ζ η I =
      (IsAbnormalCurveOn ψ ζ η I ∧ ¬ IsNormalCurveOn Ω ψ g η I) := by rfl
@[simp, grind =] theorem isStrictlyAbnormalCurveOn_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1}
    {η : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsStrictlyAbnormalCurveOn ψ g ζ η I ↔
      IsAbnormalCurveOn ψ ζ η I ∧ ¬ IsNormalCurveOn Ω ψ g η I := by rfl

omit Ω ψ g in
/-- Length-three Lie-bracket non-degeneracy condition at time `t`:
`max(|⟨λ(t), [X₁, [X₁, X₂]]⟩|, |⟨λ(t), [X₂, [X₁, X₂]]⟩|) ≠ 0`. -/
def IsNonDegenerateAbnormalAt (X₁ X₂ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ))
    (γ : ℝ → ℝ × ℝ × ℝ) (lam : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (t : ℝ) : Prop :=
  max |lam t (VectorField.lieBracket ℝ X₁ (VectorField.lieBracket ℝ X₁ X₂) (γ t))|
      |lam t (VectorField.lieBracket ℝ X₂ (VectorField.lieBracket ℝ X₁ X₂) (γ t))| ≠ 0
omit Ω ψ g in theorem isNonDegenerateAbnormalAt_def (X₁ X₂ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ))
    (γ : ℝ → ℝ × ℝ × ℝ) (lam : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (t : ℝ) :
    IsNonDegenerateAbnormalAt X₁ X₂ γ lam t =
      (max |lam t (VectorField.lieBracket ℝ X₁ (VectorField.lieBracket ℝ X₁ X₂) (γ t))|
           |lam t (VectorField.lieBracket ℝ X₂ (VectorField.lieBracket ℝ X₁ X₂) (γ t))| ≠ 0) :=
  by rfl
@[simp, grind =] theorem isNonDegenerateAbnormalAt_iff {X₁ X₂ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)}
    {γ : ℝ → ℝ × ℝ × ℝ} {lam : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {t : ℝ} :
    IsNonDegenerateAbnormalAt X₁ X₂ γ lam t ↔
      max |lam t (VectorField.lieBracket ℝ X₁ (VectorField.lieBracket ℝ X₁ X₂) (γ t))|
          |lam t (VectorField.lieBracket ℝ X₂ (VectorField.lieBracket ℝ X₁ X₂) (γ t))| ≠ 0 := by rfl

omit Ω ψ g in
/-- Cotangent-bundle version of `IsNonDegenerateAbnormalAt` for a lift
`lam : ℝ → T*(cylinderOpens Ω)` transported via `TauCeti.CotangentBundle.openInclusion`. -/
def IsNonDegenerateAbnormalLiftAt {Ω : Opens (ℝ × ℝ)} (X₁ X₂ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ))
    (γ : ℝ → ℝ × ℝ × ℝ) (lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω))
    (t : ℝ) : Prop :=
  IsNonDegenerateAbnormalAt X₁ X₂ γ
    (fun s ↦ (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) (lam s)).2.comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (lam s).proj.1).symm.toContinuousLinearMap) t
omit Ω ψ g in theorem isNonDegenerateAbnormalLiftAt_def {Ω : Opens (ℝ × ℝ)}
    (X₁ X₂ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) (γ : ℝ → ℝ × ℝ × ℝ)
    (lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)) (t : ℝ) :
    IsNonDegenerateAbnormalLiftAt X₁ X₂ γ lam t =
      IsNonDegenerateAbnormalAt X₁ X₂ γ
        (fun s ↦ (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) (lam s)).2.comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ)
            (lam s).proj.1).symm.toContinuousLinearMap) t := by rfl
@[simp, grind =] theorem isNonDegenerateAbnormalLiftAt_iff {Ω : Opens (ℝ × ℝ)}
    {X₁ X₂ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)} {γ : ℝ → ℝ × ℝ × ℝ}
    {lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)} {t : ℝ} :
    IsNonDegenerateAbnormalLiftAt X₁ X₂ γ lam t ↔
      IsNonDegenerateAbnormalAt X₁ X₂ γ
        (fun s ↦ (TauCeti.CotangentBundle.openInclusion (cylinderOpens Ω) (lam s)).2.comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ)
            (lam s).proj.1).symm.toContinuousLinearMap) t := by rfl

end HamiltonianAndExtremals

end Papers.arxiv_2505_11284
