module
/- Source paper attribution (adapted work):
   Title: Observability on the classes of non-nilpotent solvable three-dimensional Lie groups
   Creators: Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   Source: arXiv:2503.19899v1 (2025-03-25), https://arxiv.org/abs/2503.19899
   Copyright: Copyright © 2025 Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2503_19899.LieObservability
public import Papers.arxiv_2503_19899.SemidirectGroups

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Observability and Fiber Conjugation for Semidirect Drift Flows

This module formalizes the general observability definitions, fiber reduction criteria, and
$\mathrm{GL}_2(\mathbb{R})$-conjugation invariance (Eq. (8), line 447) for drift
vector fields $\mathcal{X}(t, v) = (\mathcal{D}^* v + \Lambda_t \xi)$ on the simply connected
three-dimensional semidirect Lie groups $\mathbb{R} \ltimes_\rho \mathbb{R}^2$ in Section 3
(lines 390–475) of Victor Ayala, Thiago Matheus Cavalheiro, and Alexandre José Santana,
*"Observability on the classes of non-nilpotent solvable three-dimensional Lie groups"*
(`arXiv:2503.19899v1`).

## Main declarations

* `semidirectLinearFlow`: packages `semidirectFlowMap θ Dstar ξ` as a `LinearFlow` whenever
  `Commute Dstar θ`.
* `semidirectIndistinguishableSet`, `semidirectIsLocallyObservable`, `semidirectIsObservable`:
  two-sided indistinguishability set $I$, local observability, and global observability modulo
  a subgroup $K \le \mathbb{R} \ltimes_\rho \mathbb{R}^2$.
* `semidirectIsLocallyObservable_iff_linearFlow`, `semidirectIsObservable_iff_linearFlow`:
  equivalence with `LinearFlow.IsLocallyObservable` and `LinearFlow.IsObservable` when
  `[D^*, θ] = 0`.
* `semidirectIsObservable_iff_of_subset_t_eq_zero`: reduces both local and global observability
  for any subgroup $K \le \{t = 0\}$ closed under fiber scaling to triviality of the
  $e^{s\mathcal{D}^*}$-invariant subspace inside $K$.
* `exp_smul_conj_mulVec`: fiber $\mathrm{GL}_2(\mathbb{R})$-conjugation identity
  $e^{s(P\mathcal{D}^*P^{-1})}(Pv) = P(e^{s\mathcal{D}^*}v)$ (Eq. (8), line 447).
* `not_semidirectIsLocallyObservable_of_invariant_line`: failure of local observability whenever
  $K$ contains a nontrivial $e^{s\mathcal{D}^*}$-invariant line $\{0\} \times \mathbb{R}v$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2503.19899v1`), Section 3
(lines 390–475), including Eq. (8) (line 447).
-/

public section

namespace Papers.arxiv_2503_19899

open Filter Function LieGroup Manifold Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

noncomputable section

section SemidirectFlowObservability

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Package `semidirectFlowMap θ Dstar ξ` as a `LinearFlow` on `SemidirectLieGroup3D θ` whenever
`Dstar` commutes with `θ`. -/
def semidirectLinearFlow (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (hcomm : Commute Dstar θ) :
    LinearFlow 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (SemidirectLieGroup3D θ) where
  hom s :=
    { toFun := semidirectFlowMap θ Dstar ξ s
      map_one' := by ext <;> simp [t_semidirectFlowMap, v_semidirectFlowMap]
      map_mul' := fun p q ↦ (semidirectFlowMap_mul_iff_commute θ Dstar ξ).mpr hcomm s p q }
  hom_zero := MonoidHom.ext fun p ↦ semidirectFlowMap_zero θ Dstar ξ p
  hom_add s r := MonoidHom.ext fun p ↦ semidirectFlowMap_add θ Dstar ξ s r p
  contMDiff_eval := contMDiff_semidirectFlowMap θ Dstar ξ

@[simp]
theorem semidirectLinearFlow_apply (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (hcomm : Commute Dstar θ) (s : ℝ) (p : SemidirectLieGroup3D θ) :
    semidirectLinearFlow θ Dstar ξ hcomm s p = semidirectFlowMap θ Dstar ξ s p := by
  rw [LinearFlow.apply_def]; rfl

/-- Two-sided indistinguishability set
`I = {p ∈ G : φ_s(p) ∈ K ∀ s ∈ ℝ}` for the drift flow `semidirectFlowMap θ Dstar ξ`. -/
def semidirectIndistinguishableSet (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (K : Subgroup (SemidirectLieGroup3D θ)) : Set (SemidirectLieGroup3D θ) :=
  {p | ∀ s : ℝ, semidirectFlowMap θ Dstar ξ s p ∈ K}

theorem mem_semidirectIndistinguishableSet_iff (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (K : Subgroup (SemidirectLieGroup3D θ)) (p : SemidirectLieGroup3D θ) :
    p ∈ semidirectIndistinguishableSet θ Dstar ξ K ↔
      ∀ s : ℝ, semidirectFlowMap θ Dstar ξ s p ∈ K := Iff.rfl

/-- Local observability of the drift flow `semidirectFlowMap θ Dstar ξ` modulo a subgroup
`K ≤ SemidirectLieGroup3D θ`. -/
def semidirectIsLocallyObservable (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (K : Subgroup (SemidirectLieGroup3D θ)) : Prop :=
  ∀ x₁ : SemidirectLieGroup3D θ, ∀ᶠ x₂ in 𝓝 x₁,
    x₂ ≠ x₁ → ∃ s : ℝ, 0 ≤ s ∧
      cosetProj K (semidirectFlowMap θ Dstar ξ s x₁) ≠
        cosetProj K (semidirectFlowMap θ Dstar ξ s x₂)

theorem semidirectIsLocallyObservable_def (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (K : Subgroup (SemidirectLieGroup3D θ)) :
    semidirectIsLocallyObservable θ Dstar ξ K ↔
      ∀ x₁ : SemidirectLieGroup3D θ, ∀ᶠ x₂ in 𝓝 x₁,
        x₂ ≠ x₁ → ∃ s : ℝ, 0 ≤ s ∧
          cosetProj K (semidirectFlowMap θ Dstar ξ s x₁) ≠
            cosetProj K (semidirectFlowMap θ Dstar ξ s x₂) := Iff.rfl

/-- Global observability of the drift flow `semidirectFlowMap θ Dstar ξ` modulo a subgroup
`K ≤ SemidirectLieGroup3D θ`. -/
def semidirectIsObservable (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (K : Subgroup (SemidirectLieGroup3D θ)) : Prop :=
  ∀ x₁ x₂ : SemidirectLieGroup3D θ, x₂ ≠ x₁ →
    ∃ s : ℝ, 0 ≤ s ∧
      cosetProj K (semidirectFlowMap θ Dstar ξ s x₁) ≠
        cosetProj K (semidirectFlowMap θ Dstar ξ s x₂)

theorem semidirectIsObservable_def (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (K : Subgroup (SemidirectLieGroup3D θ)) :
    semidirectIsObservable θ Dstar ξ K ↔
      ∀ x₁ x₂ : SemidirectLieGroup3D θ, x₂ ≠ x₁ →
        ∃ s : ℝ, 0 ≤ s ∧
          cosetProj K (semidirectFlowMap θ Dstar ξ s x₁) ≠
            cosetProj K (semidirectFlowMap θ Dstar ξ s x₂) := Iff.rfl

theorem semidirectIsObservable.isLocallyObservable
    {θ Dstar : Matrix (Fin 2) (Fin 2) ℝ} {ξ : Fin 2 → ℝ}
    {K : Subgroup (SemidirectLieGroup3D θ)}
    (hobs : semidirectIsObservable θ Dstar ξ K) :
    semidirectIsLocallyObservable θ Dstar ξ K :=
  fun x₁ ↦ Filter.Eventually.of_forall fun x₂ hx ↦ hobs x₁ x₂ hx

/-- When `[D^*, θ] = 0`, `semidirectIsLocallyObservable` coincides with
`(semidirectLinearFlow ...).IsLocallyObservable`. -/
theorem semidirectIsLocallyObservable_iff_linearFlow (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin 2 → ℝ) (hcomm : Commute Dstar θ) (K : Subgroup (SemidirectLieGroup3D θ)) :
    semidirectIsLocallyObservable θ Dstar ξ K ↔
      (semidirectLinearFlow θ Dstar ξ hcomm).IsLocallyObservable K := by
  rw [LinearFlow.isLocallyObservable_def]
  simp_rw [LinearFlow.isLocallyObservableAt_def, semidirectLinearFlow_apply]
  exact forall_congr' fun _ ↦ Filter.eventually_iff_exists_mem

/-- When `[D^*, θ] = 0`, `semidirectIsObservable` coincides with
`(semidirectLinearFlow ...).IsObservable`. -/
theorem semidirectIsObservable_iff_linearFlow (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin 2 → ℝ) (hcomm : Commute Dstar θ) (K : Subgroup (SemidirectLieGroup3D θ)) :
    semidirectIsObservable θ Dstar ξ K ↔
      (semidirectLinearFlow θ Dstar ξ hcomm).IsObservable K := by
  rw [LinearFlow.isObservable_def]
  simp_rw [LinearFlow.isObservableAt_def, semidirectLinearFlow_apply]
  rfl

/-- Along any fixed height `t`, `φ_s(t, v₁) * φ_s(t, v₂)⁻¹ = (0, exp(s • Dstar) *ᵥ (v₁ - v₂))`
identically, independent of whether `Dstar` commutes with `θ`. -/
theorem semidirectFlowMap_mul_inv_same_t (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (s t : ℝ) (v₁ v₂ : Fin 2 → ℝ) :
    semidirectFlowMap θ Dstar ξ s (SemidirectLieGroup3D.mk t v₁) *
      (semidirectFlowMap θ Dstar ξ s (SemidirectLieGroup3D.mk t v₂))⁻¹ =
      SemidirectLieGroup3D.mk 0 (NormedSpace.exp (s • Dstar) *ᵥ (v₁ - v₂)) := by
  have hexp_cancel : NormedSpace.exp (t • θ) * NormedSpace.exp (-t • θ) = 1 := by
    rw [← exp_add_smul_matrix, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  refine SemidirectLieGroup3D.ext ?_ (funext fun i ↦ ?_)
  · simp [t_semidirectFlowMap]
  · simp only [t_semidirectFlowMap, v_semidirectFlowMap, SemidirectLieGroup3D.v_mul,
      SemidirectLieGroup3D.t_mk, SemidirectLieGroup3D.v_mk, SemidirectLieGroup3D.v_inv,
      Pi.add_apply, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      hexp_cancel, Matrix.one_mul, Pi.neg_apply, Matrix.mulVec_sub, Pi.sub_apply]
    ring

/-- Real-analytic identity principle on `Fin 2 → ℝ`: if `ψ (exp(s • Dstar) *ᵥ v) = 0` for all
`s ≥ 0` and a linear functional `ψ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ`, then it vanishes for all `s : ℝ`. -/
theorem exp_smul_linear_eq_zero_all {Dstar : Matrix (Fin 2) (Fin 2) ℝ}
    {v : Fin 2 → ℝ} (ψ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
    (hnonneg : ∀ s : ℝ, 0 ≤ s → ψ (NormedSpace.exp (s • Dstar) *ᵥ v) = 0) (s : ℝ) :
    ψ (NormedSpace.exp (s • Dstar) *ᵥ v) = 0 := by
  have hana : AnalyticOnNhd ℝ (fun r : ℝ ↦ ψ (NormedSpace.exp (r • Dstar) *ᵥ v)) Set.univ := by
    intro r _
    have hsmul : AnalyticAt ℝ (fun t : ℝ ↦ t • Dstar) r :=
      (analyticAt_id (𝕜 := ℝ)).smul analyticAt_const
    have hexp : AnalyticAt ℝ (fun t : ℝ ↦ NormedSpace.exp (t • Dstar)) r :=
      AnalyticAt.comp (g := NormedSpace.exp) (f := fun t : ℝ ↦ t • Dstar)
        (NormedSpace.exp_analytic (𝕂 := ℝ) (r • Dstar)) hsmul
    let L : (Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ ψ (M *ᵥ v)
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec]
        map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec] }
    let hlin : (Matrix (Fin 2) (Fin 2) ℝ) →L[ℝ] ℝ :=
      { L with cont := L.continuous_of_finiteDimensional }
    exact AnalyticAt.comp (g := hlin) (f := fun t : ℝ ↦ NormedSpace.exp (t • Dstar))
      (hlin.analyticAt (NormedSpace.exp (r • Dstar))) hexp
  have hev : (fun r : ℝ ↦ ψ (NormedSpace.exp (r • Dstar) *ᵥ v)) =ᶠ[𝓝 (1 : ℝ)] 0 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with r hr
    exact hnonneg r (le_of_lt hr)
  exact hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ (1 : ℝ)) hev (Set.mem_univ s)

/-- Fiber observability criterion for any subgroup `K ≤ {p | p.t = 0}` defined by linear
equations in `(x, y)` (i.e. closed under scalar multiplication on `{0} × ℝ²`): both local and
global observability hold if and only if no nonzero fiber vector remains in `K` under
`s ↦ (0, exp(s • Dstar) *ᵥ v)`. -/
theorem semidirectIsObservable_iff_of_subset_t_eq_zero
    {θ Dstar : Matrix (Fin 2) (Fin 2) ℝ} {ξ : Fin 2 → ℝ}
    {K : Subgroup (SemidirectLieGroup3D θ)}
    (ht0 : ∀ p ∈ K, p.t = 0)
    (hscale : ∀ (c : ℝ) (v : Fin 2 → ℝ),
      SemidirectLieGroup3D.mk 0 v ∈ K → SemidirectLieGroup3D.mk 0 (c • v) ∈ K) :
    (semidirectIsObservable θ Dstar ξ K ↔
      ∀ v : Fin 2 → ℝ,
        (∀ s : ℝ, SemidirectLieGroup3D.mk 0 (NormedSpace.exp (s • Dstar) *ᵥ v) ∈ K) →
          v = 0) ∧
    (semidirectIsLocallyObservable θ Dstar ξ K ↔
      ∀ v : Fin 2 → ℝ,
        (∀ s : ℝ, SemidirectLieGroup3D.mk 0 (NormedSpace.exp (s • Dstar) *ᵥ v) ∈ K) →
          v = 0) := by
  have hobs_iff : semidirectIsObservable θ Dstar ξ K ↔
      ∀ v : Fin 2 → ℝ,
        (∀ s : ℝ, SemidirectLieGroup3D.mk 0 (NormedSpace.exp (s • Dstar) *ᵥ v) ∈ K) →
          v = 0 := by
    constructor
    · intro hobs v hv
      by_contra hv0
      have hpne : SemidirectLieGroup3D.mk (θ := θ) 0 v ≠ 1 := fun h1 ↦
        hv0 (congrArg SemidirectLieGroup3D.v h1)
      obtain ⟨s, _, hne⟩ := hobs 1 (SemidirectLieGroup3D.mk 0 v) hpne
      apply hne
      rw [cosetProj_eq_iff]
      have h1eq : (1 : SemidirectLieGroup3D θ) = SemidirectLieGroup3D.mk 0 0 := rfl
      rw [h1eq, semidirectFlowMap_mul_inv_same_t, zero_sub, Matrix.mulVec_neg, ← neg_one_smul ℝ]
      exact hscale (-1) _ (hv s)
    · intro htriv x₁ x₂ hxne
      by_cases ht : x₁.t = x₂.t
      · have hvne : x₁.v - x₂.v ≠ 0 :=
          fun h0 ↦ hxne (SemidirectLieGroup3D.ext ht.symm (sub_eq_zero.mp h0).symm)
        have hnotall : ¬ ∀ s : ℝ,
            SemidirectLieGroup3D.mk (θ := θ) 0 (NormedSpace.exp (s • Dstar) *ᵥ (x₁.v - x₂.v)) ∈ K :=
          fun hall ↦ hvne (htriv _ hall)
        push Not at hnotall
        obtain ⟨s₀, hs₀⟩ := hnotall
        by_contra hnone
        push Not at hnone
        apply hs₀
        let W : Submodule ℝ (Fin 2 → ℝ) :=
          { carrier := {v | SemidirectLieGroup3D.mk (θ := θ) 0 v ∈ K}
            add_mem' := fun {u w} hu hw ↦ by
              have hmul : SemidirectLieGroup3D.mk (θ := θ) 0 u *
                  SemidirectLieGroup3D.mk (θ := θ) 0 w ∈ K := K.mul_mem hu hw
              have heq : SemidirectLieGroup3D.mk (θ := θ) 0 u *
                  SemidirectLieGroup3D.mk (θ := θ) 0 w =
                  SemidirectLieGroup3D.mk (θ := θ) 0 (u + w) := by
                ext <;> simp [SemidirectLieGroup3D.v_mul]
              rwa [heq] at hmul
            zero_mem' := K.one_mem
            smul_mem' := fun c {u} hu ↦ hscale c u hu }
        have hnonneg : ∀ s : ℝ, 0 ≤ s → NormedSpace.exp (s • Dstar) *ᵥ (x₁.v - x₂.v) ∈ W := by
          intro s hs
          have hcos := hnone s hs
          rw [cosetProj_eq_iff] at hcos
          have hx1 : x₁ = SemidirectLieGroup3D.mk x₁.t x₁.v := rfl
          have hx2 : x₂ = SemidirectLieGroup3D.mk x₁.t x₂.v :=
            SemidirectLieGroup3D.ext ht.symm rfl
          rw [hx1, hx2, semidirectFlowMap_mul_inv_same_t] at hcos
          exact hcos
        have hker : ∀ s : ℝ, W.mkQ (NormedSpace.exp (s • Dstar) *ᵥ (x₁.v - x₂.v)) = 0 := by
          intro s
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
          by_contra hnotW
          obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_notMem hnotW
          exact hφ_ne (exp_smul_linear_eq_zero_all φ (fun r hr ↦ hφ_le (hnonneg r hr)) s)
        have hmem : NormedSpace.exp (s₀ • Dstar) *ᵥ (x₁.v - x₂.v) ∈ LinearMap.ker W.mkQ :=
          LinearMap.mem_ker.mpr (hker s₀)
        rwa [Submodule.ker_mkQ] at hmem
      · refine ⟨0, le_rfl, ?_⟩
        rw [cosetProj_ne_iff]
        intro hmem
        have ht0' := ht0 _ hmem
        simp only [semidirectFlowMap_zero, SemidirectLieGroup3D.t_mul,
          SemidirectLieGroup3D.t_inv] at ht0'
        exact ht (sub_eq_zero.mp ht0')
  refine ⟨hobs_iff, ⟨fun hloc v hv ↦ ?_, fun htriv ↦ (hobs_iff.mpr htriv).isLocallyObservable⟩⟩
  by_contra hv0
  have hcont : Continuous (fun c : ℝ ↦ SemidirectLieGroup3D.mk (θ := θ) 0 (c • v)) :=
    continuous_const.prodMk (continuous_id.smul continuous_const)
  have h0 : SemidirectLieGroup3D.mk (θ := θ) 0 ((0 : ℝ) • v) = 1 := by
    rw [zero_smul]
    rfl
  have hnhds : ∀ᶠ c in 𝓝 (0 : ℝ),
      SemidirectLieGroup3D.mk (θ := θ) 0 (c • v) ≠ 1 →
        ∃ s : ℝ, 0 ≤ s ∧
          cosetProj K (semidirectFlowMap θ Dstar ξ s 1) ≠
            cosetProj K (semidirectFlowMap θ Dstar ξ s
              (SemidirectLieGroup3D.mk (θ := θ) 0 (c • v))) := by
    have hcontAt : ContinuousAt (fun c : ℝ ↦ SemidirectLieGroup3D.mk (θ := θ) 0 (c • v)) 0 :=
      hcont.continuousAt
    rw [ContinuousAt, h0] at hcontAt
    exact hcontAt.eventually (hloc 1)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδpos, hball⟩ := hnhds
  have hc_ne : SemidirectLieGroup3D.mk (θ := θ) 0 ((δ / 2) • v) ≠ 1 := by
    intro h1
    have hvec := congrArg SemidirectLieGroup3D.v h1
    simp [(half_pos hδpos).ne', hv0] at hvec
  have hc_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]
    linarith
  obtain ⟨s, _, hne⟩ := hball hc_dist hc_ne
  apply hne
  rw [cosetProj_eq_iff]
  have h1eq : (1 : SemidirectLieGroup3D θ) = SemidirectLieGroup3D.mk 0 0 := rfl
  rw [h1eq, semidirectFlowMap_mul_inv_same_t, zero_sub, Matrix.mulVec_neg, ← neg_one_smul ℝ,
    Matrix.mulVec_smul]
  exact hscale (-1) _ (hscale (δ / 2) _ (hv s))

/-- Fiber $\mathrm{GL}_2(\mathbb{R})$-conjugation identity (Eq. (8), line 447):
for $P \in \mathrm{GL}_2(\mathbb{R})$,
$e^{s(P \mathcal{D}^* P^{-1})}(P v) = P (e^{s\mathcal{D}^*} v)$. -/
theorem exp_smul_conj_mulVec (P : Matrix.GeneralLinearGroup (Fin 2) ℝ)
    (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (v : Fin 2 → ℝ) :
    NormedSpace.exp (s • ((P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar *
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
      (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v) := by
  let Pu : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    { val := (P : Matrix (Fin 2) (Fin 2) ℝ)
      inv := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)
      val_inv := by simp
      inv_val := by simp }
  change NormedSpace.exp (s • (Pu.val * Dstar * Pu.inv)) *ᵥ (Pu.val *ᵥ v) =
    Pu.val *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v)
  have hconj : s • (Pu.val * Dstar * Pu.inv) = Pu.val * (s • Dstar) * Pu.inv := by
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  have hunit : NormedSpace.exp (Pu.val * (s • Dstar) * Pu.inv) =
      Pu.val * NormedSpace.exp (s • Dstar) * Pu.inv :=
    NormedSpace.exp_units_conj Pu (s • Dstar)
  rw [hconj, hunit, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [Pu.inv_val, Matrix.mul_one, Matrix.mulVec_mulVec]

/-- When a subgroup `K ≤ SemidirectLieGroup3D θ` contains a nontrivial line `{0} × ℝ v` invariant
under `s ↦ exp(s • Dstar)`, the pair is not locally observable. -/
theorem not_semidirectIsLocallyObservable_of_invariant_line
    {θ Dstar : Matrix (Fin 2) (Fin 2) ℝ} {ξ : Fin 2 → ℝ}
    {K : Subgroup (SemidirectLieGroup3D θ)} {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hinv : ∀ (c s : ℝ), SemidirectLieGroup3D.mk 0 (NormedSpace.exp (s • Dstar) *ᵥ (c • v)) ∈ K) :
    ¬ semidirectIsLocallyObservable θ Dstar ξ K := by
  intro hloc
  have hcont : Continuous (fun c : ℝ ↦ SemidirectLieGroup3D.mk (θ := θ) 0 (c • v)) :=
    continuous_const.prodMk (continuous_id.smul continuous_const)
  have h0 : SemidirectLieGroup3D.mk (θ := θ) 0 ((0 : ℝ) • v) = 1 := by
    rw [zero_smul]
    rfl
  have hnhds : ∀ᶠ c in 𝓝 (0 : ℝ),
      SemidirectLieGroup3D.mk (θ := θ) 0 (c • v) ≠ 1 →
        ∃ s : ℝ, 0 ≤ s ∧
          cosetProj K (semidirectFlowMap θ Dstar ξ s 1) ≠
            cosetProj K (semidirectFlowMap θ Dstar ξ s
              (SemidirectLieGroup3D.mk (θ := θ) 0 (c • v))) := by
    have hcontAt : ContinuousAt (fun c : ℝ ↦ SemidirectLieGroup3D.mk (θ := θ) 0 (c • v)) 0 :=
      hcont.continuousAt
    rw [ContinuousAt, h0] at hcontAt
    exact hcontAt.eventually (hloc 1)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδpos, hball⟩ := hnhds
  have hc_ne : SemidirectLieGroup3D.mk (θ := θ) 0 ((δ / 2) • v) ≠ 1 := by
    intro h1
    have hvec := congrArg SemidirectLieGroup3D.v h1
    simp [(half_pos hδpos).ne', hv] at hvec
  have hc_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]
    linarith
  obtain ⟨s, _, hne⟩ := hball hc_dist hc_ne
  apply hne
  rw [cosetProj_eq_iff]
  have h1eq : (1 : SemidirectLieGroup3D θ) = SemidirectLieGroup3D.mk 0 0 := rfl
  rw [h1eq, semidirectFlowMap_mul_inv_same_t, zero_sub, ← neg_smul, Matrix.mulVec_smul,
    ← Matrix.mulVec_smul]
  exact hinv (-(δ / 2)) s

end SemidirectFlowObservability

end
end Papers.arxiv_2503_19899
