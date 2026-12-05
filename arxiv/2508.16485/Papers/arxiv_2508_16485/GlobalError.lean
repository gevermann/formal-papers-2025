module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.GlobalErrorQuadratic

/-!
# Global `L_2` Convergence Bounds for QUICSORT (`arXiv:2508.16485v1`)

This module establishes the unfiltered global non-asymptotic `L_2` convergence bounds for the
constant-stepsize QUICSORT scheme against synchronously coupled underdamped Langevin diffusion
started at stationarity (`thm:global_error_bound` and `thm:global_error_bound_app`), all under
standard Lean axioms:

* `global_error_bound_one`, `global_error_bound_two`, `global_error_bound_three`: explicit
  `O(h)`, `O(h^2)`, and `O(h^3)` position `L_2` convergence bounds and phase-space `L_2`
  membership.
* `global_error_bound`: main-text global error theorem (`thm:global_error_bound`) with explicit
  stepsize-dependent rate `α = α₀ - K h > 0` (`β = α / 2` for order 3) and `d`-, `h`-independent
  constants `c, C₁, C₂, C₃, K > 0`.
* `global_error_bound_app`: appendix global error theorem (`thm:global_error_bound_app`) with
  `d`-, `h`-independent contraction rate `β = globalErrBeta γ u m M₁ > 0` (`(1 / 2) β` for
  order 3).
* `SolvesULD.global_error_bound`: specialization to any abstract pathwise solution `(x, v)` of
  `SolvesULD T f γ u W x₀ v₀`.

## Source correspondence

* `thm:global_error_bound` (lines 356–375) and Appendix D (`thm:global_error_bound_app`,
  lines 1992–2141) in `arXiv:2508.16485v1`.

## Formalization notes

* Both `thm:global_error_bound` (line 357) and `thm:global_error_bound_app` (line 1993) state
  `0 < h ≤ 1` in the theorem hypotheses while invoking a small-step condition (`α > 0` and
  `α h ≤ 1 / 2`) in the proof (lines 365, 2072–2073, 2131). Because `QUICSORT` can diverge
  geometrically at `h = 1` even when `γ = 2 √(u M₁)` (witnessed in `ErrataGlobalDivergence.lean`),
  the repaired theorems include `0 < h ≤ quicsortMaxStep γ u m M₁` and `MemLp X₀ 2 P`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

section PublicGlobalBounds

private lemma quicsort_ae_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ) (t : ℕ → ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    {X₀ X₀' x₀ x₀' v₀ v₀' : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ae : X₀ =ᵐ[P] X₀') (hx_ae : x₀ =ᵐ[P] x₀') (hv_ae : v₀ =ᵐ[P] v₀') (n : ℕ)
    (hm1' : MemLp (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀' ω, v₀' ω)) n ω).1 -
      uldPos f γ u W x₀' v₀' (t n) ω) 2 P)
    (hm2' : MemLp (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀' ω, v₀' ω)) n ω).2 -
      uldVel f γ u W x₀' v₀' (t n) ω) 2 P) :
    (MemLp (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 -
      uldPos f γ u W x₀ v₀ (t n) ω) 2 P ∧
     MemLp (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).2 -
      uldVel f γ u W x₀ v₀ (t n) ω) 2 P) ∧
    lpNorm (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 -
      uldPos f γ u W x₀ v₀ (t n) ω) 2 P ≤
      lpNorm (fun ω ↦ phasePack d
        ((quicsortProcess f γ u t W (fun ω ↦ (X₀' ω, v₀' ω)) n ω).1 -
          uldPos f γ u W x₀' v₀' (t n) ω,
         (quicsortProcess f γ u t W (fun ω ↦ (X₀' ω, v₀' ω)) n ω).2 -
          uldVel f γ u W x₀' v₀' (t n) ω)) 2 P ∧
    lpNorm (fun ω ↦ X₀' ω - x₀' ω) 2 P = lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P := by
  have hae_Q := quicsortProcess_ae_congr f γ u t W hX_ae hv_ae n
  have hae_pos : uldPos f γ u W x₀ v₀ (t n) =ᵐ[P] uldPos f γ u W x₀' v₀' (t n) := by
    filter_upwards [hx_ae, hv_ae] with ω h1 h2
    simp only [uldPos_def, uldFlow_def, h1, h2]
  have hae_vel : uldVel f γ u W x₀ v₀ (t n) =ᵐ[P] uldVel f γ u W x₀' v₀' (t n) := by
    filter_upwards [hx_ae, hv_ae] with ω h1 h2
    simp only [uldVel_def, uldFlow_def, h1, h2]
  have hae_d1 :
      (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 -
        uldPos f γ u W x₀ v₀ (t n) ω) =ᵐ[P]
      fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀' ω, v₀' ω)) n ω).1 -
        uldPos f γ u W x₀' v₀' (t n) ω := by
    filter_upwards [hae_Q, hae_pos] with ω h1 h2; simp [h1, h2]
  have hae_d2 :
      (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).2 -
        uldVel f γ u W x₀ v₀ (t n) ω) =ᵐ[P]
      fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀' ω, v₀' ω)) n ω).2 -
        uldVel f γ u W x₀' v₀' (t n) ω := by
    filter_upwards [hae_Q, hae_vel] with ω h1 h2; simp [h1, h2]
  have hae_init : (fun ω ↦ X₀' ω - x₀' ω) =ᵐ[P] fun ω ↦ X₀ ω - x₀ ω := by
    filter_upwards [hX_ae, hx_ae] with ω h1 h2; simp [h1, h2]
  have hfst := lpNorm_phaseFst_le hm1' hm2'
  have hlp_eq :
      lpNorm (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 -
        uldPos f γ u W x₀ v₀ (t n) ω) 2 P =
      lpNorm (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀' ω, v₀' ω)) n ω).1 -
        uldPos f γ u W x₀' v₀' (t n) ω) 2 P := by
    simp only [lpNorm, eLpNorm_congr_ae hae_d1]
  have hinit_eq : lpNorm (fun ω ↦ X₀' ω - x₀' ω) 2 P = lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P := by
    simp only [lpNorm, eLpNorm_congr_ae hae_init]
  exact ⟨⟨hm1'.ae_eq hae_d1.symm, hm2'.ae_eq hae_d2.symm⟩, hlp_eq.symm ▸ hfst, hinit_eq⟩

/-- Order-1 global `L_2` convergence bound for constant-stepsize QUICSORT
(`thm:global_error_bound`, order 1). -/
theorem global_error_bound_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2)
    (hh0 : 0 < h) (hh_le : h ≤ quicsortMaxStep γ u m M₁)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hX₀ : MemLp X₀ 2 P)
    (hind : IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    (n : ℕ) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
    let α := quicsortContractRate γ u m M₁ 0 h
    (MemLp (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ∧
      MemLp (fun ω ↦ (Q ω).2 - uldVel f γ u W x₀ v₀ (t n) ω) 2 P) ∧
    lpNorm (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ≤
      coordCondNum 0 γ * Real.exp (-((n : ℝ) * α * h)) *
          lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
        globalErrC1 γ u m M₁ * Real.sqrt d * h := by
  intro t Q α
  obtain ⟨X₀', x₀', v₀', _, _, _, hW_f, hX₀_f, hx₀_f, hv₀_f, hz₀',
    hsub', _, hX_ae, hx_ae, hv_ae⟩ := unfiltered_to_filtered_version ha1 u hW hz₀ hX₀ hind
  let Cs : ℝ := (localStrongCX1 γ u M₁ + localStrongCV1 γ u M₁) * Real.sqrt d * h
  let B : ℝ := (localStrongCX1 γ u M₁ + localStrongCV1 γ u M₁) * Real.sqrt d * h ^ 2
  have hCs_nn : 0 ≤ Cs := mul_nonneg (mul_nonneg
    (add_pos (localStrongCX1_pos hγ hu ha2.nonneg) (localStrongCV1_pos hγ hu ha2.nonneg)).le
    (Real.sqrt_nonneg _)) hh0.le
  have hB_eq : B = Cs * h := by dsimp only [B, Cs]; ring
  have hh1 : h ≤ 1 := hh_le.trans (quicsortMaxStep_le_one γ u m M₁)
  have hloc : ∀ (t₀ : ℝ≥0) (t₁ : ℝ), (t₀ : ℝ) < t₁ → t₁ - t₀ = h →
      let err := fun ω ↦ phasePack d
        ((quicsortNext f γ u (t₁ - t₀) (uldPos f γ u W x₀' v₀' t₀ ω)
            (uldVel f γ u W x₀' v₀' t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 -
          uldPos f γ u W x₀' v₀' t₁ ω,
          (quicsortNext f γ u (t₁ - t₀) (uldPos f γ u W x₀' v₀' t₀ ω)
            (uldVel f γ u W x₀' v₀' t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2 -
          uldVel f γ u W x₀' v₀' t₁ ω)
      MemLp err 2 P ∧ lpNorm err 2 P ≤ B := fun t₀ t₁ hlt hsub ↦ by
    have hhh1 : t₁ - (t₀ : ℝ) ≤ 1 := hsub.symm ▸ hh1
    obtain ⟨hs, _, _⟩ := local_error_phase_one ha1 ha2 hγ hu hW_f hx₀_f hv₀_f hz₀' t₀ hlt hhh1
    exact ⟨hs.1, hs.2.trans_eq (by rw [hsub])⟩
  obtain ⟨⟨hm1', hm2'⟩, hbd_pack⟩ :=
    global_linear_filtered ha1 ha2 hγ hu hgam hh0 hh_le hW_f hX₀_f hx₀_f hv₀_f hsub'
      hCs_nn hB_eq hloc n
  obtain ⟨hm_pair, hfst, hinit_eq⟩ :=
    quicsort_ae_transfer f γ u t W hX_ae hx_ae hv_ae n hm1' hm2'
  refine ⟨hm_pair, ?_⟩
  have hβ_pos := globalErrBeta_pos_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam
  have hβ_le : globalErrBeta γ u m M₁ ≤ α := by
    rw [globalErrBeta_def]
    exact quicsortContractRate_ge_half_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam hh_le
  have hκ_nn : 0 ≤ coordCondNum 0 γ := (coordCondNum_pos hγ.ne).le
  have hC1_le : coordCondNum 0 γ * (Cs / α) ≤ globalErrC1 γ u m M₁ * Real.sqrt d * h := by
    rw [globalErrC1_def]
    have hdiv : Cs / α ≤ Cs / globalErrBeta γ u m M₁ :=
      div_le_div_of_nonneg_left hCs_nn hβ_pos hβ_le
    calc coordCondNum 0 γ * (Cs / α)
        ≤ coordCondNum 0 γ * (Cs / globalErrBeta γ u m M₁) :=
          mul_le_mul_of_nonneg_left hdiv hκ_nn
      _ = _ := by dsimp only [Cs]; ring
  have htr := hfst.trans hbd_pack
  rw [hinit_eq] at htr
  linarith [hC1_le]

/-- Order-2 global `L_2` convergence bound for constant-stepsize QUICSORT
(`thm:global_error_bound`, order 2). -/
theorem global_error_bound_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2)
    (hh0 : 0 < h) (hh_le : h ≤ quicsortMaxStep γ u m M₁)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hX₀ : MemLp X₀ 2 P)
    (hind : IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    (n : ℕ) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
    let α := quicsortContractRate γ u m M₁ 0 h
    (MemLp (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ∧
      MemLp (fun ω ↦ (Q ω).2 - uldVel f γ u W x₀ v₀ (t n) ω) 2 P) ∧
    lpNorm (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ≤
      coordCondNum 0 γ * Real.exp (-((n : ℝ) * α * h)) *
          lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
        globalErrC2 γ u m M₁ M₂ * d * h ^ 2 := by
  intro t Q α
  obtain ⟨X₀', x₀', v₀', _, _, _, hW_f, hX₀_f, hx₀_f, hv₀_f, hz₀',
    hsub', _, hX_ae, hx_ae, hv_ae⟩ := unfiltered_to_filtered_version ha1 u hW hz₀ hX₀ hind
  let Cs : ℝ := (localStrongCX2 γ u M₁ + localStrongCV2 γ u M₁ M₂) * d * h ^ 2
  let B : ℝ := (localStrongCX2 γ u M₁ + localStrongCV2 γ u M₁ M₂) * d * h ^ 3
  have hCs_nn : 0 ≤ Cs := mul_nonneg (mul_nonneg
    (add_pos (localStrongCX2_pos hγ hu ha2.nonneg)
      (localStrongCV2_pos hγ hu ha2.nonneg ha3.nonneg)).le
    (Nat.cast_nonneg _)) (pow_nonneg hh0.le 2)
  have hB_eq : B = Cs * h := by dsimp only [B, Cs]; ring
  have hh1 : h ≤ 1 := hh_le.trans (quicsortMaxStep_le_one γ u m M₁)
  have hloc : ∀ (t₀ : ℝ≥0) (t₁ : ℝ), (t₀ : ℝ) < t₁ → t₁ - t₀ = h →
      let err := fun ω ↦ phasePack d
        ((quicsortNext f γ u (t₁ - t₀) (uldPos f γ u W x₀' v₀' t₀ ω)
            (uldVel f γ u W x₀' v₀' t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 -
          uldPos f γ u W x₀' v₀' t₁ ω,
          (quicsortNext f γ u (t₁ - t₀) (uldPos f γ u W x₀' v₀' t₀ ω)
            (uldVel f γ u W x₀' v₀' t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2 -
          uldVel f γ u W x₀' v₀' t₁ ω)
      MemLp err 2 P ∧ lpNorm err 2 P ≤ B := fun t₀ t₁ hlt hsub ↦ by
    have hhh1 : t₁ - (t₀ : ℝ) ≤ 1 := hsub.symm ▸ hh1
    obtain ⟨hs, _, _⟩ :=
      local_error_phase_two ha1 ha2 ha3 hγ hu hW_f hx₀_f hv₀_f hz₀' t₀ hlt hhh1
    exact ⟨hs.1, hs.2.trans_eq (by rw [hsub])⟩
  obtain ⟨⟨hm1', hm2'⟩, hbd_pack⟩ :=
    global_linear_filtered ha1 ha2 hγ hu hgam hh0 hh_le hW_f hX₀_f hx₀_f hv₀_f hsub'
      hCs_nn hB_eq hloc n
  obtain ⟨hm_pair, hfst, hinit_eq⟩ :=
    quicsort_ae_transfer f γ u t W hX_ae hx_ae hv_ae n hm1' hm2'
  refine ⟨hm_pair, ?_⟩
  have hβ_pos := globalErrBeta_pos_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam
  have hβ_le : globalErrBeta γ u m M₁ ≤ α := by
    rw [globalErrBeta_def]
    exact quicsortContractRate_ge_half_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam hh_le
  have hκ_nn : 0 ≤ coordCondNum 0 γ := (coordCondNum_pos hγ.ne).le
  have hC2_le : coordCondNum 0 γ * (Cs / α) ≤ globalErrC2 γ u m M₁ M₂ * d * h ^ 2 := by
    rw [globalErrC2_def]
    have hdiv : Cs / α ≤ Cs / globalErrBeta γ u m M₁ :=
      div_le_div_of_nonneg_left hCs_nn hβ_pos hβ_le
    calc coordCondNum 0 γ * (Cs / α)
        ≤ coordCondNum 0 γ * (Cs / globalErrBeta γ u m M₁) :=
          mul_le_mul_of_nonneg_left hdiv hκ_nn
      _ = _ := by dsimp only [Cs]; ring
  have htr := hfst.trans hbd_pack
  rw [hinit_eq] at htr
  linarith [hC2_le]

/-- Order-3 global `L_2` convergence bound for constant-stepsize QUICSORT
(`thm:global_error_bound`, order 3). -/
theorem global_error_bound_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2)
    (hh0 : 0 < h) (hh_le : h ≤ quicsortMaxStep γ u m M₁)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hX₀ : MemLp X₀ 2 P)
    (hind : IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    (n : ℕ) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
    let β := quicsortContractRate γ u m M₁ 0 h / 2
    (MemLp (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ∧
      MemLp (fun ω ↦ (Q ω).2 - uldVel f γ u W x₀ v₀ (t n) ω) 2 P) ∧
    lpNorm (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ≤
      coordCondNum 0 γ * Real.exp (-((n : ℝ) * β * h)) *
          lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
        globalErrC3 γ u m M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 := by
  intro t Q β
  obtain ⟨X₀', x₀', v₀', _, _, _, hW_f, hX₀_f, hx₀_f, hv₀_f, hz₀',
    hsub', _, hX_ae, hx_ae, hv_ae⟩ := unfiltered_to_filtered_version ha1 u hW hz₀ hX₀ hind
  obtain ⟨⟨hm1', hm2'⟩, hbd_pack⟩ :=
    global_quadratic_filtered ha1 ha2 ha3 ha4 hγ hu hgam hh0 hh_le hW_f hX₀_f hx₀_f hv₀_f hz₀'
      hsub' n
  obtain ⟨hm_pair, hfst, hinit_eq⟩ :=
    quicsort_ae_transfer f γ u t W hX_ae hx_ae hv_ae n hm1' hm2'
  refine ⟨hm_pair, ?_⟩
  let α := quicsortContractRate γ u m M₁ 0 h
  let Cs := localStrongCX3 γ u M₁ M₂ + localStrongCV3 γ u M₁ M₂ M₃
  let Cw := localWeakCX3 γ u M₁ M₂ + localWeakCV3 γ u M₁ M₂ M₃
  let κ := coordCondNum 0 γ
  let Cq := quicsortGrowthConst γ u M₁
  have hβ_pos := globalErrBeta_pos_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam
  have hβ_le : globalErrBeta γ u m M₁ ≤ α := by
    rw [globalErrBeta_def]
    exact quicsortContractRate_ge_half_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam hh_le
  have hκ_nn : 0 ≤ κ := (coordCondNum_pos hγ.ne).le
  have hCq_nn : 0 ≤ Cq := (quicsortGrowthConst_pos hγ hu.le ha2.nonneg).le
  have hCs_nn : 0 ≤ Cs :=
    (add_pos (localStrongCX3_pos hγ hu ha2.nonneg ha3.nonneg)
      (localStrongCV3_pos hγ hu ha2.nonneg ha3.nonneg ha4.nonneg)).le
  have hCw_nn : 0 ≤ Cw :=
    (add_pos (localWeakCX3_pos hγ hu ha2.nonneg ha3.nonneg)
      (localWeakCV3_pos hγ hu ha2.nonneg ha3.nonneg ha4.nonneg)).le
  have hC3_le : κ * (Cs / Real.sqrt α + (Cw + κ * Cq * Cs) / α) ≤
      globalErrC3 γ u m M₁ M₂ M₃ := by
    rw [globalErrC3_def]
    have hrt_le : Real.sqrt (globalErrBeta γ u m M₁) ≤ Real.sqrt α := Real.sqrt_le_sqrt hβ_le
    have hrt_pos : 0 < Real.sqrt (globalErrBeta γ u m M₁) := Real.sqrt_pos.mpr hβ_pos
    have hnum_nn : 0 ≤ Cw + κ * Cq * Cs := add_nonneg hCw_nn (mul_nonneg (mul_nonneg hκ_nn hCq_nn)
      hCs_nn)
    gcongr
  have hdh_nn : 0 ≤ (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hh0.le 3)
  have htail_le : κ * (Cs / Real.sqrt α + (Cw + κ * Cq * Cs) / α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 ≤
      globalErrC3 γ u m M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 := by
    calc κ * (Cs / Real.sqrt α + (Cw + κ * Cq * Cs) / α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3
        = (κ * (Cs / Real.sqrt α + (Cw + κ * Cq * Cs) / α)) * ((d : ℝ) ^ (1.5 : ℝ) * h ^ 3) := by
          ring
      _ ≤ globalErrC3 γ u m M₁ M₂ M₃ * ((d : ℝ) ^ (1.5 : ℝ) * h ^ 3) :=
          mul_le_mul_of_nonneg_right hC3_le hdh_nn
      _ = _ := by ring
  have htr := hfst.trans hbd_pack
  rw [hinit_eq] at htr
  linarith [htail_le]

/-- Main-text global `L_2` convergence theorem for QUICSORT (`thm:global_error_bound`,
lines 356–375), combining orders 1, 2, and 3 with `α = quicsortContractRate γ u m M₁ 0 h > 0`
(`β = α / 2` for order 3) and `d`-, `h`-independent constants `c, C₁, C₂, C₃, K > 0`. -/
theorem global_error_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hgam : 2 * Real.sqrt (u * M₁) ≤ γ)
    (hh0 : 0 < h) (hh_le : h ≤ quicsortMaxStep γ u m M₁)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hX₀ : MemLp X₀ 2 P)
    (hind : IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    let α := quicsortContractRate γ u m M₁ 0 h
    let c := coordCondNum 0 γ
    let C₁ := globalErrC1 γ u m M₁
    let K := quicsortContractK γ u m M₁ 0
    0 < α ∧ 0 < c ∧ 0 < C₁ ∧ 0 < K ∧
    α = quicsortContractRate0 γ u m M₁ 0 - K * h ∧
    (∀ n : ℕ,
      let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
      (MemLp (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ∧
        MemLp (fun ω ↦ (Q ω).2 - uldVel f γ u W x₀ v₀ (t n) ω) 2 P) ∧
      lpNorm (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ≤
        c * Real.exp (-((n : ℝ) * α * h)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
          C₁ * Real.sqrt d * h) ∧
    (∀ {M₂ : ℝ}, HasPotentialA3 M₂ f →
      let C₂ := globalErrC2 γ u m M₁ M₂
      0 < C₂ ∧ ∀ n : ℕ,
        let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
        lpNorm (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ≤
          c * Real.exp (-((n : ℝ) * α * h)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
            C₂ * d * h ^ 2) ∧
    (∀ {M₂ M₃ : ℝ}, HasPotentialA3 M₂ f → HasPotentialA4 M₃ f →
      let β := α / 2
      let C₃ := globalErrC3 γ u m M₁ M₂ M₃
      0 < C₃ ∧ ∀ n : ℕ,
        let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
        lpNorm (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ≤
          c * Real.exp (-((n : ℝ) * β * h)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
            C₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3) := by
  intro t α c C₁ K
  have hgam_sq := gamma_sq_gt_quadrature_of_ge_two_sqrt hγ hu ha2.nonneg hgam
  have hβ_pos := globalErrBeta_pos hγ hu ha1.pos ha2.nonneg hgam
  have hα_pos : 0 < α := by
    have hge := quicsortContractRate_ge_half_of_le hγ hu ha1.pos ha2.nonneg hgam hh_le
    rw [← globalErrBeta_def] at hge
    exact lt_of_lt_of_le hβ_pos hge
  have hc_pos : 0 < c := coordCondNum_pos hγ.ne
  have hC1_pos : 0 < C₁ := globalErrC1_pos hγ hu ha1.pos ha2.nonneg hgam
  have hK_pos : 0 < K :=
    quicsortContractK_pos (m := m) hu.le ha2.nonneg le_rfl (by linarith : (0 : ℝ) < γ / 2)
  refine ⟨hα_pos, hc_pos, hC1_pos, hK_pos, quicsortContractRate_def .., ?_, ?_, ?_⟩
  · intro n
    exact global_error_bound_one ha1 ha2 hγ hu hgam_sq hh0 hh_le hW hz₀ hX₀ hind n
  · intro M₂ ha3
    exact ⟨globalErrC2_pos hγ hu ha1.pos ha2.nonneg ha3.nonneg hgam,
      fun n ↦ (global_error_bound_two ha1 ha2 ha3 hγ hu hgam_sq hh0 hh_le hW hz₀ hX₀ hind n).2⟩
  · intro M₂ M₃ ha3 ha4
    exact ⟨globalErrC3_pos hγ hu ha1.pos ha2.nonneg ha3.nonneg ha4.nonneg hgam,
      fun n ↦
        (global_error_bound_three ha1 ha2 ha3 ha4 hγ hu hgam_sq hh0 hh_le hW hz₀ hX₀ hind n).2⟩

/-- Appendix D global `L_2` convergence theorem (`thm:global_error_bound_app`, lines 1992–2141)
with `d`-, `h`-independent contraction rate `β = globalErrBeta γ u m M₁ > 0` (`(1 / 2) β` for
order 3) and explicit constants `c, C₁, C₂, C₃ > 0`. -/
theorem global_error_bound_app {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hgam : 2 * Real.sqrt (u * M₁) ≤ γ)
    (hh0 : 0 < h) (hh_le : h ≤ quicsortMaxStep γ u m M₁)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hX₀ : MemLp X₀ 2 P)
    (hind : IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    let c := coordCondNum 0 γ
    let β := globalErrBeta γ u m M₁
    let C₁ := globalErrC1 γ u m M₁
    0 < c ∧ 0 < β ∧ 0 < C₁ ∧
    (∀ n : ℕ,
      let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
      lpNorm (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ≤
        c * Real.exp (-((n : ℝ) * β * h)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
          C₁ * Real.sqrt d * h) ∧
    (∀ {M₂ : ℝ}, HasPotentialA3 M₂ f →
      let C₂ := globalErrC2 γ u m M₁ M₂
      0 < C₂ ∧ ∀ n : ℕ,
        let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
        lpNorm (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ≤
          c * Real.exp (-((n : ℝ) * β * h)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
            C₂ * d * h ^ 2) ∧
    (∀ {M₂ M₃ : ℝ}, HasPotentialA3 M₂ f → HasPotentialA4 M₃ f →
      let C₃ := globalErrC3 γ u m M₁ M₂ M₃
      0 < C₃ ∧ ∀ n : ℕ,
        let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
        lpNorm (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ≤
          c * Real.exp (-((1 / 2 : ℝ) * (n : ℝ) * β * h)) *
              lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
            C₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3) := by
  intro t c β C₁
  have hmain := global_error_bound ha1 ha2 hγ hu hgam hh0 hh_le hW hz₀ hX₀ hind
  obtain ⟨_, hc_pos, hC1_pos, _, _, h1, h2, h3⟩ := hmain
  have hβ_pos := globalErrBeta_pos hγ hu ha1.pos ha2.nonneg hgam
  have hβ_le : β ≤ quicsortContractRate γ u m M₁ 0 h := by
    dsimp only [β]
    rw [globalErrBeta_def]
    exact quicsortContractRate_ge_half_of_le hγ hu ha1.pos ha2.nonneg hgam hh_le
  have hexp1 : ∀ n : ℕ, Real.exp (-((n : ℝ) * quicsortContractRate γ u m M₁ 0 h * h)) ≤
      Real.exp (-((n : ℝ) * β * h)) := fun n ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn0 hh0.le]
  have hexp2 : ∀ n : ℕ, Real.exp (-((n : ℝ) * (quicsortContractRate γ u m M₁ 0 h / 2) * h)) ≤
      Real.exp (-((1 / 2 : ℝ) * (n : ℝ) * β * h)) := fun n ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn0 hh0.le]
  have hlp0 : 0 ≤ lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P := lpNorm_nonneg
  refine ⟨hc_pos, hβ_pos, hC1_pos, ?_, ?_, ?_⟩
  · intro n
    have hb := (h1 n).2
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hexp1 n) hc_pos.le) hlp0
    linarith
  · intro M₂ ha3
    obtain ⟨hC2_pos, hb2⟩ := h2 ha3
    refine ⟨hC2_pos, fun n ↦ ?_⟩
    have hb := hb2 n
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hexp1 n) hc_pos.le) hlp0
    linarith
  · intro M₂ M₃ ha3 ha4
    obtain ⟨hC3_pos, hb3⟩ := h3 ha3 ha4
    refine ⟨hC3_pos, fun n ↦ ?_⟩
    have hb := hb3 n
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hexp2 n) hc_pos.le) hlp0
    linarith

/-- `SolvesULD` form of `global_error_bound` for any pathwise solution `(x, v)` of ULD on `[0, T]`
evaluated at step `n` with `(n : ℝ) * h ≤ T`. -/
theorem SolvesULD.global_error_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hgam : 2 * Real.sqrt (u * M₁) ≤ γ)
    (hh0 : 0 < h) (hh_le : h ≤ quicsortMaxStep γ u m M₁)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hX₀ : MemLp X₀ 2 P)
    (hind : IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    let α := quicsortContractRate γ u m M₁ 0 h
    let c := coordCondNum 0 γ
    let C₁ := globalErrC1 γ u m M₁
    0 < α ∧ 0 < c ∧ 0 < C₁ ∧
    (∀ n : ℕ, t n ≤ T →
      let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
      lpNorm (fun ω ↦ (Q ω).1 - x (t n) ω) 2 P ≤
        c * Real.exp (-((n : ℝ) * α * h)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
          C₁ * Real.sqrt d * h) ∧
    (∀ {M₂ : ℝ}, HasPotentialA3 M₂ f →
      let C₂ := globalErrC2 γ u m M₁ M₂
      0 < C₂ ∧ ∀ n : ℕ, t n ≤ T →
        let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
        lpNorm (fun ω ↦ (Q ω).1 - x (t n) ω) 2 P ≤
          c * Real.exp (-((n : ℝ) * α * h)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
            C₂ * d * h ^ 2) ∧
    (∀ {M₂ M₃ : ℝ}, HasPotentialA3 M₂ f → HasPotentialA4 M₃ f →
      let β := α / 2
      let C₃ := globalErrC3 γ u m M₁ M₂ M₃
      0 < C₃ ∧ ∀ n : ℕ, t n ≤ T →
        let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
        lpNorm (fun ω ↦ (Q ω).1 - x (t n) ω) 2 P ≤
          c * Real.exp (-((n : ℝ) * β * h)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
            C₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3) := by
  intro t α c C₁
  have hsol_flow := solvesULD_uldPos_uldVel T ha2 γ u hW.continuous_path x₀ v₀
  have hxt : ∀ n : ℕ, t n ≤ T → x (t n) = uldPos f γ u W x₀ v₀ (t n) := fun n hnT ↦ by
    have hmem : t n ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg n) hh0.le, hnT⟩
    exact funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).1 hmem
  obtain ⟨hα, hc, hC1, _, _, h1, h2, h3⟩ :=
    Papers.arxiv_2508_16485.global_error_bound ha1 ha2 hγ hu hgam hh0 hh_le hW hz₀ hX₀ hind
  refine ⟨hα, hc, hC1, ?_, ?_, ?_⟩
  · intro n hnT
    simpa only [hxt n hnT] using (h1 n).2
  · intro M₂ ha3
    obtain ⟨hC2, hb2⟩ := h2 ha3
    exact ⟨hC2, fun n hnT ↦ by simpa only [hxt n hnT] using hb2 n⟩
  · intro M₂ M₃ ha3 ha4
    obtain ⟨hC3, hb3⟩ := h3 ha3 ha4
    exact ⟨hC3, fun n hnT ↦ by simpa only [hxt n hnT] using hb3 n⟩

end PublicGlobalBounds

end Papers.arxiv_2508_16485

end
