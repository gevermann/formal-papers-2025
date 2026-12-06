module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federica Ferrarese, "Control strategies for
   magnetized plasma: a polar coordinates framework", arXiv:2511.10214 (v2),
   https://arxiv.org/abs/2511.10214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10214.PolarDynamics
public import Papers.arxiv_2511_10214.BoxQuadraticOpt
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousOn

/-!
# Control Strategy Two: Particle-Level Instantaneous Control and Cell Interpolation (Proposition 2)

Formalizes Section 3.2 (`sec:strategy2`) and Proposition 2 (`prop:istctrl_2`) of
F. Ferrarese, *Control strategies for magnetized plasma: a polar coordinates framework*,
`arXiv:2511.10214v2`.

## Main declarations

* `strategyTwoParticleCostScaled` and `strategyTwoTotalCostScaled`: Single-particle and ensemble
  one-step discretized cost functionals `𝒥^{h,N}(B_1, …, B_N)` (`eq:J_discr_strategy2`) under
  the parameter rescaling `α_r ↦ α_r / h`, `β_r ↦ β_r / h`, `γ ↦ γ h` (`eq:scaling_new`).
* `strategyTwoNumV`, `strategyTwoNumR`, `strategyTwoDenV`, `strategyTwoDenR`: Exact numerator
  and denominator terms (`eq:terms_in_B_strategy2`).
* `strategyTwoControl`: Closed-form particle-level box-projected feedback control
  `B_m = ℙ_{[-M, M]}(-(ℛ_{r,m}^{N,n} + ℛ_{v,m}^{N,n}) / (γ + 𝒮_{r,m}^{N,n} + 𝒮_{v,m}^{N,n}))`.
* `strategyTwo_isMinOn` and `strategyTwo_unique_minimizer`: Proof that `strategyTwoControl` is
  the unique global minimizer of `strategyTwoTotalCostScaled` over `{B | ∀ m ∈ P, B m ∈ [-M, M]}`.
* `strategyTwo_tendsto_continuous`: Convergence as `h → 0⁺` (`nhdsWithin 0 (Set.Ioi 0)`) to the
  continuous-time particle feedback law (`eq:Bk_strategy2`).
* `piecewiseCellInterp` and `cellMeanInterp`: Piecewise-constant interpolation operator
  `ℬ = ℐ(ℬ_N, 𝐫_c)` (`eq:Bk_strategy2_interp`) preserving the box constraint `[-M, M]`.

## Source correspondence

* `eq:J_discr_strategy2` (`book_chapter_plasmi.tex:362-368`): `strategyTwoParticleCostScaled`,
  `strategyTwoTotalCostScaled`.
* `prop:istctrl_2`, `eq:Bk_strategy2_h`, `eq:terms_in_B_strategy2`
  (`book_chapter_plasmi.tex:374-393`): `strategyTwoControl`, `strategyTwo_isMinOn`,
  `strategyTwo_unique_minimizer`.
* `eq:Bk_strategy2` (`book_chapter_plasmi.tex:395-404`): `strategyTwo_tendsto_continuous`.
* `eq:Bk_strategy2_interp` (`book_chapter_plasmi.tex:408-413`): `piecewiseCellInterp`,
  `piecewiseCellInterp_mem_Icc`, `cellMeanInterp`, `cellMeanInterp_mem_Icc`.

## Formalization Notes

In `eq:Bk_strategy2_h` and `eq:Bk_strategy2` (`book_chapter_plasmi.tex:381, 396`), the ratio
inside `ℙ_{[-M, M]}` is written with a plus sign `+(ℛ_{r,m} + ℛ_{v,m}) / (...)`; differentiating
`eq:J_discr_strategy2` along `eq:explicit_dinamics` yields stationarity at
`-(ℛ_{r,m} + ℛ_{v,m}) / (...)` (recorded in `README.md#formalization-notes`). In
`eq:terms_in_B_strategy2` (`book_chapter_plasmi.tex:387`), `h v_{_m}^n` is a typographical omission
for `h v_{r_m}^n`.
-/

public section

namespace Papers.arxiv_2511_10214

/-- Single-particle contribution to the parameter-rescaled Strategy Two cost functional
(`eq:J_discr_strategy2` under `α_r ↦ α_r / h`, `β_r ↦ β_r / h`, `γ ↦ γ h`, `eq:scaling_new`)
evaluated at particle control `u`. -/
noncomputable def strategyTwoParticleCostScaled (pm : PolarParticle) (Erm : ℝ)
    (h αv βv αr βr γ vrBar0 rBar0 vrHat rHat u : ℝ) : ℝ :=
  let vr1 := explicitVrDrift h Erm pm + h * pm.vθ * u
  let r1 := pm.r + h * vr1
  (αr / 2) * (r1 - rHat) ^ 2 +
    (βr / 2) * (r1 - rBar0) ^ 2 +
    (h * αv / 2) * (vr1 - vrHat) ^ 2 +
    (h * βv / 2) * (vr1 - vrBar0) ^ 2 +
    (h ^ 2 * γ / 2) * u ^ 2

theorem strategyTwoParticleCostScaled_def (pm : PolarParticle) (Erm : ℝ)
    (h αv βv αr βr γ vrBar0 rBar0 vrHat rHat u : ℝ) :
    strategyTwoParticleCostScaled pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat u =
      let vr1 := explicitVrDrift h Erm pm + h * pm.vθ * u
      let r1 := pm.r + h * vr1
      (αr / 2) * (r1 - rHat) ^ 2 +
        (βr / 2) * (r1 - rBar0) ^ 2 +
        (h * αv / 2) * (vr1 - vrHat) ^ 2 +
        (h * βv / 2) * (vr1 - vrBar0) ^ 2 +
        (h ^ 2 * γ / 2) * u ^ 2 := by
  rfl

/-- Ensemble one-step discretized cost functional `𝒥^{h,N}(B)` (`eq:J_discr_strategy2` under
`α_r ↦ α_r / h`, `β_r ↦ β_r / h`, `γ ↦ γ h`) summed over particle ensemble `P : Finset ι`. -/
noncomputable def strategyTwoTotalCostScaled {ι : Type*} (P : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αv βv αr βr γ vrHat rHat : ℝ) (B : ι → ℝ) : ℝ :=
  let vrBar0 := cellMean P (fun m ↦ (p m).vr)
  let rBar0 := cellMean P (fun m ↦ (p m).r)
  ∑ m ∈ P, strategyTwoParticleCostScaled (p m) (Er m) h αv βv αr βr γ vrBar0 rBar0 vrHat rHat (B m)

/-- Velocity numerator `ℛ_{v,m}^{N,n}` (`eq:terms_in_B_strategy2`). -/
noncomputable def strategyTwoNumV (pm : PolarParticle) (Erm h αv βv vrBar0 vrHat : ℝ) : ℝ :=
  let am := explicitVrDrift h Erm pm
  αv * pm.vθ * (am - vrHat) + βv * pm.vθ * (am - vrBar0)

theorem strategyTwoNumV_def (pm : PolarParticle) (Erm h αv βv vrBar0 vrHat : ℝ) :
    strategyTwoNumV pm Erm h αv βv vrBar0 vrHat =
      αv * pm.vθ * (explicitVrDrift h Erm pm - vrHat) +
        βv * pm.vθ * (explicitVrDrift h Erm pm - vrBar0) := by
  rfl

/-- Radial numerator `ℛ_{r,m}^{N,n}` (`eq:terms_in_B_strategy2`). -/
noncomputable def strategyTwoNumR (pm : PolarParticle) (Erm h αr βr rBar0 rHat : ℝ) : ℝ :=
  let am := explicitVrDrift h Erm pm
  αr * pm.vθ * (pm.r + h * am - rHat) + βr * pm.vθ * (pm.r + h * am - rBar0)

theorem strategyTwoNumR_def (pm : PolarParticle) (Erm h αr βr rBar0 rHat : ℝ) :
    strategyTwoNumR pm Erm h αr βr rBar0 rHat =
      αr * pm.vθ * (pm.r + h * explicitVrDrift h Erm pm - rHat) +
        βr * pm.vθ * (pm.r + h * explicitVrDrift h Erm pm - rBar0) := by
  rfl

/-- Velocity denominator `𝒮_{v,m}^{N,n}` (`eq:terms_in_B_strategy2`). -/
def strategyTwoDenV (pm : PolarParticle) (h αv βv : ℝ) : ℝ :=
  h * (αv + βv) * pm.vθ ^ 2

theorem strategyTwoDenV_def (pm : PolarParticle) (h αv βv : ℝ) :
    strategyTwoDenV pm h αv βv = h * (αv + βv) * pm.vθ ^ 2 := by
  rfl

/-- Radial denominator `𝒮_{r,m}^{N,n}` (`eq:terms_in_B_strategy2`). -/
def strategyTwoDenR (pm : PolarParticle) (h αr βr : ℝ) : ℝ :=
  h ^ 2 * (αr + βr) * pm.vθ ^ 2

theorem strategyTwoDenR_def (pm : PolarParticle) (h αr βr : ℝ) :
    strategyTwoDenR pm h αr βr = h ^ 2 * (αr + βr) * pm.vθ ^ 2 := by
  rfl

/-- Continuous-time (`h → 0⁺`) particle velocity numerator `ℛ_{v,m}^N` (`eq:Bk_strategy2`). -/
def strategyTwoNumVCont (pm : PolarParticle) (αv βv vrBar0 vrHat : ℝ) : ℝ :=
  αv * pm.vθ * (pm.vr - vrHat) + βv * pm.vθ * (pm.vr - vrBar0)

/-- Continuous-time (`h → 0⁺`) particle radial numerator `ℛ_{r,m}^N` (`eq:Bk_strategy2`). -/
def strategyTwoNumRCont (pm : PolarParticle) (αr βr rBar0 rHat : ℝ) : ℝ :=
  αr * pm.vθ * (pm.r - rHat) + βr * pm.vθ * (pm.r - rBar0)

/-- Closed-form box-projected particle-level feedback control for Strategy Two
(`prop:istctrl_2`). -/
noncomputable def strategyTwoControl (pm : PolarParticle) (Erm : ℝ)
    (h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M : ℝ) (hM : 0 ≤ M) : ℝ :=
  boxProj M hM
    (-(strategyTwoNumR pm Erm h αr βr rBar0 rHat + strategyTwoNumV pm Erm h αv βv vrBar0 vrHat) /
      (γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv))

theorem strategyTwoControl_def (pm : PolarParticle) (Erm : ℝ)
    (h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M : ℝ) (hM : 0 ≤ M) :
    strategyTwoControl pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M hM =
      boxProj M hM
        (-(strategyTwoNumR pm Erm h αr βr rBar0 rHat +
            strategyTwoNumV pm Erm h αv βv vrBar0 vrHat) /
          (γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv)) := by
  rfl

/-- Continuous-time (`h → 0⁺`) particle-level feedback control (`eq:Bk_strategy2`). -/
noncomputable def strategyTwoControlCont (pm : PolarParticle)
    (αv βv αr βr γ vrBar0 rBar0 vrHat rHat M : ℝ) (hM : 0 ≤ M) : ℝ :=
  boxProj M hM
    (-(strategyTwoNumVCont pm αv βv vrBar0 vrHat + strategyTwoNumRCont pm αr βr rBar0 rHat) / γ)

/-- Exact quadratic expansion of `strategyTwoParticleCostScaled` in `u = B_m`:
`𝒥_m^{h}(u) = (1 / 2) * A_m * u^2 + C_m * u + D_m` where
`A_m = h^2 * (γ + 𝒮_{r,m}^{N,n} + 𝒮_{v,m}^{N,n})` and
`C_m = h^2 * (ℛ_{r,m}^{N,n} + ℛ_{v,m}^{N,n})`. -/
theorem strategyTwoParticleCostScaled_eq_quadratic (pm : PolarParticle) (Erm : ℝ)
    (h αv βv αr βr γ vrBar0 rBar0 vrHat rHat : ℝ) :
    ∃ D : ℝ, ∀ u : ℝ,
      strategyTwoParticleCostScaled pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat u =
        (1 / 2) *
            (h ^ 2 * (γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv)) * u ^ 2 +
          (h ^ 2 * (strategyTwoNumR pm Erm h αr βr rBar0 rHat +
            strategyTwoNumV pm Erm h αv βv vrBar0 vrHat)) * u +
          D := by
  let am := explicitVrDrift h Erm pm
  refine ⟨(αr / 2) * (pm.r + h * am - rHat) ^ 2 +
    (βr / 2) * (pm.r + h * am - rBar0) ^ 2 +
    (h * αv / 2) * (am - vrHat) ^ 2 +
    (h * βv / 2) * (am - vrBar0) ^ 2, fun u ↦ ?_⟩
  dsimp only [strategyTwoParticleCostScaled, strategyTwoNumR, strategyTwoNumV,
    strategyTwoDenR, strategyTwoDenV, am]
  ring

private lemma strategyTwo_hessian_pos (pm : PolarParticle)
    {h αv βv αr βr γ : ℝ} (hh : 0 < h) (hγ : 0 < γ)
    (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hαr : 0 ≤ αr) (hβr : 0 ≤ βr) :
    0 < h ^ 2 * (γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv) := by
  have hDenR : 0 ≤ strategyTwoDenR pm h αr βr := by
    unfold strategyTwoDenR
    positivity
  have hDenV : 0 ≤ strategyTwoDenV pm h αv βv := by
    unfold strategyTwoDenV
    positivity
  have hTot : 0 < γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv := by
    linarith
  positivity

private lemma strategyTwo_control_ratio (pm : PolarParticle) (Erm : ℝ)
    {h αv βv αr βr γ vrBar0 rBar0 vrHat rHat : ℝ} (hh : 0 < h) :
    -(h ^ 2 * (strategyTwoNumR pm Erm h αr βr rBar0 rHat +
        strategyTwoNumV pm Erm h αv βv vrBar0 vrHat)) /
      (h ^ 2 * (γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv)) =
      -(strategyTwoNumR pm Erm h αr βr rBar0 rHat + strategyTwoNumV pm Erm h αv βv vrBar0 vrHat) /
        (γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv) := by
  have hh2_ne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  calc
    -(h ^ 2 * (strategyTwoNumR pm Erm h αr βr rBar0 rHat +
        strategyTwoNumV pm Erm h αv βv vrBar0 vrHat)) /
      (h ^ 2 * (γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv))
        = (h ^ 2 * -(strategyTwoNumR pm Erm h αr βr rBar0 rHat +
            strategyTwoNumV pm Erm h αv βv vrBar0 vrHat)) /
          (h ^ 2 * (γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv)) := by
          ring
    _ = -(strategyTwoNumR pm Erm h αr βr rBar0 rHat +
          strategyTwoNumV pm Erm h αv βv vrBar0 vrHat) /
        (γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv) :=
          mul_div_mul_left _ _ hh2_ne

/-- Single-particle global optimality of `strategyTwoControl` on `Set.Icc (-M) M`. -/
theorem strategyTwoParticle_isMinOn (pm : PolarParticle) (Erm : ℝ)
    {h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M : ℝ}
    (hh : 0 < h) (hγ : 0 < γ)
    (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hαr : 0 ≤ αr) (hβr : 0 ≤ βr) (hM : 0 ≤ M) :
    IsMinOn (strategyTwoParticleCostScaled pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat)
      (Set.Icc (-M) M)
      (strategyTwoControl pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M hM) := by
  intro u hu
  obtain ⟨D, hq⟩ :=
    strategyTwoParticleCostScaled_eq_quadratic pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat
  have hA := strategyTwo_hessian_pos pm hh hγ hαv hβv hαr hβr
  have hmin := isMinOn_quadratic_boxProj
    (C := h ^ 2 * (strategyTwoNumR pm Erm h αr βr rBar0 rHat +
      strategyTwoNumV pm Erm h αv βv vrBar0 vrHat))
    (D := D) hA hM hu
  dsimp only [strategyTwoControl]
  rw [← strategyTwo_control_ratio pm Erm hh]
  simpa only [← hq] using hmin

/-- Single-particle uniqueness of `strategyTwoControl` on `Set.Icc (-M) M`. -/
theorem strategyTwoParticle_unique_minimizer (pm : PolarParticle) (Erm : ℝ)
    {h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M u : ℝ}
    (hh : 0 < h) (hγ : 0 < γ)
    (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hαr : 0 ≤ αr) (hβr : 0 ≤ βr) (hM : 0 ≤ M)
    (hu : u ∈ Set.Icc (-M) M)
    (hmin : ∀ v ∈ Set.Icc (-M) M,
      strategyTwoParticleCostScaled pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat u ≤
        strategyTwoParticleCostScaled pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat v) :
    u = strategyTwoControl pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M hM := by
  obtain ⟨D, hq⟩ :=
    strategyTwoParticleCostScaled_eq_quadratic pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat
  have hA := strategyTwo_hessian_pos pm hh hγ hαv hβv hαr hβr
  have huniq := unique_minimizer_quadratic_boxProj (D := D) hA hM hu (fun v hv ↦ by
    have := hmin v hv
    rwa [hq u, hq v] at this)
  dsimp only [strategyTwoControl]
  rw [← strategyTwo_control_ratio pm Erm hh]
  exact huniq

/-- **Proposition 2 (Ensemble Global Optimality, `prop:istctrl_2`)**:
For any step size `h > 0`, penalty `γ > 0`, weights `α_v, β_v, α_r, β_r ≥ 0`, and bound `M ≥ 0`,
the particle-level feedback control `m ↦ strategyTwoControl (p m) (Er m) ...` minimizes the
ensemble objective `strategyTwoTotalCostScaled` over `{B | ∀ m ∈ P, B m ∈ Set.Icc (-M) M}`. -/
theorem strategyTwo_isMinOn {ι : Type*} (P : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) {h αv βv αr βr γ vrHat rHat M : ℝ}
    (hh : 0 < h) (hγ : 0 < γ)
    (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hαr : 0 ≤ αr) (hβr : 0 ≤ βr) (hM : 0 ≤ M) :
    IsMinOn (strategyTwoTotalCostScaled P p Er h αv βv αr βr γ vrHat rHat)
      {B : ι → ℝ | ∀ m ∈ P, B m ∈ Set.Icc (-M) M}
      (fun m ↦ strategyTwoControl (p m) (Er m) h αv βv αr βr γ
        (cellMean P (fun j ↦ (p j).vr)) (cellMean P (fun j ↦ (p j).r)) vrHat rHat M hM) := by
  intro B hB
  dsimp only [strategyTwoTotalCostScaled]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  exact strategyTwoParticle_isMinOn (p m) (Er m) hh hγ hαv hβv hαr hβr hM (hB m hm)

/-- **Proposition 2 (Ensemble Uniqueness on `P`, `prop:istctrl_2`)**:
Any admissible control profile `B` minimizing `strategyTwoTotalCostScaled` over
`{B | ∀ m ∈ P, B m ∈ Set.Icc (-M) M}` coincides with `strategyTwoControl` at every particle
`m ∈ P`. -/
theorem strategyTwo_unique_minimizer {ι : Type*} (P : Finset ι)
    (p : ι → PolarParticle) (Er : ι → ℝ) {h αv βv αr βr γ vrHat rHat M : ℝ}
    (hh : 0 < h) (hγ : 0 < γ)
    (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hαr : 0 ≤ αr) (hβr : 0 ≤ βr) (hM : 0 ≤ M)
    {B : ι → ℝ} (hB : ∀ m ∈ P, B m ∈ Set.Icc (-M) M)
    (hmin : ∀ B' : ι → ℝ, (∀ j ∈ P, B' j ∈ Set.Icc (-M) M) →
      strategyTwoTotalCostScaled P p Er h αv βv αr βr γ vrHat rHat B ≤
        strategyTwoTotalCostScaled P p Er h αv βv αr βr γ vrHat rHat B') :
    ∀ m ∈ P,
      B m = strategyTwoControl (p m) (Er m) h αv βv αr βr γ
        (cellMean P (fun j ↦ (p j).vr)) (cellMean P (fun j ↦ (p j).r)) vrHat rHat M hM := by
  classical
  intro m hm
  refine strategyTwoParticle_unique_minimizer (p m) (Er m) hh hγ hαv hβv hαr hβr hM (hB m hm)
    fun v hv ↦ ?_
  let B' : ι → ℝ := fun j ↦ if j = m then v else B j
  have hB' : ∀ j ∈ P, B' j ∈ Set.Icc (-M) M := by
    intro j hj
    dsimp only [B']
    split_ifs with hjm
    · exact hv
    · exact hB j hj
  have htot := hmin B' hB'
  dsimp only [strategyTwoTotalCostScaled] at htot
  have hsum_eq :
      ∑ j ∈ P, strategyTwoParticleCostScaled (p j) (Er j) h αv βv αr βr γ
        (cellMean P fun i ↦ (p i).vr) (cellMean P fun i ↦ (p i).r) vrHat rHat (B' j) =
      (∑ j ∈ P.erase m, strategyTwoParticleCostScaled (p j) (Er j) h αv βv αr βr γ
        (cellMean P fun i ↦ (p i).vr) (cellMean P fun i ↦ (p i).r) vrHat rHat (B j)) +
      strategyTwoParticleCostScaled (p m) (Er m) h αv βv αr βr γ
        (cellMean P fun i ↦ (p i).vr) (cellMean P fun i ↦ (p i).r) vrHat rHat v := by
    rw [← Finset.add_sum_erase P _ hm]
    have h_other :
        ∑ j ∈ P.erase m, strategyTwoParticleCostScaled (p j) (Er j) h αv βv αr βr γ
          (cellMean P fun i ↦ (p i).vr) (cellMean P fun i ↦ (p i).r) vrHat rHat (B' j) =
        ∑ j ∈ P.erase m, strategyTwoParticleCostScaled (p j) (Er j) h αv βv αr βr γ
          (cellMean P fun i ↦ (p i).vr) (cellMean P fun i ↦ (p i).r) vrHat rHat (B j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ m := (Finset.mem_erase.mp hj).1
      simp [B', hne]
    rw [h_other, add_comm]
    simp [B']
  rw [← Finset.add_sum_erase P _ hm, add_comm, hsum_eq] at htot
  linarith

/-- **Proposition 2 (Continuous-Time Limit `h → 0⁺`, `eq:Bk_strategy2`)**:
For `γ > 0` and `M ≥ 0`, as `h → 0⁺` (`nhdsWithin 0 (Set.Ioi 0)`), `strategyTwoControl`
converges to `strategyTwoControlCont`. -/
theorem strategyTwo_tendsto_continuous (pm : PolarParticle) (Erm : ℝ)
    {αv βv αr βr γ vrBar0 rBar0 vrHat rHat M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) :
    Filter.Tendsto
      (fun h ↦ strategyTwoControl pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M hM)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (strategyTwoControlCont pm αv βv αr βr γ vrBar0 rBar0 vrHat rHat M hM)) := by
  dsimp only [strategyTwoControl, strategyTwoControlCont]
  apply boxProj_tendsto
  have hContNumR : Continuous (fun h ↦ strategyTwoNumR pm Erm h αr βr rBar0 rHat) := by
    dsimp only [strategyTwoNumR]
    simp only [explicitVrDrift_def]
    fun_prop
  have hEqNumR : strategyTwoNumR pm Erm 0 αr βr rBar0 rHat =
      strategyTwoNumRCont pm αr βr rBar0 rHat := by
    dsimp only [strategyTwoNumR, strategyTwoNumRCont]
    simp only [explicitVrDrift_def]
    ring
  have hNumR : Filter.Tendsto (fun h ↦ strategyTwoNumR pm Erm h αr βr rBar0 rHat)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (strategyTwoNumRCont pm αr βr rBar0 rHat)) :=
    (hEqNumR ▸ hContNumR.tendsto 0).mono_left nhdsWithin_le_nhds
  have hContNumV : Continuous (fun h ↦ strategyTwoNumV pm Erm h αv βv vrBar0 vrHat) := by
    dsimp only [strategyTwoNumV]
    simp only [explicitVrDrift_def]
    fun_prop
  have hEqNumV : strategyTwoNumV pm Erm 0 αv βv vrBar0 vrHat =
      strategyTwoNumVCont pm αv βv vrBar0 vrHat := by
    dsimp only [strategyTwoNumV, strategyTwoNumVCont]
    simp only [explicitVrDrift_def]
    ring
  have hNumV : Filter.Tendsto (fun h ↦ strategyTwoNumV pm Erm h αv βv vrBar0 vrHat)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (strategyTwoNumVCont pm αv βv vrBar0 vrHat)) :=
    (hEqNumV ▸ hContNumV.tendsto 0).mono_left nhdsWithin_le_nhds
  have hContDenR : Continuous (fun h ↦ strategyTwoDenR pm h αr βr) := by
    dsimp only [strategyTwoDenR]
    fun_prop
  have hEqDenR : strategyTwoDenR pm 0 αr βr = 0 := by
    dsimp only [strategyTwoDenR]
    ring
  have hDenR : Filter.Tendsto (fun h ↦ strategyTwoDenR pm h αr βr)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hEqDenR ▸ hContDenR.tendsto 0).mono_left nhdsWithin_le_nhds
  have hContDenV : Continuous (fun h ↦ strategyTwoDenV pm h αv βv) := by
    dsimp only [strategyTwoDenV]
    fun_prop
  have hEqDenV : strategyTwoDenV pm 0 αv βv = 0 := by
    dsimp only [strategyTwoDenV]
    ring
  have hDenV : Filter.Tendsto (fun h ↦ strategyTwoDenV pm h αv βv)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hEqDenV ▸ hContDenV.tendsto 0).mono_left nhdsWithin_le_nhds
  have hDen : Filter.Tendsto
      (fun h ↦ γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds γ) := by
    convert (tendsto_const_nhds.add hDenR).add hDenV using 2
    ring
  have hNum : Filter.Tendsto
      (fun h ↦ -(strategyTwoNumR pm Erm h αr βr rBar0 rHat +
        strategyTwoNumV pm Erm h αv βv vrBar0 vrHat))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(strategyTwoNumVCont pm αv βv vrBar0 vrHat +
        strategyTwoNumRCont pm αr βr rBar0 rHat))) := by
    convert (hNumR.add hNumV).neg using 2
    ring
  exact hNum.div hDen hγ.ne'

/-- Convex-weight piecewise-constant interpolation operator `ℐ(ℬ_N, 𝐫_c)` (`eq:Bk_strategy2_interp`)
assigning cell control `B̂_k = ∑_{m ∈ P} w_{k,m} B_m` on cell `C_k`. -/
noncomputable def piecewiseCellInterp {ι κ : Type*} (P : Finset ι) (w : κ → ι → ℝ)
    (BN : ι → ℝ) (k : κ) : ℝ :=
  ∑ m ∈ P, w k m * BN m

/-- Admissibility preservation under normalized nonnegative cell interpolation:
if `w k m ≥ 0`, `∑_{m ∈ P} w k m = 1`, and `BN m ∈ [-M, M]` for all `m ∈ P`, then
`piecewiseCellInterp P w BN k ∈ [-M, M]`. -/
theorem piecewiseCellInterp_mem_Icc {ι κ : Type*} (P : Finset ι) (w : κ → ι → ℝ)
    (BN : ι → ℝ) {M : ℝ} (k : κ)
    (hw_nonneg : ∀ m ∈ P, 0 ≤ w k m) (hw_sum : ∑ m ∈ P, w k m = 1)
    (hBN : ∀ m ∈ P, BN m ∈ Set.Icc (-M) M) :
    piecewiseCellInterp P w BN k ∈ Set.Icc (-M) M := by
  unfold piecewiseCellInterp
  constructor
  · have hlo : ∑ m ∈ P, w k m * (-M) ≤ ∑ m ∈ P, w k m * BN m :=
      Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hBN m hm).1 (hw_nonneg m hm)
    rw [← Finset.sum_mul, hw_sum, one_mul] at hlo
    exact hlo
  · have hhi : ∑ m ∈ P, w k m * BN m ≤ ∑ m ∈ P, w k m * M :=
      Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hBN m hm).2 (hw_nonneg m hm)
    rw [← Finset.sum_mul, hw_sum, one_mul] at hhi
    exact hhi

/-- Cell-average interpolation `B̂_k = cellMean C_k BN` of particle controls inside cell `C_k`. -/
noncomputable def cellMeanInterp {ι : Type*} (C : Finset ι) (BN : ι → ℝ) : ℝ :=
  cellMean C BN

/-- Cell-average interpolation preserves the admissible control box `[-M, M]` on any nonempty
cell `C_k`. -/
theorem cellMeanInterp_mem_Icc {ι : Type*} (C : Finset ι) (BN : ι → ℝ) {M : ℝ}
    (hC : C.Nonempty) (hBN : ∀ m ∈ C, BN m ∈ Set.Icc (-M) M) :
    cellMeanInterp C BN ∈ Set.Icc (-M) M := by
  have hcard_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  have hcard_ne : (C.card : ℝ) ≠ 0 := hcard_pos.ne'
  have h_eq : cellMeanInterp C BN =
      piecewiseCellInterp C (fun (_ : Unit) _ ↦ (C.card : ℝ)⁻¹) BN () := by
    simp only [cellMeanInterp, cellMean_def, piecewiseCellInterp, ← Finset.mul_sum]
    ring
  rw [h_eq]
  refine piecewiseCellInterp_mem_Icc C _ BN () (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le) ?_ hBN
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard_ne

/-- Joint intended-domain non-vacuity on the Section 4 Diocotron benchmark parameters
(`α = 0.3`, `k = 3`, `r_0 = 6.5, r_1 = 7 ∈ [5, 8]`, `α_r = 100`, `α_v = 5`, `β_r = 10`, `β_v = 5`,
`γ = 10^{-4}`, `M = 100`, `h = 0.5`): confirms strict positivity of the initial spatial density
at every particle, joint box admissibility `[-M, M]` of both the Strategy Two particle controls and
their cell-averaged interpolation on a two-particle ensemble. -/
theorem benchmark_diocotron_joint_nonvacuity :
    let P : Finset (Fin 2) := Finset.univ
    let p : Fin 2 → PolarParticle :=
      fun m ↦ if m = 0 then ⟨13 / 2, 0, 1, 2⟩ else ⟨7, 1, -1, 1⟩
    let Er : Fin 2 → ℝ := fun _ ↦ 0
    let hM : (0 : ℝ) ≤ 100 := by norm_num
    let BN : Fin 2 → ℝ := fun m ↦
      strategyTwoControl (p m) (Er m) (1 / 2) 5 5 100 10 (1 / 10000)
        (cellMean P fun j ↦ (p j).vr) (cellMean P fun j ↦ (p j).r) 0 (13 / 2) 100 hM
    (∀ m ∈ P, 0 < diocotronInitialSpatialDensity (3 / 10) 3 (p m).r (p m).θ) ∧
      (∀ m ∈ P, BN m ∈ Set.Icc (-100) 100) ∧
      cellMeanInterp P BN ∈ Set.Icc (-100) 100 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro m _
    rw [diocotronInitialSpatialDensity_def]
    have hθ : (if m = 0 then (⟨13 / 2, 0, 1, 2⟩ : PolarParticle) else ⟨7, 1, -1, 1⟩).θ =
        if m = 0 then 0 else 1 := by
      split_ifs <;> rfl
    rw [hθ]
    have hpi : 0 < 2 * Real.pi := by positivity
    have hcos_ge : -1 ≤ Real.cos (((3 : ℕ) : ℝ) * (if m = 0 then (0 : ℝ) else 1)) :=
      (abs_le.mp (Real.abs_cos_le_one _)).1
    have hmul : (3 / 10 : ℝ) * (-1) ≤
        (3 / 10 : ℝ) * Real.cos (((3 : ℕ) : ℝ) * (if m = 0 then (0 : ℝ) else 1)) :=
      mul_le_mul_of_nonneg_left hcos_ge (by norm_num)
    have hfac :
        0 < 1 + (3 / 10 : ℝ) * Real.cos (((3 : ℕ) : ℝ) * (if m = 0 then (0 : ℝ) else 1)) := by
      linarith
    positivity
  · intro m _
    exact boxProj_mem_Icc 100 (by norm_num) _
  · exact cellMeanInterp_mem_Icc (Finset.univ : Finset (Fin 2)) _ Finset.univ_nonempty
      (fun m _ ↦ boxProj_mem_Icc 100 (by norm_num) _)

attribute [nolint defsWithUnderscore]
  strategyTwoParticleCostScaled strategyTwoTotalCostScaled strategyTwoNumV strategyTwoNumR
  strategyTwoDenV strategyTwoDenR strategyTwoNumVCont strategyTwoNumRCont
  strategyTwoControl strategyTwoControlCont piecewiseCellInterp cellMeanInterp

end Papers.arxiv_2511_10214
end
