module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federica Ferrarese, "Control strategies for
   magnetized plasma: a polar coordinates framework", arXiv:2511.10214 (v2),
   https://arxiv.org/abs/2511.10214. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10214.StrategyOne
public import Papers.arxiv_2511_10214.StrategyTwo

/-!
# Source Statement Discrepancies and Counterexamples (`arXiv:2511.10214v2`)

Provides self-contained, compiling counterexamples on genuine non-degenerate plasma configurations
(strictly positive radial coordinates `r > 0`, nonzero angular velocities `v_θ ≠ 0`, positive
step size `h > 0`, positive regularization `γ > 0`, and interior control bounds `M > 0`) for the
discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

* `strategyOnePaperControl`: Literal formula of `eq:Bk_strategy1_h` (`book_chapter_plasmi.tex:318`)
  without the minus sign and using `strategyOneDenVPaper` / `strategyOneDenRPaper`.
* `strategyTwoPaperControl`: Literal formula of `eq:Bk_strategy2_h` (`book_chapter_plasmi.tex:381`)
  without the minus sign.
* `explicitPredictiveStepPaper`, `strategyTwoParticleCostScaledPaperDyn`,
  `strategyTwoControlPaperDyn`: Literal `eq:explicit_dinamics` update
  (`book_chapter_plasmi.tex:284-287`, omitting `h` on `± v B`), its `eq:scaling_new`-rescaled
  Strategy Two objective, and its exact minimizer on `[-M, M]`.
* `erratum_prop1_sign_counterexample`: Single-particle configuration (`r = 1`, `v_r = 1`,
  `v_θ = 1`, `v̂_r = 0`, `h = 1`, `γ = 1`, `α_v = 1`, `M = 10`) where the signed minimizer
  `B_k^* = -1` achieves `𝒥_k^{N,h}(-1) = 1`, whereas `strategyOnePaperControl = +1` gives
  `𝒥_k^{N,h}(+1) = 5 > 1`.
* `erratum_prop1_cell_variance_counterexample`: Symmetric two-particle cell (`r_0 = r_1 = 1`,
  `v_{r,0} = 1`, `v_{r,1} = -1`, `v_{\theta,0} = 1`, `v_{\theta,1} = -1`, `h = 1`, `γ = 1`,
  `β_v = 2`, `M = 10`) where `v̄_{θ,k}^n = 0` causes `strategyOneDenVPaper` to omit the cell
  angular-velocity variance, yielding cost `4` (at `-2`) or `12` (at `+2`) instead of the minimum
  `4 / 3` at `B_k^* = -2 / 3`.
* `erratum_prop2_sign_counterexample`: Single-particle configuration for Strategy Two where
  `strategyTwoControl = -1` achieves `𝒥^{h,N}(-1) = 1`, whereas `strategyTwoPaperControl = +1`
  gives `𝒥^{h,N}(+1) = 5 > 1`.
* `erratum_vlasov_coriolis_sign_counterexample`: Non-degenerate state (`r = 1`, `v_r = 1`,
  `v_θ = 1`, `E = 0`, `B = 0`) witnessing the opposite sign of the angular Coriolis term in
  `eq:vlasov_poisson` (`book_chapter_plasmi.tex:172-176`) and `eq:explicit_dinamics`
  (`book_chapter_plasmi.tex:287`) vs `eq:char_curves_polar` (`book_chapter_plasmi.tex:228-229`).
* `erratum_explicit_dynamics_step_factor`: Non-degenerate configuration (`h = 1 / 2`, `r = 1`,
  `v_r = 0`, `v_θ = 1`, `α_v = 1`, `γ = 2`, `v̂_r = 1`) showing that omitting `h` on `v_θ B_k` in
  `eq:explicit_dinamics` (`book_chapter_plasmi.tex:286`) under `eq:scaling_new` shifts the exact
  minimizer from `1 / 5` to `1 / 4`, increasing the consistent cost from `1 / 20` to `13 / 256`
  (and conversely `1 / 4` minimizes the unscaled-step objective with cost `1 / 32 < 13 / 400`).

## Source correspondence

* `prop:istctrl_1`, `eq:Bk_strategy1_h`, `eq:terms_in_B` (`book_chapter_plasmi.tex:311-331`):
  `strategyOnePaperControl`, `erratum_prop1_sign_counterexample`,
  `erratum_prop1_cell_variance_counterexample`.
* `prop:istctrl_2`, `eq:Bk_strategy2_h` (`book_chapter_plasmi.tex:374-393`):
  `strategyTwoPaperControl`, `erratum_prop2_sign_counterexample`.
* `eq:vlasov_poisson`, `eq:explicit_dinamics` vs `eq:char_curves_polar`
  (`book_chapter_plasmi.tex:172-176, 228-229, 287`): `erratum_vlasov_coriolis_sign_counterexample`.
* `eq:explicit_dinamics` vs `eq:scaling`, `eq:scaling_new`, `eq:terms_in_B_strategy2`
  (`book_chapter_plasmi.tex:286, 314, 377, 389`): `explicitPredictiveStepPaper`,
  `strategyTwoParticleCostScaledPaperDyn`, `strategyTwoControlPaperDyn`,
  `erratum_explicit_dynamics_step_factor`.
-/

public section

namespace Papers.arxiv_2511_10214

/-- Literal formula printed in `eq:Bk_strategy1_h` (`book_chapter_plasmi.tex:318`) using the
positive sign and cell-mean denominator `strategyOneDenVPaper + strategyOneDenRPaper`. -/
noncomputable def strategyOnePaperControl {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αv βv αr βr γ vrHat rHat M : ℝ) (hM : 0 ≤ M) : ℝ :=
  boxProj M hM
    ((strategyOneNumVPaper C p Er h αv βv vrHat + strategyOneNumRPaper C p Er h αr βr rHat) /
      (γ + strategyOneDenVPaper C p h αv βv + strategyOneDenRPaper C p h αr βr))

/-- Literal formula printed in `eq:Bk_strategy2_h` (`book_chapter_plasmi.tex:381`) using the
positive sign. -/
noncomputable def strategyTwoPaperControl (pm : PolarParticle) (Erm : ℝ)
    (h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M : ℝ) (hM : 0 ≤ M) : ℝ :=
  boxProj M hM
    ((strategyTwoNumR pm Erm h αr βr rBar0 rHat + strategyTwoNumV pm Erm h αv βv vrBar0 vrHat) /
      (γ + strategyTwoDenR pm h αr βr + strategyTwoDenV pm h αv βv))

/-- Counterexample to the sign in `eq:Bk_strategy1_h` (`book_chapter_plasmi.tex:318`):
for a single particle in `C = {()}` with `r = 1 > 0`, `θ = 0`, `v_r = 1`, `v_θ = 1`, `E_r = 0`,
`h = 1`, `α_v = 1`, `β_v = α_r = β_r = 0`, `γ = 1`, `v̂_r = 0`, and `M = 10`, the signed control
`strategyOneControlExact = -1` achieves cost `1`, whereas `strategyOnePaperControl = +1` gives
cost `5`. -/
theorem erratum_prop1_sign_counterexample :
    let C : Finset Unit := {()}
    let p : Unit → PolarParticle := fun _ ↦ ⟨1, 0, 1, 1⟩
    let Er : Unit → ℝ := fun _ ↦ 0
    let hM : (0 : ℝ) ≤ 10 := by norm_num
    let bExact := strategyOneControlExact C p Er 1 1 0 0 0 1 0 1 10 hM
    let bPaper := strategyOnePaperControl C p Er 1 1 0 0 0 1 0 1 10 hM
    bExact = -1 ∧ bPaper = 1 ∧
      strategyOneCostScaled C p Er 1 1 0 0 0 1 0 1 bExact <
        strategyOneCostScaled C p Er 1 1 0 0 0 1 0 1 bPaper := by
  dsimp only
  have hExact :
      strategyOneControlExact ({()} : Finset Unit) (fun _ ↦ ⟨1, 0, 1, 1⟩) (fun _ ↦ 0)
        1 1 0 0 0 1 0 1 10 (by norm_num) = -1 := by
    rw [strategyOneControlExact_def, strategyOneNumVExact_def, strategyOneNumRExact_def,
      strategyOneDenVExact_def, strategyOneDenRExact_def]
    simp only [explicitVrDrift_def, cellMean_def, Finset.card_singleton, Nat.cast_one,
      Finset.sum_singleton]
    rw [← boxProj_of_mem (by norm_num)
      (show (-1 : ℝ) ∈ Set.Icc (-10) 10 by constructor <;> norm_num)]
    exact congrArg (boxProj 10 _) (by norm_num)
  have hPaper :
      strategyOnePaperControl ({()} : Finset Unit) (fun _ ↦ ⟨1, 0, 1, 1⟩) (fun _ ↦ 0)
        1 1 0 0 0 1 0 1 10 (by norm_num) = 1 := by
    dsimp only [strategyOnePaperControl]
    rw [strategyOneNumVPaper_def, strategyOneNumRPaper_def,
      strategyOneDenVPaper_def, strategyOneDenRPaper_def]
    simp only [cellMean_def, Finset.card_singleton, Nat.cast_one, Finset.sum_singleton]
    rw [← boxProj_of_mem (by norm_num)
      (show (1 : ℝ) ∈ Set.Icc (-10) 10 by constructor <;> norm_num)]
    exact congrArg (boxProj 10 _) (by norm_num)
  refine ⟨hExact, hPaper, ?_⟩
  rw [hExact, hPaper, strategyOneCostScaled_def, strategyOneCostScaled_def]
  simp only [explicitVrDrift_def, cellMean_def, Finset.card_singleton, Nat.cast_one,
    Finset.sum_singleton]
  norm_num

/-- Counterexample to the cell-mean denominator `𝒮_{v,k}^{N,n}` in `eq:terms_in_B`
(`book_chapter_plasmi.tex:327`) for multi-particle cells: on `C = {false, true}` with
`p false = ⟨1, 0, 1, 1⟩`, `p true = ⟨1, 0, -1, -1⟩`, `E_r = 0`, `h = 1`, `β_v = 2`, `γ = 1`, and
`M = 10`, we have `v̄_{θ,k}^n = 0` so `strategyOneDenVPaper = 0` (giving signed paper control `-2`
with cost `4`), whereas `strategyOneControlExact = -2 / 3` achieves the strict minimum
cost `4 / 3`. -/
theorem erratum_prop1_cell_variance_counterexample :
    let C : Finset Bool := Finset.univ
    let p : Bool → PolarParticle := fun b ↦ if b then ⟨1, 0, -1, -1⟩ else ⟨1, 0, 1, 1⟩
    let Er : Bool → ℝ := fun _ ↦ 0
    let hM : (0 : ℝ) ≤ 10 := by norm_num
    let bExact := strategyOneControlExact C p Er 1 0 2 0 0 1 0 1 10 hM
    let bSignedPaper := boxProj 10 hM
      (-(strategyOneNumVPaper C p Er 1 0 2 0 + strategyOneNumRPaper C p Er 1 0 0 1) /
        (1 + strategyOneDenVPaper C p 1 0 2 + strategyOneDenRPaper C p 1 0 0))
    bExact = -2 / 3 ∧ bSignedPaper = -2 ∧
      strategyOneCostScaled C p Er 1 0 2 0 0 1 0 1 bExact <
        strategyOneCostScaled C p Er 1 0 2 0 0 1 0 1 bSignedPaper := by
  dsimp only
  have hExact :
      strategyOneControlExact (Finset.univ : Finset Bool)
        (fun b ↦ if b then ⟨1, 0, -1, -1⟩ else ⟨1, 0, 1, 1⟩) (fun _ ↦ 0)
        1 0 2 0 0 1 0 1 10 (by norm_num) = -2 / 3 := by
    rw [strategyOneControlExact_def, strategyOneNumVExact_def, strategyOneNumRExact_def,
      strategyOneDenVExact_def, strategyOneDenRExact_def]
    simp only [explicitVrDrift_def, cellMean_def, Fintype.sum_bool, Finset.card_univ,
      Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte]
    rw [← boxProj_of_mem (by norm_num)
      (show (-2 / 3 : ℝ) ∈ Set.Icc (-10) 10 by constructor <;> norm_num)]
    exact congrArg (boxProj 10 _) (by norm_num)
  have hPaper :
      boxProj 10 (by norm_num)
        (-(strategyOneNumVPaper (Finset.univ : Finset Bool)
            (fun b ↦ if b then ⟨1, 0, -1, -1⟩ else ⟨1, 0, 1, 1⟩) (fun _ ↦ 0) 1 0 2 0 +
          strategyOneNumRPaper (Finset.univ : Finset Bool)
            (fun b ↦ if b then ⟨1, 0, -1, -1⟩ else ⟨1, 0, 1, 1⟩) (fun _ ↦ 0) 1 0 0 1) /
          (1 + strategyOneDenVPaper (Finset.univ : Finset Bool)
            (fun b ↦ if b then ⟨1, 0, -1, -1⟩ else ⟨1, 0, 1, 1⟩) 1 0 2 +
          strategyOneDenRPaper (Finset.univ : Finset Bool)
            (fun b ↦ if b then ⟨1, 0, -1, -1⟩ else ⟨1, 0, 1, 1⟩) 1 0 0)) = -2 := by
    rw [strategyOneNumVPaper_def, strategyOneNumRPaper_def,
      strategyOneDenVPaper_def, strategyOneDenRPaper_def]
    simp only [cellMean_def, Fintype.sum_bool, Finset.card_univ, Fintype.card_bool,
      Nat.cast_ofNat, ↓reduceIte]
    rw [← boxProj_of_mem (by norm_num)
      (show (-2 : ℝ) ∈ Set.Icc (-10) 10 by constructor <;> norm_num)]
    exact congrArg (boxProj 10 _) (by norm_num)
  refine ⟨hExact, hPaper, ?_⟩
  rw [hExact, hPaper, strategyOneCostScaled_def, strategyOneCostScaled_def]
  simp only [explicitVrDrift_def, cellMean_def, Fintype.sum_bool, Finset.card_univ,
    Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte]
  norm_num

/-- Counterexample to the sign in `eq:Bk_strategy2_h` (`book_chapter_plasmi.tex:381`):
for `pm = ⟨1, 0, 1, 1⟩`, `Erm = 0`, `h = 1`, `α_v = 1`, `β_v = α_r = β_r = 0`, `γ = 1`, `v̂_r = 0`,
and `M = 10`, `strategyTwoControl = -1` achieves cost `1`, whereas `strategyTwoPaperControl = +1`
gives cost `5`. -/
theorem erratum_prop2_sign_counterexample :
    let pm : PolarParticle := ⟨1, 0, 1, 1⟩
    let hM : (0 : ℝ) ≤ 10 := by norm_num
    let bExact := strategyTwoControl pm 0 1 1 0 0 0 1 1 1 0 1 10 hM
    let bPaper := strategyTwoPaperControl pm 0 1 1 0 0 0 1 1 1 0 1 10 hM
    bExact = -1 ∧ bPaper = 1 ∧
      strategyTwoParticleCostScaled pm 0 1 1 0 0 0 1 1 1 0 1 bExact <
        strategyTwoParticleCostScaled pm 0 1 1 0 0 0 1 1 1 0 1 bPaper := by
  dsimp only
  have hExact :
      strategyTwoControl ⟨1, 0, 1, 1⟩ 0 1 1 0 0 0 1 1 1 0 1 10 (by norm_num) = -1 := by
    rw [strategyTwoControl_def, strategyTwoNumR_def, strategyTwoNumV_def,
      strategyTwoDenR_def, strategyTwoDenV_def]
    simp only [explicitVrDrift_def]
    rw [← boxProj_of_mem (by norm_num)
      (show (-1 : ℝ) ∈ Set.Icc (-10) 10 by constructor <;> norm_num)]
    exact congrArg (boxProj 10 _) (by norm_num)
  have hPaper :
      strategyTwoPaperControl ⟨1, 0, 1, 1⟩ 0 1 1 0 0 0 1 1 1 0 1 10 (by norm_num) = 1 := by
    dsimp only [strategyTwoPaperControl]
    rw [strategyTwoNumR_def, strategyTwoNumV_def, strategyTwoDenR_def, strategyTwoDenV_def]
    simp only [explicitVrDrift_def]
    rw [← boxProj_of_mem (by norm_num)
      (show (1 : ℝ) ∈ Set.Icc (-10) 10 by constructor <;> norm_num)]
    exact congrArg (boxProj 10 _) (by norm_num)
  refine ⟨hExact, hPaper, ?_⟩
  rw [hExact, hPaper]
  rw [strategyTwoParticleCostScaled_def, strategyTwoParticleCostScaled_def]
  simp only [explicitVrDrift_def]
  norm_num

/-- Counterexample to the sign of the second component in the centrifugal/Coriolis vector
`(v_θ / r) (v_θ, v_r)^⊤` printed in `eq:vlasov_poisson` (`book_chapter_plasmi.tex:172-176`) and
retained in `eq:explicit_dinamics` (`book_chapter_plasmi.tex:287`): at `r = 1 > 0`, `θ = 0`,
`v_r = 1 ≠ 0`, `v_θ = 1 ≠ 0` with `E_r = E_θ = B = 0`, the characteristic acceleration
`polarCharacteristicRHS 0 0 0 ⟨1, 0, 1, 1⟩` (`eq:char_curves_polar`,
`book_chapter_plasmi.tex:228-229`) has `(v̇_r, v̇_θ) = (1, -1)` (matching zero Cartesian
acceleration via `polarVel_lorentz_eq`), whereas the printed vector `(v_θ^2 / r, v_θ v_r / r)`
evaluates to `(1, 1) ≠ (1, -1)`. -/
theorem erratum_vlasov_coriolis_sign_counterexample :
    let p : PolarParticle := ⟨1, 0, 1, 1⟩
    let rhs := polarCharacteristicRHS 0 0 0 p
    let printedDrift : ℝ × ℝ := (p.vθ ^ 2 / p.r, p.vθ * p.vr / p.r)
    (rhs.vr, rhs.vθ) = (1, -1) ∧ printedDrift = (1, 1) ∧ (rhs.vr, rhs.vθ) ≠ printedDrift := by
  dsimp only
  rw [polarCharacteristicRHS_def]
  norm_num

/-- Literal predictive step printed in `eq:explicit_dinamics` (`book_chapter_plasmi.tex:284-287`),
omitting the time-step factor `h` on the magnetic force terms `± v B` (and retaining the printed `+`
Coriolis sign in `vθ1`). -/
noncomputable def explicitPredictiveStepPaper (h Er Eθ B : ℝ) (p : PolarParticle) :
    PolarParticle :=
  let vr1 := p.vr + h * (p.vθ ^ 2 / p.r) + p.vθ * B + h * Er
  let vθ1 := p.vθ + h * (p.vθ * p.vr / p.r) - p.vr * B + h * Eθ
  let r1 := p.r + h * vr1
  let θ1 := p.θ + h * (vθ1 / r1)
  ⟨r1, θ1, vr1, vθ1⟩

/-- Single-particle Strategy Two cost functional (`eq:J_discr_strategy2` under `eq:scaling_new`)
evaluated along the literal `eq:explicit_dinamics` update `explicitPredictiveStepPaper`
(omitting the factor `h` on `v_θ u`). -/
noncomputable def strategyTwoParticleCostScaledPaperDyn (pm : PolarParticle) (Erm : ℝ)
    (h αv βv αr βr γ vrBar0 rBar0 vrHat rHat u : ℝ) : ℝ :=
  let p1 := explicitPredictiveStepPaper h Erm 0 u pm
  (αr / 2) * (p1.r - rHat) ^ 2 +
    (βr / 2) * (p1.r - rBar0) ^ 2 +
    (h * αv / 2) * (p1.vr - vrHat) ^ 2 +
    (h * βv / 2) * (p1.vr - vrBar0) ^ 2 +
    (h ^ 2 * γ / 2) * u ^ 2

theorem strategyTwoParticleCostScaledPaperDyn_def (pm : PolarParticle) (Erm : ℝ)
    (h αv βv αr βr γ vrBar0 rBar0 vrHat rHat u : ℝ) :
    strategyTwoParticleCostScaledPaperDyn pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat u =
      let vr1 := explicitVrDrift h Erm pm + pm.vθ * u
      let r1 := pm.r + h * vr1
      (αr / 2) * (r1 - rHat) ^ 2 +
        (βr / 2) * (r1 - rBar0) ^ 2 +
        (h * αv / 2) * (vr1 - vrHat) ^ 2 +
        (h * βv / 2) * (vr1 - vrBar0) ^ 2 +
        (h ^ 2 * γ / 2) * u ^ 2 := by
  dsimp only [strategyTwoParticleCostScaledPaperDyn, explicitPredictiveStepPaper]
  rw [explicitVrDrift_def]
  ring_nf

/-- Exact box-projected minimizer of `strategyTwoParticleCostScaledPaperDyn` over `[-M, M]`:
omitting `h` on `v_θ u` replaces the consistent denominator
`γ + h(α_v+β_v)v_θ^2 + h^2(α_r+β_r)v_θ^2` with `h γ + (α_v+β_v)v_θ^2 + h(α_r+β_r)v_θ^2`. -/
noncomputable def strategyTwoControlPaperDyn (pm : PolarParticle) (Erm : ℝ)
    (h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M : ℝ) (hM : 0 ≤ M) : ℝ :=
  boxProj M hM
    (-(strategyTwoNumR pm Erm h αr βr rBar0 rHat + strategyTwoNumV pm Erm h αv βv vrBar0 vrHat) /
      (h * γ + (αv + βv) * pm.vθ ^ 2 + h * (αr + βr) * pm.vθ ^ 2))

theorem strategyTwoControlPaperDyn_def (pm : PolarParticle) (Erm : ℝ)
    (h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M : ℝ) (hM : 0 ≤ M) :
    strategyTwoControlPaperDyn pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M hM =
      boxProj M hM
        (-(strategyTwoNumR pm Erm h αr βr rBar0 rHat +
            strategyTwoNumV pm Erm h αv βv vrBar0 vrHat) /
          (h * γ + (αv + βv) * pm.vθ ^ 2 + h * (αr + βr) * pm.vθ ^ 2)) := by
  rfl

/-- Exact quadratic expansion of `strategyTwoParticleCostScaledPaperDyn` in `u`. -/
theorem strategyTwoParticleCostScaledPaperDyn_eq_quadratic (pm : PolarParticle) (Erm : ℝ)
    (h αv βv αr βr γ vrBar0 rBar0 vrHat rHat : ℝ) :
    ∃ D : ℝ, ∀ u : ℝ,
      strategyTwoParticleCostScaledPaperDyn pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat u =
        (1 / 2) *
            (h * (h * γ + (αv + βv) * pm.vθ ^ 2 + h * (αr + βr) * pm.vθ ^ 2)) * u ^ 2 +
          (h * (strategyTwoNumR pm Erm h αr βr rBar0 rHat +
            strategyTwoNumV pm Erm h αv βv vrBar0 vrHat)) * u +
          D := by
  let am := explicitVrDrift h Erm pm
  refine ⟨(αr / 2) * (pm.r + h * am - rHat) ^ 2 +
    (βr / 2) * (pm.r + h * am - rBar0) ^ 2 +
    (h * αv / 2) * (am - vrHat) ^ 2 +
    (h * βv / 2) * (am - vrBar0) ^ 2, fun u ↦ ?_⟩
  rw [strategyTwoParticleCostScaledPaperDyn_def, strategyTwoNumR_def, strategyTwoNumV_def]
  dsimp only [am]
  ring

/-- Global optimality of `strategyTwoControlPaperDyn` for `strategyTwoParticleCostScaledPaperDyn`
over `Set.Icc (-M) M`. -/
theorem strategyTwoParticleCostScaledPaperDyn_isMinOn (pm : PolarParticle) (Erm : ℝ)
    {h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M : ℝ}
    (hh : 0 < h) (hγ : 0 < γ)
    (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hαr : 0 ≤ αr) (hβr : 0 ≤ βr) (hM : 0 ≤ M) :
    IsMinOn (strategyTwoParticleCostScaledPaperDyn pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat)
      (Set.Icc (-M) M)
      (strategyTwoControlPaperDyn pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat M hM) := by
  intro u hu
  obtain ⟨D, hq⟩ := strategyTwoParticleCostScaledPaperDyn_eq_quadratic
    pm Erm h αv βv αr βr γ vrBar0 rBar0 vrHat rHat
  have hA :
      0 < h * (h * γ + (αv + βv) * pm.vθ ^ 2 + h * (αr + βr) * pm.vθ ^ 2) := by
    have h1 : 0 ≤ (αv + βv) * pm.vθ ^ 2 := by positivity
    have h2 : 0 ≤ h * (αr + βr) * pm.vθ ^ 2 := by positivity
    have h3 : 0 < h * γ := mul_pos hh hγ
    nlinarith
  have hmin := isMinOn_quadratic_boxProj
    (C := h * (strategyTwoNumR pm Erm h αr βr rBar0 rHat +
      strategyTwoNumV pm Erm h αv βv vrBar0 vrHat))
    (D := D) hA hM hu
  have hratio :
      -(h * (strategyTwoNumR pm Erm h αr βr rBar0 rHat +
          strategyTwoNumV pm Erm h αv βv vrBar0 vrHat)) /
        (h * (h * γ + (αv + βv) * pm.vθ ^ 2 + h * (αr + βr) * pm.vθ ^ 2)) =
      -(strategyTwoNumR pm Erm h αr βr rBar0 rHat + strategyTwoNumV pm Erm h αv βv vrBar0 vrHat) /
        (h * γ + (αv + βv) * pm.vθ ^ 2 + h * (αr + βr) * pm.vθ ^ 2) := by
    have hh_ne : h ≠ 0 := hh.ne'
    calc
      -(h * (strategyTwoNumR pm Erm h αr βr rBar0 rHat +
          strategyTwoNumV pm Erm h αv βv vrBar0 vrHat)) /
        (h * (h * γ + (αv + βv) * pm.vθ ^ 2 + h * (αr + βr) * pm.vθ ^ 2))
          = (h * -(strategyTwoNumR pm Erm h αr βr rBar0 rHat +
              strategyTwoNumV pm Erm h αv βv vrBar0 vrHat)) /
            (h * (h * γ + (αv + βv) * pm.vθ ^ 2 + h * (αr + βr) * pm.vθ ^ 2)) := by
            ring
      _ = -(strategyTwoNumR pm Erm h αr βr rBar0 rHat +
            strategyTwoNumV pm Erm h αv βv vrBar0 vrHat) /
          (h * γ + (αv + βv) * pm.vθ ^ 2 + h * (αr + βr) * pm.vθ ^ 2) :=
            mul_div_mul_left _ _ hh_ne
  dsimp only [strategyTwoControlPaperDyn]
  rw [← hratio]
  simpa only [← hq] using hmin

/-- Counterexample showing that omitting the time step `h` on `v_{θ_m}^n B_k` in
`eq:explicit_dinamics` (`book_chapter_plasmi.tex:286`) under the rescaling `eq:scaling_new`
(`α_r ↦ α_r / h`, `β_r ↦ β_r / h`, `γ ↦ γ h`) shifts the denominator of the minimizer from
`γ + h(α_v + β_v)v_θ^2 + h^2(α_r + β_r)v_θ^2` to `h γ + (α_v + β_v)v_θ^2 + h(α_r + β_r)v_θ^2`:
at `h = 1 / 2`, `r = 1`, `v_r = 0`, `v_θ = 1`, `α_v = 1`, `γ = 2`, `v̂_r = 1`, `M = 10`, the
consistent Euler minimizer `strategyTwoControl = 1 / 5` strictly beats the unscaled-step minimizer
`strategyTwoControlPaperDyn = 1 / 4` on the consistent objective (`1 / 20 < 13 / 256`), whereas
`1 / 4` minimizes `strategyTwoParticleCostScaledPaperDyn` (`1 / 32 < 13 / 400`). -/
theorem erratum_explicit_dynamics_step_factor :
    let pm : PolarParticle := ⟨1, 0, 0, 1⟩
    let hM : (0 : ℝ) ≤ 10 := by norm_num
    let bConsistent := strategyTwoControl pm 0 (1 / 2) 1 0 0 0 2 0 1 1 1 10 hM
    let bUnscaledStep := strategyTwoControlPaperDyn pm 0 (1 / 2) 1 0 0 0 2 0 1 1 1 10 hM
    bConsistent = 1 / 5 ∧ bUnscaledStep = 1 / 4 ∧ bConsistent ≠ bUnscaledStep ∧
      strategyTwoParticleCostScaled pm 0 (1 / 2) 1 0 0 0 2 0 1 1 1 bConsistent <
        strategyTwoParticleCostScaled pm 0 (1 / 2) 1 0 0 0 2 0 1 1 1 bUnscaledStep ∧
      strategyTwoParticleCostScaledPaperDyn pm 0 (1 / 2) 1 0 0 0 2 0 1 1 1 bUnscaledStep <
        strategyTwoParticleCostScaledPaperDyn pm 0 (1 / 2) 1 0 0 0 2 0 1 1 1 bConsistent := by
  dsimp only
  have hCons :
      strategyTwoControl ⟨1, 0, 0, 1⟩ 0 (1 / 2) 1 0 0 0 2 0 1 1 1 10 (by norm_num) = 1 / 5 := by
    rw [strategyTwoControl_def, strategyTwoNumR_def, strategyTwoNumV_def,
      strategyTwoDenR_def, strategyTwoDenV_def]
    simp only [explicitVrDrift_def]
    rw [← boxProj_of_mem (by norm_num)
      (show (1 / 5 : ℝ) ∈ Set.Icc (-10) 10 by constructor <;> norm_num)]
    exact congrArg (boxProj 10 _) (by norm_num)
  have hUnsc :
      strategyTwoControlPaperDyn ⟨1, 0, 0, 1⟩ 0 (1 / 2) 1 0 0 0 2 0 1 1 1 10 (by norm_num) =
        1 / 4 := by
    rw [strategyTwoControlPaperDyn_def, strategyTwoNumR_def, strategyTwoNumV_def]
    simp only [explicitVrDrift_def]
    rw [← boxProj_of_mem (by norm_num)
      (show (1 / 4 : ℝ) ∈ Set.Icc (-10) 10 by constructor <;> norm_num)]
    exact congrArg (boxProj 10 _) (by norm_num)
  refine ⟨hCons, hUnsc, ?_, ?_, ?_⟩
  · rw [hCons, hUnsc]
    norm_num
  · rw [hCons, hUnsc, strategyTwoParticleCostScaled_def, strategyTwoParticleCostScaled_def]
    simp only [explicitVrDrift_def]
    norm_num
  · rw [hCons, hUnsc, strategyTwoParticleCostScaledPaperDyn_def,
      strategyTwoParticleCostScaledPaperDyn_def]
    simp only [explicitVrDrift_def]
    norm_num

attribute [nolint defsWithUnderscore]
  strategyOnePaperControl strategyTwoPaperControl explicitPredictiveStepPaper
  strategyTwoParticleCostScaledPaperDyn strategyTwoControlPaperDyn

end Papers.arxiv_2511_10214
end
