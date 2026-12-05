module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federica Ferrarese, "Control strategies for
   magnetized plasma: a polar coordinates framework", arXiv:2511.10214 (v1),
   https://arxiv.org/abs/2511.10214. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10214.StrategyOne
public import Papers.arxiv_2511_10214.StrategyTwo

/-!
# Source Statement Discrepancies and Counterexamples (`arXiv:2511.10214v1`)

Provides self-contained, compiling counterexamples on genuine non-degenerate plasma configurations
(strictly positive radial coordinates `r > 0`, nonzero angular velocities `v_θ ≠ 0`, positive
step size `h > 0`, positive regularization `γ > 0`, and interior control bounds `M > 0`) for the
discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

* `strategyOnePaperControl`: Literal formula of `eq:Bk_strategy1_h` (`book_chapter_plasmi.tex:318`)
  without the minus sign and using `strategyOneDenVPaper` / `strategyOneDenRPaper`.
* `strategyTwoPaperControl`: Literal formula of `eq:Bk_strategy2_h` (`book_chapter_plasmi.tex:381`)
  without the minus sign.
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
  `eq:vlasov_poisson` (`book_chapter_plasmi.tex:172-176`) vs `eq:char_curves_polar`
  (`book_chapter_plasmi.tex:228-229`).
* `erratum_explicit_dynamics_step_factor`: Non-degenerate configuration (`h = 1 / 2`, `r = 1`,
  `v_r = 0`, `v_θ = 1`, `α_v = 1`, `γ = 1`, `v̂_r = 1`) showing that omitting `h` on `v_θ B_k` in
  `eq:explicit_dinamics` (`book_chapter_plasmi.tex:286`) under `eq:scaling` shifts the denominator
  by a factor of `h`.

## Source correspondence

* `prop:istctrl_1`, `eq:Bk_strategy1_h`, `eq:terms_in_B` (`book_chapter_plasmi.tex:311-331`):
  `strategyOnePaperControl`, `erratum_prop1_sign_counterexample`,
  `erratum_prop1_cell_variance_counterexample`.
* `prop:istctrl_2`, `eq:Bk_strategy2_h` (`book_chapter_plasmi.tex:374-393`):
  `strategyTwoPaperControl`, `erratum_prop2_sign_counterexample`.
* `eq:vlasov_poisson` vs `eq:char_curves_polar` (`book_chapter_plasmi.tex:172-176, 228-229`):
  `erratum_vlasov_coriolis_sign_counterexample`.
* `eq:explicit_dinamics` vs `eq:scaling`, `eq:terms_in_B` (`book_chapter_plasmi.tex:286, 314, 327`):
  `erratum_explicit_dynamics_step_factor`.
-/

@[expose] public section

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
`(v_θ / r) (v_θ, v_r)^⊤` printed in `eq:vlasov_poisson` (`book_chapter_plasmi.tex:172-176`):
at `r = 1 > 0`, `θ = 0`, `v_r = 1 ≠ 0`, `v_θ = 1 ≠ 0` with `E_r = E_θ = B = 0`, the characteristic
acceleration `polarCharacteristicRHS 0 0 0 ⟨1, 0, 1, 1⟩` (`eq:char_curves_polar`,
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

/-- Counterexample showing that omitting the time step `h` on `v_{θ_m}^n B_k` in
`eq:explicit_dinamics` (`book_chapter_plasmi.tex:286`) under the rescaling `eq:scaling`
(`α_r ↦ α_r / h`, `β_r ↦ β_r / h`, `γ ↦ γ h`) produces an unscaled `O(1)` velocity term
`h α_v v_θ^2` instead of `h^2 α_v v_θ^2` in the quadratic coefficient: at `h = 1 / 2`, `r = 1`,
`v_r = 0`, `v_θ = 1`, `α_v = 1`, `γ = 1`, `v̂_r = 1`, the consistent Euler step achieves strict
minimum cost `1 / 24` at `B^* = 1 / 3`, whereas omitting `h` on `v_θ B` gives a strictly higher
cost `11 / 256` at `B = 1 / 4`. -/
theorem erratum_explicit_dynamics_step_factor :
    let pm : PolarParticle := ⟨1, 0, 0, 1⟩
    let hM : (0 : ℝ) ≤ 10 := by norm_num
    let bConsistent := strategyTwoControl pm 0 (1 / 2) 1 0 0 0 1 0 1 1 1 10 hM
    let bUnscaledStep : ℝ := 1 / 4
    bConsistent = 1 / 3 ∧
      strategyTwoParticleCostScaled pm 0 (1 / 2) 1 0 0 0 1 0 1 1 1 bConsistent <
        strategyTwoParticleCostScaled pm 0 (1 / 2) 1 0 0 0 1 0 1 1 1 bUnscaledStep := by
  dsimp only
  have hCons :
      strategyTwoControl ⟨1, 0, 0, 1⟩ 0 (1 / 2) 1 0 0 0 1 0 1 1 1 10 (by norm_num) = 1 / 3 := by
    rw [strategyTwoControl_def, strategyTwoNumR_def, strategyTwoNumV_def,
      strategyTwoDenR_def, strategyTwoDenV_def]
    simp only [explicitVrDrift_def]
    rw [← boxProj_of_mem (by norm_num)
      (show (1 / 3 : ℝ) ∈ Set.Icc (-10) 10 by constructor <;> norm_num)]
    exact congrArg (boxProj 10 _) (by norm_num)
  refine ⟨hCons, ?_⟩
  rw [hCons]
  rw [strategyTwoParticleCostScaled_def, strategyTwoParticleCostScaled_def]
  simp only [explicitVrDrift_def]
  norm_num

end Papers.arxiv_2511_10214
end
