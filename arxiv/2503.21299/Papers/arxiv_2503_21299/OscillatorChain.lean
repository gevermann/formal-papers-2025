module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ronald Mickens and Talitha Washington, "Microscopic limits of PDEs modeling macroscopic heat
conduction", arXiv:2503.21299, https://arxiv.org/abs/2503.21299. Original paper copyright (c)
2025 Ronald Mickens and Talitha Washington, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2503_21299.MicroscopicLimits

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Semi-Discrete Wave Equation, Coupled Harmonic Oscillators, and Bidirectional Synthesis

Complete formalization of Section 5 and Figure `\ref{fig1}` of Ronald Mickens and Talitha
Washington, *Microscopic limits of PDEs modeling macroscopic heat conduction* (`arXiv:2503.21299`),
connecting the 1D linear wave PDE `u_{tt} = c^2 u_{xx}` to an infinite chain of coupled linear
harmonic oscillators `M d^2 u_m / dt^2 = k ((u_{m+1} - u_m) - (u_m - u_{m-1}))` with spring
constant `k = M c^2 / (Δx)^2`, together with a unified synthesis of the bidirectional microscopic
↔ macroscopic correspondences across all four PDE models in the paper.

## Main declarations

- **Semi-discrete lattice sampling and coupled harmonic oscillator chain**:
  `Papers.arxiv_2503_21299.semiDiscreteSample`,
  `Papers.arxiv_2503_21299.semiDiscreteSample_def`,
  `Papers.arxiv_2503_21299.semiDiscreteSample_apply`,
  `Papers.arxiv_2503_21299.IsSemiDiscreteWave`,
  `Papers.arxiv_2503_21299.isSemiDiscreteWave_iff`,
  `Papers.arxiv_2503_21299.IsHarmonicOscillatorChain`,
  `Papers.arxiv_2503_21299.isHarmonicOscillatorChain_iff`,
  `Papers.arxiv_2503_21299.isHarmonicOscillatorChain_iff_semiDiscreteWave`,
  `Papers.arxiv_2503_21299.tendsto_semiDiscreteWave_rhs_of_isWaveSolution`,
  `Papers.arxiv_2503_21299.isWaveSolution_of_harmonicOscillatorChain_limit`,
  `Papers.arxiv_2503_21299.isHarmonicOscillatorChain_normalMode`,
  `Papers.arxiv_2503_21299.erratum_eq5pt4_missing_parentheses`.
- **Unified bidirectional MIL ↔ MAL synthesis (Figure `\ref{fig1}`)**:
  `Papers.arxiv_2503_21299.bidirectional_mil_mal_heat_and_wave`.

## Source correspondence

`maina.tex`:
- Section 5, Eqs. `\label{5pt1}`, `\label{5pt3}`:
  `semiDiscreteSample`, `IsSemiDiscreteWave`, `tendsto_semiDiscreteWave_rhs_of_isWaveSolution`.
- Section 5, Eqs. `\label{5pt4}`, `\label{5pt5}`:
  `IsHarmonicOscillatorChain`, `isHarmonicOscillatorChain_iff_semiDiscreteWave`,
  `isWaveSolution_of_harmonicOscillatorChain_limit`, `isHarmonicOscillatorChain_normalMode`,
  `erratum_eq5pt4_missing_parentheses`.
- Figure `\label{fig1}` and Sections 2–5 synthesis:
  `bidirectional_mil_mal_heat_and_wave`.

## Formalization Notes

See `README.md#formalization-notes` (Item 3):
- Eq. `\label{5pt4}` (`maina.tex`, line 378) omits outer grouping parentheses around
  `(u_{m+1} - u_m) - (u_m - u_{m-1})`, printing `k (u_{m+1} - u_m) - (u_m - u_{m-1})` instead of
  `k ((u_{m+1} - u_m) - (u_m - u_{m-1}))`; formalized in `erratum_eq5pt4_missing_parentheses`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2503_21299

/-! ### 1. Semi-Discrete Wave ODE and Coupled Harmonic Oscillator Chain -/

section OscillatorChain

/-- Semi-discrete spatial lattice sampling `u_m(t) = u(Δx · m, t)` of a continuum field
`u : ℝ × ℝ → ℝ` at lattice site `m : ℤ` and continuous time `t : ℝ` (Eq. `\label{5pt2}`). -/
def semiDiscreteSample (Δx : ℝ) (u : ℝ × ℝ → ℝ) (m : ℤ) (t : ℝ) : ℝ :=
  u (Δx * m, t)

/-- Definitional expansion of `semiDiscreteSample`. -/
theorem semiDiscreteSample_def (Δx : ℝ) (u : ℝ × ℝ → ℝ) (m : ℤ) (t : ℝ) :
    semiDiscreteSample Δx u m t = u (Δx * m, t) := by rfl

@[simp, grind =] theorem semiDiscreteSample_apply (Δx : ℝ) (u : ℝ × ℝ → ℝ) (m : ℤ) (t : ℝ) :
    semiDiscreteSample Δx u m t = u (Δx * m, t) := by rfl

/-- Predicate stating that a spatially discrete, continuous-time lattice family `w : ℤ → ℝ → ℝ`
satisfies the semi-discrete 1D wave ODE
`d^2 w_m / dt^2 = (c^2 / (Δx)^2) (w_{m+1} - 2 w_m + w_{m-1})` (Eq. `\label{5pt3}`). -/
def IsSemiDiscreteWave (c Δx : ℝ) (w : ℤ → ℝ → ℝ) : Prop :=
  (∀ m, ContDiff ℝ 2 (w m)) ∧
    ∀ m t, iteratedDeriv 2 (w m) t =
      (c ^ 2 / Δx ^ 2) * (w (m + 1) t - 2 * w m t + w (m - 1) t)

/-- Definitional expansion of `IsSemiDiscreteWave`. -/
theorem isSemiDiscreteWave_def (c Δx : ℝ) (w : ℤ → ℝ → ℝ) :
    IsSemiDiscreteWave c Δx w =
      ((∀ m, ContDiff ℝ 2 (w m)) ∧
        ∀ m t, iteratedDeriv 2 (w m) t =
          (c ^ 2 / Δx ^ 2) * (w (m + 1) t - 2 * w m t + w (m - 1) t)) := by rfl

@[simp, grind =] theorem isSemiDiscreteWave_iff (c Δx : ℝ) (w : ℤ → ℝ → ℝ) :
    IsSemiDiscreteWave c Δx w ↔
      (∀ m, ContDiff ℝ 2 (w m)) ∧
        ∀ m t, iteratedDeriv 2 (w m) t =
          (c ^ 2 / Δx ^ 2) * (w (m + 1) t - 2 * w m t + w (m - 1) t) := by rfl

/-- Predicate stating that `w : ℤ → ℝ → ℝ` satisfies the infinite coupled linear harmonic
oscillator chain ODE `M d^2 w_m / dt^2 = k ((w_{m+1} - w_m) - (w_m - w_{m-1}))` with particle mass
`M` and nearest-neighbor spring constant `k` (repaired Eq. `\label{5pt4}`). -/
def IsHarmonicOscillatorChain (M k : ℝ) (w : ℤ → ℝ → ℝ) : Prop :=
  (∀ m, ContDiff ℝ 2 (w m)) ∧
    ∀ m t, M * iteratedDeriv 2 (w m) t =
      k * ((w (m + 1) t - w m t) - (w m t - w (m - 1) t))

/-- Definitional expansion of `IsHarmonicOscillatorChain`. -/
theorem isHarmonicOscillatorChain_def (M k : ℝ) (w : ℤ → ℝ → ℝ) :
    IsHarmonicOscillatorChain M k w =
      ((∀ m, ContDiff ℝ 2 (w m)) ∧
        ∀ m t, M * iteratedDeriv 2 (w m) t =
          k * ((w (m + 1) t - w m t) - (w m t - w (m - 1) t))) := by rfl

@[simp, grind =] theorem isHarmonicOscillatorChain_iff (M k : ℝ) (w : ℤ → ℝ → ℝ) :
    IsHarmonicOscillatorChain M k w ↔
      (∀ m, ContDiff ℝ 2 (w m)) ∧
        ∀ m t, M * iteratedDeriv 2 (w m) t =
          k * ((w (m + 1) t - w m t) - (w m t - w (m - 1) t)) := by rfl

/-- Equivalence between the coupled harmonic oscillator chain `IsHarmonicOscillatorChain M k w` with
spring constant `k = M c^2 / (Δx)^2` (Eq. `\label{5pt5}`) and the semi-discrete wave equation
`IsSemiDiscreteWave c Δx w` (Eq. `\label{5pt3}`) for nonzero mass `M ≠ 0`. -/
theorem isHarmonicOscillatorChain_iff_semiDiscreteWave {M c Δx : ℝ} (hM : M ≠ 0)
    (w : ℤ → ℝ → ℝ) :
    IsHarmonicOscillatorChain M ((M * c ^ 2) / Δx ^ 2) w ↔ IsSemiDiscreteWave c Δx w := by
  simp only [isHarmonicOscillatorChain_iff, isSemiDiscreteWave_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun m t ↦ ?_
  have hrhs : ((M * c ^ 2) / Δx ^ 2) * ((w (m + 1) t - w m t) - (w m t - w (m - 1) t)) =
      M * ((c ^ 2 / Δx ^ 2) * (w (m + 1) t - 2 * w m t + w (m - 1) t)) := by ring
  rw [hrhs, mul_right_inj' hM]

/-- Spatial consistency of the semi-discrete wave ODE (Eqs. `\label{5pt1}`): for any
classical solution `u` of `u_{tt} = c^2 u_{xx}`, the spatial central difference at `x_m = Δx · m`
converges to `u_{tt}(x_m, t)` as `Δx → 0` (`Δx ≠ 0`). -/
theorem tendsto_semiDiscreteWave_rhs_of_isWaveSolution {c : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsWaveSolution c u) (x t : ℝ) :
    Tendsto
      (fun Δx : ℝ ↦
        (c ^ 2 / Δx ^ 2) * (u (x + Δx, t) - 2 * u (x, t) + u (x - Δx, t)))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (partialTT u x t)) := by
  rcases (isWaveSolution_iff c u).mp hu with ⟨_, hx2, hpde⟩
  have hlim : Tendsto
      (fun Δx : ℝ ↦ c ^ 2 * ((u (x + Δx, t) - 2 * u (x, t) + u (x - Δx, t)) / Δx ^ 2))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (c ^ 2 * partialXX u x t)) := by
    rw [partialXX_def]
    exact (tendsto_centralSecondDiff_div_sq (hx2 t) x).const_mul (c ^ 2)
  rw [hpde x t]
  refine hlim.congr fun Δx ↦ ?_
  ring

/-- Forward continuum limit from the coupled harmonic oscillator chain to the 1D wave PDE
(Eqs. `\label{5pt4}`): if `u` is `C^2` in time and space and its
lattice samples `semiDiscreteSample (aSeq n) (fun p ↦ u (x + p.1, p.2))` obey
`IsHarmonicOscillatorChain M (M c^2 / (aSeq n)^2)` along `aSeq n → 0` (`aSeq n ≠ 0`, `M ≠ 0`),
then `IsWaveSolution c u`. -/
theorem isWaveSolution_of_harmonicOscillatorChain_limit {M c : ℝ} (hM : M ≠ 0)
    {u : ℝ × ℝ → ℝ} (ht2 : ∀ x, ContDiff ℝ 2 (fun s ↦ u (x, s)))
    (hx2 : ∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t)))
    {aSeq : ℕ → ℝ} (ha_lim : Tendsto aSeq atTop (nhds 0)) (ha_ne : ∀ n, aSeq n ≠ 0)
    (hchain : ∀ x n, IsHarmonicOscillatorChain M ((M * c ^ 2) / (aSeq n) ^ 2)
      (semiDiscreteSample (aSeq n) (fun p ↦ u (x + p.1, p.2)))) :
    IsWaveSolution c u := by
  refine (isWaveSolution_iff c u).mpr ⟨ht2, hx2, fun x t ↦ ?_⟩
  have ha_nhds : Tendsto aSeq atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha_lim, Eventually.of_forall ha_ne⟩
  have h_rhs : Tendsto
      (fun n ↦ c ^ 2 * ((u (x + aSeq n, t) - 2 * u (x, t) + u (x - aSeq n, t)) / (aSeq n) ^ 2))
      atTop (nhds (c ^ 2 * partialXX u x t)) := by
    rw [partialXX_def]
    exact ((tendsto_centralSecondDiff_div_sq (hx2 t) x).const_mul (c ^ 2)).comp ha_nhds
  have h_const : (fun n ↦ c ^ 2 * ((u (x + aSeq n, t) - 2 * u (x, t) + u (x - aSeq n, t)) /
      (aSeq n) ^ 2)) = fun _ ↦ partialTT u x t := by
    ext n
    have hwave := ((isHarmonicOscillatorChain_iff_semiDiscreteWave hM
      (semiDiscreteSample (aSeq n) (fun p ↦ u (x + p.1, p.2)))).mp (hchain x n)).2 0 t
    simp only [semiDiscreteSample_apply, zero_add, zero_sub, Int.cast_zero, mul_zero,
      Int.cast_one, mul_one, Int.cast_neg, mul_neg, add_zero, ← sub_eq_add_neg] at hwave
    have hfun : semiDiscreteSample (aSeq n) (fun p ↦ u (x + p.1, p.2)) 0 = fun s ↦ u (x, s) := by
      ext s; simp
    rw [partialTT_def, ← hfun]
    calc c ^ 2 * ((u (x + aSeq n, t) - 2 * u (x, t) + u (x - aSeq n, t)) / (aSeq n) ^ 2)
        = (c ^ 2 / (aSeq n) ^ 2) * (u (x + aSeq n, t) - 2 * u (x, t) + u (x - aSeq n, t)) := by
            ring
      _ = iteratedDeriv 2 (semiDiscreteSample (aSeq n) (fun p ↦ u (x + p.1, p.2)) 0) t :=
            hwave.symm
  rw [h_const] at h_rhs
  exact tendsto_nhds_unique tendsto_const_nhds h_rhs

private lemma deriv_cos_phase (κ ω : ℝ) (m : ℤ) (t : ℝ) :
    deriv (fun s ↦ Real.cos (κ * m - ω * s)) t = ω * Real.sin (κ * m - ω * t) := by
  have h1 : HasDerivAt (fun s ↦ κ * m - ω * s) (-ω) t := by
    simpa using ((hasDerivAt_id' t).const_mul ω).const_sub (κ * m)
  convert h1.cos.deriv using 1
  ring

private lemma iteratedDeriv_two_cos_phase (κ ω : ℝ) (m : ℤ) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.cos (κ * m - ω * s)) t =
      -(ω ^ 2 * Real.cos (κ * m - ω * t)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (fun s ↦ Real.cos (κ * m - ω * s)) =
      fun s ↦ ω * Real.sin (κ * m - ω * s) := funext (deriv_cos_phase κ ω m)
  rw [hfun]
  have h1 : HasDerivAt (fun s ↦ κ * m - ω * s) (-ω) t := by
    simpa using ((hasDerivAt_id' t).const_mul ω).const_sub (κ * m)
  convert (h1.sin.const_mul ω).deriv using 1
  ring

/-- Non-vacuity witness for `IsHarmonicOscillatorChain`: for any `0 < M`, `0 < k`, and wave
number `κ : ℝ`, the lattice traveling wave `w_m(t) = cos(κ m - ω t)` is a smooth solution of
`IsHarmonicOscillatorChain M k` whenever `ω` obeys the lattice dispersion relation
`ω^2 = (4 k / M) sin^2(κ / 2)`. -/
theorem isHarmonicOscillatorChain_normalMode {M k κ ω : ℝ} (hM : M ≠ 0)
    (hdisp : ω ^ 2 = (4 * k / M) * Real.sin (κ / 2) ^ 2) :
    IsHarmonicOscillatorChain M k (fun m t ↦ Real.cos (κ * m - ω * t)) := by
  refine ⟨fun m ↦ by fun_prop, fun m t ↦ ?_⟩
  rw [iteratedDeriv_two_cos_phase]
  dsimp only
  set θ : ℝ := κ * m - ω * t
  have hplus : κ * ((m + 1 : ℤ) : ℝ) - ω * t = θ + κ := by push_cast; dsimp [θ]; ring
  have hminus : κ * ((m - 1 : ℤ) : ℝ) - ω * t = θ - κ := by push_cast; dsimp [θ]; ring
  rw [hplus, hminus]
  have hcos_sum : Real.cos (θ + κ) + Real.cos (θ - κ) = 2 * Real.cos θ * Real.cos κ := by
    rw [Real.cos_add θ κ, Real.cos_sub θ κ]
    ring
  have hcos_double : Real.cos κ = 1 - 2 * Real.sin (κ / 2) ^ 2 := by
    calc Real.cos κ = Real.cos (2 * (κ / 2)) := by ring_nf
      _ = Real.cos (κ / 2) ^ 2 - Real.sin (κ / 2) ^ 2 := Real.cos_two_mul' (κ / 2)
      _ = 1 - 2 * Real.sin (κ / 2) ^ 2 := by linarith [Real.cos_sq_add_sin_sq (κ / 2)]
  have hMω : M * ω ^ 2 = 4 * k * Real.sin (κ / 2) ^ 2 := by
    rw [hdisp]
    field_simp [hM]
  calc M * -(ω ^ 2 * Real.cos θ)
      = -(M * ω ^ 2) * Real.cos θ := by ring
    _ = -(4 * k * Real.sin (κ / 2) ^ 2) * Real.cos θ := by rw [hMω]
    _ = k * (2 * Real.cos θ * (1 - 2 * Real.sin (κ / 2) ^ 2) - 2 * Real.cos θ) := by ring
    _ = k * (2 * Real.cos θ * Real.cos κ - 2 * Real.cos θ) := by rw [← hcos_double]
    _ = k * ((Real.cos (θ + κ) - Real.cos θ) - (Real.cos θ - Real.cos (θ - κ))) := by
        rw [← hcos_sum]
        ring

/-- Source discrepancy witness for Eq. `\label{5pt4}` (`maina.tex`, line 378): the unparenthesized
expression `k * (w_{m+1}(t) - w_m(t)) - (w_m(t) - w_{m-1}(t))` differs from the true oscillator
restoring force `k * ((w_{m+1}(t) - w_m(t)) - (w_m(t) - w_{m-1}(t)))` whenever `k ≠ 1` and
`w_m(t) ≠ w_{m-1}(t)`. -/
theorem erratum_eq5pt4_missing_parentheses {k : ℝ} (hk : k ≠ 1)
    {w : ℤ → ℝ → ℝ} {m : ℤ} {t : ℝ} (hw : w m t ≠ w (m - 1) t) :
    k * (w (m + 1) t - w m t) - (w m t - w (m - 1) t) ≠
      k * ((w (m + 1) t - w m t) - (w m t - w (m - 1) t)) := by
  intro h
  have hprod : (k - 1) * (w m t - w (m - 1) t) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hk1 | hw0
  · exact hk (sub_eq_zero.mp hk1)
  · exact hw (sub_eq_zero.mp hw0)

end OscillatorChain

/-! ### 2. Unified Bidirectional MIL ↔ MAL Synthesis (Figure `\ref{fig1}`) -/

section BidirectionalSynthesis

/-- Unified synthesis of Mickens and Washington (`arXiv:2503.21299`, Sections 2–5 and Figure
`\ref{fig1}`): for positive macroscopic parameters `0 < D`, `0 < τ`, `0 < c`, and `0 < M`:
1. the standard heat PDE (`u_t = D u_{xx}`) reduces via forward-Euler/central differencing at
   `(Δx)^2 = 2 D Δt` to the symmetric two-point random walk `IsStandardRandomWalk` (and conversely
   recovers `u_t = D u_{xx}` in the diffusive continuum limit);
2. the Maxwell-Cattaneo PDE (`τ u_{tt} + u_t = D u_{xx}`) reduces at `Δt = 2 τ`,
   `Δx = 2 √(τ D)` to `IsStandardRandomWalk`;
3. the symmetry-derived heat PDE (`u_t = D u_{xx} + (τ D) u_{txx}`) reduces at `Δt = 2 τ`,
   `Δx = √(3 τ D)` to the uniform three-point walk `IsUniformThreePointWalk`;
4. the 1D wave PDE (`u_{tt} = c^2 u_{xx}`) corresponds at spatial step `Δx > 0` and spring
   constant `k = M c^2 / (Δx)^2` to the coupled harmonic oscillator chain
   `IsHarmonicOscillatorChain M k`. -/
theorem bidirectional_mil_mal_heat_and_wave {D τ c M : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hc : 0 < c) (hM : 0 < M) :
    (∀ Δx Δt : ℝ, Δx ≠ 0 → Δt ≠ 0 → Δx ^ 2 / (2 * Δt) = D →
      ∀ u : ℕ → ℤ → ℝ,
        (∀ k m, forwardCentralHeatScheme D Δx Δt u k m) ↔ IsStandardRandomWalk u) ∧
    (∃ Δx Δt : ℝ, 0 < Δx ∧ 0 < Δt ∧
      ∀ u : ℕ → ℤ → ℝ,
        (∀ k m, maxwellCattaneoDuFortFrankelScheme τ D Δx Δt u k m) ↔ IsStandardRandomWalk u) ∧
    (∃ Δx Δt : ℝ, 0 < Δx ∧ 0 < Δt ∧
      ∀ u : ℕ → ℤ → ℝ,
        (∀ k m, symmetryHeatNSFDMethod τ D Δx Δt u k m) ↔ IsUniformThreePointWalk u) ∧
    (∀ Δx : ℝ, 0 < Δx →
      0 < (M * c ^ 2) / Δx ^ 2 ∧
      ∀ w : ℤ → ℝ → ℝ,
        IsHarmonicOscillatorChain M ((M * c ^ 2) / Δx ^ 2) w ↔ IsSemiDiscreteWave c Δx w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Δx Δt hΔx hΔt hscale u
    exact forwardCentralHeatScheme_iff_standardRandomWalk hΔt hΔx hscale u
  · obtain ⟨Δx, Δt, hΔx, hΔt, _, hiff⟩ := exists_maxwellCattaneo_microscopic_witness hτ hD
    refine ⟨Δx, Δt, hΔx, hΔt, fun u ↦ ?_⟩
    simp only [hiff, isStandardRandomWalk_iff]
  · obtain ⟨Δx, Δt, hΔx, hΔt, _, hiff⟩ := exists_symmetryHeat_microscopic_witness hτ hD
    exact ⟨Δx, Δt, hΔx, hΔt, hiff⟩
  · intro Δx hΔx
    exact ⟨by positivity, fun w ↦ isHarmonicOscillatorChain_iff_semiDiscreteWave hM.ne' w⟩

end BidirectionalSynthesis

end Papers.arxiv_2503_21299
