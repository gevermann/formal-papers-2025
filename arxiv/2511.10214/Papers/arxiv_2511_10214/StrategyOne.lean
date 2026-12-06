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
# Control Strategy One: Cell-Averaged Instantaneous Feedback Control (Proposition 1)

Formalizes Section 3.1 (`sec:strategy1`) and Proposition 1 (`prop:istctrl_1`) of
F. Ferrarese, *Control strategies for magnetized plasma: a polar coordinates framework*,
`arXiv:2511.10214v2`.

## Main declarations

* `strategyOneCostScaled`: One-step discretized cell cost functional `𝒥_k^{N,h}(B_k)`
  (`eq:discr_J_strategy1`) under the parameter rescaling `α_r ↦ α_r / h`, `β_r ↦ β_r / h`,
  `γ ↦ γ h` (`eq:scaling`).
* `strategyOneNumVExact`, `strategyOneNumRExact`, `strategyOneDenVExact`, `strategyOneDenRExact`:
  Exact first-order and second-order quadratic coefficients of `strategyOneCostScaled` with
  respect to the cell-constant magnetic control `B_k`.
* `strategyOneControlExact`: Closed-form box-projected feedback control
  `ℙ_{[-M, M]}(-(ℛ_{v,k}^{exact} + ℛ_{r,k}^{exact}) / (γ + 𝒮_{v,k}^{exact} + 𝒮_{r,k}^{exact}))`.
* `strategyOne_isMinOn` and `strategyOne_unique_minimizer`: Proof that `strategyOneControlExact`
  is the unique global minimizer of `strategyOneCostScaled` over `Set.Icc (-M) M`.
* `strategyOne_uniform_cell_eq`: Reduction of the exact coefficients to the paper's cell-mean
  expressions (`eq:terms_in_B`) when particles in cell `C_k` share common radius and angular
  velocity (in particular for single-particle cells).
* `strategyOne_tendsto_continuous`: Convergence as `h → 0⁺` (`nhdsWithin 0 (Set.Ioi 0)`) to the
  continuous-time feedback control (`eq:Bk_strategy1`).

## Source correspondence

* `eq:discr_J_strategy1` (`book_chapter_plasmi.tex:296-301`): `strategyOneCostScaled`.
* `prop:istctrl_1`, `eq:Bk_strategy1_h`, `eq:terms_in_B` (`book_chapter_plasmi.tex:311-331`):
  `strategyOneControlExact`, `strategyOne_isMinOn`, `strategyOne_unique_minimizer`,
  `strategyOne_uniform_cell_eq`.
* `eq:Bk_strategy1` (`book_chapter_plasmi.tex:333-342`): `strategyOne_tendsto_continuous`.

## Formalization Notes

1. In `eq:Bk_strategy1_h` and `eq:Bk_strategy1` (`book_chapter_plasmi.tex:318, 334`), the ratio
   inside `ℙ_{[-M, M]}` is written with a plus sign `+(ℛ_{v,k} + ℛ_{r,k}) / (...)`; differentiating
   `eq:discr_J_strategy1` along `eq:explicit_dinamics` yields stationarity at
   `-(ℛ_{v,k} + ℛ_{r,k}) / (...)` (recorded in `README.md#formalization-notes`).
2. In `eq:terms_in_B` (`book_chapter_plasmi.tex:323-328`), the cell-averaged centrifugal term
   `cellMean C_k (fun i ↦ (v_{θ_i}^n)^2 / r_i^n)` is replaced by `(v̄_{θ,k}^n)^2 / r̄_k^n` and the
   second moment `cellMean C_k (fun i ↦ (v_{θ_i}^n)^2)` in the `β_v, β_r` Hessian terms is replaced
   by `(v̄_{θ,k}^n)^2` (`strategyOne_uniform_cell_eq` proves agreement when `r_i^n` and `v_{θ_i}^n`
   are uniform across `C_k`, while `Errata.lean` gives a two-particle counterexample).
-/

public section

namespace Papers.arxiv_2511_10214

/-- Parameter-rescaled one-step discretized cost functional `𝒥_k^{N,h}(u)` (`eq:discr_J_strategy1`)
over a cell `C : Finset ι` under `α_r ↦ α_r / h`, `β_r ↦ β_r / h`, `γ ↦ γ h` (`eq:scaling`),
evaluated at scalar cell control `u = B_k`. -/
noncomputable def strategyOneCostScaled {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αv βv αr βr γ vrHat rHat u : ℝ) : ℝ :=
  let vr1 : ι → ℝ := fun i ↦ explicitVrDrift h (Er i) (p i) + h * (p i).vθ * u
  let r1 : ι → ℝ := fun i ↦ (p i).r + h * vr1 i
  let vrBar0 := cellMean C (fun i ↦ (p i).vr)
  let rBar0 := cellMean C (fun i ↦ (p i).r)
  let vrBar1 := cellMean C vr1
  let rBar1 := cellMean C r1
  (h * αv / 2) * (vrBar1 - vrHat) ^ 2 +
    (h * βv / 2) * cellMean C (fun i ↦ (vr1 i - vrBar0) ^ 2) +
    (αr / 2) * (rBar1 - rHat) ^ 2 +
    (βr / 2) * cellMean C (fun i ↦ (r1 i - rBar0) ^ 2) +
    (h ^ 2 * γ / 2) * u ^ 2

theorem strategyOneCostScaled_def {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αv βv αr βr γ vrHat rHat u : ℝ) :
    strategyOneCostScaled C p Er h αv βv αr βr γ vrHat rHat u =
      let vr1 : ι → ℝ := fun i ↦ explicitVrDrift h (Er i) (p i) + h * (p i).vθ * u
      let r1 : ι → ℝ := fun i ↦ (p i).r + h * vr1 i
      (h * αv / 2) * (cellMean C vr1 - vrHat) ^ 2 +
        (h * βv / 2) * cellMean C (fun i ↦ (vr1 i - cellMean C (fun j ↦ (p j).vr)) ^ 2) +
        (αr / 2) * (cellMean C r1 - rHat) ^ 2 +
        (βr / 2) * cellMean C (fun i ↦ (r1 i - cellMean C (fun j ↦ (p j).r)) ^ 2) +
        (h ^ 2 * γ / 2) * u ^ 2 := by
  rfl

/-- Exact velocity numerator coefficient `ℛ_{v,k}^{exact}` in the gradient of
`strategyOneCostScaled`. -/
noncomputable def strategyOneNumVExact {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αv βv vrHat : ℝ) : ℝ :=
  let vθBar := cellMean C (fun i ↦ (p i).vθ)
  let vrBar := cellMean C (fun i ↦ (p i).vr)
  let aBar := cellMean C (fun i ↦ explicitVrDrift h (Er i) (p i))
  αv * vθBar * (aBar - vrHat) +
    βv * cellMean C (fun i ↦ (p i).vθ * (explicitVrDrift h (Er i) (p i) - vrBar))

theorem strategyOneNumVExact_def {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αv βv vrHat : ℝ) :
    strategyOneNumVExact C p Er h αv βv vrHat =
      αv * cellMean C (fun i ↦ (p i).vθ) *
          (cellMean C (fun i ↦ explicitVrDrift h (Er i) (p i)) - vrHat) +
        βv * cellMean C (fun i ↦ (p i).vθ *
          (explicitVrDrift h (Er i) (p i) - cellMean C (fun j ↦ (p j).vr))) := by
  rfl

/-- Exact radial-position numerator coefficient `ℛ_{r,k}^{exact}` in the gradient of
`strategyOneCostScaled`. -/
noncomputable def strategyOneNumRExact {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αr βr rHat : ℝ) : ℝ :=
  let vθBar := cellMean C (fun i ↦ (p i).vθ)
  let rBar := cellMean C (fun i ↦ (p i).r)
  let aBar := cellMean C (fun i ↦ explicitVrDrift h (Er i) (p i))
  αr * vθBar * (rBar + h * aBar - rHat) +
    βr * cellMean C (fun i ↦ (p i).vθ * ((p i).r + h * explicitVrDrift h (Er i) (p i) - rBar))

theorem strategyOneNumRExact_def {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αr βr rHat : ℝ) :
    strategyOneNumRExact C p Er h αr βr rHat =
      αr * cellMean C (fun i ↦ (p i).vθ) *
          (cellMean C (fun i ↦ (p i).r) +
            h * cellMean C (fun i ↦ explicitVrDrift h (Er i) (p i)) - rHat) +
        βr * cellMean C (fun i ↦ (p i).vθ *
          ((p i).r + h * explicitVrDrift h (Er i) (p i) - cellMean C (fun j ↦ (p j).r))) := by
  rfl

/-- Exact velocity denominator coefficient `𝒮_{v,k}^{exact}` in the Hessian of
`strategyOneCostScaled`. -/
noncomputable def strategyOneDenVExact {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (h αv βv : ℝ) : ℝ :=
  let vθBar := cellMean C (fun i ↦ (p i).vθ)
  let vθSqBar := cellMean C (fun i ↦ (p i).vθ ^ 2)
  h * (αv * vθBar ^ 2 + βv * vθSqBar)

theorem strategyOneDenVExact_def {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (h αv βv : ℝ) :
    strategyOneDenVExact C p h αv βv =
      h * (αv * (cellMean C (fun i ↦ (p i).vθ)) ^ 2 +
        βv * cellMean C (fun i ↦ (p i).vθ ^ 2)) := by
  rfl

/-- Exact radial-position denominator coefficient `𝒮_{r,k}^{exact}` in the Hessian of
`strategyOneCostScaled`. -/
noncomputable def strategyOneDenRExact {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (h αr βr : ℝ) : ℝ :=
  let vθBar := cellMean C (fun i ↦ (p i).vθ)
  let vθSqBar := cellMean C (fun i ↦ (p i).vθ ^ 2)
  h ^ 2 * (αr * vθBar ^ 2 + βr * vθSqBar)

theorem strategyOneDenRExact_def {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (h αr βr : ℝ) :
    strategyOneDenRExact C p h αr βr =
      h ^ 2 * (αr * (cellMean C (fun i ↦ (p i).vθ)) ^ 2 +
        βr * cellMean C (fun i ↦ (p i).vθ ^ 2)) := by
  rfl

/-- Paper's cell-mean velocity numerator `ℛ_{v,k}^{N,n}` (`eq:terms_in_B`). -/
noncomputable def strategyOneNumVPaper {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αv βv vrHat : ℝ) : ℝ :=
  let vθBar := cellMean C (fun i ↦ (p i).vθ)
  let vrBar := cellMean C (fun i ↦ (p i).vr)
  let rBar := cellMean C (fun i ↦ (p i).r)
  let ErBar := cellMean C Er
  αv * vθBar * (vrBar + h * (vθBar ^ 2 / rBar) + h * ErBar - vrHat) +
    (βv / (C.card : ℝ)) *
      ∑ i ∈ C, (p i).vθ * ((p i).vr + h * ((p i).vθ ^ 2 / (p i).r) + h * Er i - vrBar)

theorem strategyOneNumVPaper_def {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αv βv vrHat : ℝ) :
    strategyOneNumVPaper C p Er h αv βv vrHat =
      let vθBar := cellMean C (fun i ↦ (p i).vθ)
      let vrBar := cellMean C (fun i ↦ (p i).vr)
      let rBar := cellMean C (fun i ↦ (p i).r)
      let ErBar := cellMean C Er
      αv * vθBar * (vrBar + h * (vθBar ^ 2 / rBar) + h * ErBar - vrHat) +
        (βv / (C.card : ℝ)) *
          ∑ i ∈ C, (p i).vθ * ((p i).vr + h * ((p i).vθ ^ 2 / (p i).r) + h * Er i - vrBar) := by
  rfl

/-- Paper's cell-mean radial numerator `ℛ_{r,k}^{N,n}` (`eq:terms_in_B`). -/
noncomputable def strategyOneNumRPaper {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αr βr rHat : ℝ) : ℝ :=
  let vθBar := cellMean C (fun i ↦ (p i).vθ)
  let vrBar := cellMean C (fun i ↦ (p i).vr)
  let rBar := cellMean C (fun i ↦ (p i).r)
  let ErBar := cellMean C Er
  αr * vθBar *
      (rBar + h * vrBar + h ^ 2 * (vθBar ^ 2 / rBar) + h ^ 2 * ErBar - rHat) +
    (βr / (C.card : ℝ)) *
      ∑ i ∈ C,
        (p i).vθ *
          ((p i).r + h * (p i).vr + h ^ 2 * ((p i).vθ ^ 2 / (p i).r) + h ^ 2 * Er i - rBar)

theorem strategyOneNumRPaper_def {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αr βr rHat : ℝ) :
    strategyOneNumRPaper C p Er h αr βr rHat =
      let vθBar := cellMean C (fun i ↦ (p i).vθ)
      let vrBar := cellMean C (fun i ↦ (p i).vr)
      let rBar := cellMean C (fun i ↦ (p i).r)
      let ErBar := cellMean C Er
      αr * vθBar *
          (rBar + h * vrBar + h ^ 2 * (vθBar ^ 2 / rBar) + h ^ 2 * ErBar - rHat) +
        (βr / (C.card : ℝ)) *
          ∑ i ∈ C,
            (p i).vθ *
              ((p i).r + h * (p i).vr + h ^ 2 * ((p i).vθ ^ 2 / (p i).r) +
                h ^ 2 * Er i - rBar) := by
  rfl

/-- Paper's cell-mean velocity denominator `𝒮_{v,k}^{N,n}` (`eq:terms_in_B`). -/
noncomputable def strategyOneDenVPaper {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (h αv βv : ℝ) : ℝ :=
  h * (αv + βv) * (cellMean C (fun i ↦ (p i).vθ)) ^ 2

theorem strategyOneDenVPaper_def {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (h αv βv : ℝ) :
    strategyOneDenVPaper C p h αv βv =
      h * (αv + βv) * (cellMean C (fun i ↦ (p i).vθ)) ^ 2 := by
  rfl

/-- Paper's cell-mean radial denominator `𝒮_{r,k}^{N,n}` (`eq:terms_in_B`). -/
noncomputable def strategyOneDenRPaper {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (h αr βr : ℝ) : ℝ :=
  h ^ 2 * (αr + βr) * (cellMean C (fun i ↦ (p i).vθ)) ^ 2

theorem strategyOneDenRPaper_def {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (h αr βr : ℝ) :
    strategyOneDenRPaper C p h αr βr =
      h ^ 2 * (αr + βr) * (cellMean C (fun i ↦ (p i).vθ)) ^ 2 := by
  rfl

/-- Continuous-time (`h → 0⁺`) velocity numerator `ℛ_{v,k}^N` (`eq:Bk_strategy1`). -/
noncomputable def strategyOneNumVCont {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (αv βv vrHat : ℝ) : ℝ :=
  let vθBar := cellMean C (fun i ↦ (p i).vθ)
  let vrBar := cellMean C (fun i ↦ (p i).vr)
  αv * vθBar * (vrBar - vrHat) +
    (βv / (C.card : ℝ)) * ∑ i ∈ C, (p i).vθ * ((p i).vr - vrBar)

/-- Continuous-time (`h → 0⁺`) radial numerator `ℛ_{r,k}^N` (`eq:Bk_strategy1`). -/
noncomputable def strategyOneNumRCont {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (αr βr rHat : ℝ) : ℝ :=
  let vθBar := cellMean C (fun i ↦ (p i).vθ)
  let rBar := cellMean C (fun i ↦ (p i).r)
  αr * vθBar * (rBar - rHat) +
    (βr / (C.card : ℝ)) * ∑ i ∈ C, (p i).vθ * ((p i).r - rBar)

/-- Closed-form box-projected instantaneous feedback control for Strategy One (`prop:istctrl_1`). -/
noncomputable def strategyOneControlExact {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αv βv αr βr γ vrHat rHat M : ℝ) (hM : 0 ≤ M) : ℝ :=
  boxProj M hM
    (-(strategyOneNumVExact C p Er h αv βv vrHat + strategyOneNumRExact C p Er h αr βr rHat) /
      (γ + strategyOneDenVExact C p h αv βv + strategyOneDenRExact C p h αr βr))

theorem strategyOneControlExact_def {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αv βv αr βr γ vrHat rHat M : ℝ) (hM : 0 ≤ M) :
    strategyOneControlExact C p Er h αv βv αr βr γ vrHat rHat M hM =
      boxProj M hM
        (-(strategyOneNumVExact C p Er h αv βv vrHat + strategyOneNumRExact C p Er h αr βr rHat) /
          (γ + strategyOneDenVExact C p h αv βv + strategyOneDenRExact C p h αr βr)) := by
  rfl

/-- Continuous-time (`h → 0⁺`) feedback control for Strategy One (`eq:Bk_strategy1`). -/
noncomputable def strategyOneControlCont {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (αv βv αr βr γ vrHat rHat M : ℝ) (hM : 0 ≤ M) : ℝ :=
  boxProj M hM
    (-(strategyOneNumVCont C p αv βv vrHat + strategyOneNumRCont C p αr βr rHat) / γ)

private lemma cellMean_add_mul {ι : Type*} (C : Finset ι) (a b : ι → ℝ) (u : ℝ) :
    cellMean C (fun i ↦ a i + b i * u) = cellMean C a + cellMean C b * u := by
  simp only [cellMean_def, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

private lemma cellMean_sq_linear {ι : Type*} (C : Finset ι) (d b : ι → ℝ) (u : ℝ) :
    cellMean C (fun i ↦ (d i + b i * u) ^ 2) =
      cellMean C (fun i ↦ b i ^ 2) * u ^ 2 +
        2 * cellMean C (fun i ↦ b i * d i) * u +
        cellMean C (fun i ↦ d i ^ 2) := by
  have hsum : ∀ i ∈ C, (d i + b i * u) ^ 2 =
      b i ^ 2 * u ^ 2 + 2 * (b i * d i) * u + d i ^ 2 := fun i _ ↦ by ring
  simp only [cellMean_def]
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Exact quadratic expansion of `strategyOneCostScaled` in the cell control `u`:
`𝒥_k^{N,h}(u) = (1 / 2) * A * u^2 + C_lin * u + D_const` where
`A = h^2 * (γ + 𝒮_{v,k}^{exact} + 𝒮_{r,k}^{exact})` and
`C_lin = h^2 * (ℛ_{v,k}^{exact} + ℛ_{r,k}^{exact})`. -/
theorem strategyOneCostScaled_eq_quadratic {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) (h αv βv αr βr γ vrHat rHat : ℝ) :
    ∃ D : ℝ, ∀ u : ℝ,
      strategyOneCostScaled C p Er h αv βv αr βr γ vrHat rHat u =
        (1 / 2) *
            (h ^ 2 * (γ + strategyOneDenVExact C p h αv βv + strategyOneDenRExact C p h αr βr)) *
            u ^ 2 +
          (h ^ 2 * (strategyOneNumVExact C p Er h αv βv vrHat +
            strategyOneNumRExact C p Er h αr βr rHat)) * u +
          D := by
  let a : ι → ℝ := fun i ↦ explicitVrDrift h (Er i) (p i)
  let b : ι → ℝ := fun i ↦ (p i).vθ
  let vrBar0 := cellMean C (fun i ↦ (p i).vr)
  let rBar0 := cellMean C (fun i ↦ (p i).r)
  let aBar := cellMean C a
  let bBar := cellMean C b
  let bSqBar := cellMean C (fun i ↦ b i ^ 2)
  refine ⟨(h * αv / 2) * (aBar - vrHat) ^ 2 +
    (h * βv / 2) * cellMean C (fun i ↦ (a i - vrBar0) ^ 2) +
    (αr / 2) * (rBar0 + h * aBar - rHat) ^ 2 +
    (βr / 2) * cellMean C (fun i ↦ ((p i).r + h * a i - rBar0) ^ 2), fun u ↦ ?_⟩
  have h_vr1Bar : cellMean C (fun i ↦ a i + (h * b i) * u) - vrHat =
      (aBar - vrHat) + (h * bBar) * u := by
    rw [cellMean_add_mul]
    have h1 : cellMean C (fun i ↦ h * b i) = h * bBar := by
      simp only [bBar, cellMean_def, ← Finset.mul_sum]
      ring
    rw [h1]
    ring
  have h_r1Bar : cellMean C (fun i ↦ (p i).r + h * (a i + (h * b i) * u)) - rHat =
      (rBar0 + h * aBar - rHat) + (h ^ 2 * bBar) * u := by
    have h1 : (fun i ↦ (p i).r + h * (a i + (h * b i) * u)) =
        fun i ↦ ((p i).r + h * a i) + (h ^ 2 * b i) * u := by
      ext i
      ring
    rw [h1, cellMean_add_mul]
    have h2 : cellMean C (fun i ↦ (p i).r + h * a i) = rBar0 + h * aBar := by
      simp only [rBar0, aBar, cellMean_def, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have h3 : cellMean C (fun i ↦ h ^ 2 * b i) = h ^ 2 * bBar := by
      simp only [bBar, cellMean_def, ← Finset.mul_sum]
      ring
    rw [h2, h3]
    ring
  have h_vrVar : cellMean C (fun i ↦ (a i + (h * b i) * u - vrBar0) ^ 2) =
      cellMean C (fun i ↦ (h * b i) ^ 2) * u ^ 2 +
        2 * cellMean C (fun i ↦ (h * b i) * (a i - vrBar0)) * u +
        cellMean C (fun i ↦ (a i - vrBar0) ^ 2) := by
    have h1 : (fun i ↦ (a i + (h * b i) * u - vrBar0) ^ 2) =
        fun i ↦ ((a i - vrBar0) + (h * b i) * u) ^ 2 := by
      ext i
      ring
    rw [h1, cellMean_sq_linear]
  have h_rVar : cellMean C (fun i ↦ ((p i).r + h * (a i + (h * b i) * u) - rBar0) ^ 2) =
      cellMean C (fun i ↦ (h ^ 2 * b i) ^ 2) * u ^ 2 +
        2 * cellMean C (fun i ↦ (h ^ 2 * b i) * ((p i).r + h * a i - rBar0)) * u +
        cellMean C (fun i ↦ ((p i).r + h * a i - rBar0) ^ 2) := by
    have h1 : (fun i ↦ ((p i).r + h * (a i + (h * b i) * u) - rBar0) ^ 2) =
        fun i ↦ (((p i).r + h * a i - rBar0) + (h ^ 2 * b i) * u) ^ 2 := by
      ext i
      ring
    rw [h1, cellMean_sq_linear]
  have h_hbSq : cellMean C (fun i ↦ (h * b i) ^ 2) = h ^ 2 * bSqBar := by
    have h1 : (fun i ↦ (h * b i) ^ 2) = fun i ↦ h ^ 2 * b i ^ 2 := by
      ext i
      ring
    rw [h1]
    simp only [bSqBar, cellMean_def, ← Finset.mul_sum]
    ring
  have h_h2bSq : cellMean C (fun i ↦ (h ^ 2 * b i) ^ 2) = h ^ 4 * bSqBar := by
    have h1 : (fun i ↦ (h ^ 2 * b i) ^ 2) = fun i ↦ h ^ 4 * b i ^ 2 := by
      ext i
      ring
    rw [h1]
    simp only [bSqBar, cellMean_def, ← Finset.mul_sum]
    ring
  have h_hbLin : cellMean C (fun i ↦ (h * b i) * (a i - vrBar0)) =
      h * cellMean C (fun i ↦ b i * (a i - vrBar0)) := by
    have h1 : (fun i ↦ (h * b i) * (a i - vrBar0)) = fun i ↦ h * (b i * (a i - vrBar0)) := by
      ext i
      ring
    rw [h1]
    simp only [cellMean_def, ← Finset.mul_sum]
    ring
  have h_h2bLin : cellMean C (fun i ↦ (h ^ 2 * b i) * ((p i).r + h * a i - rBar0)) =
      h ^ 2 * cellMean C (fun i ↦ b i * ((p i).r + h * a i - rBar0)) := by
    have h1 : (fun i ↦ (h ^ 2 * b i) * ((p i).r + h * a i - rBar0)) =
        fun i ↦ h ^ 2 * (b i * ((p i).r + h * a i - rBar0)) := by
      ext i
      ring
    rw [h1]
    simp only [cellMean_def, ← Finset.mul_sum]
    ring
  dsimp only [strategyOneCostScaled, strategyOneNumVExact, strategyOneNumRExact,
    strategyOneDenVExact, strategyOneDenRExact]
  change (h * αv / 2) * (cellMean C (fun i ↦ a i + (h * b i) * u) - vrHat) ^ 2 +
      (h * βv / 2) * cellMean C (fun i ↦ (a i + (h * b i) * u - vrBar0) ^ 2) +
      (αr / 2) * (cellMean C (fun i ↦ (p i).r + h * (a i + (h * b i) * u)) - rHat) ^ 2 +
      (βr / 2) * cellMean C (fun i ↦ ((p i).r + h * (a i + (h * b i) * u) - rBar0) ^ 2) +
      (h ^ 2 * γ / 2) * u ^ 2 = _
  rw [h_vr1Bar, h_vrVar, h_r1Bar, h_rVar, h_hbSq, h_h2bSq, h_hbLin, h_h2bLin]
  dsimp only [bBar, bSqBar, aBar, vrBar0, rBar0, a, b]
  simp only [cellMean_def]
  ring

private lemma strategyOne_hessian_pos {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    {h αv βv αr βr γ : ℝ} (hh : 0 < h) (hγ : 0 < γ)
    (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hαr : 0 ≤ αr) (hβr : 0 ≤ βr) :
    0 < h ^ 2 * (γ + strategyOneDenVExact C p h αv βv + strategyOneDenRExact C p h αr βr) := by
  have hSq : 0 ≤ cellMean C (fun i ↦ (p i).vθ ^ 2) := by
    rw [cellMean_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  have hDenV : 0 ≤ strategyOneDenVExact C p h αv βv := by
    unfold strategyOneDenVExact
    have : 0 ≤ αv * (cellMean C fun i ↦ (p i).vθ) ^ 2 +
        βv * cellMean C (fun i ↦ (p i).vθ ^ 2) := by
      have := sq_nonneg (cellMean C fun i ↦ (p i).vθ)
      positivity
    positivity
  have hDenR : 0 ≤ strategyOneDenRExact C p h αr βr := by
    unfold strategyOneDenRExact
    have : 0 ≤ αr * (cellMean C fun i ↦ (p i).vθ) ^ 2 +
        βr * cellMean C (fun i ↦ (p i).vθ ^ 2) := by
      have := sq_nonneg (cellMean C fun i ↦ (p i).vθ)
      positivity
    positivity
  have hTot : 0 < γ + strategyOneDenVExact C p h αv βv + strategyOneDenRExact C p h αr βr := by
    linarith
  positivity

private lemma strategyOne_control_ratio {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) {h αv βv αr βr γ vrHat rHat : ℝ} (hh : 0 < h) :
    -(h ^ 2 * (strategyOneNumVExact C p Er h αv βv vrHat +
        strategyOneNumRExact C p Er h αr βr rHat)) /
      (h ^ 2 * (γ + strategyOneDenVExact C p h αv βv + strategyOneDenRExact C p h αr βr)) =
      -(strategyOneNumVExact C p Er h αv βv vrHat + strategyOneNumRExact C p Er h αr βr rHat) /
        (γ + strategyOneDenVExact C p h αv βv + strategyOneDenRExact C p h αr βr) := by
  have hh2_ne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  calc
    -(h ^ 2 * (strategyOneNumVExact C p Er h αv βv vrHat +
        strategyOneNumRExact C p Er h αr βr rHat)) /
      (h ^ 2 * (γ + strategyOneDenVExact C p h αv βv + strategyOneDenRExact C p h αr βr))
        = (h ^ 2 * -(strategyOneNumVExact C p Er h αv βv vrHat +
            strategyOneNumRExact C p Er h αr βr rHat)) /
          (h ^ 2 * (γ + strategyOneDenVExact C p h αv βv + strategyOneDenRExact C p h αr βr)) := by
          ring
    _ = -(strategyOneNumVExact C p Er h αv βv vrHat +
          strategyOneNumRExact C p Er h αr βr rHat) /
        (γ + strategyOneDenVExact C p h αv βv + strategyOneDenRExact C p h αr βr) :=
          mul_div_mul_left _ _ hh2_ne

/-- **Proposition 1 (Global Optimality, `prop:istctrl_1`)**:
For any step size `h > 0`, penalty `γ > 0`, weights `α_v, β_v, α_r, β_r ≥ 0`, and bound `M ≥ 0`,
`strategyOneControlExact` minimizes `strategyOneCostScaled` globally over `Set.Icc (-M) M`. -/
theorem strategyOne_isMinOn {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) {h αv βv αr βr γ vrHat rHat M : ℝ}
    (hh : 0 < h) (hγ : 0 < γ)
    (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hαr : 0 ≤ αr) (hβr : 0 ≤ βr) (hM : 0 ≤ M) :
    IsMinOn (strategyOneCostScaled C p Er h αv βv αr βr γ vrHat rHat) (Set.Icc (-M) M)
      (strategyOneControlExact C p Er h αv βv αr βr γ vrHat rHat M hM) := by
  intro u hu
  obtain ⟨D, hq⟩ := strategyOneCostScaled_eq_quadratic C p Er h αv βv αr βr γ vrHat rHat
  have hA := strategyOne_hessian_pos C p hh hγ hαv hβv hαr hβr
  have hmin := isMinOn_quadratic_boxProj
    (C := h ^ 2 * (strategyOneNumVExact C p Er h αv βv vrHat +
      strategyOneNumRExact C p Er h αr βr rHat))
    (D := D) hA hM hu
  dsimp only [strategyOneControlExact]
  rw [← strategyOne_control_ratio C p Er hh]
  simpa only [← hq] using hmin

/-- **Proposition 1 (Uniqueness, `prop:istctrl_1`)**:
`strategyOneControlExact` is the unique global minimizer of `strategyOneCostScaled` on
`Set.Icc (-M) M`. -/
theorem strategyOne_unique_minimizer {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) {h αv βv αr βr γ vrHat rHat M u : ℝ}
    (hh : 0 < h) (hγ : 0 < γ)
    (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hαr : 0 ≤ αr) (hβr : 0 ≤ βr) (hM : 0 ≤ M)
    (hu : u ∈ Set.Icc (-M) M)
    (hmin : ∀ v ∈ Set.Icc (-M) M,
      strategyOneCostScaled C p Er h αv βv αr βr γ vrHat rHat u ≤
        strategyOneCostScaled C p Er h αv βv αr βr γ vrHat rHat v) :
    u = strategyOneControlExact C p Er h αv βv αr βr γ vrHat rHat M hM := by
  obtain ⟨D, hq⟩ := strategyOneCostScaled_eq_quadratic C p Er h αv βv αr βr γ vrHat rHat
  have hA := strategyOne_hessian_pos C p hh hγ hαv hβv hαr hβr
  have huniq := unique_minimizer_quadratic_boxProj (D := D) hA hM hu (fun v hv ↦ by
    have := hmin v hv
    rwa [hq u, hq v] at this)
  dsimp only [strategyOneControlExact]
  rw [← strategyOne_control_ratio C p Er hh]
  exact huniq

/-- Exact agreement between `strategyOneDenVExact`, `strategyOneDenRExact`, `strategyOneNumVExact`,
`strategyOneNumRExact` and the cell-mean expressions `eq:terms_in_B` whenever all particles in cell
`C` share common radius `r₀` and common angular velocity `vθ₀` (in particular for single-particle
cells). -/
theorem strategyOne_uniform_cell_eq {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) {r0 vθ0 : ℝ} (hC : C.Nonempty)
    (hr : ∀ i ∈ C, (p i).r = r0) (hvθ : ∀ i ∈ C, (p i).vθ = vθ0)
    (h αv βv αr βr vrHat rHat : ℝ) :
    strategyOneDenVExact C p h αv βv = strategyOneDenVPaper C p h αv βv ∧
      strategyOneDenRExact C p h αr βr = strategyOneDenRPaper C p h αr βr ∧
      strategyOneNumVExact C p Er h αv βv vrHat =
        strategyOneNumVPaper C p Er h αv βv vrHat ∧
      strategyOneNumRExact C p Er h αr βr rHat =
        strategyOneNumRPaper C p Er h αr βr rHat := by
  have hcard_ne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have hrBar : cellMean C (fun i ↦ (p i).r) = r0 := by
    simp only [cellMean_def, Finset.sum_congr rfl hr, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
  have hvθBar : cellMean C (fun i ↦ (p i).vθ) = vθ0 := by
    simp only [cellMean_def, Finset.sum_congr rfl hvθ, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
  have hvθSqBar : cellMean C (fun i ↦ (p i).vθ ^ 2) = vθ0 ^ 2 := by
    have hsq : ∀ i ∈ C, (p i).vθ ^ 2 = vθ0 ^ 2 := fun i hi ↦ by rw [hvθ i hi]
    simp only [cellMean_def, Finset.sum_congr rfl hsq, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
  have hcentBar : cellMean C (fun i ↦ (p i).vθ ^ 2 / (p i).r) = vθ0 ^ 2 / r0 := by
    have hc : ∀ i ∈ C, (p i).vθ ^ 2 / (p i).r = vθ0 ^ 2 / r0 := fun i hi ↦ by
      rw [hvθ i hi, hr i hi]
    simp only [cellMean_def, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
  have haBar : cellMean C (fun i ↦ explicitVrDrift h (Er i) (p i)) =
      cellMean C (fun i ↦ (p i).vr) + h * (vθ0 ^ 2 / r0) + h * cellMean C Er := by
    have hsplit : (∑ i ∈ C, explicitVrDrift h (Er i) (p i)) =
        (∑ i ∈ C, (p i).vr) + h * (∑ i ∈ C, (p i).vθ ^ 2 / (p i).r) + h * ∑ i ∈ C, Er i := by
      simp only [explicitVrDrift_def, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcentSum : (∑ i ∈ C, (p i).vθ ^ 2 / (p i).r) / (C.card : ℝ) = vθ0 ^ 2 / r0 := by
      rw [← cellMean_def]
      exact hcentBar
    simp only [cellMean_def, hsplit]
    calc
      ((∑ i ∈ C, (p i).vr) + h * (∑ i ∈ C, (p i).vθ ^ 2 / (p i).r) + h * ∑ i ∈ C, Er i) /
          (C.card : ℝ) =
        (∑ i ∈ C, (p i).vr) / (C.card : ℝ) +
          h * ((∑ i ∈ C, (p i).vθ ^ 2 / (p i).r) / (C.card : ℝ)) +
          h * ((∑ i ∈ C, Er i) / (C.card : ℝ)) := by ring
      _ = (∑ i ∈ C, (p i).vr) / (C.card : ℝ) + h * (vθ0 ^ 2 / r0) +
          h * ((∑ i ∈ C, Er i) / (C.card : ℝ)) := by rw [hcentSum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [strategyOneDenVExact, strategyOneDenVPaper]
    rw [hvθBar, hvθSqBar]
    ring
  · dsimp only [strategyOneDenRExact, strategyOneDenRPaper]
    rw [hvθBar, hvθSqBar]
    ring
  · dsimp only [strategyOneNumVExact, strategyOneNumVPaper]
    rw [hvθBar, hrBar, haBar]
    simp only [cellMean_def, explicitVrDrift_def]
    ring
  · dsimp only [strategyOneNumRExact, strategyOneNumRPaper]
    rw [hvθBar, hrBar, haBar]
    simp only [cellMean_def, explicitVrDrift_def]
    have hsum :
        (∑ i ∈ C, (p i).vθ * ((p i).r + h * ((p i).vr + h * ((p i).vθ ^ 2 / (p i).r) + h * Er i) -
          r0)) =
        (∑ i ∈ C, (p i).vθ * ((p i).r + h * (p i).vr + h ^ 2 * ((p i).vθ ^ 2 / (p i).r) +
          h ^ 2 * Er i - r0)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    ring

/-- **Proposition 1 (Continuous-Time Limit `h → 0⁺`, `eq:Bk_strategy1`)**:
For `γ > 0` and `M ≥ 0`, as `h → 0⁺` (`nhdsWithin 0 (Set.Ioi 0)`), `strategyOneControlExact`
converges to `strategyOneControlCont`. -/
theorem strategyOne_tendsto_continuous {ι : Type*} (C : Finset ι) (p : ι → PolarParticle)
    (Er : ι → ℝ) {αv βv αr βr γ vrHat rHat M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) :
    Filter.Tendsto
      (fun h ↦ strategyOneControlExact C p Er h αv βv αr βr γ vrHat rHat M hM)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (strategyOneControlCont C p αv βv αr βr γ vrHat rHat M hM)) := by
  dsimp only [strategyOneControlExact, strategyOneControlCont]
  apply boxProj_tendsto
  have hContNumV : Continuous (fun h ↦ strategyOneNumVExact C p Er h αv βv vrHat) := by
    dsimp only [strategyOneNumVExact]
    simp only [explicitVrDrift_def, cellMean_def]
    fun_prop
  have hEqNumV : strategyOneNumVExact C p Er 0 αv βv vrHat =
      strategyOneNumVCont C p αv βv vrHat := by
    dsimp only [strategyOneNumVExact, strategyOneNumVCont]
    simp only [explicitVrDrift_def, cellMean_def, zero_mul, add_zero]
    ring
  have hNumV : Filter.Tendsto (fun h ↦ strategyOneNumVExact C p Er h αv βv vrHat)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (strategyOneNumVCont C p αv βv vrHat)) :=
    (hEqNumV ▸ hContNumV.tendsto 0).mono_left nhdsWithin_le_nhds
  have hContNumR : Continuous (fun h ↦ strategyOneNumRExact C p Er h αr βr rHat) := by
    dsimp only [strategyOneNumRExact]
    simp only [explicitVrDrift_def, cellMean_def]
    fun_prop
  have hEqNumR : strategyOneNumRExact C p Er 0 αr βr rHat =
      strategyOneNumRCont C p αr βr rHat := by
    dsimp only [strategyOneNumRExact, strategyOneNumRCont]
    simp only [explicitVrDrift_def, cellMean_def, zero_mul, add_zero]
    ring
  have hNumR : Filter.Tendsto (fun h ↦ strategyOneNumRExact C p Er h αr βr rHat)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (strategyOneNumRCont C p αr βr rHat)) :=
    (hEqNumR ▸ hContNumR.tendsto 0).mono_left nhdsWithin_le_nhds
  have hContDenV : Continuous (fun h ↦ strategyOneDenVExact C p h αv βv) := by
    dsimp only [strategyOneDenVExact]
    fun_prop
  have hEqDenV : strategyOneDenVExact C p 0 αv βv = 0 := by
    dsimp only [strategyOneDenVExact]
    ring
  have hDenV : Filter.Tendsto (fun h ↦ strategyOneDenVExact C p h αv βv)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hEqDenV ▸ hContDenV.tendsto 0).mono_left nhdsWithin_le_nhds
  have hContDenR : Continuous (fun h ↦ strategyOneDenRExact C p h αr βr) := by
    dsimp only [strategyOneDenRExact]
    fun_prop
  have hEqDenR : strategyOneDenRExact C p 0 αr βr = 0 := by
    dsimp only [strategyOneDenRExact]
    ring
  have hDenR : Filter.Tendsto (fun h ↦ strategyOneDenRExact C p h αr βr)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hEqDenR ▸ hContDenR.tendsto 0).mono_left nhdsWithin_le_nhds
  have hDen : Filter.Tendsto
      (fun h ↦ γ + strategyOneDenVExact C p h αv βv + strategyOneDenRExact C p h αr βr)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds γ) := by
    convert (tendsto_const_nhds.add hDenV).add hDenR using 2
    ring
  exact (hNumV.add hNumR).neg.div hDen hγ.ne'

attribute [nolint defsWithUnderscore]
  strategyOneCostScaled strategyOneNumVExact strategyOneNumRExact strategyOneDenVExact
  strategyOneDenRExact strategyOneNumVPaper strategyOneNumRPaper strategyOneDenVPaper
  strategyOneDenRPaper strategyOneNumVCont strategyOneNumRCont strategyOneControlExact
  strategyOneControlCont

end Papers.arxiv_2511_10214
end
