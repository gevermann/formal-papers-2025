module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Heidema, H. J. van Waarde, B.
   Besselink, "Learning in Memristive Neural Networks", arXiv:2507.15324,
   https://arxiv.org/abs/2507.15324v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15324.Reading
public import Papers.arxiv_2507_15324.Writing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Layer Signed-Pair Memristive Networks (Remark 4 and Section VII-B)

This module formalizes the multi-layer signed-pair memristive neural network circuit of Heidema,
van Waarde, and Besselink (`arXiv:2507.15324v1`, Remark 4 and Section VII-B), where each layer `ℓ`
uses a `(2 n_ℓ) × n_{ℓ-1}` doubled crossbar (positive half `φ₀⁺, S⁺` and negative half `φ₀⁻, S⁻`)
with differential activation `P_k^ℓ(t) = σ(J_bar_k^{ℓ,+}(t) - J_bar_k^{ℓ,-}(t))`.

## Main declarations

- `Papers.arxiv_2507_15324.hardwareSignedVoltage`,
  `Papers.arxiv_2507_15324.hardwareSignedFluxPos`,
  `Papers.arxiv_2507_15324.hardwareSignedFluxNeg`,
  `Papers.arxiv_2507_15324.hardwareSignedCurrentPos`,
  `Papers.arxiv_2507_15324.hardwareSignedCurrentNeg`,
  `Papers.arxiv_2507_15324.hardwareSignedOutput`: multi-layer signed-pair circuit trajectories.
- `Papers.arxiv_2507_15324.doubledCrossbarFlux`,
  `Papers.arxiv_2507_15324.doubledCrossbarSwitches`,
  `Papers.arxiv_2507_15324.hardwareSigned_eq_doubledCrossbar`: exact equivalence with a single
  `(2 n_ℓ) × n_{ℓ-1}` crossbar array per layer.
- `Papers.arxiv_2507_15324.lemma_signed_odd_voltage`,
  `Papers.arxiv_2507_15324.SolvesSignedInferenceProblem`,
  `Papers.arxiv_2507_15324.theorem_signed_inference_of_switches`,
  `Papers.arxiv_2507_15324.theorem_signed_inference_allClosed`: non-invasive multi-layer
  signed-pair inference (Remark 4 and Section VII-B) for arbitrary constant binary switches
  `S⁺, S⁻` and for all switches closed.
- `Papers.arxiv_2507_15324.hardwareSigned_eq_unsigned_of_neg_zero`,
  `Papers.arxiv_2507_15324.hardwareSigned_reading_pos_of_neg_zero`,
  `Papers.arxiv_2507_15324.hardwareSigned_writing_pos_of_neg_zero`,
  `Papers.arxiv_2507_15324.hardwareSigned_negTarget_eq_unsigned`,
  `Papers.arxiv_2507_15324.hardwareSigned_reading_neg_single`,
  `Papers.arxiv_2507_15324.hardwareSigned_writing_neg_single`: exact reductions and
  single-memristor reading/writing theorems showing that Remark 4 reading and writing algorithms
  carry over directly to positive and negative memristor halves by opening complementary switches.

## Source correspondence

- `Memristors/ANN_in_hardware.tex` (`\label{remark: pair of memristors}`, lines 44--56):
  doubled-row signed-weight circuit.
- `Applications/Application2.tex` (`\label{sec: mnist example}`, lines 14--28): switched
  memristor-pair implementation and differential activation
  `P_k^ℓ = σ(J_bar_k^ℓ - J_bar_{k+n_ℓ}^ℓ)`.

## Formalization notes

See `Papers/arxiv_2507_15324/Applications.lean` and `Papers/arxiv_2507_15324/README.md`
(`## Formalization Notes`) for `Applications/Application2.tex` lines 19--21
(`\hat{M}^ℓ ∈ \mathcal{D}^ℓ` and `\varphi_0^ℓ`).
-/

public section

namespace Papers.arxiv_2507_15324

open MeasureTheory Set
open scoped Matrix

/-! ### Multi-Layer Signed-Pair Hardware Circuit Dynamics -/

section SignedCircuit

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Layer voltages `P^0, …, P^L` of a signed-pair hardware ANN with differential activation
`P^ℓ(t) = σ(J_bar^{ℓ,+}(t) - J_bar^{ℓ,-}(t))`. -/
noncomputable def hardwareSignedVoltage (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) : ∀ κ : Fin (L + 1), ℝ → Fin (n κ) → ℝ :=
  Fin.induction u fun ℓ prev t ↦ applyActivation σ
    (crossbarRowCurrent W (φ₀_pos ℓ) (S_pos ℓ) prev t -
      crossbarRowCurrent W (φ₀_neg ℓ) (S_neg ℓ) prev t)

/-- Flux trajectory `φ^{ℓ,+}(t)` of the positive-weight memristor half at layer `ℓ`. -/
noncomputable def hardwareSignedFluxPos (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) :
    Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ :=
  crossbarFluxTrajectory (φ₀_pos ℓ) (S_pos ℓ)
    (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) t

/-- Flux trajectory `φ^{ℓ,-}(t)` of the negative-weight memristor half at layer `ℓ`. -/
noncomputable def hardwareSignedFluxNeg (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) :
    Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ :=
  crossbarFluxTrajectory (φ₀_neg ℓ) (S_neg ℓ)
    (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) t

/-- Row-terminal current `J_bar^{ℓ,+}(t)` of the positive-weight crossbar half at layer `ℓ`. -/
noncomputable def hardwareSignedCurrentPos (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) : Fin (n ℓ.succ) → ℝ :=
  crossbarRowCurrent W (φ₀_pos ℓ) (S_pos ℓ)
    (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) t

/-- Row-terminal current `J_bar^{ℓ,-}(t)` of the negative-weight crossbar half at layer `ℓ`. -/
noncomputable def hardwareSignedCurrentNeg (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) : Fin (n ℓ.succ) → ℝ :=
  crossbarRowCurrent W (φ₀_neg ℓ) (S_neg ℓ)
    (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) t

/-- Output potential `P^L(t)` of the multi-layer signed-pair hardware ANN. -/
noncomputable def hardwareSignedOutput (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (t : ℝ) : Fin (n (Fin.last L)) → ℝ :=
  hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u (Fin.last L) t

@[simp]
theorem hardwareSignedVoltage_zero (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) :
    hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u 0 = u := by rfl

theorem hardwareSignedFluxPos_def (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) :
    hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t =
      crossbarFluxTrajectory (φ₀_pos ℓ) (S_pos ℓ)
        (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) t := by rfl

theorem hardwareSignedFluxNeg_def (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) :
    hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t =
      crossbarFluxTrajectory (φ₀_neg ℓ) (S_neg ℓ)
        (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) t := by rfl

theorem hardwareSignedCurrentPos_def (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) :
    hardwareSignedCurrentPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t =
      crossbarRowCurrent W (φ₀_pos ℓ) (S_pos ℓ)
        (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) t := by rfl

theorem hardwareSignedCurrentNeg_def (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) :
    hardwareSignedCurrentNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t =
      crossbarRowCurrent W (φ₀_neg ℓ) (S_neg ℓ)
        (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) t := by rfl

@[simp]
theorem hardwareSignedVoltage_succ (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) :
    hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.succ t =
      applyActivation σ
        (hardwareSignedCurrentPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t -
          hardwareSignedCurrentNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t) := by rfl

@[simp]
theorem hardwareSignedFluxPos_apply (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)) :
    hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t a b =
      φ₀_pos ℓ a b + ∫ r in (0 : ℝ)..t, S_pos ℓ r a b *
        hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc r b := by
  simp [hardwareSignedFluxPos]

@[simp]
theorem hardwareSignedFluxNeg_apply (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)) :
    hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t a b =
      φ₀_neg ℓ a b + ∫ r in (0 : ℝ)..t, S_neg ℓ r a b *
        hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc r b := by
  simp [hardwareSignedFluxNeg]

theorem hardwareSignedOutput_def (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (t : ℝ) :
    hardwareSignedOutput σ W φ₀_pos φ₀_neg S_pos S_neg u t =
      hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u (Fin.last L) t := by rfl

@[simp]
theorem hardwareSignedOutput_apply (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (t : ℝ) (k : Fin (n (Fin.last L))) :
    hardwareSignedOutput σ W φ₀_pos φ₀_neg S_pos S_neg u t k =
      hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u (Fin.last L) t k := by rfl

/-- Doubled `(n_out + n_out) × n_in` flux matrix packing positive rows `0, …, n_out - 1` above
negative rows `n_out, …, 2 n_out - 1`. -/
def doubledCrossbarFlux {n_out n_in : ℕ}
    (φ_pos φ_neg : Matrix (Fin n_out) (Fin n_in) ℝ) : Matrix (Fin (n_out + n_out)) (Fin n_in) ℝ :=
  Matrix.of fun k j ↦
    if hk : k.val < n_out then φ_pos ⟨k.val, hk⟩ j else φ_neg ⟨k.val - n_out, by omega⟩ j

theorem doubledCrossbarFlux_def {n_out n_in : ℕ}
    (φ_pos φ_neg : Matrix (Fin n_out) (Fin n_in) ℝ) :
    doubledCrossbarFlux φ_pos φ_neg = Matrix.of (fun k j ↦
      if hk : k.val < n_out then φ_pos ⟨k.val, hk⟩ j
      else φ_neg ⟨k.val - n_out, by omega⟩ j) := by rfl

@[simp]
theorem doubledCrossbarFlux_left {n_out n_in : ℕ}
    (φ_pos φ_neg : Matrix (Fin n_out) (Fin n_in) ℝ) (k : Fin n_out) (j : Fin n_in) :
    doubledCrossbarFlux φ_pos φ_neg ⟨k.val, by omega⟩ j = φ_pos k j := by
  simp [doubledCrossbarFlux]

@[simp]
theorem doubledCrossbarFlux_right {n_out n_in : ℕ}
    (φ_pos φ_neg : Matrix (Fin n_out) (Fin n_in) ℝ) (k : Fin n_out) (j : Fin n_in) :
    doubledCrossbarFlux φ_pos φ_neg ⟨k.val + n_out, by omega⟩ j = φ_neg k j := by
  simp [doubledCrossbarFlux, show ¬ (k.val + n_out < n_out) by omega]

/-- Doubled `(n_out + n_out) × n_in` switch matrix matching `doubledCrossbarFlux`. -/
def doubledCrossbarSwitches {n_out n_in : ℕ}
    (S_pos S_neg : Matrix (Fin n_out) (Fin n_in) ℝ) :
    Matrix (Fin (n_out + n_out)) (Fin n_in) ℝ :=
  doubledCrossbarFlux S_pos S_neg

theorem doubledCrossbarSwitches_def {n_out n_in : ℕ}
    (S_pos S_neg : Matrix (Fin n_out) (Fin n_in) ℝ) :
    doubledCrossbarSwitches S_pos S_neg = doubledCrossbarFlux S_pos S_neg := by rfl

/-- Exact correspondence between the split signed-pair layer trajectories and a single doubled
`(2 n_ℓ) × n_{ℓ-1}` crossbar array (`Application2.tex`, lines 16 and 24). -/
theorem hardwareSigned_eq_doubledCrossbar (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) (k : Fin (n ℓ.succ)) :
    let φ_dbl := doubledCrossbarFlux (φ₀_pos ℓ) (φ₀_neg ℓ)
    let S_dbl : ℝ → Matrix (Fin (n ℓ.succ + n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ :=
      fun r ↦ doubledCrossbarSwitches (S_pos ℓ r) (S_neg ℓ r)
    let P_prev := hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc
    let J_dbl := crossbarRowCurrent W φ_dbl S_dbl P_prev t
    (∀ j : Fin (n ℓ.castSucc),
      crossbarFluxTrajectory φ_dbl S_dbl P_prev t ⟨k.val, by omega⟩ j =
        hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t k j ∧
      crossbarFluxTrajectory φ_dbl S_dbl P_prev t ⟨k.val + n ℓ.succ, by omega⟩ j =
        hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t k j) ∧
    (J_dbl ⟨k.val, by omega⟩ = hardwareSignedCurrentPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t k ∧
      J_dbl ⟨k.val + n ℓ.succ, by omega⟩ =
        hardwareSignedCurrentNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t k ∧
      hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.succ t k =
        σ (J_dbl ⟨k.val, by omega⟩ - J_dbl ⟨k.val + n ℓ.succ, by omega⟩)) := by
  intro φ_dbl S_dbl P_prev J_dbl
  have hfl : ∀ j : Fin (n ℓ.castSucc),
      crossbarFluxTrajectory φ_dbl S_dbl P_prev t ⟨k.val, by omega⟩ j =
        hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t k j ∧
      crossbarFluxTrajectory φ_dbl S_dbl P_prev t ⟨k.val + n ℓ.succ, by omega⟩ j =
        hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t k j := fun j ↦ by
    refine ⟨?_, ?_⟩
    · simp only [crossbarFluxTrajectory_apply, hardwareSignedFluxPos_apply, φ_dbl, S_dbl,
        doubledCrossbarSwitches, doubledCrossbarFlux_left]
      rfl
    · simp only [crossbarFluxTrajectory_apply, hardwareSignedFluxNeg_apply, φ_dbl, S_dbl,
        doubledCrossbarSwitches, doubledCrossbarFlux_right]
      rfl
  have hJ1 : J_dbl ⟨k.val, by omega⟩ =
      hardwareSignedCurrentPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t k := by
    simp only [J_dbl, crossbarRowCurrent_apply, hardwareSignedCurrentPos_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hfl j).1]
    simp [S_dbl, doubledCrossbarSwitches, P_prev]
  have hJ2 : J_dbl ⟨k.val + n ℓ.succ, by omega⟩ =
      hardwareSignedCurrentNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t k := by
    simp only [J_dbl, crossbarRowCurrent_apply, hardwareSignedCurrentNeg_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hfl j).2]
    simp [S_dbl, doubledCrossbarSwitches, P_prev]
  exact ⟨hfl, hJ1, hJ2, by simp [hJ1, hJ2]⟩

end SignedCircuit

/-! ### Regularity, Lemma 1 Symmetry, and Multi-Layer Signed Inference (Remark 4 & Sec. VII-B) -/

section SignedInference

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

private lemma continuous_crossbarFlux_coord {n_out n_in : ℕ}
    (φ₀ : Matrix (Fin n_out) (Fin n_in) ℝ) (S : ℝ → Matrix (Fin n_out) (Fin n_in) ℝ)
    (P : ℝ → Fin n_in → ℝ) (hS : ∀ a b, IsLocallyBoundedMeasurable (fun t ↦ S t a b))
    (hP : ∀ b, IsLocallyBoundedMeasurable (fun t ↦ P t b)) (a : Fin n_out) (b : Fin n_in) :
    Continuous (fun t ↦ crossbarFluxTrajectory φ₀ S P t a b) := by
  have hprod := (hS a b).mul (hP b)
  exact (continuous_const.add (intervalIntegral.continuous_primitive
    (fun x y ↦ hprod.intervalIntegrable x y) 0)).congr
    fun t ↦ (crossbarFluxTrajectory_apply φ₀ S P t a b).symm

private lemma isLocallyBoundedMeasurable_crossbarRowCurrent {n_out n_in : ℕ} {W : ℝ → ℝ}
    (hW : Continuous W) (φ₀ : Matrix (Fin n_out) (Fin n_in) ℝ)
    (S : ℝ → Matrix (Fin n_out) (Fin n_in) ℝ) (P : ℝ → Fin n_in → ℝ)
    (hS : ∀ a b, IsLocallyBoundedMeasurable (fun t ↦ S t a b))
    (hP : ∀ b, IsLocallyBoundedMeasurable (fun t ↦ P t b)) (a : Fin n_out) :
    IsLocallyBoundedMeasurable (fun t ↦ crossbarRowCurrent W φ₀ S P t a) := by
  have hterm : ∀ b : Fin n_in, IsLocallyBoundedMeasurable
      (fun t ↦ W (crossbarFluxTrajectory φ₀ S P t a b) * S t a b * P t b) := fun b ↦
    ((isLocallyBoundedMeasurable_of_continuous
      (hW.comp (continuous_crossbarFlux_coord φ₀ S P hS hP a b))).mul (hS a b)).mul (hP b)
  have hsum : ∀ s : Finset (Fin n_in), IsLocallyBoundedMeasurable
      (fun t ↦ ∑ b ∈ s, W (crossbarFluxTrajectory φ₀ S P t a b) * S t a b * P t b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isLocallyBoundedMeasurable_const 0
    | insert b s hbs hs => simpa [Finset.sum_insert hbs] using (hterm b).add hs
  simpa only [crossbarRowCurrent_apply] using hsum Finset.univ

/-- Every layer voltage of the signed-pair circuit is locally bounded and measurable whenever `σ`
and `W` are continuous and the external inputs and switch matrices are locally bounded and
measurable. -/
theorem isLocallyBoundedMeasurable_hardwareSignedVoltage {σ W : ℝ → ℝ}
    (hσ : Continuous σ) (hW : Continuous W)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    {S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    {u : ℝ → Fin (n 0) → ℝ}
    (hS_pos : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ S_pos ℓ t a b))
    (hS_neg : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ S_neg ℓ t a b))
    (hu : ∀ j, IsLocallyBoundedMeasurable (fun t ↦ u t j)) :
    ∀ (κ : Fin (L + 1)) (i : Fin (n κ)),
      IsLocallyBoundedMeasurable
        (fun t ↦ hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u κ t i) := by
  refine Fin.induction (fun j ↦ by simpa using hu j) (fun ℓ ih a ↦ ?_)
  have hp := isLocallyBoundedMeasurable_crossbarRowCurrent hW (φ₀_pos ℓ) (S_pos ℓ)
    (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) (hS_pos ℓ) ih a
  have hn := isLocallyBoundedMeasurable_crossbarRowCurrent hW (φ₀_neg ℓ) (S_neg ℓ)
    (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) (hS_neg ℓ) ih a
  have hneg : IsLocallyBoundedMeasurable
      (fun t ↦ -crossbarRowCurrent W (φ₀_neg ℓ) (S_neg ℓ)
        (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) t a) := by
    simpa only [neg_one_mul] using (isLocallyBoundedMeasurable_const (-1)).mul hn
  have hsub : IsLocallyBoundedMeasurable
      (fun t ↦ crossbarRowCurrent W (φ₀_pos ℓ) (S_pos ℓ)
          (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) t a -
        crossbarRowCurrent W (φ₀_neg ℓ) (S_neg ℓ)
          (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) t a) := by
    simpa [sub_eq_add_neg] using hp.add hneg
  simpa [hardwareSignedVoltage_succ, hardwareSignedCurrentPos_def, hardwareSignedCurrentNeg_def]
    using hsub.comp_continuous hσ

private lemma signed_congr_on_Icc (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L)
    {Sp Sn : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ} {T : ℝ}
    (hSp : ∀ t ∈ Icc 0 T, S_pos ℓ t = Sp) (hSn : ∀ t ∈ Icc 0 T, S_neg ℓ t = Sn)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let P_prev := hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc
    hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t =
      crossbarFluxTrajectory (φ₀_pos ℓ) (fun _ ↦ Sp) P_prev t ∧
    hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t =
      crossbarFluxTrajectory (φ₀_neg ℓ) (fun _ ↦ Sn) P_prev t ∧
    hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.succ t =
      applyActivation σ
        (crossbarRowCurrent W (φ₀_pos ℓ) (fun _ ↦ Sp) P_prev t -
          crossbarRowCurrent W (φ₀_neg ℓ) (fun _ ↦ Sn) P_prev t) := by
  intro P_prev
  have hflp : hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t =
      crossbarFluxTrajectory (φ₀_pos ℓ) (fun _ ↦ Sp) P_prev t := by
    ext a b; simp only [hardwareSignedFluxPos_apply, crossbarFluxTrajectory_apply]; congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht.1] at hr; rw [hSp r ⟨hr.1, le_trans hr.2 ht.2⟩]
  have hfln : hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ t =
      crossbarFluxTrajectory (φ₀_neg ℓ) (fun _ ↦ Sn) P_prev t := by
    ext a b; simp only [hardwareSignedFluxNeg_apply, crossbarFluxTrajectory_apply]; congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht.1] at hr; rw [hSn r ⟨hr.1, le_trans hr.2 ht.2⟩]
  refine ⟨hflp, hfln, ?_⟩
  rw [hardwareSignedVoltage_succ, hardwareSignedCurrentPos_def, hardwareSignedCurrentNeg_def,
    crossbarRowCurrent_def, crossbarRowCurrent_def, crossbarRowCurrent_def, crossbarRowCurrent_def,
    ← hardwareSignedFluxPos_def, ← hardwareSignedFluxNeg_def, hflp, hfln, hSp t ht, hSn t ht]

private lemma isEvenOnInterval_congr_Icc {α : Type*} {f g : ℝ → α} {a b : ℝ}
    (hfg : ∀ t ∈ Icc a b, f t = g t) (hg : IsEvenOnInterval g a b) : IsEvenOnInterval f a b :=
  isEvenOnInterval_iff.mpr fun t ht ↦ by
    rw [hfg t ⟨ht.1, by linarith [ht.1, ht.2]⟩,
      hfg _ ⟨by linarith [ht.1, ht.2], by linarith [ht.1]⟩]
    exact isEvenOnInterval_iff.mp hg t ht

private lemma isOddOnInterval_congr_Icc {α : Type*} [Neg α] {f g : ℝ → α} {a b : ℝ}
    (hfg : ∀ t ∈ Icc a b, f t = g t) (hg : IsOddOnInterval g a b) : IsOddOnInterval f a b :=
  isOddOnInterval_iff.mpr fun t ht ↦ by
    rw [hfg t ⟨ht.1, by linarith [ht.1, ht.2]⟩,
      hfg _ ⟨by linarith [ht.1, ht.2], by linarith [ht.1]⟩]
    exact isOddOnInterval_iff.mp hg t ht

/-- **Lemma 1 for signed memristor pairs** (Remark 4): when `σ` is odd, `S_pos ℓ` and `S_neg ℓ`
are constant on `[0, T]`, and `P^{ℓ-1}` is open-midpoint odd on `[0, T/2]` and `[T/2, T]`, both
`φ^{ℓ,+}` and `φ^{ℓ,-}` are even on both halves and restore to their initial values at `T / 2` and
`T`, and `P^ℓ = σ(J_bar^{ℓ,+} - J_bar^{ℓ,-})` is open-midpoint odd on both halves. -/
theorem lemma_signed_odd_voltage {σ W : ℝ → ℝ} (hσ : Function.Odd σ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    {S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    {u : ℝ → Fin (n 0) → ℝ} (ℓ : Fin L)
    {Sp Sn : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ} {T : ℝ} (hT : 0 < T)
    (hSp : ∀ t ∈ Icc 0 T, S_pos ℓ t = Sp) (hSn : ∀ t ∈ Icc 0 T, S_neg ℓ t = Sn)
    (hP : ∀ b, IsLocallyBoundedMeasurable
      (fun t ↦ hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc t b))
    (hOdd₁ : IsOddOnInterval
      (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) 0 (T / 2))
    (hOdd₂ : IsOddOnInterval
      (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc) (T / 2) T) :
    (IsEvenOnInterval (hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ) 0 (T / 2) ∧
      IsEvenOnInterval (hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ) (T / 2) T) ∧
    (IsEvenOnInterval (hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ) 0 (T / 2) ∧
      IsEvenOnInterval (hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ) (T / 2) T) ∧
    (hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ (T / 2) = φ₀_pos ℓ ∧
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ T = φ₀_pos ℓ ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ (T / 2) = φ₀_neg ℓ ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ T = φ₀_neg ℓ) ∧
    (IsOddOnInterval (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.succ) 0 (T / 2) ∧
      IsOddOnInterval (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.succ) (T / 2) T) :=
  by
  let P_prev := hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ.castSucc
  have hp := crossbar_even_flux_and_odd_voltage_of_isOddOnInterval (W := W) hσ (φ₀_pos ℓ) Sp hP hT
    hOdd₁ hOdd₂
  have hn := crossbar_even_flux_and_odd_voltage_of_isOddOnInterval (W := W) hσ (φ₀_neg ℓ) Sn hP hT
    hOdd₁ hOdd₂
  have hag := fun {t : ℝ} (ht : t ∈ Icc 0 T) ↦
    signed_congr_on_Icc σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ hSp hSn ht
  have hrefl : ∀ {a b : ℝ},
      IsEvenOnInterval (crossbarFluxTrajectory (φ₀_pos ℓ) (fun _ ↦ Sp) P_prev) a b →
      IsEvenOnInterval (crossbarFluxTrajectory (φ₀_neg ℓ) (fun _ ↦ Sn) P_prev) a b →
      IsOddOnInterval P_prev a b →
      IsOddOnInterval (fun t ↦ applyActivation σ
        (crossbarRowCurrent W (φ₀_pos ℓ) (fun _ ↦ Sp) P_prev t -
          crossbarRowCurrent W (φ₀_neg ℓ) (fun _ ↦ Sn) P_prev t)) a b :=
    fun {a b} hEp hEn hOp ↦ isOddOnInterval_iff.mpr fun t ht ↦ by
      ext k; simp only [applyActivation_apply, Pi.neg_apply]
      have hfp := isEvenOnInterval_iff.mp hEp t ⟨ht.1, ht.2.le⟩
      have hfn := isEvenOnInterval_iff.mp hEn t ⟨ht.1, ht.2.le⟩
      have hvp := isOddOnInterval_iff.mp hOp t ht
      have hJ : crossbarRowCurrent W (φ₀_pos ℓ) (fun _ ↦ Sp) P_prev t k -
          crossbarRowCurrent W (φ₀_neg ℓ) (fun _ ↦ Sn) P_prev t k =
          -(crossbarRowCurrent W (φ₀_pos ℓ) (fun _ ↦ Sp) P_prev (a + b - t) k -
            crossbarRowCurrent W (φ₀_neg ℓ) (fun _ ↦ Sn) P_prev (a + b - t) k) := by
        simp only [crossbarRowCurrent_apply]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [congrArg (fun M ↦ M k j) hfp, congrArg (fun M ↦ M k j) hfn, congrFun hvp j,
          Pi.neg_apply]
        ring
      simp only [Pi.sub_apply]
      rw [hJ, hσ]
  exact ⟨⟨isEvenOnInterval_congr_Icc (fun t ht ↦ (hag ⟨ht.1, by linarith [ht.2]⟩).1) hp.1.1,
      isEvenOnInterval_congr_Icc (fun t ht ↦ (hag ⟨by linarith [ht.1], ht.2⟩).1) hp.1.2⟩,
    ⟨isEvenOnInterval_congr_Icc (fun t ht ↦ (hag ⟨ht.1, by linarith [ht.2]⟩).2.1) hn.1.1,
      isEvenOnInterval_congr_Icc (fun t ht ↦ (hag ⟨by linarith [ht.1], ht.2⟩).2.1) hn.1.2⟩,
    ⟨(hag ⟨by linarith, by linarith⟩).1.trans hp.2.1.1,
      (hag ⟨hT.le, le_rfl⟩).1.trans hp.2.1.2,
      (hag ⟨by linarith, by linarith⟩).2.1.trans hn.2.1.1,
      (hag ⟨hT.le, le_rfl⟩).2.1.trans hn.2.1.2⟩,
    ⟨isOddOnInterval_congr_Icc (fun t ht ↦ (hag ⟨ht.1, by linarith [ht.2]⟩).2.2)
        (hrefl hp.1.1 hn.1.1 hOdd₁),
      isOddOnInterval_congr_Icc (fun t ht ↦ (hag ⟨by linarith [ht.1], ht.2⟩).2.2)
        (hrefl hp.1.2 hn.1.2 hOdd₂)⟩⟩

/-- Multi-layer signed-pair **Inference Problem** specification (Remark 4 and Section VII-B):
with binary switch schedules `S_pos, S_neg`, `(Λ_enc, Λ_dec)` (with `Λ_dec` depending only on
`y|_{[0, T]}`) computes `annEval σ M_hat u_hat` from `hardwareSignedOutput` with integrable
trajectories on `[0, T]` while restoring both `φ^{ℓ,+}(T) = φ₀_pos ℓ` and
`φ^{ℓ,-}(T) = φ₀_neg ℓ` for every initial pair realizing `M_hat ℓ`. -/
def SolvesSignedInferenceProblem (σ W : ℝ → ℝ)
    (M_hat : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (T : ℝ)
    (Λ_enc : (Fin (n 0) → ℝ) → ℝ → Fin (n 0) → ℝ)
    (Λ_dec : (ℝ → Fin (n (Fin.last L)) → ℝ) → Fin (n (Fin.last L)) → ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) : Prop :=
  0 < T ∧
    (∀ (ℓ : Fin L), ∀ t ∈ Icc 0 T, IsSwitchMatrix (S_pos ℓ t) ∧ IsSwitchMatrix (S_neg ℓ t)) ∧
    (∀ y₁ y₂ : ℝ → Fin (n (Fin.last L)) → ℝ,
      (∀ t ∈ Icc 0 T, y₁ t = y₂ t) → Λ_dec y₁ = Λ_dec y₂) ∧
    ∀ (u_hat : Fin (n 0) → ℝ)
      (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ),
      (∀ ℓ : Fin L,
        memductanceMatrix W (φ₀_pos ℓ) ⊙ S_pos ℓ (T / 2) -
          memductanceMatrix W (φ₀_neg ℓ) ⊙ S_neg ℓ (T / 2) = M_hat ℓ) →
        (∀ j : Fin (n 0), IntervalIntegrable (fun r ↦ Λ_enc u_hat r j) volume 0 T) ∧
        (∀ (ℓ : Fin L) (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)),
          IntervalIntegrable
            (fun r ↦ S_pos ℓ r a b *
              hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg (Λ_enc u_hat) ℓ.castSucc r b)
            volume 0 T) ∧
        (∀ (ℓ : Fin L) (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)),
          IntervalIntegrable
            (fun r ↦ S_neg ℓ r a b *
              hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg (Λ_enc u_hat) ℓ.castSucc r b)
            volume 0 T) ∧
        Λ_dec (hardwareSignedOutput σ W φ₀_pos φ₀_neg S_pos S_neg (Λ_enc u_hat)) =
          annEval σ M_hat u_hat ∧
        ∀ ℓ : Fin L,
          hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg (Λ_enc u_hat) ℓ T = φ₀_pos ℓ ∧
          hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg (Λ_enc u_hat) ℓ T = φ₀_neg ℓ

theorem solvesSignedInferenceProblem_def (σ W : ℝ → ℝ)
    (M_hat : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (T : ℝ)
    (Λ_enc : (Fin (n 0) → ℝ) → ℝ → Fin (n 0) → ℝ)
    (Λ_dec : (ℝ → Fin (n (Fin.last L)) → ℝ) → Fin (n (Fin.last L)) → ℝ)
    (S_pos S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) :
    SolvesSignedInferenceProblem σ W M_hat T Λ_enc Λ_dec S_pos S_neg =
      (0 < T ∧
        (∀ (ℓ : Fin L), ∀ t ∈ Icc 0 T, IsSwitchMatrix (S_pos ℓ t) ∧ IsSwitchMatrix (S_neg ℓ t)) ∧
        (∀ y₁ y₂ : ℝ → Fin (n (Fin.last L)) → ℝ,
          (∀ t ∈ Icc 0 T, y₁ t = y₂ t) → Λ_dec y₁ = Λ_dec y₂) ∧
        ∀ (u_hat : Fin (n 0) → ℝ)
          (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ),
          (∀ ℓ : Fin L,
            memductanceMatrix W (φ₀_pos ℓ) ⊙ S_pos ℓ (T / 2) -
              memductanceMatrix W (φ₀_neg ℓ) ⊙ S_neg ℓ (T / 2) = M_hat ℓ) →
            (∀ j : Fin (n 0), IntervalIntegrable (fun r ↦ Λ_enc u_hat r j) volume 0 T) ∧
            (∀ (ℓ : Fin L) (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)),
              IntervalIntegrable
                (fun r ↦ S_pos ℓ r a b *
                  hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg
                    (Λ_enc u_hat) ℓ.castSucc r b)
                volume 0 T) ∧
            (∀ (ℓ : Fin L) (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)),
              IntervalIntegrable
                (fun r ↦ S_neg ℓ r a b *
                  hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg
                    (Λ_enc u_hat) ℓ.castSucc r b)
                volume 0 T) ∧
            Λ_dec (hardwareSignedOutput σ W φ₀_pos φ₀_neg S_pos S_neg (Λ_enc u_hat)) =
              annEval σ M_hat u_hat ∧
            ∀ ℓ : Fin L,
              hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg (Λ_enc u_hat) ℓ T = φ₀_pos ℓ ∧
              hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg (Λ_enc u_hat) ℓ T =
                φ₀_neg ℓ) := by
  rfl

/-- **Remark 4 & Section VII-B Multi-Layer Signed Inference**: for any continuous odd `σ`,
continuous `W`, `τ > 0`, and constant binary switch matrices `(Sp, Sn)`, `(inferenceEncode τ,
inferenceDecode (4 * τ))` solves `SolvesSignedInferenceProblem` on horizon `T = 4τ` (matching
switched weights `W(φ₀^+) ⊙ Sp - W(φ₀^-) ⊙ Sn = M_hat` as in `Application2.tex`, line 16). -/
theorem theorem_signed_inference_of_switches {σ W : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_odd : Function.Odd σ) (hW : Continuous W)
    (M_hat : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (Sp Sn : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (hSp : ∀ ℓ, IsSwitchMatrix (Sp ℓ)) (hSn : ∀ ℓ, IsSwitchMatrix (Sn ℓ)) :
    SolvesSignedInferenceProblem σ W M_hat (4 * τ) (inferenceEncode τ) (inferenceDecode (4 * τ))
      (fun ℓ _ ↦ Sp ℓ) (fun ℓ _ ↦ Sn ℓ) := by
  have hT : 0 < 4 * τ := by linarith
  have hHalf_eq : (4 * τ) / 2 = 2 * τ := by ring
  let S_pos : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ := fun ℓ _ ↦ Sp ℓ
  let S_neg : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ := fun ℓ _ ↦ Sn ℓ
  rw [solvesSignedInferenceProblem_def]
  refine ⟨hT, fun ℓ _ _ ↦ ⟨hSp ℓ, hSn ℓ⟩, ?_, fun u_hat φ₀_pos φ₀_neg hM ↦ ?_⟩
  · intro y₁ y₂ hy
    simp only [inferenceDecode_def]
    exact hy ((4 * τ) / 2) ⟨by linarith, by linarith⟩
  let u := inferenceEncode τ u_hat
  have hSp_meas : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ S_pos ℓ t a b) :=
    fun _ _ _ ↦ isLocallyBoundedMeasurable_const _
  have hSn_meas : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ S_neg ℓ t a b) :=
    fun _ _ _ ↦ isLocallyBoundedMeasurable_const _
  have hV_meas := isLocallyBoundedMeasurable_hardwareSignedVoltage hσ_cont hW φ₀_pos φ₀_neg
    (S_pos := S_pos) (S_neg := S_neg) (u := u)
    hSp_meas hSn_meas (isLocallyBoundedMeasurable_inferenceEncode τ u_hat)
  have hOdd_all : ∀ κ : Fin (L + 1),
      IsOddOnInterval
        (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u κ) 0 ((4 * τ) / 2) ∧
      IsOddOnInterval
        (hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u κ) ((4 * τ) / 2) (4 * τ) :=
    Fin.induction
      (by rw [hardwareSignedVoltage_zero, hHalf_eq]
          exact ⟨isOddOnInterval_inferenceEncode_left hτ u_hat,
            isOddOnInterval_inferenceEncode_right hτ u_hat⟩)
      (fun ℓ ih ↦ (lemma_signed_odd_voltage hσ_odd φ₀_pos φ₀_neg (S_pos := S_pos) (S_neg := S_neg)
        (u := u) ℓ hT (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (hV_meas ℓ.castSucc) ih.1 ih.2).2.2.2)
  have hRest : ∀ ℓ : Fin L,
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ ((4 * τ) / 2) = φ₀_pos ℓ ∧
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ (4 * τ) = φ₀_pos ℓ ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ ((4 * τ) / 2) = φ₀_neg ℓ ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos S_neg u ℓ (4 * τ) = φ₀_neg ℓ := fun ℓ ↦
    (lemma_signed_odd_voltage hσ_odd φ₀_pos φ₀_neg (S_pos := S_pos) (S_neg := S_neg)
      (u := u) ℓ hT (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (hV_meas ℓ.castSucc)
      (hOdd_all ℓ.castSucc).1 (hOdd_all ℓ.castSucc).2).2.2.1
  have hAct : ∀ κ : Fin (L + 1),
      hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos S_neg u κ ((4 * τ) / 2) =
        annActivity σ M_hat u_hat κ :=
    Fin.induction
      (by rw [hardwareSignedVoltage_zero, annActivity_zero, hHalf_eq]
          exact inferenceEncode_midpoint hτ.le u_hat)
      (fun ℓ ih ↦ by
        rw [hardwareSignedVoltage_succ, annActivity_succ, hardwareSignedCurrentPos_def,
          hardwareSignedCurrentNeg_def, crossbarRowCurrent_def, crossbarRowCurrent_def,
          ← hardwareSignedFluxPos_def, ← hardwareSignedFluxNeg_def, (hRest ℓ).1, (hRest ℓ).2.2.1,
          ← Matrix.sub_mulVec, hM ℓ, ih])
  refine ⟨fun j ↦ (isLocallyBoundedMeasurable_inferenceEncode τ u_hat j).intervalIntegrable 0 _,
    fun ℓ a b ↦ ((hSp_meas ℓ a b).mul (hV_meas ℓ.castSucc b)).intervalIntegrable 0 _,
    fun ℓ a b ↦ ((hSn_meas ℓ a b).mul (hV_meas ℓ.castSucc b)).intervalIntegrable 0 _,
    ?_, fun ℓ ↦ ⟨(hRest ℓ).2.1, (hRest ℓ).2.2.2⟩⟩
  rw [inferenceDecode_def, hardwareSignedOutput_def, annEval_def]
  exact hAct (Fin.last L)

/-- **Remark 4 (All-Closed Signed Inference)**: with all switches closed (`allClosedSwitches`),
`(inferenceEncode τ, inferenceDecode (4 * τ))` solves `SolvesSignedInferenceProblem` whenever
`W(φ₀^+) - W(φ₀^-) = M_hat`. -/
theorem theorem_signed_inference_allClosed {σ W : ℝ → ℝ} {η : ℝ}
    (hσ : IsActivationFunction σ η) (hW : Continuous W)
    (M_hat : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    SolvesSignedInferenceProblem σ W M_hat (4 * τ) (inferenceEncode τ) (inferenceDecode (4 * τ))
      allClosedSwitches allClosedSwitches := by
  have hmain := theorem_signed_inference_of_switches hσ.continuous hσ.odd hW M_hat hτ
    (fun _ ↦ Matrix.of fun _ _ ↦ 1) (fun _ ↦ Matrix.of fun _ _ ↦ 1)
    (fun _ ↦ isSwitchMatrix_ones) (fun _ ↦ isSwitchMatrix_ones)
  have hsw : (fun (ℓ : Fin L) (_ : ℝ) ↦ Matrix.of fun (_ : Fin (n ℓ.succ))
      (_ : Fin (n ℓ.castSucc)) ↦ (1 : ℝ)) = allClosedSwitches := by
    ext ℓ t a b; simp
  simpa [hsw] using hmain

end SignedInference

/-! ### Remark 4 Reading and Writing Reductions by Complementary Switch Opening -/

section SignedReadingAndWriting

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- When all negative-half switches are open (`S_neg = 0`), the signed-pair circuit reduces exactly
to the single-crossbar hardware ANN on `(φ₀_pos, S_pos)` while keeping `φ^{ℓ,-}` frozen at
`φ₀_neg` and `J_bar^{ℓ,-} = 0`. -/
theorem hardwareSigned_eq_unsigned_of_neg_zero (σ W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S_pos : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) :
    (∀ (κ : Fin (L + 1)) (t : ℝ),
      hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos (fun _ _ ↦ 0) u κ t =
        hardwareVoltage σ W φ₀_pos S_pos u κ t) ∧
    (∀ (ℓ : Fin L) (t : ℝ),
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S_pos (fun _ _ ↦ 0) u ℓ t =
        hardwareFlux σ W φ₀_pos S_pos u ℓ t ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S_pos (fun _ _ ↦ 0) u ℓ t = φ₀_neg ℓ ∧
      hardwareSignedCurrentPos σ W φ₀_pos φ₀_neg S_pos (fun _ _ ↦ 0) u ℓ t =
        hardwareCurrent σ W φ₀_pos S_pos u ℓ t ∧
      hardwareSignedCurrentNeg σ W φ₀_pos φ₀_neg S_pos (fun _ _ ↦ 0) u ℓ t = 0) := by
  have hcur_neg0 : ∀ (ℓ : Fin L) (P : ℝ → Fin (n ℓ.castSucc) → ℝ) (t : ℝ),
      crossbarRowCurrent W (φ₀_neg ℓ) (fun _ ↦ 0) P t = 0 := fun ℓ P t ↦ by
    ext k; simp [crossbarRowCurrent_apply]
  have hvolt : ∀ (κ : Fin (L + 1)) (t : ℝ),
      hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos (fun _ _ ↦ 0) u κ t =
        hardwareVoltage σ W φ₀_pos S_pos u κ t :=
    Fin.induction (fun _ ↦ by rw [hardwareSignedVoltage_zero, hardwareVoltage_zero])
      fun ℓ ih t ↦ by
      have hpeq : hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos (fun _ _ ↦ 0) u ℓ.castSucc =
          hardwareVoltage σ W φ₀_pos S_pos u ℓ.castSucc := funext ih
      rw [hardwareSignedVoltage_succ, hardwareVoltage_succ, hardwareSignedCurrentPos_def,
        hardwareSignedCurrentNeg_def, hardwareCurrent_def, hcur_neg0, sub_zero, hpeq]
  refine ⟨hvolt, fun ℓ t ↦ ?_⟩
  have hpeq : hardwareSignedVoltage σ W φ₀_pos φ₀_neg S_pos (fun _ _ ↦ 0) u ℓ.castSucc =
      hardwareVoltage σ W φ₀_pos S_pos u ℓ.castSucc := funext (hvolt ℓ.castSucc)
  refine ⟨by rw [hardwareSignedFluxPos_def, hardwareFlux_def, hpeq],
    by ext a b; simp [hardwareSignedFluxNeg_apply],
    by rw [hardwareSignedCurrentPos_def, hardwareCurrent_def, hpeq],
    hcur_neg0 ℓ _ t⟩

/-- Reading positive-half memductances (`Remark 4`): applying Algorithm 2 `(readingFullInput hn τ,
readingFullSwitches hn τ)` on `S_pos` with `S_neg = 0` reads every `W(φ₀_pos ℓ)` non-invasively
while leaving every `φ_neg ℓ` untouched. -/
theorem hardwareSigned_reading_pos_of_neg_zero {σ W : ℝ → ℝ} {η : ℝ}
    (hσ : IsActivationFunction σ η) (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x)
    (hn : ∀ κ : Fin (L + 1), 0 < n κ) {τ : ℝ} (hτ : 0 < τ)
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) :
    let T := (4 * τ) * (totalMemristorCount n : ℝ)
    let u := readingFullInput hn τ
    let S := readingFullSwitches hn τ
    (∀ ℓ : Fin L,
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S (fun _ _ ↦ 0) u ℓ T = φ₀_pos ℓ ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S (fun _ _ ↦ 0) u ℓ T = φ₀_neg ℓ) ∧
    ∀ φ₀_pos_bar : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ,
      (∀ (ℓ : Fin L), ∀ t ∈ Icc 0 T,
        hardwareSignedCurrentPos σ W φ₀_pos φ₀_neg S (fun _ _ ↦ 0) u ℓ t =
          hardwareSignedCurrentPos σ W φ₀_pos_bar φ₀_neg S (fun _ _ ↦ 0) u ℓ t) →
      ∀ ℓ : Fin L, memductanceMatrix W (φ₀_pos ℓ) = memductanceMatrix W (φ₀_pos_bar ℓ) := by
  intro T u S
  have hread := corollary_reading_full hσ hW_cont hW_pos hn hτ
  have hmem_eq : ∀ φ₀_bar : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ,
      (∀ (ℓ : Fin L), ∀ t ∈ Icc 0 T,
        hardwareCurrent σ W φ₀_pos S u ℓ t = hardwareCurrent σ W φ₀_bar S u ℓ t) →
      ∀ ℓ : Fin L, memductanceMatrix W (φ₀_pos ℓ) = memductanceMatrix W (φ₀_bar ℓ) :=
    fun φ₀_bar hJ ↦ hread.memductanceMatrix_eq_of_hardwareCurrent_eq hJ
  rw [solvesReadingProblem_def] at hread
  have heq := fun φp ↦ hardwareSigned_eq_unsigned_of_neg_zero σ W φp φ₀_neg S u
  refine ⟨fun ℓ ↦ ⟨((heq φ₀_pos).2 ℓ T).1.trans (hread.2.2.2 φ₀_pos ℓ).2.2,
      ((heq φ₀_pos).2 ℓ T).2.1⟩, fun φ₀_pos_bar hJ ↦ ?_⟩
  refine hmem_eq φ₀_pos_bar fun ℓ t ht ↦ ?_
  rw [← ((heq φ₀_pos).2 ℓ t).2.2.1, ← ((heq φ₀_pos_bar).2 ℓ t).2.2.1]
  exact hJ ℓ t ht

/-- Writing positive-half memductances (`Remark 4`): any solution `(T_hat, P₀, S)` from
`corollary_writing_full` applied to `S_pos` with `S_neg = 0` steers `W(φ_pos^ℓ(T_hat))` within `ε`
of `W_d_pos ℓ` while leaving `φ_neg` unchanged. -/
theorem hardwareSigned_writing_pos_of_neg_zero {σ W : ℝ → ℝ} {η β W_min W_max : ℝ}
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    (hn : ∀ κ : Fin (L + 1), 0 < n κ) {ε : ℝ} (hε : 0 < ε)
    {W_d_pos : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hWd : ∀ ℓ, W_d_pos ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)))
    {α T : Fin L → ℝ}
    (hparams : ∀ ℓ : Fin L, 0 < α ℓ ∧ 0 < T ℓ ∧ T ℓ * α ℓ ≤ 1 / (β * (η * W_max) ^ ℓ.val))
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) :
    ∃ (T_hat : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
      (P₀ : ℝ → Fin (n 0) → ℝ)
      (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ),
      let T_tot := ∑ ℓ : Fin L, ∑ k : Fin (n ℓ.succ), ∑ j : Fin (n ℓ.castSucc), T_hat ℓ k j
      (∀ ℓ k j, 0 ≤ T_hat ℓ k j) ∧ 0 ≤ T_tot ∧
      (∀ (ℓ : Fin L), ∀ t ∈ Icc 0 T_tot, IsSwitchMatrix (S ℓ t)) ∧
      (∀ ℓ k j,
        |W_d_pos ℓ k j -
          W (hardwareSignedFluxPos σ W φ₀_pos φ₀_neg S (fun _ _ ↦ 0) P₀ ℓ T_tot k j)| ≤ ε) ∧
      (∀ ℓ, hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg S (fun _ _ ↦ 0) P₀ ℓ T_tot = φ₀_neg ℓ) := by
  obtain ⟨T_hat, P₀, S, hT_nn, hwrite⟩ :=
    corollary_writing_full hσ hW hn hε hWd hparams φ₀_pos
  rw [solvesWritingProblem_def] at hwrite
  have heq := hardwareSigned_eq_unsigned_of_neg_zero σ W φ₀_pos φ₀_neg S P₀
  refine ⟨T_hat, P₀, S, hT_nn, hwrite.1, hwrite.2.1, fun ℓ k j ↦ ?_,
    fun ℓ ↦ (heq.2 ℓ _).2.1⟩
  rw [(heq.2 ℓ _).1]
  exact hwrite.2.2.2.2 ℓ k j

/-- Reading or writing a negative-half memristor at layer `ℓ` along a path schedule `S`
(`Remark 4`): setting `S⁺ = S` on `κ ≠ ℓ`, `S⁺ ℓ = 0`, `S⁻ ℓ = S ℓ`, and `S⁻ = 0` on `κ ≠ ℓ` leaves
all `φ⁺` on `κ ≥ ℓ` and all `φ⁻` on `κ ≠ ℓ` frozen, while matching the unsigned circuit
trajectories on `φ_mix κ := if h : κ = ℓ then h ▸ φ₀_neg ℓ else φ₀_pos κ` at all layers `κ ≤ ℓ`
(and freezing all downstream layers `κ > ℓ` when `σ 0 = 0` and `S (ℓ + 1) = 0`). -/
theorem hardwareSigned_negTarget_eq_unsigned {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (W : ℝ → ℝ)
    (φ₀_pos φ₀_neg : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    {ℓ : Fin L} (S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (hS_cut : ∀ κ : Fin L, κ.val = ℓ.val + 1 → ∀ t : ℝ, S κ t = 0)
    (u : ℝ → Fin (n 0) → ℝ) :
    let Sp : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
      fun κ ↦ if κ = ℓ then 0 else S κ
    let Sn : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
      fun κ ↦ if h : κ = ℓ then h ▸ S ℓ else 0
    let φ_mix : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
      fun κ ↦ if h : κ = ℓ then h ▸ φ₀_neg ℓ else φ₀_pos κ
    (∀ (κ : Fin (L + 1)), κ.val ≤ ℓ.val → ∀ t : ℝ,
      hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u κ t =
        hardwareVoltage σ W φ_mix S u κ t) ∧
    (∀ (κ : Fin L), κ.val < ℓ.val → ∀ t : ℝ,
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u κ t =
        hardwareFlux σ W φ_mix S u κ t ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u κ t = φ₀_neg κ) ∧
    (∀ t : ℝ,
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u ℓ t = φ₀_pos ℓ ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u ℓ t =
        hardwareFlux σ W φ_mix S u ℓ t ∧
      hardwareSignedCurrentNeg σ W φ₀_pos φ₀_neg Sp Sn u ℓ t =
        hardwareCurrent σ W φ_mix S u ℓ t) ∧
    (∀ (κ : Fin L), ℓ.val < κ.val → ∀ t : ℝ,
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u κ t = φ₀_pos κ ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u κ t = φ₀_neg κ ∧
      hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u κ.succ t = 0) := by
  intro Sp Sn φ_mix
  have hSp_ne : ∀ {κ : Fin L}, κ ≠ ℓ → Sp κ = S κ := fun {κ} hne ↦ by
    dsimp [Sp]; split_ifs with h <;> [exact absurd h hne; rfl]
  have hSn_ne : ∀ {κ : Fin L}, κ ≠ ℓ → Sn κ = 0 := fun {κ} hne ↦ by
    dsimp [Sn]; split_ifs with h <;> [exact absurd h hne; rfl]
  have hφ_ne : ∀ {κ : Fin L}, κ ≠ ℓ → φ_mix κ = φ₀_pos κ := fun {κ} hne ↦ by
    dsimp [φ_mix]; split_ifs with h <;> [exact absurd h hne; rfl]
  have hSp_ℓ : Sp ℓ = 0 := by dsimp [Sp]; split_ifs with h <;> [rfl; exact absurd rfl h]
  have hSn_ℓ : Sn ℓ = S ℓ := by dsimp [Sn]; split_ifs with h <;> [rfl; exact absurd rfl h]
  have hφ_ℓ : φ_mix ℓ = φ₀_neg ℓ := by dsimp [φ_mix]; split_ifs with h <;> [rfl; exact absurd rfl h]
  have hcur_zero : ∀ {m k : ℕ} (φ : Matrix (Fin m) (Fin k) ℝ) (P : ℝ → Fin k → ℝ) (t : ℝ),
      crossbarRowCurrent W φ 0 P t = 0 := fun _ _ _ ↦ by
    ext a; simp [crossbarRowCurrent_apply]
  have hvolt_le : ∀ (m : ℕ) (hm : m ≤ ℓ.val) (t : ℝ),
      hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u ⟨m, by omega⟩ t =
        hardwareVoltage σ W φ_mix S u ⟨m, by omega⟩ t := by
    intro m; induction m with
    | zero =>
      intro _ t
      change hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u 0 t =
        hardwareVoltage σ W φ_mix S u 0 t
      rw [hardwareSignedVoltage_zero, hardwareVoltage_zero]
    | succ m ih =>
      intro hm t
      let κ : Fin L := ⟨m, by omega⟩
      have hne : κ ≠ ℓ := fun h ↦ by have := congrArg Fin.val h; dsimp [κ] at this; omega
      have hSpκ : Sp κ = S κ := hSp_ne hne
      have hSnκ : Sn κ = 0 := hSn_ne hne
      have hφκ : φ_mix κ = φ₀_pos κ := hφ_ne hne
      have hv_prev : hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u κ.castSucc =
          hardwareVoltage σ W φ_mix S u κ.castSucc := funext (ih (by omega))
      change hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u κ.succ t =
        hardwareVoltage σ W φ_mix S u κ.succ t
      rw [hardwareSignedVoltage_succ, hardwareVoltage_succ, hardwareSignedCurrentPos_def,
        hardwareSignedCurrentNeg_def, hardwareCurrent_def, hSpκ, hSnκ, hφκ, hv_prev]
      rw [hcur_zero, sub_zero]
  have hvolt_le' : ∀ (κ : Fin (L + 1)), κ.val ≤ ℓ.val → ∀ t : ℝ,
      hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u κ t =
        hardwareVoltage σ W φ_mix S u κ t := fun κ hκ t ↦ hvolt_le κ.val hκ t
  have hlt : ∀ (κ : Fin L), κ.val < ℓ.val → ∀ t : ℝ,
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u κ t =
        hardwareFlux σ W φ_mix S u κ t ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u κ t = φ₀_neg κ := fun κ hκ t ↦ by
    have hne : κ ≠ ℓ := fun h ↦ by omega
    have hv : hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u κ.castSucc =
        hardwareVoltage σ W φ_mix S u κ.castSucc :=
      funext (hvolt_le' κ.castSucc (by change κ.val ≤ ℓ.val; omega))
    refine ⟨?_, ?_⟩
    · rw [hardwareSignedFluxPos_def, hardwareFlux_def, hSp_ne hne, hφ_ne hne, hv]
    · ext a b; simp [hardwareSignedFluxNeg_apply, hSn_ne hne]
  have hat : ∀ t : ℝ,
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u ℓ t = φ₀_pos ℓ ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u ℓ t =
        hardwareFlux σ W φ_mix S u ℓ t ∧
      hardwareSignedCurrentNeg σ W φ₀_pos φ₀_neg Sp Sn u ℓ t =
        hardwareCurrent σ W φ_mix S u ℓ t := fun t ↦ by
    have hv : hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u ℓ.castSucc =
        hardwareVoltage σ W φ_mix S u ℓ.castSucc := funext (hvolt_le' ℓ.castSucc le_rfl)
    refine ⟨?_, ?_, ?_⟩
    · ext a b; simp [hardwareSignedFluxPos_apply, hSp_ℓ]
    · rw [hardwareSignedFluxNeg_def, hardwareFlux_def, hSn_ℓ, hφ_ℓ, hv]
    · rw [hardwareSignedCurrentNeg_def, hardwareCurrent_def, hSn_ℓ, hφ_ℓ, hv]
  have hdown : ∀ (d : ℕ) (κ : Fin L), κ.val = ℓ.val + 1 + d → ∀ t : ℝ,
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u κ t = φ₀_pos κ ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u κ t = φ₀_neg κ ∧
      hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u κ.succ t = 0 := by
    have step : ∀ (κ : Fin L), κ ≠ ℓ →
        (∀ r a b, Sp κ r a b *
          hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u κ.castSucc r b = 0) →
        ∀ t : ℝ,
          hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u κ t = φ₀_pos κ ∧
          hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u κ t = φ₀_neg κ ∧
          hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u κ.succ t = 0 := by
      intro κ hne hprod t
      have hflp : hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u κ t = φ₀_pos κ := by
        ext a b; simp [hardwareSignedFluxPos_apply, hprod]
      have hfln : hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u κ t = φ₀_neg κ := by
        ext a b; simp [hardwareSignedFluxNeg_apply, hSn_ne hne]
      have hv0 : hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u κ.succ t = 0 := by
        ext a
        have hp : hardwareSignedCurrentPos σ W φ₀_pos φ₀_neg Sp Sn u κ t a = 0 := by
          rw [hardwareSignedCurrentPos_def, crossbarRowCurrent_apply]
          exact Finset.sum_eq_zero fun b _ ↦ by rw [mul_assoc, hprod t a b, mul_zero]
        have hn : hardwareSignedCurrentNeg σ W φ₀_pos φ₀_neg Sp Sn u κ t a = 0 := by
          rw [hardwareSignedCurrentNeg_def, crossbarRowCurrent_apply]
          exact Finset.sum_eq_zero fun b _ ↦ by simp [hSn_ne hne]
        rw [hardwareSignedVoltage_succ, applyActivation_apply, Pi.sub_apply, hp, hn, sub_zero,
          hσ0]
        rfl
      exact ⟨hflp, hfln, hv0⟩
    intro d; induction d with
    | zero =>
      intro κ hκ t
      have hne : κ ≠ ℓ := fun h ↦ by omega
      exact step κ hne (fun r a b ↦ by rw [hSp_ne hne, hS_cut κ (by omega) r]; simp) t
    | succ d ih =>
      intro κ hκ t
      have hne : κ ≠ ℓ := fun h ↦ by omega
      let κ₀ : Fin L := ⟨ℓ.val + 1 + d, by omega⟩
      have hcast : κ.castSucc = κ₀.succ := by ext; dsimp [κ₀]; omega
      have hv : ∀ r : ℝ, hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u κ.castSucc r = 0 :=
        fun r ↦ by rw [hcast]; exact (ih κ₀ rfl r).2.2
      exact step κ hne (fun r a b ↦ by simp [hv r]) t
  exact ⟨hvolt_le', hlt, hat, fun κ hκ t ↦ hdown (κ.val - (ℓ.val + 1)) κ (by omega) t⟩

private lemma hardwareVoltage_congr_of_lt (σ W : ℝ → ℝ)
    {φ₁ φ₂ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ}
    (S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L)
    (hφ : ∀ κ : Fin L, κ.val < ℓ.val → φ₁ κ = φ₂ κ) :
    ∀ (m : ℕ) (hm : m ≤ ℓ.val),
      hardwareVoltage σ W φ₁ S u ⟨m, by omega⟩ =
        hardwareVoltage σ W φ₂ S u ⟨m, by omega⟩ := by
  intro m
  induction m with
  | zero =>
    intro _
    change hardwareVoltage σ W φ₁ S u 0 = hardwareVoltage σ W φ₂ S u 0
    rw [hardwareVoltage_zero, hardwareVoltage_zero]
  | succ m ih =>
    intro hm
    let κ : Fin L := ⟨m, by omega⟩
    have hv : hardwareVoltage σ W φ₁ S u κ.castSucc =
        hardwareVoltage σ W φ₂ S u κ.castSucc := ih (by omega)
    ext t a
    change hardwareVoltage σ W φ₁ S u κ.succ t a = hardwareVoltage σ W φ₂ S u κ.succ t a
    rw [hardwareVoltage_succ, hardwareVoltage_succ, hardwareCurrent_def, hardwareCurrent_def,
      hφ κ (by dsimp [κ]; omega), hv]

/-- Reading a single negative-half memristor `(k, j)` at layer `ℓ` along path `γ` (`Remark 4`):
opening `S⁺` at layer `ℓ` and `S⁻` at all `κ ≠ ℓ` while driving `S⁺` along `γ` up to `ℓ`
restores every positive and negative flux across all layers at `2τ` and `4τ`, produces positive
midpoint column potential `P^{ℓ-1}_j(2τ) > 0`, recovers `W(φ₀_neg ℓ k j)` from
`J_bar^{ℓ,-}_k(2τ) / P^{ℓ-1}_j(2τ)`, and identifies `W(φ₀_neg ℓ k j)` from
`hardwareSignedCurrentNeg` on `[0, 4τ]`. -/
theorem hardwareSigned_reading_neg_single {σ W : ℝ → ℝ} {η : ℝ}
    (hσ : IsActivationFunction σ η) (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x)
    {τ : ℝ} (hτ : 0 < τ) {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (γ : MemristorPath n ℓ k j)
    (φ₀_pos φ₀_neg : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    let S := pathSwitchSchedule γ
    let Sp : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
      fun κ ↦ if κ = ℓ then 0 else S κ
    let Sn : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
      fun κ ↦ if h : κ = ℓ then h ▸ S ℓ else 0
    let u := readingSingleInput τ γ
    (∀ κ : Fin L,
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u κ (2 * τ) = φ₀_pos κ ∧
      hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u κ (4 * τ) = φ₀_pos κ ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u κ (2 * τ) = φ₀_neg κ ∧
      hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u κ (4 * τ) = φ₀_neg κ) ∧
    0 < hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u ℓ.castSucc (2 * τ) j ∧
    W (φ₀_neg ℓ k j) =
      hardwareSignedCurrentNeg σ W φ₀_pos φ₀_neg Sp Sn u ℓ (2 * τ) k /
        hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u ℓ.castSucc (2 * τ) j ∧
    (∀ φ₀_neg_bar : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ,
      (∀ t ∈ Icc 0 (4 * τ),
        hardwareSignedCurrentNeg σ W φ₀_pos φ₀_neg Sp Sn u ℓ t =
          hardwareSignedCurrentNeg σ W φ₀_pos φ₀_neg_bar Sp Sn u ℓ t) →
      W (φ₀_neg ℓ k j) = W (φ₀_neg_bar ℓ k j)) := by
  intro S Sp Sn u
  let φ_mix : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
    fun κ ↦ if h : κ = ℓ then h ▸ φ₀_neg ℓ else φ₀_pos κ
  have hS : IsPathSwitchSchedule γ S := isPathSwitchSchedule_pathSwitchSchedule γ
  have hS_cut : ∀ κ : Fin L, κ.val = ℓ.val + 1 → ∀ t : ℝ, S κ t = 0 :=
    fun _ hκ t ↦ hS.eq_zero_of_eq_succ hκ t
  have hneg := hardwareSigned_negTarget_eq_unsigned hσ.map_zero W φ₀_pos φ₀_neg S hS_cut u
  have hread := thm_reading hσ hW_cont hW_pos hτ γ hS φ_mix
  have hdiv := reading_memductance_eq_div_voltage hσ hW_cont hW_pos hτ γ hS φ_mix
  have hφ_ℓ : φ_mix ℓ = φ₀_neg ℓ := by
    dsimp [φ_mix]; split_ifs with h <;> [rfl; exact absurd rfl h]
  have hφ_ne : ∀ {κ : Fin L}, κ ≠ ℓ → φ_mix κ = φ₀_pos κ := fun {κ} hne ↦ by
    dsimp [φ_mix]; split_ifs with h <;> [exact absurd h hne; rfl]
  have hv_mid : hardwareSignedVoltage σ W φ₀_pos φ₀_neg Sp Sn u ℓ.castSucc (2 * τ) j =
      hardwareVoltage σ W φ_mix S u ℓ.castSucc (2 * τ) j :=
    congrFun (hneg.1 ℓ.castSucc le_rfl (2 * τ)) j
  refine ⟨fun κ ↦ ?_, ?_, ?_, fun φ₀_neg_bar hJ ↦ ?_⟩
  · rcases lt_trichotomy κ.val ℓ.val with hlt | heq | hgt
    · have hne : κ ≠ ℓ := fun h ↦ by subst h; exact lt_irrefl _ hlt
      exact ⟨(hneg.2.1 κ hlt (2 * τ)).1.trans ((hread.1 κ).1.trans (hφ_ne hne)),
        (hneg.2.1 κ hlt (4 * τ)).1.trans ((hread.1 κ).2.trans (hφ_ne hne)),
        (hneg.2.1 κ hlt (2 * τ)).2, (hneg.2.1 κ hlt (4 * τ)).2⟩
    · have hκ : κ = ℓ := Fin.ext heq
      rw [hκ]
      exact ⟨(hneg.2.2.1 (2 * τ)).1, (hneg.2.2.1 (4 * τ)).1,
        (hneg.2.2.1 (2 * τ)).2.1.trans ((hread.1 ℓ).1.trans hφ_ℓ),
        (hneg.2.2.1 (4 * τ)).2.1.trans ((hread.1 ℓ).2.trans hφ_ℓ)⟩
    · exact ⟨(hneg.2.2.2 κ hgt (2 * τ)).1, (hneg.2.2.2 κ hgt (4 * τ)).1,
        (hneg.2.2.2 κ hgt (2 * τ)).2.1, (hneg.2.2.2 κ hgt (4 * τ)).2.1⟩
  · rw [hv_mid]
    exact hread.2.2.1
  · rw [hv_mid, (hneg.2.2.1 (2 * τ)).2.2]
    calc
      W (φ₀_neg ℓ k j) = W (φ_mix ℓ k j) := by rw [hφ_ℓ]
      _ = hardwareCurrent σ W φ_mix S u ℓ (2 * τ) k /
            hardwareVoltage σ W φ_mix S u ℓ.castSucc (2 * τ) j := hdiv
  · let φ_mix_bar : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
      fun κ ↦ if h : κ = ℓ then h ▸ φ₀_neg_bar ℓ else φ₀_pos κ
    have hneg_bar :=
      hardwareSigned_negTarget_eq_unsigned hσ.map_zero W φ₀_pos φ₀_neg_bar S hS_cut u
    have hφ_bar_ℓ : φ_mix_bar ℓ = φ₀_neg_bar ℓ := by
      dsimp [φ_mix_bar]; split_ifs with h <;> [rfl; exact absurd rfl h]
    have hV_bar : hardwareVoltage σ W φ_mix_bar S u ℓ.castSucc =
        hardwareVoltage σ W φ_mix S u ℓ.castSucc :=
      hardwareVoltage_congr_of_lt σ W S u ℓ (fun κ hκ ↦ by
        have hne : κ ≠ ℓ := fun h ↦ by subst h; exact lt_irrefl _ hκ
        dsimp [φ_mix, φ_mix_bar]
        split_ifs with h <;> [exact absurd h hne; rfl]) ℓ.val le_rfl
    have hcur_eq : ∀ t ∈ Icc 0 (4 * τ),
        crossbarRowCurrent W (φ_mix ℓ) (S ℓ) (hardwareVoltage σ W φ_mix S u ℓ.castSucc) t =
          crossbarRowCurrent W (φ₀_neg_bar ℓ) (S ℓ)
            (hardwareVoltage σ W φ_mix S u ℓ.castSucc) t := fun t ht ↦ by
      have ht_eq := hJ t ht
      rw [(hneg.2.2.1 t).2.2, (hneg_bar.2.2.1 t).2.2, hardwareCurrent_def,
        hardwareCurrent_def] at ht_eq
      change crossbarRowCurrent W (φ_mix ℓ) (S ℓ)
          (hardwareVoltage σ W φ_mix S u ℓ.castSucc) t =
        crossbarRowCurrent W (φ_mix_bar ℓ) (S ℓ)
          (hardwareVoltage σ W φ_mix_bar S u ℓ.castSucc) t at ht_eq
      rwa [hφ_bar_ℓ, hV_bar] at ht_eq
    have hres := hread.2.2.2.2 (φ₀_neg_bar ℓ) hcur_eq
    rwa [hφ_ℓ] at hres

/-- Writing a single negative-half memristor `(k, j)` at layer `ℓ` along path `γ` (`Remark 4`):
opening `S⁺` at layer `ℓ` and `S⁻` at all `κ ≠ ℓ` while driving `S⁺` along `γ` up to `ℓ`
with `writingSingleInput` on `φ_mix` steers `W(φ^{ℓ,-}_{kj}(T_hat))` within `ε` of `W_d_neg_ℓ k j`,
keeps `φ^{ℓ,+}` at `φ₀_pos ℓ`, freezes all downstream layers `κ > ℓ` on both halves, freezes all
upstream `φ^{κ,-}` (`κ < ℓ`), and preserves all off-target entries `(k', j') ≠ (k, j)` in
`φ^{ℓ,-}`. -/
theorem hardwareSigned_writing_neg_single {σ W : ℝ → ℝ} {η β W_min W_max : ℝ}
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {ε : ℝ} (hε : 0 < ε) (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc))
    {W_d_neg_ℓ : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hWd : W_d_neg_ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)))
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (hTα : T * α ≤ 1 / (β * (η * W_max) ^ ℓ.val))
    (γ : MemristorPath n ℓ k j) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (φ₀_pos φ₀_neg : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    let φ_mix : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
      fun κ ↦ if h : κ = ℓ then h ▸ φ₀_neg ℓ else φ₀_pos κ
    let S := pathSwitchSchedule γ
    let Sp : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
      fun κ ↦ if κ = ℓ then 0 else S κ
    let Sn : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
      fun κ ↦ if h : κ = ℓ then h ▸ S ℓ else 0
    ∃ m : ℕ, 1 ≤ m ∧
      let T_hat : ℝ := (m : ℝ) * T
      let u := writingSingleInput σ W φ_mix γ α T (W_d_neg_ℓ k j) x₀ m
      0 ≤ T_hat ∧
        |W_d_neg_ℓ k j -
          W (hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u ℓ T_hat k j)| ≤ ε ∧
        hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u ℓ T_hat = φ₀_pos ℓ ∧
        (∀ κ : Fin L, ℓ.val < κ.val →
          hardwareSignedFluxPos σ W φ₀_pos φ₀_neg Sp Sn u κ T_hat = φ₀_pos κ ∧
          hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u κ T_hat = φ₀_neg κ) ∧
        (∀ κ : Fin L, κ.val < ℓ.val →
          hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u κ T_hat = φ₀_neg κ) ∧
        (∀ (k' : Fin (n ℓ.succ)) (j' : Fin (n ℓ.castSucc)), (k', j') ≠ (k, j) →
          hardwareSignedFluxNeg σ W φ₀_pos φ₀_neg Sp Sn u ℓ T_hat k' j' = φ₀_neg ℓ k' j') := by
  intro φ_mix S Sp Sn
  have hS : IsPathSwitchSchedule γ S := isPathSwitchSchedule_pathSwitchSchedule γ
  have hS_cut : ∀ κ : Fin L, κ.val = ℓ.val + 1 → ∀ t : ℝ, S κ t = 0 :=
    fun _ hκ t ↦ hS.eq_zero_of_eq_succ hκ t
  obtain ⟨m, hm, hT_nn, herr, _, _, hoff⟩ :=
    theorem_writing_algorithm hσ hW hε ℓ k j hWd hα hT hTα γ hx₀ φ_mix
  let T_hat : ℝ := (m : ℝ) * T
  let u := writingSingleInput σ W φ_mix γ α T (W_d_neg_ℓ k j) x₀ m
  have hneg := hardwareSigned_negTarget_eq_unsigned hσ.map_zero W φ₀_pos φ₀_neg S hS_cut u
  have hφ_ℓ : φ_mix ℓ = φ₀_neg ℓ := by
    dsimp [φ_mix]; split_ifs with h <;> [rfl; exact absurd rfl h]
  refine ⟨m, hm, hT_nn, ?_, (hneg.2.2.1 T_hat).1,
    fun κ hκ ↦ ⟨(hneg.2.2.2 κ hκ T_hat).1, (hneg.2.2.2 κ hκ T_hat).2.1⟩,
    fun κ hκ ↦ (hneg.2.1 κ hκ T_hat).2, fun k' j' hne ↦ ?_⟩
  · rw [congrArg (fun M ↦ M k j) (hneg.2.2.1 T_hat).2.1]
    exact herr
  · rw [congrArg (fun M ↦ M k' j') (hneg.2.2.1 T_hat).2.1, hoff k' j' hne, hφ_ℓ]

end SignedReadingAndWriting

end Papers.arxiv_2507_15324

