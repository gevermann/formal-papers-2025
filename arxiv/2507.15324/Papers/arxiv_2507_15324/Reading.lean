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

public import Papers.arxiv_2507_15324.Inference
public import Papers.arxiv_2507_15324.PathDynamics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Invasive Reading of Memductances in Memristive Neural Networks

This module formalizes Section V (lines 74--205) of Heidema, van Waarde, and Besselink
(`arXiv:2507.15324v1`), establishing single-memristor non-invasive reading along a path
(Algorithm 1 and Theorem 2), explicit midpoint current-to-memductance readout formulas
(unnumbered displays at lines 158--170 and Remark 6), and full-network sequential non-invasive
reading solving `SolvesReadingProblem` within finite horizon `T ∑_{κ=0}^{L-1} n_κ n_{κ+1}`
(Algorithm 2 and Corollary 1).

## Main declarations

- `Papers.arxiv_2507_15324.readingSingleInput`,
  `Papers.arxiv_2507_15324.hardwareTrajectory_congr_of_inputIndex_eq`: Algorithm 1 block-signal
  input and invariance of hardware trajectories under off-path input variations.
- `Papers.arxiv_2507_15324.thm_reading`: Theorem 2 establishing non-invasiveness, positive
  midpoint path voltages, path-current identifiability, and crossbar row-current identifiability.
- `Papers.arxiv_2507_15324.reading_memductance_eq_div_voltage`,
  `Papers.arxiv_2507_15324.reading_memductance_firstLayer`,
  `Papers.arxiv_2507_15324.reading_memductance_hiddenLayer`,
  `Papers.arxiv_2507_15324.reading_onPath_memductance_all`,
  `Papers.arxiv_2507_15324.reading_firstLayer_div_activation_input_eq_iff`,
  `Papers.arxiv_2507_15324.not_firstLayer_div_activation_input_eq_memductance`,
  `Papers.arxiv_2507_15324.not_firstLayer_div_activation_input_eq_memductance_arctan`:
  explicit closed-form memductance readout formulas at `t = T / 2 = 2τ` and first-layer
  boundary characterization with concrete `σ(x) = x / 2` and `W(φ) = 2 + arctan(φ)` witnesses.
- `Papers.arxiv_2507_15324.totalMemristorCount`, `Papers.arxiv_2507_15324.memristorEnumeration`,
  `Papers.arxiv_2507_15324.readingFullInput`, `Papers.arxiv_2507_15324.readingFullSwitches`,
  `Papers.arxiv_2507_15324.corollary_reading_full`: Algorithm 2 sequential schedule and
  Corollary 1 solving `SolvesReadingProblem`.

## Source correspondence

- `Reading/algorithm.tex` (`\label{algorithm reading - v2}`, lines 75--155): Algorithm 1 and
  Theorem 2.
- `Reading/algorithm.tex` (`\label{eqn: compute M_kj^l}`,
  lines 157--204): midpoint readout displays (lines 158--170), Algorithm 2, Corollary 1, and
  Remark 6.

## Formalization notes

In `arXiv:2507.15324v1`, `Memristors/Problem.tex` (`\label{eqn: voltage potential}`,
lines 13--15), Step 4 of Algorithm 1 (`Reading/algorithm.tex`, line 88), and the unnumbered
readout equations (`Reading/algorithm.tex`, lines 164--170) write
`P^{\ell-1} = \sigma^{\ell-1}(\bar{J}^{\ell-1})`, `P_γ^{ℓ-1}(T/2) = σ(J_bar_γ^{ℓ-1}(T/2))`, and
`W(φ_{kj}^ℓ(0)) = J_bar_k^ℓ(T/2) / σ(J_bar_j^{ℓ-1}(T/2))` uniformly for `ℓ ∈ [L]`. The general
voltage-ratio display (`Reading/algorithm.tex`, line 160; `reading_memductance_eq_div_voltage`)
holds for every layer `ℓ : Fin L`, and the activation-ratio display (`\label{eqn: compute M_kj^l}`,
lines 164--170) holds for every hidden/output layer `0 < ℓ.val`
(`reading_memductance_hiddenLayer`). For the first layer `ℓ.val = 0` (paper `ℓ = 1`), there is no
preceding crossbar current `J_bar^0`; instead `P_γ^0(T/2) = Q(0) = 1` directly, giving
`W(φ_{kj}^1(0)) = J_bar_k^1(T/2)` (`reading_memductance_firstLayer`), whereas dividing by
`σ(P_j^0(T/2)) = σ(1)` differs from `W(φ_{kj}^1(0))` whenever `σ(1) ≠ 1`
(`reading_firstLayer_div_activation_input_eq_iff`,
`not_firstLayer_div_activation_input_eq_memductance`, and
`not_firstLayer_div_activation_input_eq_memductance_arctan`).
-/

public section

namespace Papers.arxiv_2507_15324

open MeasureTheory Set
open scoped Matrix

/-! ### Algorithm 1 Input Signal and Off-Input Invariance -/

section SingleMemristorReading

variable {L : ℕ} {n : Fin (L + 1) → ℕ} {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}

/-- External input voltage `P^0(t)` of **Algorithm 1**: applies
the shifted block signal `Q(t - 2τ)` (`= Q(t - T / 2)` for `T = 4τ`) at `γ.inputIndex` and `0` at
all off-path input terminals. -/
noncomputable def readingSingleInput (τ : ℝ) (γ : MemristorPath n ℓ k j) (t : ℝ) : Fin (n 0) → ℝ :=
  fun b ↦ if b = γ.inputIndex then blockSignal τ (t - 2 * τ) else 0

theorem readingSingleInput_def (τ : ℝ) (γ : MemristorPath n ℓ k j) (t : ℝ) :
    readingSingleInput τ γ t =
      fun b ↦ if b = γ.inputIndex then blockSignal τ (t - 2 * τ) else 0 := by rfl

@[simp] theorem readingSingleInput_apply (τ : ℝ) (γ : MemristorPath n ℓ k j) (t : ℝ)
    (b : Fin (n 0)) :
    readingSingleInput τ γ t b = if b = γ.inputIndex then blockSignal τ (t - 2 * τ) else 0 := by rfl

theorem readingSingleInput_inputIndex (τ : ℝ) (γ : MemristorPath n ℓ k j) (t : ℝ) :
    readingSingleInput τ γ t γ.inputIndex = blockSignal τ (t - 2 * τ) := by simp

theorem readingSingleInput_of_ne (τ : ℝ) (γ : MemristorPath n ℓ k j) (t : ℝ) {b : Fin (n 0)}
    (hb : b ≠ γ.inputIndex) : readingSingleInput τ γ t b = 0 := by simp [hb]

theorem readingSingleInput_midpoint {τ : ℝ} (hτ : 0 ≤ τ) (γ : MemristorPath n ℓ k j) :
    readingSingleInput τ γ (2 * τ) γ.inputIndex = 1 := by simp [hτ]

private theorem readingSingleInput_eq_inferenceEncode (τ : ℝ) (γ : MemristorPath n ℓ k j) :
    readingSingleInput τ γ =
      inferenceEncode τ (fun b : Fin (n 0) ↦ if b = γ.inputIndex then (1 : ℝ) else 0) := by
  ext t b; by_cases hb : b = γ.inputIndex <;> simp [hb]

theorem isLocallyBoundedMeasurable_readingSingleInput (τ : ℝ) (γ : MemristorPath n ℓ k j)
    (b : Fin (n 0)) : IsLocallyBoundedMeasurable (fun t ↦ readingSingleInput τ γ t b) := by
  rw [readingSingleInput_eq_inferenceEncode]; exact isLocallyBoundedMeasurable_inferenceEncode τ _ b

theorem isOddOnInterval_readingSingleInput_left {τ : ℝ} (hτ : 0 < τ) (γ : MemristorPath n ℓ k j) :
    IsOddOnInterval (readingSingleInput τ γ) 0 (2 * τ) := by
  rw [readingSingleInput_eq_inferenceEncode]; exact isOddOnInterval_inferenceEncode_left hτ _

theorem isOddOnInterval_readingSingleInput_right {τ : ℝ} (hτ : 0 < τ) (γ : MemristorPath n ℓ k j) :
    IsOddOnInterval (readingSingleInput τ γ) (2 * τ) (4 * τ) := by
  rw [readingSingleInput_eq_inferenceEncode]; exact isOddOnInterval_inferenceEncode_right hτ _

/-- Under any switch schedule `S` corresponding to `γ`, off-path input coordinates `b ≠ γ_0` are
disconnected at layer `0`, so any two external inputs agreeing at `γ.inputIndex` on `uIcc 0 T`
induce identical hardware fluxes, currents, and post-input voltages on `uIcc 0 T`. -/
theorem hardwareTrajectory_congr_of_inputIndex_eq_on_uIcc {γ : MemristorPath n ℓ k j}
    {S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ}
    (hS : IsPathSwitchSchedule γ S) (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    {u₁ u₂ : ℝ → Fin (n 0) → ℝ} {T : ℝ}
    (hu : ∀ r ∈ uIcc 0 T, u₁ r γ.inputIndex = u₂ r γ.inputIndex) :
    ∀ (κ : Fin L), ∀ t ∈ uIcc 0 T,
      hardwareFlux σ W φ₀ S u₁ κ t = hardwareFlux σ W φ₀ S u₂ κ t ∧
      hardwareCurrent σ W φ₀ S u₁ κ t = hardwareCurrent σ W φ₀ S u₂ κ t ∧
      hardwareVoltage σ W φ₀ S u₁ κ.succ t = hardwareVoltage σ W φ₀ S u₂ κ.succ t := by
  have step_of_prod : ∀ (κ : Fin L),
      (∀ r ∈ uIcc 0 T, ∀ (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)),
        S κ r a b * hardwareVoltage σ W φ₀ S u₁ κ.castSucc r b =
          S κ r a b * hardwareVoltage σ W φ₀ S u₂ κ.castSucc r b) →
      ∀ t ∈ uIcc 0 T,
        hardwareFlux σ W φ₀ S u₁ κ t = hardwareFlux σ W φ₀ S u₂ κ t ∧
        hardwareCurrent σ W φ₀ S u₁ κ t = hardwareCurrent σ W φ₀ S u₂ κ t ∧
        hardwareVoltage σ W φ₀ S u₁ κ.succ t = hardwareVoltage σ W φ₀ S u₂ κ.succ t := by
    intro κ hprod t ht
    have hfl : hardwareFlux σ W φ₀ S u₁ κ t = hardwareFlux σ W φ₀ S u₂ κ t := by
      ext a b; simp only [hardwareFlux_apply]; congr 1
      exact intervalIntegral.integral_congr fun r hr ↦ hprod r (uIcc_subset_uIcc_left ht hr) a b
    have hcur : hardwareCurrent σ W φ₀ S u₁ κ t = hardwareCurrent σ W φ₀ S u₂ κ t := by
      ext a; rw [hardwareCurrent_apply, hardwareCurrent_apply]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [congrArg (fun M ↦ M a b) hfl, mul_assoc, mul_assoc, hprod t ht a b]
    exact ⟨hfl, hcur, by rw [hardwareVoltage_succ, hardwareVoltage_succ, hcur]⟩
  have hmain : ∀ (m : ℕ) (hm : m < L) (κ : Fin L), κ.val = m → ∀ t ∈ uIcc 0 T,
      hardwareFlux σ W φ₀ S u₁ κ t = hardwareFlux σ W φ₀ S u₂ κ t ∧
      hardwareCurrent σ W φ₀ S u₁ κ t = hardwareCurrent σ W φ₀ S u₂ κ t ∧
      hardwareVoltage σ W φ₀ S u₁ κ.succ t = hardwareVoltage σ W φ₀ S u₂ κ.succ t := by
    intro m; induction m with
    | zero =>
      intro hm κ hκ
      have hκ0 : κ = ⟨0, hm⟩ := Fin.ext hκ; subst hκ0
      refine step_of_prod ⟨0, hm⟩ fun r hr a b ↦ ?_
      have hv₁ : hardwareVoltage σ W φ₀ S u₁ (⟨0, hm⟩ : Fin L).castSucc = u₁ :=
        hardwareVoltage_zero σ W φ₀ S u₁
      have hv₂ : hardwareVoltage σ W φ₀ S u₂ (⟨0, hm⟩ : Fin L).castSucc = u₂ :=
        hardwareVoltage_zero σ W φ₀ S u₂
      rw [hv₁, hv₂]
      by_cases hb : b = γ.inputIndex
      · rw [hb, hu r hr]
      · have hoff : S ⟨0, hm⟩ r a b = 0 := hS.offPath_eq_zero (Nat.zero_le ℓ.val) r fun h ↦
          hb (h.2.trans (MemristorPath.inputIndex_def γ).symm)
        rw [hoff, zero_mul, zero_mul]
    | succ m ih =>
      intro hm κ hκ
      let κ' : Fin L := ⟨m, by omega⟩
      have hcast : κ.castSucc = κ'.succ := Fin.ext (by dsimp [κ']; omega)
      refine step_of_prod κ fun r hr a b ↦ ?_
      have hv_fn : hardwareVoltage σ W φ₀ S u₁ κ.castSucc r =
          hardwareVoltage σ W φ₀ S u₂ κ.castSucc r := hcast ▸ (ih (by omega) κ' rfl r hr).2.2
      rw [hv_fn]
  exact fun κ t ht ↦ hmain κ.val κ.isLt κ rfl t ht

/-- Global off-input invariance: under `IsPathSwitchSchedule γ S`, any two inputs `u₁, u₂` agreeing
at `γ.inputIndex` for all `t : ℝ` produce identical `hardwareFlux`, `hardwareCurrent`, and
`hardwareVoltage` for all layers `κ ≥ 1` (`κ.succ`). -/
theorem hardwareTrajectory_congr_of_inputIndex_eq {γ : MemristorPath n ℓ k j}
    {S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ}
    (hS : IsPathSwitchSchedule γ S) (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    {u₁ u₂ : ℝ → Fin (n 0) → ℝ} (hu : ∀ t : ℝ, u₁ t γ.inputIndex = u₂ t γ.inputIndex)
    (κ : Fin L) (t : ℝ) :
    hardwareFlux σ W φ₀ S u₁ κ t = hardwareFlux σ W φ₀ S u₂ κ t ∧
    hardwareCurrent σ W φ₀ S u₁ κ t = hardwareCurrent σ W φ₀ S u₂ κ t ∧
    hardwareVoltage σ W φ₀ S u₁ κ.succ t = hardwareVoltage σ W φ₀ S u₂ κ.succ t :=
  hardwareTrajectory_congr_of_inputIndex_eq_on_uIcc hS σ W φ₀ (fun r _ ↦ hu r) κ t right_mem_uIcc

end SingleMemristorReading

/-! ### Theorem 2 and Explicit Midpoint Readout Formulas -/

private theorem pathFieldComponent_pos {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η)
    (hW_pos : ∀ x : ℝ, 0 < W x) {d : ℕ} (φ : EuclideanSpace ℝ (Fin (d + 1)))
    {u₀ : ℝ} (hu₀ : 0 < u₀) : ∀ m : Fin (d + 1), 0 < pathFieldComponent σ W φ u₀ m :=
  Fin.induction (by rw [pathFieldComponent_zero]; exact hu₀) fun m ih ↦ by
    rw [pathFieldComponent_succ, hσ.pos_iff]; exact mul_pos (hW_pos (φ.ofLp m.castSucc)) ih

section Theorem2

variable {L : ℕ} {n : Fin (L + 1) → ℕ} {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
  {S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ}

private theorem hardwareFlux_eq_pathSwitchSchedule_of_le {γ : MemristorPath n ℓ k j}
    (hS : IsPathSwitchSchedule γ S) (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (u : ℝ → Fin (n 0) → ℝ)
    {κ : Fin L} (hκ : κ.val ≤ ℓ.val) :
    hardwareFlux σ W φ₀ S u κ = hardwareFlux σ W φ₀ (pathSwitchSchedule γ) u κ := by
  have hv_all : ∀ (m : ℕ) (hm : m ≤ ℓ.val + 1),
      hardwareVoltage σ W φ₀ S u ⟨m, by omega⟩ =
        hardwareVoltage σ W φ₀ (pathSwitchSchedule γ) u ⟨m, by omega⟩ := by
    intro m; induction m with
    | zero =>
      intro _; have h0 : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
      rw [h0, hardwareVoltage_zero, hardwareVoltage_zero]
    | succ m ih =>
      intro hm; let κ' : Fin L := ⟨m, by omega⟩
      have hκ' : κ'.val ≤ ℓ.val := by dsimp [κ']; omega
      have hSκ' : S κ' = pathSwitchSchedule γ κ' := by
        funext t; ext a b; rw [hS.apply_of_le hκ', pathSwitchSchedule_apply_of_le γ hκ']
      have hv' : hardwareVoltage σ W φ₀ S u κ'.castSucc =
          hardwareVoltage σ W φ₀ (pathSwitchSchedule γ) u κ'.castSucc := ih (by omega)
      change hardwareVoltage σ W φ₀ S u κ'.succ =
        hardwareVoltage σ W φ₀ (pathSwitchSchedule γ) u κ'.succ
      ext t a; simp only [hardwareVoltage_succ, hardwareCurrent_def, hSκ', hv']
  have hSκ : S κ = pathSwitchSchedule γ κ := by
    funext t; ext a b; rw [hS.apply_of_le hκ, pathSwitchSchedule_apply_of_le γ hκ]
  have hv : hardwareVoltage σ W φ₀ S u κ.castSucc =
      hardwareVoltage σ W φ₀ (pathSwitchSchedule γ) u κ.castSucc := hv_all κ.val (by omega)
  ext t a b; simp only [hardwareFlux_def, hSκ, hv]

/-- Under `IsPathSwitchSchedule γ S`, the `k`-th row current of crossbar `ℓ` for any candidate
initial flux matrix `φ_mat` reduces to the single `(k, j)` memristor current along `γ`. -/
theorem crossbarRowCurrent_onPath_target_eq {γ : MemristorPath n ℓ k j}
    (hS : IsPathSwitchSchedule γ S) (W : ℝ → ℝ)
    (φ_mat : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (P : ℝ → Fin (n ℓ.castSucc) → ℝ) (t : ℝ) :
    crossbarRowCurrent W φ_mat (S ℓ) P t k =
      W (φ_mat k j + ∫ r in (0 : ℝ)..t, P r j) * P t j := by
  have hon : ∀ r : ℝ, S ℓ r k j = 1 := fun r ↦ by
    have h := hS.onPath_eq_one le_rfl r; rwa [γ.last_eq, γ.penultimate_eq] at h
  rw [crossbarRowCurrent_apply, Finset.sum_eq_single j]
  · have hfl : crossbarFluxTrajectory φ_mat (S ℓ) P t k j =
        φ_mat k j + ∫ r in (0 : ℝ)..t, P r j := by
      rw [crossbarFluxTrajectory_apply]; congr 1
      exact intervalIntegral.integral_congr fun r _ ↦ by rw [hon r, one_mul]
    rw [hfl, hon t, mul_one]
  · intro b _ hb
    rw [hS.offPath_eq_zero le_rfl t (fun h ↦ hb (h.2.trans γ.penultimate_eq)), mul_zero, zero_mul]
  · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem

private theorem integral_midpoint_voltage_eq_zero_of_flux_eq {γ : MemristorPath n ℓ k j}
    (hS : IsPathSwitchSchedule γ S) {σ W : ℝ → ℝ}
    {φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ} {u : ℝ → Fin (n 0) → ℝ}
    {t : ℝ} (hRest : hardwareFlux σ W φ₀ S u ℓ t = φ₀ ℓ) :
    (∫ r in (0 : ℝ)..t, hardwareVoltage σ W φ₀ S u ℓ.castSucc r j) = 0 := by
  have hfl := congrArg (fun M ↦ M k j) hRest; rw [hardwareFlux_apply] at hfl
  have hon : ∀ r : ℝ, S ℓ r k j = 1 := fun r ↦ by
    have h := hS.onPath_eq_one le_rfl r; rwa [γ.last_eq, γ.penultimate_eq] at h
  have heq : (∫ r in (0 : ℝ)..t, S ℓ r k j * hardwareVoltage σ W φ₀ S u ℓ.castSucc r j) =
      ∫ r in (0 : ℝ)..t, hardwareVoltage σ W φ₀ S u ℓ.castSucc r j :=
    intervalIntegral.integral_congr fun r _ ↦ by rw [hon r, one_mul]
  linarith

/-- **Theorem 2**: for any path `γ` to `(k, j)` in layer `ℓ`, any switch
schedule `S` satisfying `IsPathSwitchSchedule γ S`, and `u = readingSingleInput τ γ` (`τ > 0`,
horizon `T = 4τ`), Algorithm 1 restores all hardware fluxes at `2τ` and `4τ`, produces strictly
positive midpoint voltages along `γ`, and uniquely identifies `W(φ₀ ℓ k j)` from either the path
current `J_bar_γ^ℓ` or the crossbar row current `J_bar^ℓ` on `[0, 4τ]`. -/
theorem thm_reading {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η)
    (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x) {τ : ℝ} (hτ : 0 < τ)
    (γ : MemristorPath n ℓ k j) (hS : IsPathSwitchSchedule γ S)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    let u := readingSingleInput τ γ
    (∀ κ : Fin L,
      hardwareFlux σ W φ₀ S u κ (2 * τ) = φ₀ κ ∧ hardwareFlux σ W φ₀ S u κ (4 * τ) = φ₀ κ) ∧
    (∀ m : Fin (ℓ.val + 1),
      0 < hardwareVoltage σ W φ₀ S u ⟨m.val, by omega⟩ (2 * τ) (γ.vertex ⟨m.val, by omega⟩)) ∧
    0 < hardwareVoltage σ W φ₀ S u ℓ.castSucc (2 * τ) j ∧
    (∀ φ_bar_ℓ : ℝ,
      (∀ t ∈ Icc 0 (4 * τ),
        W (φ₀ ℓ k j + ∫ r in (0 : ℝ)..t, hardwareVoltage σ W φ₀ S u ℓ.castSucc r j) *
            hardwareVoltage σ W φ₀ S u ℓ.castSucc t j =
          W (φ_bar_ℓ + ∫ r in (0 : ℝ)..t, hardwareVoltage σ W φ₀ S u ℓ.castSucc r j) *
            hardwareVoltage σ W φ₀ S u ℓ.castSucc t j) →
      W (φ₀ ℓ k j) = W φ_bar_ℓ) ∧
    (∀ φ₀_bar : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ,
      (∀ t ∈ Icc 0 (4 * τ),
        crossbarRowCurrent W (φ₀ ℓ) (S ℓ) (hardwareVoltage σ W φ₀ S u ℓ.castSucc) t =
          crossbarRowCurrent W φ₀_bar (S ℓ) (hardwareVoltage σ W φ₀ S u ℓ.castSucc) t) →
      W (φ₀ ℓ k j) = W (φ₀_bar k j)) := by
  intro u
  let S₀ := pathSwitchSchedule γ
  have hT : 0 < 4 * τ := by linarith
  have hHalf : (4 * τ) / 2 = 2 * τ := by ring
  have hS₀_const : ∀ (κ : Fin L) (t : ℝ), S₀ κ t = S₀ κ 0 := fun κ t ↦ by
    dsimp only [S₀]; by_cases hκ : κ.val ≤ ℓ.val
    · ext a b; rw [pathSwitchSchedule_apply_of_le γ hκ, pathSwitchSchedule_apply_of_le γ hκ]
    · have hgt : ℓ.val < κ.val := by omega
      rw [pathSwitchSchedule_of_gt γ hgt, pathSwitchSchedule_of_gt γ hgt]
  have hV_meas := isLocallyBoundedMeasurable_hardwareVoltage hσ.continuous hW_cont φ₀
    (isLocallyBoundedMeasurable_pathSwitchSchedule γ)
    (isLocallyBoundedMeasurable_readingSingleInput τ γ)
  have hOdd_S₀ : ∀ κ : Fin (L + 1),
      IsOddOnInterval (hardwareVoltage σ W φ₀ S₀ u κ) 0 ((4 * τ) / 2) ∧
      IsOddOnInterval (hardwareVoltage σ W φ₀ S₀ u κ) ((4 * τ) / 2) (4 * τ) :=
    Fin.induction
      (by rw [hardwareVoltage_zero, hHalf]
          exact ⟨isOddOnInterval_readingSingleInput_left hτ γ,
            isOddOnInterval_readingSingleInput_right hτ γ⟩)
      (fun κ ih ↦ (lemma_odd_voltage_openMidpoint hσ.odd φ₀ κ hT (fun t _ ↦ hS₀_const κ t)
        (hV_meas κ.castSucc) ih.1 ih.2).2.2)
  have hRest_S₀ : ∀ κ : Fin L,
      hardwareFlux σ W φ₀ S₀ u κ (2 * τ) = φ₀ κ ∧
      hardwareFlux σ W φ₀ S₀ u κ (4 * τ) = φ₀ κ := fun κ ↦ by
    simpa [hHalf] using (lemma_odd_voltage_openMidpoint hσ.odd φ₀ κ hT (fun t _ ↦ hS₀_const κ t)
      (hV_meas κ.castSucc) (hOdd_S₀ κ.castSucc).1 (hOdd_S₀ κ.castSucc).2).2.1
  have hRest : ∀ κ : Fin L,
      hardwareFlux σ W φ₀ S u κ (2 * τ) = φ₀ κ ∧
      hardwareFlux σ W φ₀ S u κ (4 * τ) = φ₀ κ := fun κ ↦ by
    by_cases hκ : κ.val ≤ ℓ.val
    · rw [hardwareFlux_eq_pathSwitchSchedule_of_le hS σ W φ₀ u hκ]; exact hRest_S₀ κ
    · exact ⟨hardwareFlux_downstream_eq_init hσ.map_zero hS W φ₀ u (by omega) (2 * τ),
        hardwareFlux_downstream_eq_init hσ.map_zero hS W φ₀ u (by omega) (4 * τ)⟩
  have hPos_all : ∀ m : Fin (ℓ.val + 1),
      0 < hardwareVoltage σ W φ₀ S u ⟨m.val, by omega⟩ (2 * τ) (γ.vertex ⟨m.val, by omega⟩) :=
    fun m ↦ by
      rw [(hardwareOnPath_eq_pathFieldComponent hS σ W φ₀ u m (2 * τ)).1]
      refine pathFieldComponent_pos hσ hW_pos _ ?_ m; dsimp only
      rw [show u (2 * τ) γ.inputIndex = 1 from readingSingleInput_midpoint hτ.le γ]
      exact zero_lt_one
  have hPos_target : 0 < hardwareVoltage σ W φ₀ S u ℓ.castSucc (2 * τ) j := by
    have hm := hPos_all ⟨ℓ.val, by omega⟩; rwa [γ.penultimate_eq] at hm
  have hint_mid := integral_midpoint_voltage_eq_zero_of_flux_eq hS (hRest ℓ).1
  have hId_path : ∀ φ_bar_ℓ : ℝ,
      (∀ t ∈ Icc 0 (4 * τ),
        W (φ₀ ℓ k j + ∫ r in (0 : ℝ)..t, hardwareVoltage σ W φ₀ S u ℓ.castSucc r j) *
            hardwareVoltage σ W φ₀ S u ℓ.castSucc t j =
          W (φ_bar_ℓ + ∫ r in (0 : ℝ)..t, hardwareVoltage σ W φ₀ S u ℓ.castSucc r j) *
            hardwareVoltage σ W φ₀ S u ℓ.castSucc t j) →
      W (φ₀ ℓ k j) = W φ_bar_ℓ := fun φ_bar_ℓ hJ ↦ by
    have hmid := hJ (2 * τ) ⟨by linarith, by linarith⟩
    rw [hint_mid, add_zero, add_zero] at hmid; exact mul_right_cancel₀ (ne_of_gt hPos_target) hmid
  refine ⟨hRest, hPos_all, hPos_target, hId_path,
    fun φ₀_bar hJ ↦ hId_path (φ₀_bar k j) fun t ht ↦ ?_⟩
  have hk := congrFun (hJ t ht) k
  rwa [crossbarRowCurrent_onPath_target_eq hS, crossbarRowCurrent_onPath_target_eq hS] at hk

/-- Pointwise midpoint identifiability: matching the `k`-th row current of crossbar `ℓ` at the
single sample instant `t = 2τ` (`T / 2`) suffices to identify `W(φ₀ ℓ k j)`. -/
theorem reading_identifiable_at_midpoint {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η)
    (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x) {τ : ℝ} (hτ : 0 < τ)
    (γ : MemristorPath n ℓ k j) (hS : IsPathSwitchSchedule γ S)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (φ₀_bar : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (hmid : crossbarRowCurrent W (φ₀ ℓ) (S ℓ)
        (hardwareVoltage σ W φ₀ S (readingSingleInput τ γ) ℓ.castSucc) (2 * τ) k =
      crossbarRowCurrent W φ₀_bar (S ℓ)
        (hardwareVoltage σ W φ₀ S (readingSingleInput τ γ) ℓ.castSucc) (2 * τ) k) :
    W (φ₀ ℓ k j) = W (φ₀_bar k j) := by
  obtain ⟨hRest, _, hPos_target, _, _⟩ := thm_reading hσ hW_cont hW_pos hτ γ hS φ₀
  rw [crossbarRowCurrent_onPath_target_eq hS, crossbarRowCurrent_onPath_target_eq hS,
    integral_midpoint_voltage_eq_zero_of_flux_eq hS (hRest ℓ).1, add_zero, add_zero] at hmid
  exact mul_right_cancel₀ (ne_of_gt hPos_target) hmid

/-- **Remark 6 (Simultaneous On-Path Readout)** (`Reading/algorithm.tex`, lines 201--202): running
Algorithm 1 along `γ` simultaneously determines the initial memductance of every memristor
`(γ_{m+1}, γ_m)` on `γ` (`m ∈ {0, …, ℓ.val}`) at `t = 2τ`. -/
theorem reading_onPath_memductance_all {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η)
    (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x) {τ : ℝ} (hτ : 0 < τ)
    (γ : MemristorPath n ℓ k j) (hS : IsPathSwitchSchedule γ S)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (m : Fin (ℓ.val + 1)) :
    let u := readingSingleInput τ γ
    W (φ₀ ⟨m.val, by omega⟩ (γ.vertex ⟨m.val + 1, by omega⟩) (γ.vertex ⟨m.val, by omega⟩)) =
      hardwareCurrent σ W φ₀ S u ⟨m.val, by omega⟩ (2 * τ) (γ.vertex ⟨m.val + 1, by omega⟩) /
        hardwareVoltage σ W φ₀ S u ⟨m.val, by omega⟩ (2 * τ) (γ.vertex ⟨m.val, by omega⟩) := by
  intro u
  obtain ⟨hRest, hPos_all, _, _, _⟩ := thm_reading hσ hW_cont hW_pos hτ γ hS φ₀
  have hred := hardwareOnPath_eq_pathFieldComponent hS σ W φ₀ u m (2 * τ)
  have hfl : (extractPathFlux γ (fun κ ↦ hardwareFlux σ W φ₀ S u κ (2 * τ))).ofLp m =
      φ₀ ⟨m.val, by omega⟩ (γ.vertex ⟨m.val + 1, by omega⟩) (γ.vertex ⟨m.val, by omega⟩) := by
    rw [extractPathFlux_ofLp, (hRest ⟨m.val, by omega⟩).1]
  have hpos_f := hred.1 ▸ hPos_all m
  rw [hred.2.1, hred.1, pathCurrentVec_apply, hfl, mul_div_cancel_right₀ _ (ne_of_gt hpos_f)]

/-- **Midpoint Voltage-Ratio Readout** (`Reading/algorithm.tex`, line 160): explicit memductance
formula `W(φ₀^ℓ_{kj}) = J_bar_k^ℓ(T/2) / P_j^{ℓ-1}(T/2)` valid for every layer `ℓ : Fin L`. -/
theorem reading_memductance_eq_div_voltage {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η)
    (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x) {τ : ℝ} (hτ : 0 < τ)
    (γ : MemristorPath n ℓ k j) (hS : IsPathSwitchSchedule γ S)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    let u := readingSingleInput τ γ
    W (φ₀ ℓ k j) =
      hardwareCurrent σ W φ₀ S u ℓ (2 * τ) k / hardwareVoltage σ W φ₀ S u ℓ.castSucc (2 * τ) j := by
  intro u
  have h : W (φ₀ ℓ (γ.vertex ⟨ℓ.val + 1, by omega⟩) (γ.vertex ⟨ℓ.val, by omega⟩)) =
      hardwareCurrent σ W φ₀ S u ℓ (2 * τ) (γ.vertex ⟨ℓ.val + 1, by omega⟩) /
        hardwareVoltage σ W φ₀ S u ℓ.castSucc (2 * τ) (γ.vertex ⟨ℓ.val, by omega⟩) :=
    reading_onPath_memductance_all hσ hW_cont hW_pos hτ γ hS φ₀ ⟨ℓ.val, by omega⟩
  rwa [γ.last_eq, γ.penultimate_eq] at h

private theorem reading_firstLayer_midpoint_voltage_eq_one (hℓ : ℓ.val = 0) {σ W : ℝ → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) (γ : MemristorPath n ℓ k j)
    (S' : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    hardwareVoltage σ W φ₀ S' (readingSingleInput τ γ) ℓ.castSucc (2 * τ) j = 1 := by
  cases ℓ with
  | mk v hv =>
    subst hℓ
    have hj : (j : Fin (n 0)) = γ.inputIndex :=
      γ.penultimate_eq.symm.trans (MemristorPath.inputIndex_def γ).symm
    change hardwareVoltage σ W φ₀ S' (readingSingleInput τ γ) 0 (2 * τ) (j : Fin (n 0)) = 1
    rw [hardwareVoltage_zero]
    exact (congrArg (readingSingleInput τ γ (2 * τ)) hj).trans (readingSingleInput_midpoint hτ γ)

/-- First-layer (`ℓ.val = 0`, paper `ℓ = 1`) midpoint readout formula: since `P_j^0(T/2) = Q(0) = 1`
directly, `W(φ₀^1_{kj}) = J_bar_k^1(T/2)` without applying `σ`. -/
theorem reading_memductance_firstLayer (hℓ : ℓ.val = 0) {σ W : ℝ → ℝ} {η : ℝ}
    (hσ : IsActivationFunction σ η) (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x)
    {τ : ℝ} (hτ : 0 < τ) (γ : MemristorPath n ℓ k j) (hS : IsPathSwitchSchedule γ S)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    W (φ₀ ℓ k j) = hardwareCurrent σ W φ₀ S (readingSingleInput τ γ) ℓ (2 * τ) k := by
  have hdiv : W (φ₀ ℓ k j) = _ := reading_memductance_eq_div_voltage hσ hW_cont hW_pos hτ γ hS φ₀
  rw [hdiv, reading_firstLayer_midpoint_voltage_eq_one hℓ hτ.le γ S φ₀, div_one]

/-- **Hidden-Layer Activation-Ratio Readout & Algorithm 1 Step 4** (`\label{eqn: compute M_kj^l}`,
`Reading/algorithm.tex`, lines 88, 164--170) for hidden and output layers (`0 < ℓ.val`, paper
`ℓ ≥ 2`): `σ(J_bar_j^{ℓ-1}(T/2)) > 0` and
`W(φ₀^ℓ_{kj}) = J_bar_k^ℓ(T/2) / σ(J_bar_j^{ℓ-1}(T/2))`. -/
theorem reading_memductance_hiddenLayer (hℓ : 0 < ℓ.val) {σ W : ℝ → ℝ} {η : ℝ}
    (hσ : IsActivationFunction σ η) (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x)
    {τ : ℝ} (hτ : 0 < τ) (γ : MemristorPath n ℓ k j) (hS : IsPathSwitchSchedule γ S)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    let u := readingSingleInput τ γ
    let ℓ_prev : Fin L := ⟨ℓ.val - 1, by omega⟩
    let j_prev : Fin (n ℓ_prev.succ) :=
      Fin.cast (by congr 2; exact Fin.ext (by dsimp [ℓ_prev]; omega)) j
    0 < σ (hardwareCurrent σ W φ₀ S u ℓ_prev (2 * τ) j_prev) ∧
    W (φ₀ ℓ k j) =
      hardwareCurrent σ W φ₀ S u ℓ (2 * τ) k /
        σ (hardwareCurrent σ W φ₀ S u ℓ_prev (2 * τ) j_prev) := by
  intro u ℓ_prev j_prev
  obtain ⟨_, _, hPos_target, _, _⟩ := thm_reading hσ hW_cont hW_pos hτ γ hS φ₀
  have hdiv : W (φ₀ ℓ k j) = hardwareCurrent σ W φ₀ S u ℓ (2 * τ) k /
      hardwareVoltage σ W φ₀ S u ℓ.castSucc (2 * τ) j :=
    reading_memductance_eq_div_voltage hσ hW_cont hW_pos hτ γ hS φ₀
  have hsucc : ℓ.castSucc = ℓ_prev.succ := Fin.ext (by dsimp [ℓ_prev]; omega)
  have hv_eq : hardwareVoltage σ W φ₀ S u ℓ.castSucc (2 * τ) j =
      σ (hardwareCurrent σ W φ₀ S u ℓ_prev (2 * τ) j_prev) := by
    have hcongr : ∀ (κ₁ κ₂ : Fin (L + 1)) (h : κ₁ = κ₂) (i : Fin (n κ₁)),
        hardwareVoltage σ W φ₀ S u κ₁ (2 * τ) i =
          hardwareVoltage σ W φ₀ S u κ₂ (2 * τ) (Fin.cast (congrArg n h) i) := by
      rintro κ₁ _ rfl i; rfl
    rw [hcongr ℓ.castSucc ℓ_prev.succ hsucc j, hardwareVoltage_succ, applyActivation_apply]
  rw [hv_eq] at hPos_target hdiv; exact ⟨hPos_target, hdiv⟩

/-- Boundary characterization for `ℓ.val = 0` (paper `ℓ = 1`): dividing `J_bar_k^1(T/2)` by
`σ(P_j^0(T/2))` recovers `W(φ₀^1_{kj})` if and only if `σ 1 = 1`. -/
theorem reading_firstLayer_div_activation_input_eq_iff (hℓ : ℓ.val = 0) {σ W : ℝ → ℝ} {η : ℝ}
    (hσ : IsActivationFunction σ η) (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x)
    {τ : ℝ} (hτ : 0 < τ) (γ : MemristorPath n ℓ k j) (hS : IsPathSwitchSchedule γ S)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    let u := readingSingleInput τ γ
    hardwareCurrent σ W φ₀ S u ℓ (2 * τ) k /
        σ (hardwareVoltage σ W φ₀ S u ℓ.castSucc (2 * τ) j) = W (φ₀ ℓ k j) ↔ σ 1 = 1 := by
  intro u
  have hcur := (reading_memductance_firstLayer hℓ hσ hW_cont hW_pos hτ γ hS φ₀).symm
  have hv1 := reading_firstLayer_midpoint_voltage_eq_one (σ := σ) (W := W) hℓ hτ.le γ S φ₀
  have hσ1_ne : σ 1 ≠ 0 := ne_of_gt (hσ.pos_iff.mpr zero_lt_one)
  have hW_ne : W (φ₀ ℓ k j) ≠ 0 := ne_of_gt (hW_pos (φ₀ ℓ k j))
  rw [hcur, hv1, div_eq_iff hσ1_ne]
  exact ⟨fun h ↦ mul_left_cancel₀ hW_ne (by linarith), fun h ↦ by rw [h, mul_one]⟩

end Theorem2

/-- Concrete genuine-carrier counterexample to applying `1 / σ(...)` at layer `ℓ = 1` (`ℓ.val = 0`):
with activation `σ(x) = x / 2` (`IsActivationFunction σ (1 / 2)`, `σ 1 = 1 / 2 ≠ 1`), positive
continuous memductance `W`, and `τ = 1`, `J_bar_0^1(T/2) / σ(P_0^0(T/2)) ≠ W(φ₀ 0 0 0)`. -/
theorem not_firstLayer_div_activation_input_eq_memductance {W : ℝ → ℝ}
    (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x)
    (φ₀ : ∀ κ : Fin 1, Matrix (Fin ((fun _ : Fin 2 ↦ 1) κ.succ))
      (Fin ((fun _ : Fin 2 ↦ 1) κ.castSucc)) ℝ) :
    let σ : ℝ → ℝ := fun x ↦ x / 2
    let γ : MemristorPath (fun _ : Fin 2 ↦ 1) 0 0 0 :=
      canonicalMemristorPath (fun _ ↦ Nat.zero_lt_one) 0 0 0
    let S := pathSwitchSchedule γ
    let u := readingSingleInput 1 γ
    IsActivationFunction σ (1 / 2) ∧
    hardwareCurrent (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 2 0 /
      σ (hardwareVoltage (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 2 0) ≠ W (φ₀ 0 0 0) := by
  intro σ γ S u
  have hσ : IsActivationFunction σ (1 / 2) :=
    isActivationFunction_iff.mpr ⟨contDiff_id.div_const 2, fun x ↦ by dsimp [σ]; ring,
      fun x y hxy ↦ by dsimp [σ]; linarith, by norm_num, fun x y ↦ by
        dsimp [σ]
        rw [show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]⟩
  refine ⟨hσ, fun heq ↦ ?_⟩
  have hiff : hardwareCurrent (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 (2 * (1 : ℝ)) 0 /
        σ (hardwareVoltage (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u (0 : Fin 1).castSucc
          (2 * (1 : ℝ)) 0) = W (φ₀ 0 0 0) ↔ σ 1 = 1 :=
    reading_firstLayer_div_activation_input_eq_iff rfl hσ hW_cont hW_pos zero_lt_one γ
      (isPathSwitchSchedule_pathSwitchSchedule γ) φ₀
  rw [show (2 * (1 : ℝ)) = 2 by ring, show (0 : Fin 1).castSucc = 0 from rfl] at hiff
  have h1 : σ 1 = 1 := hiff.mp heq
  dsimp [σ] at h1; norm_num at h1

/-- Concrete zero-hypothesis witness for `not_firstLayer_div_activation_input_eq_memductance`
using `W(φ) = 2 + arctan(φ)` and `φ₀ = 0`. -/
theorem not_firstLayer_div_activation_input_eq_memductance_arctan :
    let σ : ℝ → ℝ := fun x ↦ x / 2
    let W : ℝ → ℝ := fun φ ↦ 2 + Real.arctan φ
    let φ₀ : ∀ κ : Fin 1, Matrix (Fin ((fun _ : Fin 2 ↦ 1) κ.succ))
      (Fin ((fun _ : Fin 2 ↦ 1) κ.castSucc)) ℝ := fun _ _ _ ↦ 0
    let γ : MemristorPath (fun _ : Fin 2 ↦ 1) 0 0 0 :=
      canonicalMemristorPath (fun _ ↦ Nat.zero_lt_one) 0 0 0
    let S := pathSwitchSchedule γ
    let u := readingSingleInput 1 γ
    IsActivationFunction σ (1 / 2) ∧
    hardwareCurrent (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 2 0 /
      σ (hardwareVoltage (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 2 0) ≠ W (φ₀ 0 0 0) :=
  not_firstLayer_div_activation_input_eq_memductance (W := fun φ ↦ 2 + Real.arctan φ)
    (continuous_const.add Real.continuous_arctan)
    (fun φ ↦ by linarith [Real.neg_pi_div_two_lt_arctan φ, Real.pi_lt_four])
    (fun _ _ _ ↦ 0)

/-! ### Algorithm 2 and Corollary 1 (Full-Network Sequential Reading) -/

section FullNetworkReading

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Total number of memristors `∑_{κ=0}^{L-1} n_κ n_{κ+1}` across all `L` crossbar layers. -/
def totalMemristorCount (n : Fin (L + 1) → ℕ) : ℕ :=
  ∑ κ : Fin L, n κ.castSucc * n κ.succ

theorem totalMemristorCount_def (n : Fin (L + 1) → ℕ) :
    totalMemristorCount n = ∑ κ : Fin L, n κ.castSucc * n κ.succ := by rfl

/-- Triple-loop enumeration `(ℓ, j, k)` of all memristors in **Algorithm 2**
(`\label{algorithm: reading full}`, `Reading/algorithm.tex`, lines 180--187). -/
def memristorEnumeration (n : Fin (L + 1) → ℕ) :
    List (Σ ℓ : Fin L, Fin (n ℓ.castSucc) × Fin (n ℓ.succ)) :=
  (List.finRange L).flatMap fun ℓ ↦
    (List.finRange (n ℓ.castSucc)).flatMap fun j ↦
      (List.finRange (n ℓ.succ)).map fun k ↦ ⟨ℓ, (j, k)⟩

theorem mem_memristorEnumeration (ℓ : Fin L) (j : Fin (n ℓ.castSucc)) (k : Fin (n ℓ.succ)) :
    (⟨ℓ, (j, k)⟩ : Σ κ : Fin L, Fin (n κ.castSucc) × Fin (n κ.succ)) ∈
      memristorEnumeration n := by
  simp only [memristorEnumeration, List.mem_flatMap, List.mem_map]
  exact ⟨ℓ, List.mem_finRange ℓ, j, List.mem_finRange j, k, List.mem_finRange k, rfl⟩

theorem length_memristorEnumeration (n : Fin (L + 1) → ℕ) :
    (memristorEnumeration n).length = totalMemristorCount n := by
  have hinner : ∀ ℓ : Fin L,
      (((List.finRange (n ℓ.castSucc)).flatMap fun j ↦
          (List.finRange (n ℓ.succ)).map fun k ↦
            (⟨ℓ, (j, k)⟩ : Σ κ : Fin L, Fin (n κ.castSucc) × Fin (n κ.succ)))).length =
        n ℓ.castSucc * n ℓ.succ := fun ℓ ↦ by
    rw [List.length_flatMap]
    have hrep : ((List.finRange (n ℓ.castSucc)).map fun j ↦
        ((List.finRange (n ℓ.succ)).map fun k ↦
          (⟨ℓ, (j, k)⟩ : Σ κ : Fin L, Fin (n κ.castSucc) × Fin (n κ.succ))).length) =
        List.replicate (n ℓ.castSucc) (n ℓ.succ) := by simp [List.map_const']
    rw [hrep, List.sum_replicate, smul_eq_mul]
  rw [memristorEnumeration, List.length_flatMap, totalMemristorCount, Fin.sum_univ_def]
  exact congrArg List.sum (List.map_congr_left fun ℓ _ ↦ hinner ℓ)

/-- Sequential concatenation of Algorithm 1 external inputs over an arbitrary list `xs` of
target memristors `(ℓ, j, k)` using path family `γ_sel`, with stage duration `4τ`. -/
noncomputable def readingListInput
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    (τ : ℝ) : List (Σ ℓ : Fin L, Fin (n ℓ.castSucc) × Fin (n ℓ.succ)) → ℝ → Fin (n 0) → ℝ
  | [] => fun _ _ ↦ 0
  | ⟨ℓ, (j, k)⟩ :: xs =>
    concatSignal (4 * τ) (readingSingleInput τ (γ_sel ℓ k j)) (readingListInput γ_sel τ xs)

@[simp]
theorem readingListInput_nil
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    (τ : ℝ) : readingListInput γ_sel τ [] = fun _ _ ↦ 0 := by rfl

@[simp]
theorem readingListInput_cons
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    (τ : ℝ) (ℓ : Fin L) (j : Fin (n ℓ.castSucc)) (k : Fin (n ℓ.succ))
    (xs : List (Σ κ : Fin L, Fin (n κ.castSucc) × Fin (n κ.succ))) :
    readingListInput γ_sel τ (⟨ℓ, (j, k)⟩ :: xs) =
      concatSignal (4 * τ) (readingSingleInput τ (γ_sel ℓ k j)) (readingListInput γ_sel τ xs) := by
  rfl

/-- Sequential concatenation of Algorithm 1 switch schedules over an arbitrary list `xs` of
target memristors `(ℓ, j, k)` using path family `γ_sel`, with stage duration `4τ`. -/
noncomputable def readingListSwitches
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    (τ : ℝ) : List (Σ ℓ : Fin L, Fin (n ℓ.castSucc) × Fin (n ℓ.succ)) →
      ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ
  | [] => fun _ _ ↦ 0
  | ⟨ℓ, (j, k)⟩ :: xs =>
    fun κ ↦ concatSignal (4 * τ) (pathSwitchSchedule (γ_sel ℓ k j) κ)
      (readingListSwitches γ_sel τ xs κ)

@[simp]
theorem readingListSwitches_nil
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    (τ : ℝ) : readingListSwitches γ_sel τ [] = fun _ _ _ ↦ 0 := by rfl

@[simp]
theorem readingListSwitches_cons
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    (τ : ℝ) (ℓ : Fin L) (j : Fin (n ℓ.castSucc)) (k : Fin (n ℓ.succ))
    (xs : List (Σ κ : Fin L, Fin (n κ.castSucc) × Fin (n κ.succ))) (κ : Fin L) :
    readingListSwitches γ_sel τ (⟨ℓ, (j, k)⟩ :: xs) κ =
      concatSignal (4 * τ) (pathSwitchSchedule (γ_sel ℓ k j) κ)
        (readingListSwitches γ_sel τ xs κ) := by rfl

/-- Inductive verification of multi-stage sequential reading over any list `xs` of target
memristors `(ℓ, j, k)`: total horizon `(4τ) * xs.length ≥ 0`, binary switches, signal regularity,
endpoint flux restoration, and memductance identifiability for every target in `xs`. -/
theorem readingList_spec {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η)
    (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x)
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    {τ : ℝ} (hτ : 0 < τ) (xs : List (Σ ℓ : Fin L, Fin (n ℓ.castSucc) × Fin (n ℓ.succ))) :
    let T_xs := (4 * τ) * (xs.length : ℝ)
    let u_xs := readingListInput γ_sel τ xs
    let S_xs := readingListSwitches γ_sel τ xs
    0 ≤ T_xs ∧
    (∀ (κ : Fin L) (t : ℝ), IsSwitchMatrix (S_xs κ t)) ∧
    ((∀ i, IsLocallyBoundedMeasurable (fun t ↦ u_xs t i)) ∧
      (∀ κ a b, IsLocallyBoundedMeasurable (fun t ↦ S_xs κ t a b))) ∧
    (∀ (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (κ : Fin L),
      hardwareFlux σ W φ₀ S_xs u_xs κ T_xs = φ₀ κ) ∧
    (∀ (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
      (ℓ : Fin L) (j : Fin (n ℓ.castSucc)) (k : Fin (n ℓ.succ)),
      (⟨ℓ, (j, k)⟩ : Σ κ : Fin L, Fin (n κ.castSucc) × Fin (n κ.succ)) ∈ xs →
      ∀ φ₀_bar : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ,
        (∀ t ∈ Ioc 0 T_xs,
          crossbarRowCurrent W (φ₀ ℓ) (S_xs ℓ) (hardwareVoltage σ W φ₀ S_xs u_xs ℓ.castSucc) t =
            crossbarRowCurrent W φ₀_bar (S_xs ℓ) (hardwareVoltage σ W φ₀ S_xs u_xs ℓ.castSucc) t) →
        W (φ₀ ℓ k j) = W (φ₀_bar k j)) := by
  induction xs with
  | nil =>
    refine ⟨by simp, fun _ _ ↦ isSwitchMatrix_zero,
      ⟨fun _ ↦ isLocallyBoundedMeasurable_const 0, fun _ _ _ ↦ isLocallyBoundedMeasurable_const 0⟩,
      fun φ₀ κ ↦ by
        rw [List.length_nil, Nat.cast_zero, mul_zero]; exact hardwareFlux_zero _ _ _ _ _ _,
      fun _ _ _ _ hmem ↦ False.elim (List.not_mem_nil hmem)⟩
  | cons item xs ih =>
    rcases item with ⟨ℓ₀, ⟨j₀, k₀⟩⟩
    obtain ⟨hT_tail, hSw_tail, ⟨hu_tail, hS_tail⟩, hRest_tail, hId_tail⟩ := ih
    let γ₀ := γ_sel ℓ₀ k₀ j₀
    let u₁ := readingSingleInput τ γ₀; let S₁ := pathSwitchSchedule γ₀
    let u₂ := readingListInput γ_sel τ xs; let S₂ := readingListSwitches γ_sel τ xs
    let T_tail := (4 * τ) * (xs.length : ℝ)
    have hT_cons_eq : (4 * τ) * (((⟨ℓ₀, (j₀, k₀)⟩ :: xs).length : ℕ) : ℝ) = 4 * τ + T_tail := by
      dsimp [T_tail]; push_cast; ring
    have hu₁ := isLocallyBoundedMeasurable_readingSingleInput τ γ₀
    have hS₁ := isLocallyBoundedMeasurable_pathSwitchSchedule γ₀
    have hSw_cons : ∀ (κ : Fin L) (t : ℝ),
        IsSwitchMatrix (readingListSwitches γ_sel τ (⟨ℓ₀, (j₀, k₀)⟩ :: xs) κ t) := fun κ t ↦ by
      dsimp [readingListSwitches]; by_cases ht : t ≤ 4 * τ
      · rw [concatSignal_of_le ht]
        exact (isPathSwitchSchedule_pathSwitchSchedule γ₀).isSwitchMatrix κ t
      · rw [concatSignal_of_gt (not_le.mp ht)]; exact hSw_tail κ (t - 4 * τ)
    have hu_cons : ∀ i, IsLocallyBoundedMeasurable
        (fun t ↦ readingListInput γ_sel τ (⟨ℓ₀, (j₀, k₀)⟩ :: xs) t i) := fun i ↦ by
      have heq : (fun t ↦ readingListInput γ_sel τ (⟨ℓ₀, (j₀, k₀)⟩ :: xs) t i) =
          concatSignal (4 * τ) (fun t ↦ u₁ t i) (fun t ↦ u₂ t i) := by
        ext t; by_cases ht : t ≤ 4 * τ <;> simp [readingListInput, u₁, u₂, γ₀, ht, not_le.mp]
      exact heq ▸ (hu₁ i).concatSignal (hu_tail i)
    have hS_cons : ∀ κ a b, IsLocallyBoundedMeasurable
        (fun t ↦ readingListSwitches γ_sel τ (⟨ℓ₀, (j₀, k₀)⟩ :: xs) κ t a b) := fun κ a b ↦ by
      have heq : (fun t ↦ readingListSwitches γ_sel τ (⟨ℓ₀, (j₀, k₀)⟩ :: xs) κ t a b) =
          concatSignal (4 * τ) (fun t ↦ S₁ κ t a b) (fun t ↦ S₂ κ t a b) := by
        ext t; by_cases ht : t ≤ 4 * τ <;> simp [readingListSwitches, S₁, S₂, γ₀, ht, not_le.mp]
      exact heq ▸ (hS₁ κ a b).concatSignal (hS_tail κ a b)
    have hRest₁ : ∀ φ₀ (κ : Fin L), hardwareFlux σ W φ₀ S₁ u₁ κ (4 * τ) = φ₀ κ := fun φ₀ κ ↦
      ((thm_reading hσ hW_cont hW_pos hτ γ₀ (isPathSwitchSchedule_pathSwitchSchedule γ₀) φ₀).1 κ).2
    have hRest_cons : ∀ φ₀ (κ : Fin L),
        hardwareFlux σ W φ₀ (readingListSwitches γ_sel τ (⟨ℓ₀, (j₀, k₀)⟩ :: xs))
          (readingListInput γ_sel τ (⟨ℓ₀, (j₀, k₀)⟩ :: xs)) κ
          ((4 * τ) * (((⟨ℓ₀, (j₀, k₀)⟩ :: xs).length : ℕ) : ℝ)) = φ₀ κ := fun φ₀ κ ↦ by
      rw [hT_cons_eq]
      have hright := (hardwareTrajectory_concatSignal_right hσ.continuous hW_cont φ₀
        hS₁ hS_tail hu₁ hu_tail (by linarith : 0 ≤ 4 * τ)).2 κ
      have hφ₁ : (fun κ' ↦ hardwareFlux σ W φ₀ S₁ u₁ κ' (4 * τ)) = φ₀ := funext (hRest₁ φ₀)
      have hfl := hright.1 T_tail hT_tail
      dsimp [readingListSwitches, readingListInput]; rwa [hφ₁, hRest_tail φ₀ κ] at hfl
    refine ⟨by rw [hT_cons_eq]; linarith, hSw_cons, ⟨hu_cons, hS_cons⟩, hRest_cons, ?_⟩
    intro φ₀ ℓ j k hmem φ₀_bar hJ
    rw [hT_cons_eq] at hJ
    rcases List.mem_cons.mp hmem with heq | hmem_tail
    · cases heq
      have hmid_eq := hJ (2 * τ) ⟨by linarith, by linarith⟩
      have hmid_Icc : 2 * τ ∈ Icc 0 (4 * τ) := ⟨by linarith, by linarith⟩
      dsimp [readingListSwitches, readingListInput] at hmid_eq
      rw [crossbarRowCurrent_concatSignal_left σ W φ₀ S₁ S₂ u₁ u₂ ℓ₀ (φ₀ ℓ₀) hmid_Icc,
        crossbarRowCurrent_concatSignal_left σ W φ₀ S₁ S₂ u₁ u₂ ℓ₀ φ₀_bar hmid_Icc] at hmid_eq
      exact reading_identifiable_at_midpoint hσ hW_cont hW_pos hτ γ₀
        (isPathSwitchSchedule_pathSwitchSchedule γ₀) φ₀ φ₀_bar (congrFun hmid_eq k₀)
    · refine hId_tail φ₀ ℓ j k hmem_tail φ₀_bar fun s hs ↦ ?_
      have heq_s := hJ (4 * τ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      dsimp [readingListSwitches, readingListInput] at heq_s
      rw [crossbarRowCurrent_concatSignal_right hσ.continuous hW_cont φ₀ hS₁ hS_tail hu₁
          hu_tail (by linarith) (hRest₁ φ₀) ℓ (φ₀ ℓ) hs.1,
        crossbarRowCurrent_concatSignal_right hσ.continuous hW_cont φ₀ hS₁ hS_tail hu₁
          hu_tail (by linarith) (hRest₁ φ₀) ℓ φ₀_bar hs.1] at heq_s
      exact heq_s

/-- Full-network input voltage schedule of **Algorithm 2** for
an arbitrary family of paths `γ_sel`. -/
noncomputable def readingFullInputWith
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    (τ : ℝ) : ℝ → Fin (n 0) → ℝ :=
  readingListInput γ_sel τ (memristorEnumeration n)

theorem readingFullInputWith_def
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    (τ : ℝ) :
    readingFullInputWith γ_sel τ = readingListInput γ_sel τ (memristorEnumeration n) := by rfl

/-- Full-network switch schedule of **Algorithm 2** for an
arbitrary family of paths `γ_sel`. -/
noncomputable def readingFullSwitchesWith
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    (τ : ℝ) : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
  readingListSwitches γ_sel τ (memristorEnumeration n)

theorem readingFullSwitchesWith_def
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    (τ : ℝ) :
    readingFullSwitchesWith γ_sel τ =
      readingListSwitches γ_sel τ (memristorEnumeration n) := by rfl

/-- Canonical full-network input voltage schedule of **Algorithm 2** using
`canonicalMemristorPath hn` when all layer widths are positive. -/
noncomputable def readingFullInput (hn : ∀ κ : Fin (L + 1), 0 < n κ) (τ : ℝ) : ℝ → Fin (n 0) → ℝ :=
  readingFullInputWith (canonicalMemristorPath hn) τ

theorem readingFullInput_def (hn : ∀ κ : Fin (L + 1), 0 < n κ) (τ : ℝ) :
    readingFullInput hn τ =
      readingListInput (canonicalMemristorPath hn) τ (memristorEnumeration n) := by rfl

/-- Canonical full-network binary switch schedule of **Algorithm 2** using
`canonicalMemristorPath hn` when all layer widths are positive. -/
noncomputable def readingFullSwitches (hn : ∀ κ : Fin (L + 1), 0 < n κ) (τ : ℝ) :
    ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
  readingFullSwitchesWith (canonicalMemristorPath hn) τ

theorem readingFullSwitches_def (hn : ∀ κ : Fin (L + 1), 0 < n κ) (τ : ℝ) :
    readingFullSwitches hn τ =
      readingListSwitches (canonicalMemristorPath hn) τ (memristorEnumeration n) := by rfl

/-- General form of **Corollary 1** (`Reading/algorithm.tex`, lines 196--198) for any path family
`γ_sel`: Algorithm 2 solves `SolvesReadingProblem` within finite time
`(4τ) ∑_{κ=0}^{L-1} n_κ n_{κ+1}`. -/
theorem corollary_reading_full_of_paths {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η)
    (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x)
    (γ_sel : ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), MemristorPath n ℓ k j)
    {τ : ℝ} (hτ : 0 < τ) :
    SolvesReadingProblem σ W ((4 * τ) * (totalMemristorCount n : ℝ))
      (readingFullInputWith γ_sel τ) (readingFullSwitchesWith γ_sel τ) := by
  obtain ⟨hT, hSw, ⟨hu_meas, hS_meas⟩, hRest, hId⟩ :=
    readingList_spec hσ hW_cont hW_pos γ_sel hτ (memristorEnumeration n)
  rw [length_memristorEnumeration] at hT hRest hId
  rw [solvesReadingProblem_def]
  refine ⟨hT, fun ℓ t _ ↦ hSw ℓ t, fun j ↦ (hu_meas j).intervalIntegrable 0 _,
    fun φ₀ ℓ ↦ ?_⟩
  have hV := isLocallyBoundedMeasurable_hardwareVoltage hσ.continuous hW_cont φ₀ hS_meas hu_meas
  refine ⟨fun a b ↦ ((hS_meas ℓ a b).mul (hV ℓ.castSucc b)).intervalIntegrable 0 _,
    fun φ₀_bar hJ ↦ ?_, hRest φ₀ ℓ⟩
  ext k j; simp only [memductanceMatrix_apply]
  exact hId φ₀ ℓ j k (mem_memristorEnumeration ℓ j k) φ₀_bar
    (fun t ht ↦ hJ t (Ioc_subset_Icc_self ht))

/-- **Corollary 1** (`Reading/algorithm.tex`, lines 196--198): for any `τ > 0`, activation `σ`
satisfying `IsActivationFunction σ η`, positive continuous memductance `W`, and positive layer
widths `hn`, Algorithm 2 solves the reading problem (`SolvesReadingProblem`) within finite time
`T ∑_{κ=0}^{L-1} n_κ n_{κ+1}` with `T = 4τ`. -/
theorem corollary_reading_full {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η)
    (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x) (hn : ∀ κ : Fin (L + 1), 0 < n κ)
    {τ : ℝ} (hτ : 0 < τ) :
    SolvesReadingProblem σ W ((4 * τ) * (totalMemristorCount n : ℝ))
      (readingFullInput hn τ) (readingFullSwitches hn τ) :=
  corollary_reading_full_of_paths hσ hW_cont hW_pos (canonicalMemristorPath hn) hτ

end FullNetworkReading

end Papers.arxiv_2507_15324
