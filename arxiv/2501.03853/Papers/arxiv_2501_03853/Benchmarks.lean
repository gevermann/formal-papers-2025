module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silke Glas, Benjamin Unger, "Leveraging
   time and parameters for nonlinear model reduction methods", arXiv:2501.03853,
   https://arxiv.org/abs/2501.03853v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03853.Setting
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.Analysis.PDE.ViscousBurgers

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Numerical Benchmarks: Autoencoder Training, Viscous Burgers, and Sawtooth Advection

Formalization of the benchmark autoencoder setup, error measure, and analytical PDE test cases
for `arXiv:2501.03853v1` (*Leveraging time and parameters for nonlinear model reduction methods*
by Silke Glas and Benjamin Unger):

1. **Autoencoder training setup and architectures**: the `leakyReLU` activation and its continuity,
   the benchmark dimensions (`512`, `513`, `100`), the five autoencoder configurations (`NNA`,
   `LNAext`, `LNA`, `LNAextTime`, `NLA`), the three layer-dimension scenarios `(A)`–`(C)` built on
   `NeuralNetwork.ANN` and `NeuralNetwork.AffineLayer` (including the fixed coordinate-`0` time
   encoder `extFixedTimeEncoder` linked to `extCanonicalMatrix`), exact parameter counts confirming
   that nonlinear-decoder linear-encoder configurations roughly halve trainable parameters compared
   to `NNA`, continuity of realizations, and the time-averaged relative $\ell^2$ error
   `avgRelativeL2Error`.
2. **Viscous Burgers' equation**: the exact analytical solution `burgersSol` and its Cole–Hopf heat
   potential `burgersHeatPotential`, derivation of the Cole–Hopf identity
   `burgersSol_eq_coleHopfTransform`, heat-equation and smoothness proofs
   (`isClassicalViscousBurgersOn_burgersSol`, `contDiffOn_burgersSol`), and instantiation at the
   benchmark Reynolds number `1000`.
3. **Advection equation with sawtooth initial data**: `sawtoothInitial` and `sawtoothAdvectionSol`,
   satisfaction of $\partial_t x + c\,\partial_\xi x = 0$ on all three open smooth regimes, and
   proof of non-differentiability and discontinuity across the moving kink and jump lines (in
   particular on the benchmark domain `[0, 1] × [0, 1]` with `c = 1, σ = 1/10, β = 0`).

## Main declarations

* `Papers.arxiv_2501_03853.leakyReLU`, `Papers.arxiv_2501_03853.continuous_leakyReLU`,
  `Papers.arxiv_2501_03853.AutoencoderKind`, `Papers.arxiv_2501_03853.LayerScenario`,
  `Papers.arxiv_2501_03853.extFixedTimeEncoder`,
  `Papers.arxiv_2501_03853.AutoencoderConfig`,
  `Papers.arxiv_2501_03853.avgRelativeL2Error`.
* `Papers.arxiv_2501_03853.burgersSol`, `Papers.arxiv_2501_03853.burgersHeatPotential`,
  `Papers.arxiv_2501_03853.burgersSol_eq_coleHopfTransform`,
  `Papers.arxiv_2501_03853.isClassicalViscousBurgersOn_burgersSol`,
  `Papers.arxiv_2501_03853.contDiffOn_burgersSol`.
* `Papers.arxiv_2501_03853.sawtoothInitial`, `Papers.arxiv_2501_03853.sawtoothAdvectionSol`,
  `Papers.arxiv_2501_03853.sawtoothAdvectionSol_pde_of_ne`,
  `Papers.arxiv_2501_03853.not_differentiableAt_sawtoothAdvectionSol_kink_left`,
  `Papers.arxiv_2501_03853.not_differentiableAt_sawtoothAdvectionSol_jump_right`,
  `Papers.arxiv_2501_03853.not_contDiffOn_sawtoothAdvectionSol_benchmark`.

## Source correspondence

* `GlaU25.tex` (`arXiv:2501.03853v1`):
  * Section 4.1, Eq. (7) (`GlaU25.tex:278-302`):
    `leakyReLU`, `benchmarkStateDim`, `benchmarkExtStateDim`, `benchmarkSnapshotCount`,
    `AutoencoderKind`, `LayerScenario`, `mkScenarioADecoder`, `mkScenarioBDecoder`,
    `mkScenarioCDecoder`, `extFixedTimeEncoder`, `AutoencoderConfig`, `avgRelativeL2Error`.
  * Section 4.2, Eq. (8) (`GlaU25.tex:304-319`):
    `benchmarkReynolds`, `burgersSol`, `burgersHeatPotential`, `burgersSol_eq_coleHopfTransform`,
    `isClassicalViscousBurgersOn_burgersSol`, `contDiffOn_burgersSol`.
  * Section 4.3 (`GlaU25.tex:498-513`):
    `sawtoothInitial`, `sawtoothAdvectionSol`, `sawtoothAdvectionSol_pde_left`,
    `sawtoothAdvectionSol_pde_mid`, `sawtoothAdvectionSol_pde_right`,
    `not_differentiableAt_sawtoothAdvectionSol_kink_left`,
    `not_differentiableAt_sawtoothAdvectionSol_jump_right`,
    `not_contDiffOn_sawtoothAdvectionSol_benchmark`.

## Formalization Notes

* `GlaU25.tex:512` writes $x(t, \xi) = x(\xi - ct)$ with the subscript $0$ omitted on the right-hand
  side; `sawtoothAdvectionSol` formalizes the intended travelling-wave formula $x_0(\xi - ct)$.
-/

public section

namespace Papers.arxiv_2501_03853

open Filter Set Topology
open scoped Matrix

/-! ### Autoencoder Training Setup, Architectures, and Error Measure -/

section AutoencoderTraining

/-- Leaky ReLU scalar activation function `x ↦ if 0 ≤ x then x else α * x` with negative-slope
parameter `α : ℝ`. -/
noncomputable def leakyReLU (α x : ℝ) : ℝ :=
  if 0 ≤ x then x else α * x

/-- Definitional expansion of `leakyReLU`. -/
theorem leakyReLU_def (α x : ℝ) :
    leakyReLU α x = if 0 ≤ x then x else α * x := by rfl

@[simp, grind =]
theorem leakyReLU_zero (α : ℝ) : leakyReLU α 0 = 0 := by
  simp [leakyReLU]

/-- On nonnegative inputs `0 ≤ x`, `leakyReLU α` acts as the identity `x`. -/
theorem leakyReLU_id_of_nonneg {α x : ℝ} (hx : 0 ≤ x) : leakyReLU α x = x := by
  simp [leakyReLU, hx]

/-- On nonpositive inputs `x ≤ 0`, `leakyReLU α x` equals `α * x`. -/
theorem leakyReLU_of_nonpos {α x : ℝ} (hx : x ≤ 0) : leakyReLU α x = α * x := by
  by_cases h0 : 0 ≤ x
  · have hx0 : x = 0 := le_antisymm hx h0
    subst hx0; simp
  · simp [leakyReLU, h0]

/-- Representation of `leakyReLU α x` as `max x 0 - α * max (-x) 0`. -/
theorem leakyReLU_eq_max (α x : ℝ) : leakyReLU α x = max x 0 - α * max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [leakyReLU_id_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring
  · rw [leakyReLU_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring

/-- For every negative-slope parameter `α : ℝ`, `leakyReLU α` is continuous on `ℝ`. -/
theorem continuous_leakyReLU (α : ℝ) : Continuous (leakyReLU α) := by
  have heq : leakyReLU α = fun x ↦ max x 0 - α * max (-x) 0 :=
    funext (leakyReLU_eq_max α)
  rw [heq]
  fun_prop

/-- Full-order spatial discretization dimension `n = 2^9 = 512` used in the benchmarks. -/
@[expose]
def benchmarkStateDim : ℕ := 512

/-- Extended state dimension `1 + n = 513` (time appended to spatial state) when the parameter
is fixed. -/
@[expose]
def benchmarkExtStateDim : ℕ := 513

/-- Number of snapshots `M = 100` in each of the training, validation, and testing splits. -/
def benchmarkSnapshotCount : ℕ := 100

/-- Total number of equidistant time points `300` before the 3-way split. -/
def benchmarkTotalTimePoints : ℕ := 300

/-- Reduced latent dimension `r = 1` used across the benchmark autoencoder configurations. -/
def benchmarkReducedDim : ℕ := 1

theorem benchmarkExtStateDim_eq : benchmarkExtStateDim = 1 + benchmarkStateDim := by rfl

theorem benchmarkTotalTimePoints_eq :
    benchmarkTotalTimePoints = 3 * benchmarkSnapshotCount := by rfl

/-- The five autoencoder architectures compared in the numerical benchmarks:
nonlinear–nonlinear (`NNA`), linear–nonlinear on time-extended data (`LNAext`),
linear–nonlinear on state data (`LNA`), fixed-time linear–nonlinear on extended data (`LNAextTime`),
and nonlinear–linear (`NLA`). -/
inductive AutoencoderKind : Type
  | NNA
  | LNAext
  | LNA
  | LNAextTime
  | NLA
  deriving DecidableEq, Repr

namespace AutoencoderKind

/-- Whether the architecture operates on the time-extended data (`N = 1 + n = 513`). -/
def usesExtendedData : AutoencoderKind → Bool
  | LNAext => true
  | LNAextTime => true
  | _ => false

/-- Ambient state dimension `N` (`512` for standard data, `513` for time-extended data). -/
def stateDim (k : AutoencoderKind) : ℕ :=
  if k.usesExtendedData then benchmarkExtStateDim else benchmarkStateDim

/-- Whether the encoder is fixed to the coordinate-`0` time extractor. -/
def hasFixedEncoder : AutoencoderKind → Bool
  | LNAextTime => true
  | _ => false

/-- Whether the encoder is a deep nonlinear network (as opposed to a single linear layer). -/
def hasNonlinearEncoder : AutoencoderKind → Bool
  | NNA => true
  | NLA => true
  | _ => false

/-- Whether the decoder is a deep nonlinear network (as opposed to a single linear layer). -/
def hasNonlinearDecoder : AutoencoderKind → Bool
  | NLA => false
  | _ => true

@[simp] theorem stateDim_NNA : NNA.stateDim = 512 := by rfl
@[simp] theorem stateDim_LNAext : LNAext.stateDim = 513 := by rfl
@[simp] theorem stateDim_LNA : LNA.stateDim = 512 := by rfl
@[simp] theorem stateDim_LNAextTime : LNAextTime.stateDim = 513 := by rfl
@[simp] theorem stateDim_NLA : NLA.stateDim = 512 := by rfl

theorem stateDim_pos (k : AutoencoderKind) : 0 < k.stateDim := by
  cases k <;> decide

end AutoencoderKind

/-- The three decoder layer-dimension scenarios `(A)`, `(B)`, and `(C)`. -/
inductive LayerScenario : Type
  | A
  | B
  | C
  deriving DecidableEq, Repr

namespace LayerScenario

/-- Target decoder layer dimension list for scenario `(A)`, `(B)`, or `(C)` with output dimension
`N`. -/
def decoderDims (s : LayerScenario) (N : ℕ) : List ℕ :=
  match s with
  | A => [1, 3, 9, 27, 81, 243, N]
  | B => [1, 4, 16, 64, 256, N]
  | C => [1, 5, 25, 125, N]

/-- Mirrored encoder layer dimension list `(s.decoderDims N).reverse`. -/
def encoderDims (s : LayerScenario) (N : ℕ) : List ℕ :=
  (s.decoderDims N).reverse

@[simp] theorem encoderDims_A (N : ℕ) :
    A.encoderDims N = [N, 243, 81, 27, 9, 3, 1] := by rfl

@[simp] theorem encoderDims_B (N : ℕ) :
    B.encoderDims N = [N, 256, 64, 16, 4, 1] := by rfl

@[simp] theorem encoderDims_C (N : ℕ) :
    C.encoderDims N = [N, 125, 25, 5, 1] := by rfl

end LayerScenario

/-- Construct a scenario `(A)` nonlinear decoder `ANN` with layer dimensions
`[1, 3, 9, 27, 81, 243, N]`. -/
def mkScenarioADecoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer 1 3)
    (L₂ : NeuralNetwork.AffineLayer 3 9)
    (L₃ : NeuralNetwork.AffineLayer 9 27)
    (L₄ : NeuralNetwork.AffineLayer 27 81)
    (L₅ : NeuralNetwork.AffineLayer 81 243)
    (L₆ : NeuralNetwork.AffineLayer 243 N) : NeuralNetwork.ANN :=
  ⟨1, N,
    .cons L₁ (.cons L₂ (.cons L₃ (.cons L₄ (.cons L₅ (.single L₆)))))⟩

/-- Construct a scenario `(B)` nonlinear decoder `ANN` with layer dimensions
`[1, 4, 16, 64, 256, N]`. -/
def mkScenarioBDecoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer 1 4)
    (L₂ : NeuralNetwork.AffineLayer 4 16)
    (L₃ : NeuralNetwork.AffineLayer 16 64)
    (L₄ : NeuralNetwork.AffineLayer 64 256)
    (L₅ : NeuralNetwork.AffineLayer 256 N) : NeuralNetwork.ANN :=
  ⟨1, N, .cons L₁ (.cons L₂ (.cons L₃ (.cons L₄ (.single L₅))))⟩

/-- Construct a scenario `(C)` nonlinear decoder `ANN` with layer dimensions
`[1, 5, 25, 125, N]`. -/
def mkScenarioCDecoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer 1 5)
    (L₂ : NeuralNetwork.AffineLayer 5 25)
    (L₃ : NeuralNetwork.AffineLayer 25 125)
    (L₄ : NeuralNetwork.AffineLayer 125 N) : NeuralNetwork.ANN :=
  ⟨1, N, .cons L₁ (.cons L₂ (.cons L₃ (.single L₄)))⟩

/-- Construct a mirrored scenario `(A)` nonlinear encoder `ANN` with layer dimensions
`[N, 243, 81, 27, 9, 3, 1]`. -/
def mkScenarioAEncoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer N 243)
    (L₂ : NeuralNetwork.AffineLayer 243 81)
    (L₃ : NeuralNetwork.AffineLayer 81 27)
    (L₄ : NeuralNetwork.AffineLayer 27 9)
    (L₅ : NeuralNetwork.AffineLayer 9 3)
    (L₆ : NeuralNetwork.AffineLayer 3 1) : NeuralNetwork.ANN :=
  ⟨N, 1,
    .cons L₁ (.cons L₂ (.cons L₃ (.cons L₄ (.cons L₅ (.single L₆)))))⟩

/-- Construct a mirrored scenario `(B)` nonlinear encoder `ANN` with layer dimensions
`[N, 256, 64, 16, 4, 1]`. -/
def mkScenarioBEncoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer N 256)
    (L₂ : NeuralNetwork.AffineLayer 256 64)
    (L₃ : NeuralNetwork.AffineLayer 64 16)
    (L₄ : NeuralNetwork.AffineLayer 16 4)
    (L₅ : NeuralNetwork.AffineLayer 4 1) : NeuralNetwork.ANN :=
  ⟨N, 1, .cons L₁ (.cons L₂ (.cons L₃ (.cons L₄ (.single L₅))))⟩

/-- Construct a mirrored scenario `(C)` nonlinear encoder `ANN` with layer dimensions
`[N, 125, 25, 5, 1]`. -/
def mkScenarioCEncoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer N 125)
    (L₂ : NeuralNetwork.AffineLayer 125 25)
    (L₃ : NeuralNetwork.AffineLayer 25 5)
    (L₄ : NeuralNetwork.AffineLayer 5 1) : NeuralNetwork.ANN :=
  ⟨N, 1, .cons L₁ (.cons L₂ (.cons L₃ (.single L₄)))⟩

/-- Construct a single-layer linear encoder `ANN` with layer dimensions `[N, 1]`. -/
def mkLinearEncoder {N : ℕ} (L : NeuralNetwork.AffineLayer N 1) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.single L

/-- Construct a single-layer linear decoder `ANN` with layer dimensions `[1, N]`. -/
def mkLinearDecoder {N : ℕ} (L : NeuralNetwork.AffineLayer 1 N) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.single L

@[simp, grind =]
theorem dims_mkScenarioADecoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer 1 3) (L₂ : NeuralNetwork.AffineLayer 3 9)
    (L₃ : NeuralNetwork.AffineLayer 9 27) (L₄ : NeuralNetwork.AffineLayer 27 81)
    (L₅ : NeuralNetwork.AffineLayer 81 243) (L₆ : NeuralNetwork.AffineLayer 243 N) :
    (mkScenarioADecoder L₁ L₂ L₃ L₄ L₅ L₆).dims = [1, 3, 9, 27, 81, 243, N] := by rfl

@[simp, grind =]
theorem dims_mkScenarioBDecoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer 1 4) (L₂ : NeuralNetwork.AffineLayer 4 16)
    (L₃ : NeuralNetwork.AffineLayer 16 64) (L₄ : NeuralNetwork.AffineLayer 64 256)
    (L₅ : NeuralNetwork.AffineLayer 256 N) :
    (mkScenarioBDecoder L₁ L₂ L₃ L₄ L₅).dims = [1, 4, 16, 64, 256, N] := by rfl

@[simp, grind =]
theorem dims_mkScenarioCDecoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer 1 5) (L₂ : NeuralNetwork.AffineLayer 5 25)
    (L₃ : NeuralNetwork.AffineLayer 25 125) (L₄ : NeuralNetwork.AffineLayer 125 N) :
    (mkScenarioCDecoder L₁ L₂ L₃ L₄).dims = [1, 5, 25, 125, N] := by rfl

@[simp, grind =]
theorem dims_mkScenarioAEncoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer N 243) (L₂ : NeuralNetwork.AffineLayer 243 81)
    (L₃ : NeuralNetwork.AffineLayer 81 27) (L₄ : NeuralNetwork.AffineLayer 27 9)
    (L₅ : NeuralNetwork.AffineLayer 9 3) (L₆ : NeuralNetwork.AffineLayer 3 1) :
    (mkScenarioAEncoder L₁ L₂ L₃ L₄ L₅ L₆).dims = [N, 243, 81, 27, 9, 3, 1] := by rfl

@[simp, grind =]
theorem dims_mkScenarioBEncoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer N 256) (L₂ : NeuralNetwork.AffineLayer 256 64)
    (L₃ : NeuralNetwork.AffineLayer 64 16) (L₄ : NeuralNetwork.AffineLayer 16 4)
    (L₅ : NeuralNetwork.AffineLayer 4 1) :
    (mkScenarioBEncoder L₁ L₂ L₃ L₄ L₅).dims = [N, 256, 64, 16, 4, 1] := by rfl

@[simp, grind =]
theorem dims_mkScenarioCEncoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer N 125) (L₂ : NeuralNetwork.AffineLayer 125 25)
    (L₃ : NeuralNetwork.AffineLayer 25 5) (L₄ : NeuralNetwork.AffineLayer 5 1) :
    (mkScenarioCEncoder L₁ L₂ L₃ L₄).dims = [N, 125, 25, 5, 1] := by rfl

@[simp, grind =]
theorem paramCount_mkScenarioADecoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer 1 3) (L₂ : NeuralNetwork.AffineLayer 3 9)
    (L₃ : NeuralNetwork.AffineLayer 9 27) (L₄ : NeuralNetwork.AffineLayer 27 81)
    (L₅ : NeuralNetwork.AffineLayer 81 243) (L₆ : NeuralNetwork.AffineLayer 243 N) :
    (mkScenarioADecoder L₁ L₂ L₃ L₄ L₅ L₆).paramCount = 22506 + 244 * N := by
  simp only [mkScenarioADecoder, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]
  ring

@[simp, grind =]
theorem paramCount_mkScenarioBDecoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer 1 4) (L₂ : NeuralNetwork.AffineLayer 4 16)
    (L₃ : NeuralNetwork.AffineLayer 16 64) (L₄ : NeuralNetwork.AffineLayer 64 256)
    (L₅ : NeuralNetwork.AffineLayer 256 N) :
    (mkScenarioBDecoder L₁ L₂ L₃ L₄ L₅).paramCount = 17816 + 257 * N := by
  simp only [mkScenarioBDecoder, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]
  ring

@[simp, grind =]
theorem paramCount_mkScenarioCDecoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer 1 5) (L₂ : NeuralNetwork.AffineLayer 5 25)
    (L₃ : NeuralNetwork.AffineLayer 25 125) (L₄ : NeuralNetwork.AffineLayer 125 N) :
    (mkScenarioCDecoder L₁ L₂ L₃ L₄).paramCount = 3410 + 126 * N := by
  simp only [mkScenarioCDecoder, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]
  ring

@[simp, grind =]
theorem paramCount_mkScenarioAEncoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer N 243) (L₂ : NeuralNetwork.AffineLayer 243 81)
    (L₃ : NeuralNetwork.AffineLayer 81 27) (L₄ : NeuralNetwork.AffineLayer 27 9)
    (L₅ : NeuralNetwork.AffineLayer 9 3) (L₆ : NeuralNetwork.AffineLayer 3 1) :
    (mkScenarioAEncoder L₁ L₂ L₃ L₄ L₅ L₆).paramCount = 243 * N + 22507 := by
  simp only [mkScenarioAEncoder, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]
  ring

@[simp, grind =]
theorem paramCount_mkScenarioBEncoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer N 256) (L₂ : NeuralNetwork.AffineLayer 256 64)
    (L₃ : NeuralNetwork.AffineLayer 64 16) (L₄ : NeuralNetwork.AffineLayer 16 4)
    (L₅ : NeuralNetwork.AffineLayer 4 1) :
    (mkScenarioBEncoder L₁ L₂ L₃ L₄ L₅).paramCount = 256 * N + 17817 := by
  simp only [mkScenarioBEncoder, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]
  ring

@[simp, grind =]
theorem paramCount_mkScenarioCEncoder {N : ℕ}
    (L₁ : NeuralNetwork.AffineLayer N 125) (L₂ : NeuralNetwork.AffineLayer 125 25)
    (L₃ : NeuralNetwork.AffineLayer 25 5) (L₄ : NeuralNetwork.AffineLayer 5 1) :
    (mkScenarioCEncoder L₁ L₂ L₃ L₄).paramCount = 125 * N + 3411 := by
  simp only [mkScenarioCEncoder, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]
  ring

/-- Fixed linear encoder layer `ℝ^{513} → ℝ^1` extracting the `0`-th (time) coordinate,
corresponding to the transpose of `extCanonicalMatrix 512 0`. -/
def extFixedTimeEncoder : NeuralNetwork.AffineLayer benchmarkExtStateDim 1 where
  weight := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0
  bias := 0

/-- The weight matrix of `extFixedTimeEncoder` equals `(extCanonicalMatrix 512 0)ᵀ`. -/
theorem extFixedTimeEncoder_weight_eq :
    extFixedTimeEncoder.weight = (extCanonicalMatrix benchmarkStateDim 0)ᵀ := by
  ext i j
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  change (if j.1 = 0 then (1 : ℝ) else 0) =
    extCanonicalMatrix benchmarkStateDim 0 (Fin.cast benchmarkExtStateDim_eq j) 0
  rw [extCanonicalMatrix_def]
  have hj : Fin.cast benchmarkExtStateDim_eq j = 0 ↔ j.1 = 0 := by
    simp [Fin.ext_iff]
  by_cases h0 : j.1 = 0
  · simp [h0, hj.mpr h0]
  · simp [h0, hj.not.mpr h0]

/-- Evaluation of `extFixedTimeEncoder` on any extended vector `z : Fin 513 → ℝ` extracts
coordinate `0`. -/
@[grind =]
theorem extFixedTimeEncoder_eval (z : Fin benchmarkExtStateDim → ℝ) (i : Fin 1) :
    extFixedTimeEncoder.eval z i = z ⟨0, by decide⟩ := by
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  let zeroIdx : Fin benchmarkExtStateDim := ⟨0, by decide⟩
  rw [NeuralNetwork.AffineLayer.eval_apply]
  dsimp [extFixedTimeEncoder]
  rw [add_zero, Matrix.mulVec, dotProduct, Finset.sum_eq_single zeroIdx]
  · simp [zeroIdx]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- On a packed extended state `packExt t x 0`, `extFixedTimeEncoder` recovers `t` exactly. -/
theorem extFixedTimeEncoder_eval_packExt (t : ℝ) (x : Fin benchmarkStateDim → ℝ) :
    extFixedTimeEncoder.eval (packExt t x (0 : Fin 0 → ℝ)) = fun _ ↦ t := by
  ext i
  let z : Fin benchmarkExtStateDim → ℝ := packExt t x (0 : Fin 0 → ℝ)
  change extFixedTimeEncoder.eval z i = t
  rw [extFixedTimeEncoder_eval]
  dsimp only [z]
  rw [packExt_def]
  simp

/-- Concrete autoencoder configuration bundling its architecture kind, layer scenario, Leaky ReLU
negative slope, encoder `ANN`, decoder `ANN`, and structural dimension guarantees. -/
@[ext]
structure AutoencoderConfig where
  /-- Autoencoder architecture variant (`NNA`, `LNAext`, `LNA`, `LNAextTime`, or `NLA`). -/
  kind : AutoencoderKind
  /-- Decoder width scenario (`A`, `B`, or `C`). -/
  scenario : LayerScenario
  /-- Leaky ReLU negative-slope parameter `α`. -/
  leakySlope : ℝ
  /-- Encoder feedforward neural network. -/
  encoder : NeuralNetwork.ANN
  /-- Decoder feedforward neural network. -/
  decoder : NeuralNetwork.ANN
  /-- Exact encoder layer dimension tuple determined by `kind` and `scenario`. -/
  encoder_dims : encoder.dims =
    if kind.hasNonlinearEncoder then scenario.encoderDims kind.stateDim
    else [kind.stateDim, 1]
  /-- Exact decoder layer dimension tuple determined by `kind` and `scenario`. -/
  decoder_dims : decoder.dims =
    if kind.hasNonlinearDecoder then scenario.decoderDims kind.stateDim
    else [1, kind.stateDim]
  /-- Fixed time-extraction encoder constraint for `LNAextTime`. -/
  fixed_encoder_eq : kind = .LNAextTime →
    encoder = NeuralNetwork.ANN.single extFixedTimeEncoder

namespace AutoencoderConfig

private theorem chain_getLast?_dims {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    c.dims.getLast? = some n := by
  induction c with
  | single _ => rfl
  | cons _ tail ih =>
    rw [NeuralNetwork.ANNChain.dims_cons]
    cases hd : tail.dims with
    | nil => exact absurd hd tail.dims_ne_nil
    | cons d ds => rw [hd] at ih; exact ih

/-- Input dimension of the encoder matches `cfg.kind.stateDim`. -/
theorem encoder_inDim (cfg : AutoencoderConfig) : cfg.encoder.inDim = cfg.kind.stateDim := by
  rw [← cfg.encoder.dimAt_zero, NeuralNetwork.ANN.dimAt_def, cfg.encoder_dims]
  cases cfg.kind <;> cases cfg.scenario <;> rfl

/-- Output dimension of the encoder matches `1`. -/
theorem encoder_outDim (cfg : AutoencoderConfig) : cfg.encoder.outDim = 1 := by
  have h := chain_getLast?_dims cfg.encoder.chain
  change cfg.encoder.dims.getLast? = some cfg.encoder.outDim at h
  rw [cfg.encoder_dims] at h
  have h1 : (if cfg.kind.hasNonlinearEncoder then cfg.scenario.encoderDims cfg.kind.stateDim
      else [cfg.kind.stateDim, 1]).getLast? = some 1 := by
    cases cfg.kind <;> cases cfg.scenario <;> rfl
  rw [h1] at h
  exact Option.some.inj h.symm

/-- Input dimension of the decoder matches `1`. -/
theorem decoder_inDim (cfg : AutoencoderConfig) : cfg.decoder.inDim = 1 := by
  rw [← cfg.decoder.dimAt_zero, NeuralNetwork.ANN.dimAt_def, cfg.decoder_dims]
  cases cfg.kind <;> cases cfg.scenario <;> rfl

/-- Output dimension of the decoder matches `cfg.kind.stateDim`. -/
theorem decoder_outDim (cfg : AutoencoderConfig) : cfg.decoder.outDim = cfg.kind.stateDim := by
  have h := chain_getLast?_dims cfg.decoder.chain
  change cfg.decoder.dims.getLast? = some cfg.decoder.outDim at h
  rw [cfg.decoder_dims] at h
  have h1 : (if cfg.kind.hasNonlinearDecoder then cfg.scenario.decoderDims cfg.kind.stateDim
      else [1, cfg.kind.stateDim]).getLast? = some cfg.kind.stateDim := by
    cases cfg.kind <;> cases cfg.scenario <;> rfl
  rw [h1] at h
  exact Option.some.inj h.symm

/-- Both encoder and decoder of `cfg` have strictly positive layer dimensions. -/
theorem hasPosDims (cfg : AutoencoderConfig) :
    cfg.encoder.HasPosDims ∧ cfg.decoder.HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, NeuralNetwork.ANN.hasPosDims_def,
    cfg.encoder_dims, cfg.decoder_dims]
  cases cfg.kind <;> cases cfg.scenario <;> decide

/-- Realization of the encoder `(Fin cfg.kind.stateDim → ℝ) → (Fin 1 → ℝ)` under `leakyReLU`. -/
noncomputable def encode (cfg : AutoencoderConfig) : (Fin cfg.kind.stateDim → ℝ) → (Fin 1 → ℝ) :=
  cfg.encoder.realizeAt (leakyReLU cfg.leakySlope) cfg.encoder_inDim cfg.encoder_outDim

/-- Realization of the decoder `(Fin 1 → ℝ) → (Fin cfg.kind.stateDim → ℝ)` under `leakyReLU`. -/
noncomputable def decode (cfg : AutoencoderConfig) : (Fin 1 → ℝ) → (Fin cfg.kind.stateDim → ℝ) :=
  cfg.decoder.realizeAt (leakyReLU cfg.leakySlope) cfg.decoder_inDim cfg.decoder_outDim

/-- Full autoencoder reconstruction map `decode ∘ encode`. -/
noncomputable def reconstruct (cfg : AutoencoderConfig) (x : Fin cfg.kind.stateDim → ℝ) :
    Fin cfg.kind.stateDim → ℝ :=
  cfg.decode (cfg.encode x)

/-- Continuity of the encoder realization under `leakyReLU`. -/
theorem continuous_encode (cfg : AutoencoderConfig) : Continuous cfg.encode :=
  cfg.encoder.continuous_realizeAt (continuous_leakyReLU cfg.leakySlope)
    cfg.encoder_inDim cfg.encoder_outDim

/-- Continuity of the decoder realization under `leakyReLU`. -/
theorem continuous_decode (cfg : AutoencoderConfig) : Continuous cfg.decode :=
  cfg.decoder.continuous_realizeAt (continuous_leakyReLU cfg.leakySlope)
    cfg.decoder_inDim cfg.decoder_outDim

/-- Continuity of the full autoencoder reconstruction map under `leakyReLU`. -/
theorem continuous_reconstruct (cfg : AutoencoderConfig) : Continuous cfg.reconstruct :=
  cfg.continuous_decode.comp cfg.continuous_encode

/-- Number of trainable scalar parameters (counting `0` encoder parameters when the encoder is
fixed as in `LNAextTime`). -/
def trainableParamCount (cfg : AutoencoderConfig) : ℕ :=
  (if cfg.kind.hasFixedEncoder then 0 else cfg.encoder.paramCount) + cfg.decoder.paramCount

private def listParamCount : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | m :: n :: rest => n * (m + 1) + listParamCount (n :: rest)

private theorem paramCount_eq_listParamCount (Φ : NeuralNetwork.ANN) :
    Φ.paramCount = listParamCount Φ.dims := by
  rcases Φ with ⟨m, n, c⟩
  rw [NeuralNetwork.ANN.paramCount_mk, NeuralNetwork.ANN.dims_mk]
  induction c with
  | single L =>
    simp [listParamCount]
  | cons head tail ih =>
    cases tail with
    | single L' =>
      simp only [NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single,
        NeuralNetwork.ANNChain.dims_cons, NeuralNetwork.ANNChain.dims_single]
      simp [listParamCount]
    | cons head' tail' =>
      simp only [NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.dims_cons] at ih ⊢
      rw [ih]
      rfl

private theorem trainableParamCount_formula (cfg : AutoencoderConfig) :
    cfg.trainableParamCount =
      (if cfg.kind.hasFixedEncoder then 0
       else listParamCount
         (if cfg.kind.hasNonlinearEncoder then cfg.scenario.encoderDims cfg.kind.stateDim
          else [cfg.kind.stateDim, 1])) +
      listParamCount
        (if cfg.kind.hasNonlinearDecoder then cfg.scenario.decoderDims cfg.kind.stateDim
         else [1, cfg.kind.stateDim]) := by
  rw [trainableParamCount, paramCount_eq_listParamCount cfg.encoder,
    paramCount_eq_listParamCount cfg.decoder, cfg.encoder_dims, cfg.decoder_dims]

/-- Exact trainable parameter counts in scenario `(A)`. -/
theorem trainableParamCount_A (cfg : AutoencoderConfig) (hs : cfg.scenario = .A) :
    (cfg.kind = .NNA → cfg.trainableParamCount = 294357) ∧
    (cfg.kind = .LNAext → cfg.trainableParamCount = 148192) ∧
    (cfg.kind = .LNA → cfg.trainableParamCount = 147947) ∧
    (cfg.kind = .LNAextTime → cfg.trainableParamCount = 147678) ∧
    (cfg.kind = .NLA → cfg.trainableParamCount = 147947) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hk <;>
    (rw [cfg.trainableParamCount_formula, hs, hk]; rfl)

/-- Exact trainable parameter counts in scenario `(B)`. -/
theorem trainableParamCount_B (cfg : AutoencoderConfig) (hs : cfg.scenario = .B) :
    (cfg.kind = .NNA → cfg.trainableParamCount = 298289) ∧
    (cfg.kind = .LNAext → cfg.trainableParamCount = 150171) ∧
    (cfg.kind = .LNA → cfg.trainableParamCount = 149913) ∧
    (cfg.kind = .LNAextTime → cfg.trainableParamCount = 149657) ∧
    (cfg.kind = .NLA → cfg.trainableParamCount = 149913) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hk <;>
    (rw [cfg.trainableParamCount_formula, hs, hk]; rfl)

/-- Exact trainable parameter counts in scenario `(C)`. -/
theorem trainableParamCount_C (cfg : AutoencoderConfig) (hs : cfg.scenario = .C) :
    (cfg.kind = .NNA → cfg.trainableParamCount = 135333) ∧
    (cfg.kind = .LNAext → cfg.trainableParamCount = 68562) ∧
    (cfg.kind = .LNA → cfg.trainableParamCount = 68435) ∧
    (cfg.kind = .LNAextTime → cfg.trainableParamCount = 68048) ∧
    (cfg.kind = .NLA → cfg.trainableParamCount = 68435) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hk <;>
    (rw [cfg.trainableParamCount_formula, hs, hk]; rfl)

/-- Every linear-encoder / nonlinear-decoder configuration (`LNA`, `LNAext`, `LNAextTime`) roughly
halves the trainable parameter count compared to `NNA` in the same scenario `(A)`, `(B)`, or
`(C)`: `nna.trainableParamCount ≤ 2 * lna.trainableParamCount` and
`2 * lna.trainableParamCount ≤ nna.trainableParamCount + 2100`. -/
theorem linearEncoder_roughly_halves_params (nna lna : AutoencoderConfig)
    (hs : nna.scenario = lna.scenario) (hnna : nna.kind = .NNA)
    (hlna : lna.kind = .LNA ∨ lna.kind = .LNAext ∨ lna.kind = .LNAextTime) :
    nna.trainableParamCount ≤ 2 * lna.trainableParamCount ∧
      2 * lna.trainableParamCount ≤ nna.trainableParamCount + 2100 := by
  cases hsc : lna.scenario with
  | A =>
    have hnna_c := (nna.trainableParamCount_A (hs.trans hsc)).1 hnna
    rcases hlna with h | h | h
    · have hlna_c := (lna.trainableParamCount_A hsc).2.2.1 h; omega
    · have hlna_c := (lna.trainableParamCount_A hsc).2.1 h; omega
    · have hlna_c := (lna.trainableParamCount_A hsc).2.2.2.1 h; omega
  | B =>
    have hnna_c := (nna.trainableParamCount_B (hs.trans hsc)).1 hnna
    rcases hlna with h | h | h
    · have hlna_c := (lna.trainableParamCount_B hsc).2.2.1 h; omega
    · have hlna_c := (lna.trainableParamCount_B hsc).2.1 h; omega
    · have hlna_c := (lna.trainableParamCount_B hsc).2.2.2.1 h; omega
  | C =>
    have hnna_c := (nna.trainableParamCount_C (hs.trans hsc)).1 hnna
    rcases hlna with h | h | h
    · have hlna_c := (lna.trainableParamCount_C hsc).2.2.1 h; omega
    · have hlna_c := (lna.trainableParamCount_C hsc).2.1 h; omega
    · have hlna_c := (lna.trainableParamCount_C hsc).2.2.2.1 h; omega

private def projLayer (m n : ℕ) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  bias := 0

private def mkCanonicalDecoder (s : LayerScenario) (N : ℕ) : NeuralNetwork.ANN :=
  match s with
  | .A => mkScenarioADecoder (projLayer 1 3) (projLayer 3 9) (projLayer 9 27)
      (projLayer 27 81) (projLayer 81 243) (projLayer 243 N)
  | .B => mkScenarioBDecoder (projLayer 1 4) (projLayer 4 16) (projLayer 16 64)
      (projLayer 64 256) (projLayer 256 N)
  | .C => mkScenarioCDecoder (projLayer 1 5) (projLayer 5 25) (projLayer 25 125)
      (projLayer 125 N)

private def mkCanonicalEncoder (s : LayerScenario) (N : ℕ) : NeuralNetwork.ANN :=
  match s with
  | .A => mkScenarioAEncoder (projLayer N 243) (projLayer 243 81) (projLayer 81 27)
      (projLayer 27 9) (projLayer 9 3) (projLayer 3 1)
  | .B => mkScenarioBEncoder (projLayer N 256) (projLayer 256 64) (projLayer 64 16)
      (projLayer 16 4) (projLayer 4 1)
  | .C => mkScenarioCEncoder (projLayer N 125) (projLayer 125 25) (projLayer 25 5)
      (projLayer 5 1)

/-- Non-vacuity witness: every pair `(k, s)` of `AutoencoderKind` and `LayerScenario` admits a
concrete `AutoencoderConfig` realization with Leaky ReLU slope `1 / 100`. -/
theorem exists_autoencoderConfig (k : AutoencoderKind) (s : LayerScenario) :
    ∃ cfg : AutoencoderConfig, cfg.kind = k ∧ cfg.scenario = s ∧ cfg.leakySlope = 1 / 100 := by
  let enc : NeuralNetwork.ANN :=
    if k = .LNAextTime then NeuralNetwork.ANN.single extFixedTimeEncoder
    else if k.hasNonlinearEncoder then mkCanonicalEncoder s k.stateDim
    else mkLinearEncoder (projLayer k.stateDim 1)
  let dec : NeuralNetwork.ANN :=
    if k.hasNonlinearDecoder then mkCanonicalDecoder s k.stateDim
    else mkLinearDecoder (projLayer 1 k.stateDim)
  refine ⟨⟨k, s, 1 / 100, enc, dec, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · cases k <;> cases s <;> rfl
  · cases k <;> cases s <;> rfl
  · intro hk; subst hk; rfl

end AutoencoderConfig

/-- Time-averaged relative $\ell^2$ error over `M` snapshots:
`(∑ i : Fin M, NumericalAnalysis.relativeL2Error (x i) (xApprox i)) / M`. -/
noncomputable def avgRelativeL2Error {M n : ℕ} (x xApprox : Fin M → (Fin n → ℝ)) : ℝ :=
  (∑ i : Fin M, NumericalAnalysis.relativeL2Error (x i) (xApprox i)) / M

/-- Definitional expansion of `avgRelativeL2Error`. -/
theorem avgRelativeL2Error_def {M n : ℕ} (x xApprox : Fin M → (Fin n → ℝ)) :
    avgRelativeL2Error x xApprox =
      (∑ i : Fin M, NumericalAnalysis.relativeL2Error (x i) (xApprox i)) / M := by rfl

/-- The time-averaged relative $\ell^2$ error is always nonnegative. -/
theorem avgRelativeL2Error_nonneg {M n : ℕ} (x xApprox : Fin M → (Fin n → ℝ)) :
    0 ≤ avgRelativeL2Error x xApprox := by
  rw [avgRelativeL2Error_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ NumericalAnalysis.relativeL2Error_nonneg _ _)
    (Nat.cast_nonneg M)

/-- Exact-match vanishing: `avgRelativeL2Error x x = 0`. -/
@[simp, grind =]
theorem avgRelativeL2Error_self {M n : ℕ} (x : Fin M → (Fin n → ℝ)) :
    avgRelativeL2Error x x = 0 := by
  simp [avgRelativeL2Error_def]

/-- If `xApprox = x`, then `avgRelativeL2Error x xApprox = 0`. -/
theorem avgRelativeL2Error_eq_zero_of_eq {M n : ℕ} {x xApprox : Fin M → (Fin n → ℝ)}
    (h : xApprox = x) : avgRelativeL2Error x xApprox = 0 := by
  rw [h, avgRelativeL2Error_self]

/-- On a nonempty snapshot set (`0 < M`) with nonzero reference profiles (`∀ i, x i ≠ 0`),
`avgRelativeL2Error x xApprox = 0` if and only if `xApprox = x`. -/
theorem avgRelativeL2Error_eq_zero_iff {M n : ℕ} (hM : 0 < M)
    {x xApprox : Fin M → (Fin n → ℝ)} (hx : ∀ i : Fin M, x i ≠ 0) :
    avgRelativeL2Error x xApprox = 0 ↔ xApprox = x := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [avgRelativeL2Error_def, div_eq_zero_iff, or_iff_left hM_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ NumericalAnalysis.relativeL2Error_nonneg _ _]
  constructor
  · intro h
    ext i j
    have hi := (NumericalAnalysis.relativeL2Error_eq_zero_iff (hx i)).mp (h i (Finset.mem_univ i))
    exact congrFun hi j
  · intro h i _
    rw [h, NumericalAnalysis.relativeL2Error_self]

end AutoencoderTraining

/-! ### Viscous Burgers' Equation Benchmark -/

section BurgersBenchmark

/-- Benchmark Reynolds number `Re = 1000`. -/
def benchmarkReynolds : ℝ := 1000

/-- Spatial domain `Ω = [0, 1]` for the Burgers benchmark. -/
def benchmarkBurgersOmega : Set ℝ := Set.Icc 0 1

/-- Time interval `[0, 4]` for the Burgers benchmark. -/
def benchmarkBurgersTimeInt : Set ℝ := Set.Icc 0 4

/-- Exact analytical solution to the 1D viscous Burgers equation with viscosity `1 / Re`:
`x(t, ξ) = (ξ / (t + 1)) * (1 + √((t + 1) / exp (Re / 8)) * exp (Re * ξ^2 / (4 * t + 4)))⁻¹`. -/
noncomputable def burgersSol (Re t ξ : ℝ) : ℝ :=
  (ξ / (t + 1)) *
    (1 + Real.sqrt ((t + 1) / Real.exp (Re / 8)) * Real.exp (Re * ξ ^ 2 / (4 * t + 4)))⁻¹

/-- Cole–Hopf heat-equation potential associated with `burgersSol`:
`φ(ξ, t) = 1 + √(exp (Re / 8) / (t + 1)) * exp (-Re * ξ^2 / (4 * (t + 1)))`. -/
noncomputable def burgersHeatPotential (Re ξ t : ℝ) : ℝ :=
  1 + Real.sqrt (Real.exp (Re / 8) / (t + 1)) * Real.exp (-Re * ξ ^ 2 / (4 * (t + 1)))

theorem burgersSol_def (Re t ξ : ℝ) :
    burgersSol Re t ξ = (ξ / (t + 1)) *
      (1 + Real.sqrt ((t + 1) / Real.exp (Re / 8)) * Real.exp (Re * ξ ^ 2 / (4 * t + 4)))⁻¹ := by
  rfl

theorem burgersHeatPotential_def (Re ξ t : ℝ) :
    burgersHeatPotential Re ξ t =
      1 + Real.sqrt (Real.exp (Re / 8) / (t + 1)) * Real.exp (-Re * ξ ^ 2 / (4 * (t + 1))) := by rfl

/-- Strict positivity of `burgersHeatPotential` for `t > -1`. -/
theorem burgersHeatPotential_pos {Re ξ t : ℝ} (ht : -1 < t) :
    0 < burgersHeatPotential Re ξ t := by
  have htau : 0 < t + 1 := by linarith
  have hsqrt : 0 ≤ Real.sqrt (Real.exp (Re / 8) / (t + 1)) := Real.sqrt_nonneg _
  have hexp : 0 ≤ Real.exp (-Re * ξ ^ 2 / (4 * (t + 1))) := (Real.exp_pos _).le
  rw [burgersHeatPotential_def]
  linarith [mul_nonneg hsqrt hexp]

/-- Nonvanishing of `burgersHeatPotential` for `t > -1`. -/
theorem burgersHeatPotential_ne_zero {Re ξ t : ℝ} (ht : -1 < t) :
    burgersHeatPotential Re ξ t ≠ 0 :=
  (burgersHeatPotential_pos ht).ne'

private noncomputable def burgersSpatialArg (Re t y : ℝ) : ℝ :=
  -Re * y ^ 2 / (4 * (t + 1))

private lemma hasDerivAt_burgersSpatialArg (Re t ξ : ℝ) :
    HasDerivAt (burgersSpatialArg Re t) (-Re * ξ / (2 * (t + 1))) ξ := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * ξ) ξ := by
    simpa using (hasDerivAt_pow 2 ξ)
  have hnum : HasDerivAt (fun y : ℝ ↦ -Re * y ^ 2) (-Re * (2 * ξ)) ξ :=
    hsq.const_mul (-Re)
  have hdiv : HasDerivAt (burgersSpatialArg Re t) (-Re * (2 * ξ) / (4 * (t + 1))) ξ :=
    hnum.div_const (4 * (t + 1))
  refine hdiv.congr_deriv ?_
  by_cases ht : t + 1 = 0
  · simp [ht]
  · field_simp [ht]
    ring

private lemma hasDerivAt_burgersExp_space (Re t ξ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-Re * y ^ 2 / (4 * (t + 1))))
      ((-Re * ξ / (2 * (t + 1))) * Real.exp (-Re * ξ ^ 2 / (4 * (t + 1)))) ξ := by
  have h := (Real.hasDerivAt_exp (burgersSpatialArg Re t ξ)).comp ξ
    (hasDerivAt_burgersSpatialArg Re t ξ)
  exact h.congr_deriv (by dsimp [burgersSpatialArg]; ring)

/-- First spatial derivative of `burgersHeatPotential`. -/
theorem hasDerivAt_burgersHeatPotential_space (Re ξ t : ℝ) :
    HasDerivAt (fun y ↦ burgersHeatPotential Re y t)
      (Real.sqrt (Real.exp (Re / 8) / (t + 1)) * (-Re * ξ / (2 * (t + 1))) *
        Real.exp (-Re * ξ ^ 2 / (4 * (t + 1)))) ξ := by
  unfold burgersHeatPotential
  exact ((hasDerivAt_burgersExp_space Re t ξ).const_mul _).const_add 1 |>.congr_deriv (by ring)

private lemma hasDerivAt_deriv_burgersHeatPotential_space (Re ξ t : ℝ) :
    HasDerivAt (deriv (fun y ↦ burgersHeatPotential Re y t))
      (Real.sqrt (Real.exp (Re / 8) / (t + 1)) *
        (-Re / (2 * (t + 1)) + (-Re * ξ / (2 * (t + 1))) ^ 2) *
        Real.exp (-Re * ξ ^ 2 / (4 * (t + 1)))) ξ := by
  have heq : deriv (fun y ↦ burgersHeatPotential Re y t) =
      fun y ↦ Real.sqrt (Real.exp (Re / 8) / (t + 1)) * (-Re * y / (2 * (t + 1))) *
        Real.exp (-Re * y ^ 2 / (4 * (t + 1))) :=
    funext fun y ↦ (hasDerivAt_burgersHeatPotential_space Re y t).deriv
  rw [heq]
  have hlin : HasDerivAt (fun y : ℝ ↦ -Re * y / (2 * (t + 1))) (-Re / (2 * (t + 1))) ξ := by
    have h1 := ((hasDerivAt_id ξ).const_mul (-Re)).div_const (2 * (t + 1))
    exact h1.congr_deriv (by ring)
  have hmul := (hlin.const_mul (Real.sqrt (Real.exp (Re / 8) / (t + 1)))).mul
    (hasDerivAt_burgersExp_space Re t ξ)
  refine hmul.congr_deriv ?_
  ring

private lemma hasDerivAt_deriv_deriv_burgersHeatPotential_space (Re ξ t : ℝ) :
    HasDerivAt (deriv (deriv (fun y ↦ burgersHeatPotential Re y t)))
      (Real.sqrt (Real.exp (Re / 8) / (t + 1)) *
        (3 * (-Re / (2 * (t + 1))) * (-Re * ξ / (2 * (t + 1))) +
          (-Re * ξ / (2 * (t + 1))) ^ 3) *
        Real.exp (-Re * ξ ^ 2 / (4 * (t + 1)))) ξ := by
  have heq : deriv (deriv (fun y ↦ burgersHeatPotential Re y t)) =
      fun y ↦ Real.sqrt (Real.exp (Re / 8) / (t + 1)) *
        (-Re / (2 * (t + 1)) + (-Re * y / (2 * (t + 1))) ^ 2) *
        Real.exp (-Re * y ^ 2 / (4 * (t + 1))) :=
    funext fun y ↦ (hasDerivAt_deriv_burgersHeatPotential_space Re y t).deriv
  rw [heq]
  have hlin : HasDerivAt (fun y : ℝ ↦ -Re * y / (2 * (t + 1))) (-Re / (2 * (t + 1))) ξ := by
    have h1 := ((hasDerivAt_id ξ).const_mul (-Re)).div_const (2 * (t + 1))
    exact h1.congr_deriv (by ring)
  have hsq : HasDerivAt (fun y : ℝ ↦ -Re / (2 * (t + 1)) + (-Re * y / (2 * (t + 1))) ^ 2)
      (2 * (-Re * ξ / (2 * (t + 1))) * (-Re / (2 * (t + 1)))) ξ := by
    have hp := (hlin.pow 2).const_add (-Re / (2 * (t + 1)))
    exact hp.congr_deriv (by ring)
  have hmul := (hsq.const_mul (Real.sqrt (Real.exp (Re / 8) / (t + 1)))).mul
    (hasDerivAt_burgersExp_space Re t ξ)
  refine hmul.congr_deriv ?_
  ring

private lemma hasDerivAt_burgersSqrt_time {Re t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (Real.exp (Re / 8) / (s + 1)))
      (-(1 / (2 * (t + 1))) * Real.sqrt (Real.exp (Re / 8) / (t + 1))) t := by
  have htau : t + 1 ≠ 0 := by linarith
  have htau_pos : 0 < t + 1 := by linarith
  have harg_pos : 0 < Real.exp (Re / 8) / (t + 1) := div_pos (Real.exp_pos _) htau_pos
  have hadd : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
  have hdiv : HasDerivAt (fun s : ℝ ↦ Real.exp (Re / 8) / (s + 1))
      (-Real.exp (Re / 8) / (t + 1) ^ 2) t :=
    ((hasDerivAt_const t (Real.exp (Re / 8))).div hadd htau).congr_deriv (by ring)
  have hsq := hdiv.sqrt harg_pos.ne'
  refine hsq.congr_deriv ?_
  set s := Real.sqrt (Real.exp (Re / 8) / (t + 1))
  have hsne : s ≠ 0 := (Real.sqrt_pos.mpr harg_pos).ne'
  have hs_sq : s * s = Real.exp (Re / 8) / (t + 1) := Real.mul_self_sqrt harg_pos.le
  have hexp_eq : Real.exp (Re / 8) = (t + 1) * (s * s) := by
    rw [hs_sq]
    field_simp [htau]
  rw [hexp_eq]
  field_simp [hsne, htau]

private lemma hasDerivAt_burgersExp_time {Re ξ t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-Re * ξ ^ 2 / (4 * (s + 1))))
      ((Re * ξ ^ 2 / (4 * (t + 1) ^ 2)) * Real.exp (-Re * ξ ^ 2 / (4 * (t + 1)))) t := by
  have htau : t + 1 ≠ 0 := by linarith
  have h4tau : 4 * (t + 1) ≠ 0 := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 4 * (s + 1)) 4 t :=
    ((hasDerivAt_id t).add_const 1).const_mul 4 |>.congr_deriv (by ring)
  have harg : HasDerivAt (fun s : ℝ ↦ -Re * ξ ^ 2 / (4 * (s + 1)))
      (Re * ξ ^ 2 / (4 * (t + 1) ^ 2)) t :=
    ((hasDerivAt_const t (-Re * ξ ^ 2)).div hlin h4tau).congr_deriv (by field_simp [htau]; ring)
  have hexp := (Real.hasDerivAt_exp _).comp t harg
  exact hexp.congr_deriv (by ring)

/-- Temporal derivative of `burgersHeatPotential` for `t > -1`. -/
theorem hasDerivAt_burgersHeatPotential_time {Re ξ t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s ↦ burgersHeatPotential Re ξ s)
      (Real.sqrt (Real.exp (Re / 8) / (t + 1)) *
        (-1 / (2 * (t + 1)) + Re * ξ ^ 2 / (4 * (t + 1) ^ 2)) *
        Real.exp (-Re * ξ ^ 2 / (4 * (t + 1)))) t := by
  unfold burgersHeatPotential
  have hprod := (hasDerivAt_burgersSqrt_time (Re := Re) ht).mul
    (hasDerivAt_burgersExp_time (Re := Re) (ξ := ξ) ht)
  refine (hprod.const_add 1).congr_deriv ?_
  ring

/-- `burgersHeatPotential Re` satisfies the 1D linear heat equation
`∂_t φ = (1 / Re) ∂_{ξξ} φ` whenever `Re ≠ 0` and `t > -1`. -/
theorem burgersHeatPotential_heat_eq {Re ξ t : ℝ} (hRe : Re ≠ 0) (ht : -1 < t) :
    deriv (fun s ↦ burgersHeatPotential Re ξ s) t =
      (1 / Re) * deriv (deriv (fun y ↦ burgersHeatPotential Re y t)) ξ := by
  rw [(hasDerivAt_burgersHeatPotential_time ht).deriv,
    (hasDerivAt_deriv_burgersHeatPotential_space Re ξ t).deriv]
  have htau : t + 1 ≠ 0 := by linarith
  field_simp [hRe, htau]
  ring

private lemma hasDerivAt_deriv_space_burgersHeatPotential_time {Re ξ t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ burgersHeatPotential Re y s) ξ)
      (Real.sqrt (Real.exp (Re / 8) / (t + 1)) *
        ((-Re * ξ / (2 * (t + 1))) * (-3 / (2 * (t + 1)) + Re * ξ ^ 2 / (4 * (t + 1) ^ 2))) *
        Real.exp (-Re * ξ ^ 2 / (4 * (t + 1)))) t := by
  have heq : (fun s ↦ deriv (fun y ↦ burgersHeatPotential Re y s) ξ) =
      fun s ↦ Real.sqrt (Real.exp (Re / 8) / (s + 1)) * (-Re * ξ / (2 * (s + 1))) *
        Real.exp (-Re * ξ ^ 2 / (4 * (s + 1))) :=
    funext fun s ↦ (hasDerivAt_burgersHeatPotential_space Re ξ s).deriv
  rw [heq]
  have htau : t + 1 ≠ 0 := by linarith
  have h2tau : 2 * (t + 1) ≠ 0 := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (s + 1)) 2 t :=
    ((hasDerivAt_id t).add_const 1).const_mul 2 |>.congr_deriv (by ring)
  have hcoeff : HasDerivAt (fun s : ℝ ↦ -Re * ξ / (2 * (s + 1)))
      (Re * ξ / (2 * (t + 1) ^ 2)) t :=
    ((hasDerivAt_const t (-Re * ξ)).div hlin h2tau).congr_deriv (by field_simp [htau]; ring)
  have h12 := (hasDerivAt_burgersSqrt_time (Re := Re) ht).mul hcoeff
  have h123 := h12.mul (hasDerivAt_burgersExp_time (Re := Re) (ξ := ξ) ht)
  refine h123.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp [htau]
  ring

/-- Mixed partial derivative symmetry `∂_t ∂_ξ φ = ∂_ξ ∂_t φ` for `burgersHeatPotential`
when `Re ≠ 0` and `t > -1`. -/
theorem burgersHeatPotential_mixed_deriv_eq {Re ξ t : ℝ} (hRe : Re ≠ 0) (ht : -1 < t) :
    deriv (fun s ↦ deriv (fun y ↦ burgersHeatPotential Re y s) ξ) t =
      deriv (fun y ↦ deriv (fun s ↦ burgersHeatPotential Re y s) t) ξ := by
  rw [(hasDerivAt_deriv_space_burgersHeatPotential_time ht).deriv]
  have heq : (fun y ↦ deriv (fun s ↦ burgersHeatPotential Re y s) t) =
      fun y ↦ (1 / Re) * deriv (deriv (fun z ↦ burgersHeatPotential Re z t)) y :=
    funext fun y ↦ burgersHeatPotential_heat_eq hRe ht
  rw [heq,
    deriv_const_mul (1 / Re)
      (hasDerivAt_deriv_deriv_burgersHeatPotential_space Re ξ t).differentiableAt,
    (hasDerivAt_deriv_deriv_burgersHeatPotential_space Re ξ t).deriv]
  have htau : t + 1 ≠ 0 := by linarith
  field_simp [hRe, htau]
  ring

/-- Cole–Hopf identity: for `Re > 0` and `t > -1`, `burgersSol Re t ξ` equals the Cole–Hopf
transform of `burgersHeatPotential Re` at viscosity `1 / Re`. -/
theorem burgersSol_eq_coleHopfTransform {Re t ξ : ℝ} (hRe : 0 < Re) (ht : -1 < t) :
    burgersSol Re t ξ =
      TauCeti.PDE.coleHopfTransform (1 / Re) (burgersHeatPotential Re) ξ t := by
  rw [TauCeti.PDE.coleHopfTransform_apply, (hasDerivAt_burgersHeatPotential_space Re ξ t).deriv,
    burgersSol_def, burgersHeatPotential_def]
  have htau : 0 < t + 1 := by linarith
  have hexp_c : 0 < Real.exp (Re / 8) := Real.exp_pos _
  have hAB : Real.sqrt (Real.exp (Re / 8) / (t + 1)) *
      Real.sqrt ((t + 1) / Real.exp (Re / 8)) = 1 := by
    rw [← Real.sqrt_mul (div_pos hexp_c htau).le,
      div_mul_div_cancel₀ htau.ne', div_self hexp_c.ne', Real.sqrt_one]
  have hE : Real.exp (-Re * ξ ^ 2 / (4 * (t + 1))) * Real.exp (Re * ξ ^ 2 / (4 * t + 4)) = 1 := by
    rw [← Real.exp_add]
    have hzero : -Re * ξ ^ 2 / (4 * (t + 1)) + Re * ξ ^ 2 / (4 * t + 4) = 0 := by
      field_simp [htau.ne']
      ring
    rw [hzero, Real.exp_zero]
  have hden1 : 1 + Real.sqrt (Real.exp (Re / 8) / (t + 1)) *
      Real.exp (-Re * ξ ^ 2 / (4 * (t + 1))) ≠ 0 :=
    (burgersHeatPotential_pos ht).ne'
  have hden2 : 1 + Real.sqrt ((t + 1) / Real.exp (Re / 8)) *
      Real.exp (Re * ξ ^ 2 / (4 * t + 4)) ≠ 0 := by positivity
  have hnum : -2 * (1 / Re) * (Real.sqrt (Real.exp (Re / 8) / (t + 1)) *
      (-Re * ξ / (2 * (t + 1))) * Real.exp (-Re * ξ ^ 2 / (4 * (t + 1)))) =
      (ξ / (t + 1)) * (Real.sqrt (Real.exp (Re / 8) / (t + 1)) *
        Real.exp (-Re * ξ ^ 2 / (4 * (t + 1)))) := by
    field_simp [hRe.ne', htau.ne']
  rw [hnum]
  set A := Real.sqrt (Real.exp (Re / 8) / (t + 1))
  set B := Real.sqrt ((t + 1) / Real.exp (Re / 8))
  set E₁ := Real.exp (-Re * ξ ^ 2 / (4 * (t + 1)))
  set E₂ := Real.exp (Re * ξ ^ 2 / (4 * t + 4))
  have hAE : A * E₁ * (1 + B * E₂) = 1 + A * E₁ := by
    calc
      A * E₁ * (1 + B * E₂) = A * E₁ + (A * B) * (E₁ * E₂) := by ring
      _ = A * E₁ + 1 * 1 := by rw [hAB, hE]
      _ = 1 + A * E₁ := by ring
  have hinv_eq : (1 + B * E₂)⁻¹ = (A * E₁) / (1 + A * E₁) := by
    rw [eq_div_iff hden1, inv_mul_eq_iff_eq_mul₀ hden2]
    linear_combination -hAE
  rw [hinv_eq]
  ring

/-- For every `Re > 0`, `fun ξ t ↦ burgersSol Re t ξ` is a classical solution of the 1D viscous
Burgers equation with viscosity `ν = 1 / Re` on `ℝ × (-1, ∞)`. -/
theorem isClassicalViscousBurgersOn_burgersSol_Ioi {Re : ℝ} (hRe : 0 < Re) :
    TauCeti.PDE.IsClassicalViscousBurgersOn (1 / Re) (fun ξ t ↦ burgersSol Re t ξ)
      Set.univ (Set.Ioi (-1)) := by
  have hch : TauCeti.PDE.IsClassicalViscousBurgersOn (1 / Re)
      (TauCeti.PDE.coleHopfTransform (1 / Re) (burgersHeatPotential Re))
      Set.univ (Set.Ioi (-1)) :=
    TauCeti.PDE.isClassicalViscousBurgersOn_coleHopfTransform
      (one_div_pos.mpr hRe) isOpen_univ
      (fun _ _ _ ht ↦ burgersHeatPotential_ne_zero ht)
      (fun x _ t _ ↦ (hasDerivAt_burgersHeatPotential_space Re x t).differentiableAt)
      (fun x _ t _ ↦ (hasDerivAt_deriv_burgersHeatPotential_space Re x t).differentiableAt)
      (fun x _ t _ ↦ (hasDerivAt_deriv_deriv_burgersHeatPotential_space Re x t).differentiableAt)
      (fun x _ t ht ↦ (hasDerivAt_burgersHeatPotential_time ht).differentiableAt)
      (fun x _ t ht ↦ (hasDerivAt_deriv_space_burgersHeatPotential_time ht).differentiableAt)
      (fun _ _ _ ht ↦ burgersHeatPotential_heat_eq hRe.ne' ht)
      (fun _ _ _ ht ↦ burgersHeatPotential_mixed_deriv_eq hRe.ne' ht)
  refine ⟨hch.1, fun ξ hξ t ht ↦ ?_⟩
  obtain ⟨hx, hxx, hht, hres⟩ := hch.2 ξ hξ t ht
  have hmem : Set.Ioi (-1 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
  have heq_space : (fun y ↦ burgersSol Re t y) =
      fun y ↦ TauCeti.PDE.coleHopfTransform (1 / Re) (burgersHeatPotential Re) y t :=
    funext fun y ↦ burgersSol_eq_coleHopfTransform hRe ht
  have heq_time : (fun s ↦ burgersSol Re s ξ) =ᶠ[𝓝 t]
      fun s ↦ TauCeti.PDE.coleHopfTransform (1 / Re) (burgersHeatPotential Re) ξ s :=
    Filter.mem_of_superset hmem fun s hs ↦ burgersSol_eq_coleHopfTransform hRe hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [heq_space]
  · rwa [heq_space]
  · exact hht.congr_of_eventuallyEq heq_time
  · rw [TauCeti.PDE.viscousBurgersResidual_apply, heq_space, heq_time.deriv_eq,
      burgersSol_eq_coleHopfTransform hRe ht]
    simpa [TauCeti.PDE.viscousBurgersResidual_apply] using hres

/-- For every `Re > 0`, `fun ξ t ↦ burgersSol Re t ξ` is a classical solution of the 1D viscous
Burgers equation with viscosity `ν = 1 / Re` on `ℝ × [0, ∞)`. -/
theorem isClassicalViscousBurgersOn_burgersSol {Re : ℝ} (hRe : 0 < Re) :
    TauCeti.PDE.IsClassicalViscousBurgersOn (1 / Re) (fun ξ t ↦ burgersSol Re t ξ)
      Set.univ (Set.Ici 0) :=
  (isClassicalViscousBurgersOn_burgersSol_Ioi hRe).mono_time
    (fun _ ht ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp ht]))

/-- Benchmark instantiation: at `Re = 1000`, `burgersSol` solves the viscous Burgers equation
classically on `(0, 1) × [0, 4]` and on `[0, 1] × [0, 4]`. -/
theorem isClassicalViscousBurgersOn_burgersSol_benchmark :
    TauCeti.PDE.IsClassicalViscousBurgersOn (1 / benchmarkReynolds)
      (fun ξ t ↦ burgersSol benchmarkReynolds t ξ) (Set.Ioo 0 1) benchmarkBurgersTimeInt ∧
    TauCeti.PDE.IsClassicalViscousBurgersOn (1 / benchmarkReynolds)
      (fun ξ t ↦ burgersSol benchmarkReynolds t ξ)
      benchmarkBurgersOmega benchmarkBurgersTimeInt := by
  have hRe : (0 : ℝ) < benchmarkReynolds := by norm_num [benchmarkReynolds]
  have hmain := isClassicalViscousBurgersOn_burgersSol hRe
  exact ⟨hmain.mono (Set.subset_univ _) (fun _ ht ↦ Set.mem_Ici.mpr ht.1),
    hmain.mono (Set.subset_univ _) (fun _ ht ↦ Set.mem_Ici.mpr ht.1)⟩

/-- Joint `C^∞` smoothness of `(t, ξ) ↦ burgersSol Re t ξ` on `(-1, ∞) × ℝ`. -/
theorem contDiffOn_burgersSol (Re : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ burgersSol Re p.1 p.2)
      (Set.Ioi (-1 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
  intro ⟨t, ξ⟩ ⟨ht, _⟩
  have htau_pos : 0 < t + 1 := by linarith [Set.mem_Ioi.mp ht]
  have hexp_pos : 0 < Real.exp (Re / 8) := Real.exp_pos _
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.2 / (p.1 + 1)) (t, ξ) :=
    contDiffAt_snd.div (contDiffAt_fst.add contDiffAt_const) htau_pos.ne'
  have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ Real.sqrt ((p.1 + 1) / Real.exp (Re / 8))) (t, ξ) :=
    ((contDiffAt_fst.add contDiffAt_const).div contDiffAt_const hexp_pos.ne').sqrt
      (div_pos htau_pos hexp_pos).ne'
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ Real.exp (Re * p.2 ^ 2 / (4 * p.1 + 4))) (t, ξ) :=
    ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).div
      ((contDiffAt_const.mul contDiffAt_fst).add contDiffAt_const)
      (by linarith)).exp
  have hden_pos : 0 < 1 + Real.sqrt ((t + 1) / Real.exp (Re / 8)) *
      Real.exp (Re * ξ ^ 2 / (4 * t + 4)) := by positivity
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦
        (1 + Real.sqrt ((p.1 + 1) / Real.exp (Re / 8)) *
          Real.exp (Re * p.2 ^ 2 / (4 * p.1 + 4)))⁻¹) (t, ξ) :=
    (contDiffAt_const.add (hsqrt.mul hexp)).inv hden_pos.ne'
  exact (h1.mul hinv).contDiffWithinAt

/-- Benchmark instantiation: `(t, ξ) ↦ burgersSol benchmarkReynolds t ξ` is `C^∞` on
`[0, 4] × [0, 1]`. -/
theorem contDiffOn_burgersSol_benchmark :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ burgersSol benchmarkReynolds p.1 p.2)
      (benchmarkBurgersTimeInt ×ˢ benchmarkBurgersOmega) :=
  (contDiffOn_burgersSol benchmarkReynolds).mono fun ⟨t, _⟩ ⟨ht, _⟩ ↦
    ⟨Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp ht).1]), Set.mem_univ _⟩

end BurgersBenchmark

/-! ### Advection Equation with Sawtooth Initial Value -/

section AdvectionBenchmark

/-- Benchmark wave speed `c = 1`. -/
def benchmarkAdvectionSpeed : ℝ := 1

/-- Benchmark sawtooth width `σ = 1 / 10`. -/
noncomputable def benchmarkSawtoothWidth : ℝ := 1 / 10

/-- Benchmark sawtooth shift `β = 0`. -/
def benchmarkSawtoothShift : ℝ := 0

/-- Spatial domain `Ω = [0, 1]` for the advection benchmark. -/
def benchmarkAdvectionOmega : Set ℝ := Set.Icc 0 1

/-- Time interval `[0, 1]` for the advection benchmark. -/
def benchmarkAdvectionTimeInt : Set ℝ := Set.Icc 0 1

/-- Sawtooth initial profile `x₀(ξ) = (ξ - β) / σ` for `β ≤ ξ ≤ β + σ`, and `0` elsewhere. -/
noncomputable def sawtoothInitial (σ β ξ : ℝ) : ℝ :=
  if β ≤ ξ ∧ ξ ≤ β + σ then (ξ - β) / σ else 0

/-- Travelling-wave sawtooth solution `x(t, ξ) = x₀(ξ - c * t)` of the 1D advection equation. -/
noncomputable def sawtoothAdvectionSol (c σ β t ξ : ℝ) : ℝ :=
  sawtoothInitial σ β (ξ - c * t)

theorem sawtoothInitial_def (σ β ξ : ℝ) :
    sawtoothInitial σ β ξ = if β ≤ ξ ∧ ξ ≤ β + σ then (ξ - β) / σ else 0 := by rfl

theorem sawtoothAdvectionSol_def (c σ β t ξ : ℝ) :
    sawtoothAdvectionSol c σ β t ξ = sawtoothInitial σ β (ξ - c * t) := by rfl

theorem sawtoothAdvectionSol_of_lt {c σ β t ξ : ℝ} (h : ξ - c * t < β) :
    sawtoothAdvectionSol c σ β t ξ = 0 := by
  simp [sawtoothAdvectionSol_def, sawtoothInitial_def, not_le.mpr h]

theorem sawtoothAdvectionSol_of_gt {c σ β t ξ : ℝ} (h : β + σ < ξ - c * t) :
    sawtoothAdvectionSol c σ β t ξ = 0 := by
  simp [sawtoothAdvectionSol_def, sawtoothInitial_def, not_le.mpr h]

theorem sawtoothAdvectionSol_of_mem {c σ β t ξ : ℝ}
    (h₁ : β ≤ ξ - c * t) (h₂ : ξ - c * t ≤ β + σ) :
    sawtoothAdvectionSol c σ β t ξ = (ξ - c * t - β) / σ := by
  simp [sawtoothAdvectionSol_def, sawtoothInitial_def, h₁, h₂]

private lemma eventually_lt_time {c β t ξ : ℝ} (h : ξ - c * t < β) :
    ∀ᶠ s in 𝓝 t, ξ - c * s < β :=
  (isOpen_Iio.preimage (by fun_prop : Continuous fun s : ℝ ↦ ξ - c * s)).mem_nhds h

private lemma eventually_lt_space {c β t ξ : ℝ} (h : ξ - c * t < β) :
    ∀ᶠ y in 𝓝 ξ, y - c * t < β :=
  (isOpen_Iio.preimage (by fun_prop : Continuous fun y : ℝ ↦ y - c * t)).mem_nhds h

private lemma eventually_gt_time {c σ β t ξ : ℝ} (h : β + σ < ξ - c * t) :
    ∀ᶠ s in 𝓝 t, β + σ < ξ - c * s :=
  (isOpen_Ioi.preimage (by fun_prop : Continuous fun s : ℝ ↦ ξ - c * s)).mem_nhds h

private lemma eventually_gt_space {c σ β t ξ : ℝ} (h : β + σ < ξ - c * t) :
    ∀ᶠ y in 𝓝 ξ, β + σ < y - c * t :=
  (isOpen_Ioi.preimage (by fun_prop : Continuous fun y : ℝ ↦ y - c * t)).mem_nhds h

private lemma eventually_Ioo_time {c σ β t ξ : ℝ} (h₁ : β < ξ - c * t) (h₂ : ξ - c * t < β + σ) :
    ∀ᶠ s in 𝓝 t, β < ξ - c * s ∧ ξ - c * s < β + σ :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun s : ℝ ↦ ξ - c * s)).mem_nhds ⟨h₁, h₂⟩

private lemma eventually_Ioo_space {c σ β t ξ : ℝ} (h₁ : β < ξ - c * t) (h₂ : ξ - c * t < β + σ) :
    ∀ᶠ y in 𝓝 ξ, β < y - c * t ∧ y - c * t < β + σ :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun y : ℝ ↦ y - c * t)).mem_nhds ⟨h₁, h₂⟩

/-- Temporal derivative of `sawtoothAdvectionSol` in the left zero regime `ξ - c * t < β`. -/
theorem hasDerivAt_sawtoothAdvectionSol_time_left {c σ β t ξ : ℝ} (h : ξ - c * t < β) :
    HasDerivAt (fun s ↦ sawtoothAdvectionSol c σ β s ξ) 0 t := by
  refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_time h] with s hs
  exact sawtoothAdvectionSol_of_lt hs

/-- Spatial derivative of `sawtoothAdvectionSol` in the left zero regime `ξ - c * t < β`. -/
theorem hasDerivAt_sawtoothAdvectionSol_space_left {c σ β t ξ : ℝ} (h : ξ - c * t < β) :
    HasDerivAt (fun y ↦ sawtoothAdvectionSol c σ β t y) 0 ξ := by
  refine (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_space h] with y hy
  exact sawtoothAdvectionSol_of_lt hy

/-- Advection PDE in the left zero regime `ξ - c * t < β`. -/
theorem sawtoothAdvectionSol_pde_left {c σ β t ξ : ℝ} (h : ξ - c * t < β) :
    deriv (fun s ↦ sawtoothAdvectionSol c σ β s ξ) t +
      c * deriv (fun y ↦ sawtoothAdvectionSol c σ β t y) ξ = 0 := by
  rw [(hasDerivAt_sawtoothAdvectionSol_time_left h).deriv,
    (hasDerivAt_sawtoothAdvectionSol_space_left h).deriv]
  ring

/-- Temporal derivative of `sawtoothAdvectionSol` in the open linear ramp regime
`β < ξ - c * t < β + σ`. -/
theorem hasDerivAt_sawtoothAdvectionSol_time_mid {c σ β t ξ : ℝ}
    (h₁ : β < ξ - c * t) (h₂ : ξ - c * t < β + σ) :
    HasDerivAt (fun s ↦ sawtoothAdvectionSol c σ β s ξ) (-c / σ) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (ξ - c * s - β) / σ) (-c / σ) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ ξ - c * s - β) (-c) t := by
      have hcs : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      simpa using (((hasDerivAt_const t ξ).sub hcs).sub_const β)
    exact hsub.div_const σ
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [eventually_Ioo_time h₁ h₂] with s hs
  exact sawtoothAdvectionSol_of_mem hs.1.le hs.2.le

/-- Spatial derivative of `sawtoothAdvectionSol` in the open linear ramp regime
`β < ξ - c * t < β + σ`. -/
theorem hasDerivAt_sawtoothAdvectionSol_space_mid {c σ β t ξ : ℝ}
    (h₁ : β < ξ - c * t) (h₂ : ξ - c * t < β + σ) :
    HasDerivAt (fun y ↦ sawtoothAdvectionSol c σ β t y) (1 / σ) ξ := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - c * t - β) / σ) (1 / σ) ξ := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - c * t - β) 1 ξ := by
      simpa using (((hasDerivAt_id ξ).sub_const (c * t)).sub_const β)
    exact hsub.div_const σ
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [eventually_Ioo_space h₁ h₂] with y hy
  exact sawtoothAdvectionSol_of_mem hy.1.le hy.2.le

/-- Advection PDE in the open linear ramp regime `β < ξ - c * t < β + σ`. -/
theorem sawtoothAdvectionSol_pde_mid {c σ β t ξ : ℝ}
    (h₁ : β < ξ - c * t) (h₂ : ξ - c * t < β + σ) :
    deriv (fun s ↦ sawtoothAdvectionSol c σ β s ξ) t +
      c * deriv (fun y ↦ sawtoothAdvectionSol c σ β t y) ξ = 0 := by
  rw [(hasDerivAt_sawtoothAdvectionSol_time_mid h₁ h₂).deriv,
    (hasDerivAt_sawtoothAdvectionSol_space_mid h₁ h₂).deriv]
  ring

/-- Temporal derivative of `sawtoothAdvectionSol` in the right zero regime `β + σ < ξ - c * t`. -/
theorem hasDerivAt_sawtoothAdvectionSol_time_right {c σ β t ξ : ℝ} (h : β + σ < ξ - c * t) :
    HasDerivAt (fun s ↦ sawtoothAdvectionSol c σ β s ξ) 0 t := by
  refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_time h] with s hs
  exact sawtoothAdvectionSol_of_gt hs

/-- Spatial derivative of `sawtoothAdvectionSol` in the right zero regime `β + σ < ξ - c * t`. -/
theorem hasDerivAt_sawtoothAdvectionSol_space_right {c σ β t ξ : ℝ} (h : β + σ < ξ - c * t) :
    HasDerivAt (fun y ↦ sawtoothAdvectionSol c σ β t y) 0 ξ := by
  refine (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_space h] with y hy
  exact sawtoothAdvectionSol_of_gt hy

/-- Advection PDE in the right zero regime `β + σ < ξ - c * t`. -/
theorem sawtoothAdvectionSol_pde_right {c σ β t ξ : ℝ} (h : β + σ < ξ - c * t) :
    deriv (fun s ↦ sawtoothAdvectionSol c σ β s ξ) t +
      c * deriv (fun y ↦ sawtoothAdvectionSol c σ β t y) ξ = 0 := by
  rw [(hasDerivAt_sawtoothAdvectionSol_time_right h).deriv,
    (hasDerivAt_sawtoothAdvectionSol_space_right h).deriv]
  ring

/-- The travelling-wave sawtooth `sawtoothAdvectionSol` satisfies the advection PDE
`∂_t u + c ∂_ξ u = 0` at every point off the characteristic discontinuity lines `ξ - c * t = β`
and `ξ - c * t = β + σ`. -/
theorem sawtoothAdvectionSol_pde_of_ne {c σ β t ξ : ℝ}
    (hne₁ : ξ - c * t ≠ β) (hne₂ : ξ - c * t ≠ β + σ) :
    deriv (fun s ↦ sawtoothAdvectionSol c σ β s ξ) t +
      c * deriv (fun y ↦ sawtoothAdvectionSol c σ β t y) ξ = 0 := by
  rcases lt_or_gt_of_ne hne₁ with hlt | hgt
  · exact sawtoothAdvectionSol_pde_left hlt
  · rcases lt_or_gt_of_ne hne₂ with hmid | hgt₂
    · exact sawtoothAdvectionSol_pde_mid hgt hmid
    · exact sawtoothAdvectionSol_pde_right hgt₂

/-- At the trailing kink `ξ - c * t₀ = β`, for `c ≠ 0` and `0 < σ`, the time-to-solution map
`t ↦ sawtoothAdvectionSol c σ β t ξ` is not differentiable at `t₀`. -/
theorem not_differentiableAt_sawtoothAdvectionSol_kink_left {c σ β t₀ ξ : ℝ}
    (hc : c ≠ 0) (hσ : 0 < σ) (hkink : ξ - c * t₀ = β) :
    ¬ DifferentiableAt ℝ (fun t ↦ sawtoothAdvectionSol c σ β t ξ) t₀ := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have hval : sawtoothAdvectionSol c σ β t₀ ξ = 0 := by
    rw [sawtoothAdvectionSol_of_mem (by linarith) (by linarith)]
    simp [hkink]
  have hpos_slope :
      (fun h : ℝ ↦ h⁻¹ *
        (sawtoothAdvectionSol c σ β (t₀ + h) ξ - sawtoothAdvectionSol c σ β t₀ ξ))
      =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ if 0 < c then 0 else -c / σ := by
    by_cases hcp : 0 < c
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < σ / c from div_pos hσ hcp)] with h hh
      have hlt : ξ - c * (t₀ + h) < β := by nlinarith [hh.1]
      rw [sawtoothAdvectionSol_of_lt hlt, hval, sub_zero, mul_zero]
      simp only [hcp, ↓reduceIte]
    · have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < σ / (-c) from div_pos hσ (neg_pos.mpr hcn))]
        with h hh
      have h1 : β ≤ ξ - c * (t₀ + h) := by nlinarith [hh.1]
      have h2 : ξ - c * (t₀ + h) ≤ β + σ := by
        nlinarith [(lt_div_iff₀ (neg_pos.mpr hcn)).mp hh.2]
      rw [sawtoothAdvectionSol_of_mem h1 h2, hval, sub_zero]
      simp only [hcp, ↓reduceIte]
      have hne : h ≠ 0 := hh.1.ne'
      have hdiff_eq : ξ - c * (t₀ + h) - β = -c * h := by linarith
      rw [hdiff_eq]
      field_simp [hne]
  have hneg_slope :
      (fun h : ℝ ↦ h⁻¹ *
        (sawtoothAdvectionSol c σ β (t₀ + h) ξ - sawtoothAdvectionSol c σ β t₀ ξ))
      =ᶠ[𝓝[<] (0 : ℝ)] fun _ ↦ if 0 < c then -c / σ else 0 := by
    by_cases hcp : 0 < c
    · filter_upwards [Ioo_mem_nhdsLT
          (show -(σ / c) < (0 : ℝ) from neg_lt_zero.mpr (div_pos hσ hcp))]
        with h hh
      have h1 : β ≤ ξ - c * (t₀ + h) := by nlinarith [hh.2]
      have h2 : ξ - c * (t₀ + h) ≤ β + σ := by
        have hhc : -(σ / c) * c < h * c := mul_lt_mul_of_pos_right hh.1 hcp
        have hsc : -(σ / c) * c = -σ := by field_simp [hcp.ne']
        linarith
      rw [sawtoothAdvectionSol_of_mem h1 h2, hval, sub_zero]
      simp only [hcp, ↓reduceIte]
      have hne : h ≠ 0 := hh.2.ne
      have hdiff_eq : ξ - c * (t₀ + h) - β = -c * h := by linarith
      rw [hdiff_eq]
      field_simp [hne]
    · have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc
      filter_upwards [Ioo_mem_nhdsLT
          (show -(σ / (-c)) < (0 : ℝ) from neg_lt_zero.mpr (div_pos hσ (neg_pos.mpr hcn)))]
        with h hh
      have hlt : ξ - c * (t₀ + h) < β := by nlinarith [hh.2]
      rw [sawtoothAdvectionSol_of_lt hlt, hval, sub_zero, mul_zero]
      simp only [hcp, ↓reduceIte]
  have hr : Tendsto
      (fun h : ℝ ↦ h⁻¹ *
        (sawtoothAdvectionSol c σ β (t₀ + h) ξ - sawtoothAdvectionSol c σ β t₀ ξ))
      (𝓝[>] 0) (𝓝 (deriv (fun t ↦ sawtoothAdvectionSol c σ β t ξ) t₀)) :=
    hd.tendsto_slope_zero_right
  have hl : Tendsto
      (fun h : ℝ ↦ h⁻¹ *
        (sawtoothAdvectionSol c σ β (t₀ + h) ξ - sawtoothAdvectionSol c σ β t₀ ξ))
      (𝓝[<] 0) (𝓝 (deriv (fun t ↦ sawtoothAdvectionSol c σ β t ξ) t₀)) :=
    hd.tendsto_slope_zero_left
  have hr_lim := tendsto_const_nhds.congr' hpos_slope.symm
  have hl_lim := tendsto_const_nhds.congr' hneg_slope.symm
  have heq_r := tendsto_nhds_unique hr hr_lim
  have heq_l := tendsto_nhds_unique hl hl_lim
  have hzero_eq : (if 0 < c then (0 : ℝ) else -c / σ) = if 0 < c then -c / σ else 0 :=
    heq_r.symm.trans heq_l
  by_cases hcp : 0 < c
  · simp only [hcp, ↓reduceIte] at hzero_eq
    have hne : -c / σ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hσ.ne'
    exact hne hzero_eq.symm
  · simp only [hcp, ↓reduceIte] at hzero_eq
    have hne : -c / σ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hσ.ne'
    exact hne hzero_eq

/-- At the leading jump `ξ - c * t₀ = β + σ`, for `c ≠ 0` and `0 < σ`, the time-to-solution map
`t ↦ sawtoothAdvectionSol c σ β t ξ` is discontinuous at `t₀`. -/
theorem not_continuousAt_sawtoothAdvectionSol_jump_right {c σ β t₀ ξ : ℝ}
    (hc : c ≠ 0) (hσ : 0 < σ) (hjump : ξ - c * t₀ = β + σ) :
    ¬ ContinuousAt (fun t ↦ sawtoothAdvectionSol c σ β t ξ) t₀ := by
  intro hcont
  have hval : sawtoothAdvectionSol c σ β t₀ ξ = 1 := by
    rw [sawtoothAdvectionSol_of_mem (by linarith) (by linarith)]
    have hdiff : ξ - c * t₀ - β = σ := by linarith
    rw [hdiff, div_self hσ.ne']
  have hzero : sawtoothAdvectionSol c σ β t₀ ξ = 0 := by
    by_cases hcp : 0 < c
    · have htend : Tendsto (fun t ↦ sawtoothAdvectionSol c σ β t ξ) (𝓝[<] t₀)
          (𝓝 (sawtoothAdvectionSol c σ β t₀ ξ)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have htend0 : Tendsto (fun t ↦ sawtoothAdvectionSol c σ β t ξ) (𝓝[<] t₀) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (sawtoothAdvectionSol_of_gt (by nlinarith [Set.mem_Iio.mp ht])).symm
      exact tendsto_nhds_unique htend htend0
    · have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc
      have htend : Tendsto (fun t ↦ sawtoothAdvectionSol c σ β t ξ) (𝓝[>] t₀)
          (𝓝 (sawtoothAdvectionSol c σ β t₀ ξ)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have htend0 : Tendsto (fun t ↦ sawtoothAdvectionSol c σ β t ξ) (𝓝[>] t₀) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (sawtoothAdvectionSol_of_gt (by nlinarith [Set.mem_Ioi.mp ht])).symm
      exact tendsto_nhds_unique htend htend0
  linarith

/-- At the leading jump `ξ - c * t₀ = β + σ`, for `c ≠ 0` and `0 < σ`, the time-to-solution map
`t ↦ sawtoothAdvectionSol c σ β t ξ` is not differentiable at `t₀`. -/
theorem not_differentiableAt_sawtoothAdvectionSol_jump_right {c σ β t₀ ξ : ℝ}
    (hc : c ≠ 0) (hσ : 0 < σ) (hjump : ξ - c * t₀ = β + σ) :
    ¬ DifferentiableAt ℝ (fun t ↦ sawtoothAdvectionSol c σ β t ξ) t₀ :=
  fun hdiff ↦ not_continuousAt_sawtoothAdvectionSol_jump_right hc hσ hjump hdiff.continuousAt

/-- Benchmark setup non-differentiability along the trailing kink: for `c = 1`, `σ = 1 / 10`,
`β = 0`, and any `ξ ∈ (0, 1)`, `t ↦ sawtoothAdvectionSol 1 (1 / 10) 0 t ξ` fails to be
differentiable at `t₀ = ξ ∈ (0, 1)`. -/
theorem not_differentiableAt_sawtoothAdvectionSol_benchmark {ξ : ℝ} :
    ¬ DifferentiableAt ℝ (fun t ↦
      sawtoothAdvectionSol benchmarkAdvectionSpeed benchmarkSawtoothWidth
        benchmarkSawtoothShift t ξ) ξ :=
  not_differentiableAt_sawtoothAdvectionSol_kink_left
    (by norm_num [benchmarkAdvectionSpeed])
    (by norm_num [benchmarkSawtoothWidth])
    (by norm_num [benchmarkAdvectionSpeed, benchmarkSawtoothShift])

/-- Benchmark setup non-differentiability along the leading jump: for `c = 1`, `σ = 1 / 10`,
`β = 0`, and any `ξ : ℝ`, `t ↦ sawtoothAdvectionSol 1 (1 / 10) 0 t ξ` fails to be differentiable
(and even continuous) at `t₀ = ξ - 1 / 10`. -/
theorem not_differentiableAt_sawtoothAdvectionSol_benchmark_jump (ξ : ℝ) :
    ¬ DifferentiableAt ℝ (fun t ↦
      sawtoothAdvectionSol benchmarkAdvectionSpeed benchmarkSawtoothWidth
        benchmarkSawtoothShift t ξ) (ξ - benchmarkSawtoothWidth) :=
  not_differentiableAt_sawtoothAdvectionSol_jump_right
    (by norm_num [benchmarkAdvectionSpeed])
    (by norm_num [benchmarkSawtoothWidth])
    (by norm_num [benchmarkAdvectionSpeed, benchmarkSawtoothShift])

/-- The benchmark sawtooth advection solution fails to be `C^1` on the benchmark domain
`[0, 1] × [0, 1]` (violating the smoothness assumptions of the smooth-manifold theory). -/
theorem not_contDiffOn_sawtoothAdvectionSol_benchmark :
    ¬ ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ sawtoothAdvectionSol benchmarkAdvectionSpeed benchmarkSawtoothWidth
        benchmarkSawtoothShift p.1 p.2)
      (benchmarkAdvectionTimeInt ×ˢ benchmarkAdvectionOmega) := by
  intro hcd
  have hmem : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈
      interior (benchmarkAdvectionTimeInt ×ˢ benchmarkAdvectionOmega) := by
    rw [interior_prod_eq, benchmarkAdvectionTimeInt, benchmarkAdvectionOmega, interior_Icc]
    norm_num
  have hcdAt : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ ↦ sawtoothAdvectionSol benchmarkAdvectionSpeed benchmarkSawtoothWidth
        benchmarkSawtoothShift p.1 p.2)
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) :=
    hcd.contDiffAt (mem_interior_iff_mem_nhds.mp hmem)
  have hpair : DifferentiableAt ℝ (fun t : ℝ ↦ (t, (1 / 2 : ℝ))) (1 / 2) :=
    differentiableAt_id.prodMk (differentiableAt_const (1 / 2 : ℝ))
  have hcomp : DifferentiableAt ℝ
      (fun t : ℝ ↦ sawtoothAdvectionSol benchmarkAdvectionSpeed benchmarkSawtoothWidth
        benchmarkSawtoothShift t (1 / 2)) (1 / 2) :=
    hcdAt.differentiableAt_one.comp (1 / 2 : ℝ) (f := fun t : ℝ ↦ (t, (1 / 2 : ℝ))) hpair
  exact not_differentiableAt_sawtoothAdvectionSol_benchmark hcomp

end AdvectionBenchmark

end Papers.arxiv_2501_03853
