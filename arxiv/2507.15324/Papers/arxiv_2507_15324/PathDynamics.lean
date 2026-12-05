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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_15324.Circuit
public import TauCeti.Dynamics.Flow.OfLipschitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Memristor Paths, Switch Schedules, and Reduced Path ODE Dynamics

This module formalizes memristor paths and their associated crossbar switch schedules
(`arXiv:2507.15324v1`, Section V, Definitions 1--2), the reduction of the interconnected hardware
ANN dynamics onto a selected path (equations (11)--(14)), and the analytical properties, global
Lipschitz continuity, and global existence and uniqueness of solutions to the reduced path ODE
(Appendix B, Lemmas 2--3).

## Main declarations

- `Papers.arxiv_2507_15324.MemristorPath`, `Papers.arxiv_2507_15324.canonicalMemristorPath`:
  paths `γ = (γ_0, …, γ_ℓ)` targeting the `(k, j)`-th memristor in layer `ℓ` (Definition 1).
- `Papers.arxiv_2507_15324.IsPathSwitchSchedule`, `Papers.arxiv_2507_15324.pathSwitchSchedule`:
  crossbar switch settings associated with a path `γ` (Definition 2).
- `Papers.arxiv_2507_15324.pathFieldComponent`, `Papers.arxiv_2507_15324.pathVectorField`,
  `Papers.arxiv_2507_15324.pathCurrentVec`, `Papers.arxiv_2507_15324.extractPathFlux`:
  reduced path ODE vector field, current vector, and coordinate extraction along `γ`.
- `Papers.arxiv_2507_15324.hardwareFlux_offPath_eq_init`,
  `Papers.arxiv_2507_15324.hardwareFlux_downstream_eq_init`,
  `Papers.arxiv_2507_15324.hardwareOnPath_eq_pathFieldComponent`: invariance of off-path and
  downstream memristors and exact reduction of on-path hardware dynamics.
- `Papers.arxiv_2507_15324.lemma_properties_of_fk`,
  `Papers.arxiv_2507_15324.lipschitzWith_pathVectorField`,
  `Papers.arxiv_2507_15324.lemma_existsUnique_pathODE`,
  `Papers.arxiv_2507_15324.pathConstantInputSolution`,
  `Papers.arxiv_2507_15324.extractPathFlux_hardwareFlux_eq_pathConstantInputSolution`: sign,
  upper, and lower bounds on `f^κ` (Lemma 2), global Lipschitz flow and uniqueness (Lemma 3), and
  hardware-to-flow correspondence under constant path input.

## Source correspondence

- `Reading/algorithm.tex` (`\label{definition: path}`, lines 4--70):
  Definitions 1 and 2 and reduced path dynamics (11)--(14).
- `Appendix/Proof_of_Lemma_2.tex` (`\label{lemma: properties of f^k}`, lines 4--99): Lemmas 2
  and 3 and their proofs.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_15324

open MeasureTheory Set
open scoped Matrix NNReal Topology

/-! ### Section V: Memristor Paths and Associated Switch Settings (Definitions 1--2) -/

section PathAndSwitches

/-- **Definition 1**: a path `γ = (γ_0, γ_1, …, γ_{ℓ+1})` in an
`(L + 1)`-layer architecture to the `(k, j)`-th memristor in 0-indexed crossbar layer `ℓ : Fin L`
(paper layer `ℓ.val + 1 ∈ {1, …, L}`), with `γ_ℓ = j` and `γ_{ℓ+1} = k`. -/
structure MemristorPath {L : ℕ} (n : Fin (L + 1) → ℕ) (ℓ : Fin L)
    (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)) where
  /-- Neuron index `γ_κ ∈ Fin (n κ)` at layer `κ ∈ {0, …, ℓ.val + 1}`. -/
  vertex : ∀ κ : Fin (ℓ.val + 2), Fin (n ⟨κ.val, by omega⟩)
  /-- Penultimate vertex selects column `j` in layer `ℓ`. -/
  penultimate_eq : vertex ⟨ℓ.val, by omega⟩ = j
  /-- Final vertex selects row `k` in layer `ℓ`. -/
  last_eq : vertex ⟨ℓ.val + 1, by omega⟩ = k

@[ext]
theorem MemristorPath.ext {L : ℕ} {n : Fin (L + 1) → ℕ} {ℓ : Fin L}
    {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)} {γ₁ γ₂ : MemristorPath n ℓ k j}
    (h : ∀ κ : Fin (ℓ.val + 2), γ₁.vertex κ = γ₂.vertex κ) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; congr; funext κ; exact h κ

namespace MemristorPath

variable {L : ℕ} {n : Fin (L + 1) → ℕ} {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}

/-- Input-layer neuron index `γ_0 ∈ Fin (n 0)` of a memristor path `γ`. -/
def inputIndex (γ : MemristorPath n ℓ k j) : Fin (n 0) := γ.vertex ⟨0, by omega⟩

theorem inputIndex_def (γ : MemristorPath n ℓ k j) : γ.inputIndex = γ.vertex ⟨0, by omega⟩ := by rfl

/-- Column index `γ_m` selected by `γ` in crossbar layer `m ∈ {0, …, ℓ.val}`. -/
def colAt (γ : MemristorPath n ℓ k j) (m : Fin (ℓ.val + 1)) : Fin (n ⟨m.val, by omega⟩) :=
  γ.vertex ⟨m.val, by omega⟩

@[simp]
theorem colAt_apply (γ : MemristorPath n ℓ k j) (m : Fin (ℓ.val + 1)) :
    γ.colAt m = γ.vertex ⟨m.val, by omega⟩ := by rfl

/-- Row index `γ_{m+1}` selected by `γ` in crossbar layer `m ∈ {0, …, ℓ.val}`. -/
def rowAt (γ : MemristorPath n ℓ k j) (m : Fin (ℓ.val + 1)) : Fin (n ⟨m.val + 1, by omega⟩) :=
  γ.vertex ⟨m.val + 1, by omega⟩

@[simp]
theorem rowAt_apply (γ : MemristorPath n ℓ k j) (m : Fin (ℓ.val + 1)) :
    γ.rowAt m = γ.vertex ⟨m.val + 1, by omega⟩ := by rfl

@[simp]
theorem vertex_penultimate (γ : MemristorPath n ℓ k j) : γ.vertex ⟨ℓ.val, by omega⟩ = j :=
  γ.penultimate_eq

@[simp]
theorem vertex_last (γ : MemristorPath n ℓ k j) : γ.vertex ⟨ℓ.val + 1, by omega⟩ = k := γ.last_eq

end MemristorPath

/-- Canonical constructive path to `(k, j)` in layer `ℓ` when all layer widths are positive:
selects neuron `0` in layers `< ℓ.val`, `j` at `ℓ.val`, and `k` at `ℓ.val + 1`. -/
def canonicalMemristorPath {L : ℕ} {n : Fin (L + 1) → ℕ} (hn : ∀ κ : Fin (L + 1), 0 < n κ)
    (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)) : MemristorPath n ℓ k j where
  vertex κ :=
    if h1 : κ.val = ℓ.val then Fin.cast (by congr 2; ext; exact h1.symm) j
    else if h2 : κ.val = ℓ.val + 1 then Fin.cast (by congr 2; ext; exact h2.symm) k
    else ⟨0, hn ⟨κ.val, by omega⟩⟩
  penultimate_eq := by simp
  last_eq := by simp

theorem canonicalMemristorPath_vertex {L : ℕ} {n : Fin (L + 1) → ℕ}
    (hn : ∀ κ : Fin (L + 1), 0 < n κ)
    (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)) (κ : Fin (ℓ.val + 2)) :
    (canonicalMemristorPath hn ℓ k j).vertex κ =
      if h1 : κ.val = ℓ.val then Fin.cast (by congr 2; ext; exact h1.symm) j
      else if h2 : κ.val = ℓ.val + 1 then Fin.cast (by congr 2; ext; exact h2.symm) k
      else ⟨0, hn ⟨κ.val, by omega⟩⟩ := by rfl

theorem canonicalMemristorPath_vertex_of_lt {L : ℕ} {n : Fin (L + 1) → ℕ}
    (hn : ∀ κ : Fin (L + 1), 0 < n κ) (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc))
    {κ : Fin (ℓ.val + 2)} (hκ : κ.val < ℓ.val) :
    (canonicalMemristorPath hn ℓ k j).vertex κ = ⟨0, hn ⟨κ.val, by omega⟩⟩ := by
  rw [canonicalMemristorPath_vertex]
  split_ifs <;> [omega; omega; rfl]

theorem canonicalMemristorPath_inputIndex_of_pos {L : ℕ} {n : Fin (L + 1) → ℕ}
    (hn : ∀ κ : Fin (L + 1), 0 < n κ) {ℓ : Fin L} (hℓ : 0 < ℓ.val)
    (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)) :
    (canonicalMemristorPath hn ℓ k j).inputIndex = ⟨0, hn 0⟩ := by
  rw [MemristorPath.inputIndex_def]
  exact canonicalMemristorPath_vertex_of_lt hn ℓ k j hℓ

variable {L : ℕ} {n : Fin (L + 1) → ℕ} {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}

/-- **Definition 2**: a binary crossbar switch
schedule `S` corresponds to `γ` if for `κ ≤ ℓ` only the `(γ_{κ+1}, γ_κ)` switch is closed (`= 1`),
layer `ℓ + 1` (when `ℓ + 1 < L`) has `S^{ℓ+1} = 0`, and layers `≥ ℓ + 2` are arbitrary binary
switch matrices. -/
def IsPathSwitchSchedule (γ : MemristorPath n ℓ k j)
    (S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) : Prop :=
  (∀ κ t, IsSwitchMatrix (S κ t)) ∧
    (∀ (κ : Fin L) (hκ : κ.val ≤ ℓ.val) (t : ℝ) (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)),
      S κ t a b =
        if a = γ.vertex ⟨κ.val + 1, by omega⟩ ∧ b = γ.vertex ⟨κ.val, by omega⟩ then 1 else 0) ∧
    (∀ (κ : Fin L), κ.val = ℓ.val + 1 → ∀ t : ℝ, S κ t = 0)

theorem isPathSwitchSchedule_def (γ : MemristorPath n ℓ k j)
    (S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    IsPathSwitchSchedule γ S =
      ((∀ κ t, IsSwitchMatrix (S κ t)) ∧
        (∀ (κ : Fin L) (hκ : κ.val ≤ ℓ.val) (t : ℝ) (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)),
          S κ t a b =
            if a = γ.vertex ⟨κ.val + 1, by omega⟩ ∧ b = γ.vertex ⟨κ.val, by omega⟩
            then 1 else 0) ∧
        (∀ (κ : Fin L), κ.val = ℓ.val + 1 → ∀ t : ℝ, S κ t = 0)) := by rfl

@[simp]
theorem isPathSwitchSchedule_iff {γ : MemristorPath n ℓ k j}
    {S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ} :
    IsPathSwitchSchedule γ S ↔
      (∀ κ t, IsSwitchMatrix (S κ t)) ∧
        (∀ (κ : Fin L) (hκ : κ.val ≤ ℓ.val) (t : ℝ) (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)),
          S κ t a b =
            if a = γ.vertex ⟨κ.val + 1, by omega⟩ ∧ b = γ.vertex ⟨κ.val, by omega⟩
            then 1 else 0) ∧
        (∀ (κ : Fin L), κ.val = ℓ.val + 1 → ∀ t : ℝ, S κ t = 0) := by rfl

namespace IsPathSwitchSchedule

variable {γ : MemristorPath n ℓ k j}
  {S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ}

theorem isSwitchMatrix (hS : IsPathSwitchSchedule γ S) (κ : Fin L) (t : ℝ) :
    IsSwitchMatrix (S κ t) := hS.1 κ t

theorem apply_of_le (hS : IsPathSwitchSchedule γ S) {κ : Fin L} (hκ : κ.val ≤ ℓ.val) (t : ℝ)
    (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)) :
    S κ t a b =
      if a = γ.vertex ⟨κ.val + 1, by omega⟩ ∧ b = γ.vertex ⟨κ.val, by omega⟩ then 1 else 0 :=
  hS.2.1 κ hκ t a b

theorem onPath_eq_one (hS : IsPathSwitchSchedule γ S) {κ : Fin L} (hκ : κ.val ≤ ℓ.val) (t : ℝ) :
    S κ t (γ.vertex ⟨κ.val + 1, by omega⟩) (γ.vertex ⟨κ.val, by omega⟩) = 1 := by
  rw [hS.apply_of_le hκ]; simp

theorem offPath_eq_zero (hS : IsPathSwitchSchedule γ S) {κ : Fin L} (hκ : κ.val ≤ ℓ.val) (t : ℝ)
    {a : Fin (n κ.succ)} {b : Fin (n κ.castSucc)}
    (hab : ¬ (a = γ.vertex ⟨κ.val + 1, by omega⟩ ∧ b = γ.vertex ⟨κ.val, by omega⟩)) :
    S κ t a b = 0 := by rw [hS.apply_of_le hκ]; simp [hab]

theorem eq_zero_of_eq_succ (hS : IsPathSwitchSchedule γ S) {κ : Fin L}
    (hκ : κ.val = ℓ.val + 1) (t : ℝ) : S κ t = 0 := hS.2.2 κ hκ t

end IsPathSwitchSchedule

/-- Canonical time-constant switch schedule associated with `γ`, setting `S κ t = 0` for `κ > ℓ`. -/
def pathSwitchSchedule (γ : MemristorPath n ℓ k j) :
    ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
  fun κ _ ↦ if hκ : κ.val ≤ ℓ.val then Matrix.of fun a b ↦
    if a = γ.vertex ⟨κ.val + 1, by omega⟩ ∧ b = γ.vertex ⟨κ.val, by omega⟩ then 1 else 0 else 0

theorem pathSwitchSchedule_apply_of_le (γ : MemristorPath n ℓ k j) {κ : Fin L}
    (hκ : κ.val ≤ ℓ.val) (t : ℝ) (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)) :
    pathSwitchSchedule γ κ t a b =
      if a = γ.vertex ⟨κ.val + 1, by omega⟩ ∧ b = γ.vertex ⟨κ.val, by omega⟩ then 1 else 0 := by
  simp [pathSwitchSchedule, Fin.le_def.mpr hκ]

theorem pathSwitchSchedule_of_gt (γ : MemristorPath n ℓ k j) {κ : Fin L}
    (hκ : ℓ.val < κ.val) (t : ℝ) : pathSwitchSchedule γ κ t = 0 := by
  dsimp only [pathSwitchSchedule]; split_ifs with h <;> [omega; rfl]

theorem isPathSwitchSchedule_pathSwitchSchedule (γ : MemristorPath n ℓ k j) :
    IsPathSwitchSchedule γ (pathSwitchSchedule γ) := by
  refine ⟨fun κ t ↦ isSwitchMatrix_iff.mpr fun a b ↦ ?_,
    fun κ hκ t a b ↦ pathSwitchSchedule_apply_of_le γ hκ t a b,
    fun κ hκ t ↦ pathSwitchSchedule_of_gt γ (by omega) t⟩
  by_cases hκ : κ.val ≤ ℓ.val
  · rw [pathSwitchSchedule_apply_of_le γ hκ]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · rw [pathSwitchSchedule_of_gt γ (by omega)]; exact Or.inl rfl

theorem isLocallyBoundedMeasurable_pathSwitchSchedule (γ : MemristorPath n ℓ k j)
    (κ : Fin L) (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)) :
    IsLocallyBoundedMeasurable (fun t ↦ pathSwitchSchedule γ κ t a b) :=
  isLocallyBoundedMeasurable_const _

end PathAndSwitches

/-! ### Reduced Path ODE Vector Field and Hardware-to-Path Reduction (Equations (11)--(14)) -/

section PathReduction

/-- Recursive components `f^1(φ, u₀), …, f^{d+1}(φ, u₀)` of the reduced path vector field
(equation (12)): `f^1 = u₀` and `f^{m+2} = σ(W(φ_m) f^{m+1})`. -/
def pathFieldComponent (σ W : ℝ → ℝ) {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (u₀ : ℝ) : Fin (d + 1) → ℝ :=
  Fin.induction u₀ fun m prev ↦ σ (W (φ.ofLp m.castSucc) * prev)

@[simp]
theorem pathFieldComponent_zero (σ W : ℝ → ℝ) {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (u₀ : ℝ) :
    pathFieldComponent σ W φ u₀ 0 = u₀ := Fin.induction_zero _ _

@[simp]
theorem pathFieldComponent_succ (σ W : ℝ → ℝ) {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (u₀ : ℝ) (m : Fin d) :
    pathFieldComponent σ W φ u₀ m.succ =
      σ (W (φ.ofLp m.castSucc) * pathFieldComponent σ W φ u₀ m.castSucc) :=
  Fin.induction_succ _ _ m

theorem pathFieldComponent_zero_right {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (W : ℝ → ℝ) {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (m : Fin (d + 1)) :
    pathFieldComponent σ W φ 0 m = 0 :=
  Fin.induction rfl (fun _ ih ↦ by rw [pathFieldComponent_succ, ih, mul_zero, hσ0]) m

/-- Euclidean `L²` vector field `f(φ, u₀)` of `dφ_γ/dt = f(φ_γ, P_γ^0)` (eq. (13), and
`Reading/algorithm.tex:58--65`). -/
noncomputable def pathVectorField (σ W : ℝ → ℝ) {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (u₀ : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (pathFieldComponent σ W φ u₀)

theorem pathVectorField_def (σ W : ℝ → ℝ) {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (u₀ : ℝ) :
    pathVectorField σ W φ u₀ = WithLp.toLp 2 (pathFieldComponent σ W φ u₀) := by rfl

@[simp]
theorem pathVectorField_ofLp (σ W : ℝ → ℝ) {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (u₀ : ℝ) (m : Fin (d + 1)) :
    (pathVectorField σ W φ u₀).ofLp m = pathFieldComponent σ W φ u₀ m := by rfl

/-- On-path memristor current vector `J_bar_γ = diag(W(φ_γ^1), …, W(φ_γ^{d+1})) f(φ_γ, u₀)`. -/
def pathCurrentVec (σ W : ℝ → ℝ) {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (u₀ : ℝ) : Fin (d + 1) → ℝ :=
  fun m ↦ W (φ.ofLp m) * pathFieldComponent σ W φ u₀ m

theorem pathCurrentVec_def (σ W : ℝ → ℝ) {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (u₀ : ℝ) :
    pathCurrentVec σ W φ u₀ = fun m ↦ W (φ.ofLp m) * pathFieldComponent σ W φ u₀ m := by rfl

@[simp]
theorem pathCurrentVec_apply (σ W : ℝ → ℝ) {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (u₀ : ℝ) (m : Fin (d + 1)) :
    pathCurrentVec σ W φ u₀ m = W (φ.ofLp m) * pathFieldComponent σ W φ u₀ m := by rfl

variable {L : ℕ} {n : Fin (L + 1) → ℕ} {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}

/-- Extraction of the Euclidean vector `φ_γ = [φ^1_{γ_1, γ_0}, …, φ^{ℓ+1}_{γ_{ℓ+1}, γ_ℓ}]ᵀ`
of fluxes along a memristor path `γ` from a full network flux configuration `φ`. -/
noncomputable def extractPathFlux (γ : MemristorPath n ℓ k j)
    (φ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    EuclideanSpace ℝ (Fin (ℓ.val + 1)) :=
  WithLp.toLp 2 fun m ↦
    φ ⟨m.val, by omega⟩ (γ.vertex ⟨m.val + 1, by omega⟩) (γ.vertex ⟨m.val, by omega⟩)

theorem extractPathFlux_def (γ : MemristorPath n ℓ k j)
    (φ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    extractPathFlux γ φ = WithLp.toLp 2 fun m : Fin (ℓ.val + 1) ↦
      φ ⟨m.val, by omega⟩ (γ.vertex ⟨m.val + 1, by omega⟩) (γ.vertex ⟨m.val, by omega⟩) := by rfl

@[simp]
theorem extractPathFlux_ofLp (γ : MemristorPath n ℓ k j)
    (φ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (m : Fin (ℓ.val + 1)) :
    (extractPathFlux γ φ).ofLp m =
      φ ⟨m.val, by omega⟩ (γ.vertex ⟨m.val + 1, by omega⟩) (γ.vertex ⟨m.val, by omega⟩) := by rfl

theorem extractPathFlux_last (γ : MemristorPath n ℓ k j)
    (φ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    (extractPathFlux γ φ).ofLp ⟨ℓ.val, by omega⟩ = φ ℓ k j := by simp

variable {γ : MemristorPath n ℓ k j}
  {S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ}

/-- Every off-path memristor `(a, b) ≠ (γ_{κ+1}, γ_κ)` in layer `κ ≤ ℓ` stays at `φ₀ κ a b`. -/
theorem hardwareFlux_offPath_eq_init (hS : IsPathSwitchSchedule γ S) (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (u : ℝ → Fin (n 0) → ℝ)
    {κ : Fin L} (hκ : κ.val ≤ ℓ.val) (t : ℝ) {a : Fin (n κ.succ)} {b : Fin (n κ.castSucc)}
    (hab : ¬ (a = γ.vertex ⟨κ.val + 1, by omega⟩ ∧ b = γ.vertex ⟨κ.val, by omega⟩)) :
    hardwareFlux σ W φ₀ S u κ t a b = φ₀ κ a b := by
  have hz : ∀ r : ℝ, S κ r a b * hardwareVoltage σ W φ₀ S u κ.castSucc r b = 0 := fun r ↦ by
    rw [hS.offPath_eq_zero hκ r hab, zero_mul]
  simp [hardwareFlux_apply, hz]

/-- Every off-path row `a ≠ γ_{κ+1}` in layer `κ ≤ ℓ` carries zero row-terminal current. -/
theorem hardwareCurrent_offPath_eq_zero (hS : IsPathSwitchSchedule γ S) (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (u : ℝ → Fin (n 0) → ℝ)
    {κ : Fin L} (hκ : κ.val ≤ ℓ.val) (t : ℝ) {a : Fin (n κ.succ)}
    (ha : a ≠ γ.vertex ⟨κ.val + 1, by omega⟩) :
    hardwareCurrent σ W φ₀ S u κ t a = 0 := by
  rw [hardwareCurrent_apply]
  exact Finset.sum_eq_zero fun b _ ↦ by
    rw [hS.offPath_eq_zero hκ t (fun h ↦ ha h.1), mul_zero, zero_mul]

/-- When `σ 0 = 0`, every off-path neuron `a ≠ γ_{κ+1}` in layer `κ ≤ ℓ` has zero voltage. -/
theorem hardwareVoltage_offPath_eq_zero {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hS : IsPathSwitchSchedule γ S) (W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (u : ℝ → Fin (n 0) → ℝ)
    {κ : Fin L} (hκ : κ.val ≤ ℓ.val) (t : ℝ) {a : Fin (n κ.succ)}
    (ha : a ≠ γ.vertex ⟨κ.val + 1, by omega⟩) :
    hardwareVoltage σ W φ₀ S u κ.succ t a = 0 := by
  rw [hardwareVoltage_succ, applyActivation_apply,
    hardwareCurrent_offPath_eq_zero hS σ W φ₀ u hκ t ha, hσ0]

private theorem downstream_all_zero_aux {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hS : IsPathSwitchSchedule γ S) (W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (u : ℝ → Fin (n 0) → ℝ) :
    ∀ (d : ℕ) (κ : Fin L), κ.val = ℓ.val + 1 + d →
      (∀ t : ℝ, hardwareFlux σ W φ₀ S u κ t = φ₀ κ) ∧
      (∀ t : ℝ, hardwareCurrent σ W φ₀ S u κ t = 0) ∧
      (∀ t : ℝ, hardwareVoltage σ W φ₀ S u κ.succ t = 0) := by
  have step : ∀ (κ : Fin L),
      (∀ r a b, S κ r a b * hardwareVoltage σ W φ₀ S u κ.castSucc r b = 0) →
      (∀ t : ℝ, hardwareFlux σ W φ₀ S u κ t = φ₀ κ) ∧
      (∀ t : ℝ, hardwareCurrent σ W φ₀ S u κ t = 0) ∧
      (∀ t : ℝ, hardwareVoltage σ W φ₀ S u κ.succ t = 0) := fun κ hprod ↦ by
    have hfl : ∀ t : ℝ, hardwareFlux σ W φ₀ S u κ t = φ₀ κ := fun t ↦ by
      ext a b; simp [hardwareFlux_apply, hprod]
    have hcur : ∀ t : ℝ, hardwareCurrent σ W φ₀ S u κ t = 0 := fun t ↦ by
      ext a; rw [hardwareCurrent_apply]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [mul_assoc, hprod t a b, mul_zero]
    exact ⟨hfl, hcur, fun t ↦ by rw [hardwareVoltage_succ, hcur t, applyActivation_zero hσ0]⟩
  intro d; induction d with
  | zero =>
    exact fun κ hκ ↦ step κ fun r a b ↦ by rw [hS.eq_zero_of_eq_succ (by omega) r]; simp
  | succ d ih =>
    intro κ hκ
    let κ₀ : Fin L := ⟨ℓ.val + 1 + d, by omega⟩
    have hcast : κ.castSucc = κ₀.succ := by ext; dsimp [κ₀]; omega
    have hv : ∀ r : ℝ, hardwareVoltage σ W φ₀ S u κ.castSucc r = 0 := fun r ↦ by
      rw [hcast, (ih κ₀ rfl).2.2 r]
    exact step κ fun r a b ↦ by simp [hv]

/-- Disconnecting layer `ℓ + 1` via `S^{ℓ+1} = 0` freezes every downstream layer `κ > ℓ` (even for
`κ ≥ ℓ + 2` with arbitrary binary switches `S κ`) at its initial flux `φ₀ κ` for all `t : ℝ`. -/
theorem hardwareFlux_downstream_eq_init {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hS : IsPathSwitchSchedule γ S) (W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (u : ℝ → Fin (n 0) → ℝ)
    {κ : Fin L} (hκ : ℓ.val < κ.val) (t : ℝ) :
    hardwareFlux σ W φ₀ S u κ t = φ₀ κ :=
  (downstream_all_zero_aux hσ0 hS W φ₀ u (κ.val - (ℓ.val + 1)) κ (by omega)).1 t

/-- Every downstream layer `κ > ℓ` carries zero row-terminal current for all `t : ℝ`. -/
theorem hardwareCurrent_downstream_eq_zero {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hS : IsPathSwitchSchedule γ S) (W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (u : ℝ → Fin (n 0) → ℝ)
    {κ : Fin L} (hκ : ℓ.val < κ.val) (t : ℝ) :
    hardwareCurrent σ W φ₀ S u κ t = 0 :=
  (downstream_all_zero_aux hσ0 hS W φ₀ u (κ.val - (ℓ.val + 1)) κ (by omega)).2.1 t

/-- Every downstream layer `κ > ℓ` produces zero output voltage `P^{κ+1}(t) = 0` for all `t : ℝ`. -/
theorem hardwareVoltage_downstream_eq_zero {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hS : IsPathSwitchSchedule γ S) (W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (u : ℝ → Fin (n 0) → ℝ)
    {κ : Fin L} (hκ : ℓ.val < κ.val) (t : ℝ) :
    hardwareVoltage σ W φ₀ S u κ.succ t = 0 :=
  (downstream_all_zero_aux hσ0 hS W φ₀ u (κ.val - (ℓ.val + 1)) κ (by omega)).2.2 t

/-- Exact reduction of the interconnected hardware ANN dynamics onto a selected path `γ`
(equations (11)--(14)): on-path voltages equal `pathFieldComponent`, on-path currents equal
`pathCurrentVec`, and the extracted path flux `φ_γ(t)` solves `dφ_γ/dt = f(φ_γ, P_γ^0)`. -/
theorem hardwareOnPath_eq_pathFieldComponent (hS : IsPathSwitchSchedule γ S) (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (u : ℝ → Fin (n 0) → ℝ) :
    let φ_γ : ℝ → EuclideanSpace ℝ (Fin (ℓ.val + 1)) :=
      fun t ↦ extractPathFlux γ (fun κ ↦ hardwareFlux σ W φ₀ S u κ t)
    let u₀ : ℝ → ℝ := fun t ↦ u t γ.inputIndex
    ∀ (m : Fin (ℓ.val + 1)) (t : ℝ),
      hardwareVoltage σ W φ₀ S u ⟨m.val, by omega⟩ t (γ.vertex ⟨m.val, by omega⟩) =
        pathFieldComponent σ W (φ_γ t) (u₀ t) m ∧
      hardwareCurrent σ W φ₀ S u ⟨m.val, by omega⟩ t (γ.vertex ⟨m.val + 1, by omega⟩) =
        pathCurrentVec σ W (φ_γ t) (u₀ t) m ∧
      (φ_γ t).ofLp m =
        (φ_γ 0).ofLp m + ∫ r in (0 : ℝ)..t, pathFieldComponent σ W (φ_γ r) (u₀ r) m := by
  intro φ_γ u₀
  have hcur_step : ∀ (m : Fin (ℓ.val + 1)) (t : ℝ),
      hardwareVoltage σ W φ₀ S u ⟨m.val, by omega⟩ t (γ.vertex ⟨m.val, by omega⟩) =
        pathFieldComponent σ W (φ_γ t) (u₀ t) m →
      hardwareCurrent σ W φ₀ S u ⟨m.val, by omega⟩ t (γ.vertex ⟨m.val + 1, by omega⟩) =
        pathCurrentVec σ W (φ_γ t) (u₀ t) m := fun m t hv ↦ by
    let κ : Fin L := ⟨m.val, by omega⟩
    have hκ : κ.val ≤ ℓ.val := Nat.lt_succ_iff.mp m.isLt
    change hardwareCurrent σ W φ₀ S u κ t (γ.vertex ⟨κ.val + 1, by omega⟩) = _
    rw [hardwareCurrent_apply]
    let b₀ : Fin (n κ.castSucc) := γ.vertex ⟨κ.val, by omega⟩
    rw [Finset.sum_eq_single b₀]
    · have hfl : hardwareFlux σ W φ₀ S u κ t (γ.vertex ⟨κ.val + 1, by omega⟩) b₀ =
          (φ_γ t).ofLp m := by rfl
      have hv' : hardwareVoltage σ W φ₀ S u κ.castSucc t b₀ =
          pathFieldComponent σ W (φ_γ t) (u₀ t) m := hv
      rw [hS.onPath_eq_one hκ t, hfl, hv', mul_one, pathCurrentVec_apply]
    · exact fun b _ hb ↦ by rw [hS.offPath_eq_zero hκ t (fun h ↦ hb h.2), mul_zero, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ b₀) hmem
  have hvolt : ∀ (m : Fin (ℓ.val + 1)) (t : ℝ),
      hardwareVoltage σ W φ₀ S u ⟨m.val, by omega⟩ t (γ.vertex ⟨m.val, by omega⟩) =
        pathFieldComponent σ W (φ_γ t) (u₀ t) m := by
    refine Fin.induction (fun t ↦ ?_) (fun m' ih t ↦ ?_)
    · change hardwareVoltage σ W φ₀ S u 0 t γ.inputIndex = _
      rw [hardwareVoltage_zero, pathFieldComponent_zero]
    · let κ : Fin L := ⟨m'.val, by omega⟩
      have hcur : hardwareCurrent σ W φ₀ S u κ t (γ.vertex ⟨m'.val + 1, by omega⟩) =
          pathCurrentVec σ W (φ_γ t) (u₀ t) m'.castSucc := hcur_step m'.castSucc t (ih t)
      change hardwareVoltage σ W φ₀ S u κ.succ t (γ.vertex ⟨m'.val + 1, by omega⟩) = _
      rw [hardwareVoltage_succ, applyActivation_apply, hcur, pathCurrentVec_apply,
        pathFieldComponent_succ]
  intro m t
  refine ⟨hvolt m t, hcur_step m t (hvolt m t), ?_⟩
  let κ : Fin L := ⟨m.val, by omega⟩
  have hκ : κ.val ≤ ℓ.val := Nat.lt_succ_iff.mp m.isLt
  have h0 : (φ_γ 0).ofLp m =
      φ₀ κ (γ.vertex ⟨m.val + 1, by omega⟩) (γ.vertex ⟨m.val, by omega⟩) := by simp [φ_γ, κ]
  change hardwareFlux σ W φ₀ S u κ t
      (γ.vertex ⟨m.val + 1, by omega⟩) (γ.vertex ⟨m.val, by omega⟩) = _
  rw [hardwareFlux_apply, h0]; congr 1
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hon : S κ r (γ.vertex ⟨κ.val + 1, by omega⟩) (γ.vertex ⟨κ.val, by omega⟩) = 1 :=
    hS.onPath_eq_one hκ r
  change S κ r (γ.vertex ⟨κ.val + 1, by omega⟩) (γ.vertex ⟨κ.val, by omega⟩) *
      hardwareVoltage σ W φ₀ S u ⟨m.val, by omega⟩ r (γ.vertex ⟨m.val, by omega⟩) = _
  rw [hon, one_mul, hvolt m r]

/-- Target-layer current `J_bar^ℓ_k(t) = W(φ_γ^ℓ(t)) P_γ^{ℓ-1}(t)`
(equation (14)). -/
theorem hardwareCurrent_target_eq (hS : IsPathSwitchSchedule γ S) (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (t : ℝ) :
    let φ_γ := extractPathFlux γ (fun κ ↦ hardwareFlux σ W φ₀ S u κ t)
    hardwareCurrent σ W φ₀ S u ℓ t k =
      W (hardwareFlux σ W φ₀ S u ℓ t k j) *
        pathFieldComponent σ W φ_γ (u t γ.inputIndex) ⟨ℓ.val, by omega⟩ := by
  intro φ_γ
  have hred : hardwareCurrent σ W φ₀ S u ℓ t (γ.vertex ⟨ℓ.val + 1, by omega⟩) =
      pathCurrentVec σ W φ_γ (u t γ.inputIndex) ⟨ℓ.val, by omega⟩ :=
    (hardwareOnPath_eq_pathFieldComponent hS σ W φ₀ u ⟨ℓ.val, by omega⟩ t).2.1
  rwa [γ.last_eq, pathCurrentVec_apply, extractPathFlux_last] at hred

end PathReduction

/-! ### Appendix B: Properties of `f^κ` and Global Existence/Uniqueness (Lemmas 2--3) -/

section Lemma2AndLemma3

private theorem sign_mul_of_pos {w x : ℝ} (hw : 0 < w) : Real.sign (w * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hw hx), Real.sign_of_neg hx]
  · simp
  · rw [Real.sign_of_pos (mul_pos hw hx), Real.sign_of_pos hx]

variable {σ W : ℝ → ℝ} {η β W_min W_max : ℝ}

/-- **Lemma 2**: for any `η`-Lipschitz activation function `σ`
and bounded strictly monotone memductance `W` on `[W_min, W_max]`, the recursive path vector field
components satisfy `sign(f^m) = sign(u₀)`, `|f^m| ≤ (η W_max)^m |u₀|`, and
`σ(W_min |f^m|) ≤ |f^{m+1}|`. -/
theorem lemma_properties_of_fk (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {d : ℕ} (φ : EuclideanSpace ℝ (Fin (d + 1))) (u₀ : ℝ) :
    (∀ m : Fin (d + 1), Real.sign (pathFieldComponent σ W φ u₀ m) = Real.sign u₀) ∧
    (∀ m : Fin (d + 1), |pathFieldComponent σ W φ u₀ m| ≤ (η * W_max) ^ m.val * |u₀|) ∧
    (∀ m : Fin d,
      σ (W_min * |pathFieldComponent σ W φ u₀ m.castSucc|) ≤
        |pathFieldComponent σ W φ u₀ m.succ|) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Fin.induction rfl fun m ih ↦ ?_
    rw [pathFieldComponent_succ, hσ.sign_eq, sign_mul_of_pos (hW.pos _), ih]
  · refine Fin.induction (by simp) fun m ih ↦ ?_
    rw [pathFieldComponent_succ]
    have h1 : |σ (W (φ.ofLp m.castSucc) * pathFieldComponent σ W φ u₀ m.castSucc)| ≤
        η * (W (φ.ofLp m.castSucc) * |pathFieldComponent σ W φ u₀ m.castSucc|) := by
      simpa [abs_mul, hW.abs_eq] using
        hσ.abs_le (W (φ.ofLp m.castSucc) * pathFieldComponent σ W φ u₀ m.castSucc)
    have h2 := mul_le_mul (hW.le_wMax (φ.ofLp m.castSucc)) ih (abs_nonneg _) hW.wMax_pos.le
    exact (le_trans h1 (mul_le_mul_of_nonneg_left h2 hσ.eta_pos.le)).trans_eq
      (by rw [Fin.val_succ, Fin.val_castSucc, pow_succ]; ring)
  · intro m; rw [pathFieldComponent_succ, hσ.abs_apply, abs_mul, hW.abs_eq]
    exact hσ.monotone (mul_le_mul_of_nonneg_right (hW.wMin_le _) (abs_nonneg _))

private def pathComponentLipAux (η β W_max u₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => η * W_max * pathComponentLipAux η β W_max u₀ m + η * β * (η * W_max) ^ m * |u₀|

private lemma pathComponentLipAux_nonneg (hη : 0 < η) (hβ : 0 < β) (hW : 0 < W_max) (u₀ : ℝ) :
    ∀ m : ℕ, 0 ≤ pathComponentLipAux η β W_max u₀ m
  | 0 => le_rfl
  | m + 1 => by
    have ih := pathComponentLipAux_nonneg hη hβ hW u₀ m; dsimp [pathComponentLipAux]; positivity

private lemma abs_pathFieldComponent_sub_le (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {d : ℕ} (u₀ : ℝ)
    (φ ψ : EuclideanSpace ℝ (Fin (d + 1))) (m : Fin (d + 1)) :
    |pathFieldComponent σ W φ u₀ m - pathFieldComponent σ W ψ u₀ m| ≤
      pathComponentLipAux η β W_max u₀ m.val * ‖φ - ψ‖ := by
  refine Fin.induction (by simp [pathComponentLipAux]) (fun m' ih ↦ ?_) m
  rw [pathFieldComponent_succ, pathFieldComponent_succ]
  let fφ := pathFieldComponent σ W φ u₀ m'.castSucc
  let fψ := pathFieldComponent σ W ψ u₀ m'.castSucc
  have hcoord : |φ.ofLp m'.castSucc - ψ.ofLp m'.castSucc| ≤ ‖φ - ψ‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (φ - ψ) m'.castSucc
  have hWsub := le_trans (hW.abs_sub_le (φ.ofLp m'.castSucc) (ψ.ofLp m'.castSucc))
    (mul_le_mul_of_nonneg_left hcoord hW.beta_pos.le)
  have hfψ := (lemma_properties_of_fk hσ hW ψ u₀).2.1 m'.castSucc
  have heq : W (φ.ofLp m'.castSucc) * fφ - W (ψ.ofLp m'.castSucc) * fψ =
      W (φ.ofLp m'.castSucc) * (fφ - fψ) +
        (W (φ.ofLp m'.castSucc) - W (ψ.ofLp m'.castSucc)) * fψ := by ring
  have hsplit : |W (φ.ofLp m'.castSucc) * fφ - W (ψ.ofLp m'.castSucc) * fψ| ≤
      W_max * (pathComponentLipAux η β W_max u₀ m'.val * ‖φ - ψ‖) +
        (β * ‖φ - ψ‖) * ((η * W_max) ^ m'.val * |u₀|) := by
    rw [heq]; refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, hW.abs_eq]; exact mul_le_mul (hW.le_wMax _) ih (abs_nonneg _) hW.wMax_pos.le
    · rw [abs_mul]
      exact mul_le_mul hWsub hfψ (abs_nonneg _) (mul_nonneg hW.beta_pos.le (norm_nonneg _))
  exact (le_trans (hσ.abs_sub_le _ _) (mul_le_mul_of_nonneg_left hsplit hσ.eta_pos.le)).trans_eq
    (by rw [Fin.val_succ]; dsimp [pathComponentLipAux]; ring)

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    nlinarith [ha j (Finset.mem_insert_self j s),
      Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi),
      ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))]

/-- Explicit global Lipschitz constant `K ≥ 0` on `EuclideanSpace ℝ (Fin (d + 1))` for
`φ ↦ pathVectorField σ W φ u₀`. -/
noncomputable def pathLipschitzConst (η β W_max : ℝ) (d : ℕ) (u₀ : ℝ) : ℝ≥0 :=
  (∑ m : Fin (d + 1), pathComponentLipAux η β W_max u₀ m.val).toNNReal

/-- Explicit `LipschitzWith` bound for `φ ↦ pathVectorField σ W φ u₀`
(Appendix B, eq. (24)). -/
theorem lipschitzWith_pathVectorField_const (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) (d : ℕ) (u₀ : ℝ) :
    LipschitzWith (pathLipschitzConst η β W_max d u₀)
      (fun φ : EuclideanSpace ℝ (Fin (d + 1)) ↦ pathVectorField σ W φ u₀) := by
  let K : ℝ := ∑ m : Fin (d + 1), pathComponentLipAux η β W_max u₀ m.val
  have hK : 0 ≤ K := Finset.sum_nonneg fun m _ ↦
    pathComponentLipAux_nonneg hσ.eta_pos hW.beta_pos hW.wMax_pos u₀ m.val
  refine LipschitzWith.of_dist_le_mul fun φ ψ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, pathLipschitzConst, Real.coe_toNNReal K hK]
  let v := pathVectorField σ W φ u₀ - pathVectorField σ W ψ u₀
  have hcomp_sq : (∑ m : Fin (d + 1), ‖v.ofLp m‖ ^ 2) ≤
      ∑ m : Fin (d + 1), (pathComponentLipAux η β W_max u₀ m.val * ‖φ - ψ‖) ^ 2 := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hm := abs_pathFieldComponent_sub_le hσ hW u₀ φ ψ m
    have hnn := mul_nonneg (pathComponentLipAux_nonneg hσ.eta_pos hW.beta_pos hW.wMax_pos u₀ m.val)
      (norm_nonneg (φ - ψ))
    have hvm : ‖v.ofLp m‖ = |pathFieldComponent σ W φ u₀ m - pathFieldComponent σ W ψ u₀ m| := by
      simp [v, Real.norm_eq_abs]
    rw [hvm]; nlinarith [abs_nonneg (pathFieldComponent σ W φ u₀ m - pathFieldComponent σ W ψ u₀ m)]
  have hsum_sq := sum_sq_le_sq_sum (Finset.univ : Finset (Fin (d + 1)))
    (fun m ↦ pathComponentLipAux η β W_max u₀ m.val * ‖φ - ψ‖) fun m _ ↦
      mul_nonneg (pathComponentLipAux_nonneg hσ.eta_pos hW.beta_pos hW.wMax_pos u₀ m.val)
        (norm_nonneg _)
  rw [← Finset.sum_mul] at hsum_sq
  have hv_sq : ‖v‖ ^ 2 ≤ (K * ‖φ - ψ‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; exact le_trans hcomp_sq hsum_sq
  change ‖v‖ ≤ K * ‖φ - ψ‖
  nlinarith [norm_nonneg v, mul_nonneg hK (norm_nonneg (φ - ψ))]

/-- Global Lipschitz continuity of `φ ↦ pathVectorField σ W φ u₀` on `EuclideanSpace`. -/
theorem lipschitzWith_pathVectorField (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) (d : ℕ) (u₀ : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun φ : EuclideanSpace ℝ (Fin (d + 1)) ↦ pathVectorField σ W φ u₀) :=
  ⟨pathLipschitzConst η β W_max d u₀, lipschitzWith_pathVectorField_const hσ hW d u₀⟩

/-- Unique global solution `t ↦ φ_γ(t; φ₀, u₀)` to `dφ_γ/dt = f(φ_γ, u₀)` with constant input `u₀`
and initial state `φ₀`, constructed via `TauCeti.flowOfLipschitz`. -/
noncomputable def pathConstantInputSolution (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {d : ℕ} (u₀ : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  TauCeti.flowOfLipschitz (fun φ ↦ pathVectorField σ W φ u₀)
    (lipschitzWith_pathVectorField_const hσ hW d u₀) t φ₀

@[simp]
theorem pathConstantInputSolution_zero (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {d : ℕ} (u₀ : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    pathConstantInputSolution hσ hW u₀ φ₀ 0 = φ₀ := by simp [pathConstantInputSolution]

theorem hasDerivAt_pathConstantInputSolution (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {d : ℕ} (u₀ : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    HasDerivAt (pathConstantInputSolution hσ hW u₀ φ₀)
      (pathVectorField σ W (pathConstantInputSolution hσ hW u₀ φ₀ t) u₀) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_pathVectorField_const hσ hW d u₀) φ₀ t

theorem hasDerivAt_pathConstantInputSolution_ofLp (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {d : ℕ} (u₀ : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) (m : Fin (d + 1)) :
    HasDerivAt (fun s ↦ (pathConstantInputSolution hσ hW u₀ φ₀ s).ofLp m)
      (pathFieldComponent σ W (pathConstantInputSolution hσ hW u₀ φ₀ t) u₀ m) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pathConstantInputSolution hσ hW u₀ φ₀ t)

theorem eq_pathConstantInputSolution_of_hasDerivAt (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {d : ℕ} {u₀ : ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin (d + 1))} {φ : ℝ → EuclideanSpace ℝ (Fin (d + 1))}
    (h0 : φ 0 = φ₀) (hderiv : ∀ t : ℝ, HasDerivAt φ (pathVectorField σ W (φ t) u₀) t) (t : ℝ) :
    φ t = pathConstantInputSolution hσ hW u₀ φ₀ t := by
  have heq := TauCeti.eq_flowOfLipschitz (lipschitzWith_pathVectorField_const hσ hW d u₀) hderiv t
  rwa [h0] at heq

/-- **Lemma 3**: for every constant input `u₀ : ℝ` and
initial state `φ₀`, `dφ/dt = f(φ, u₀)` with `φ 0 = φ₀` has a unique global solution. -/
theorem lemma_existsUnique_pathODE (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {d : ℕ} (u₀ : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    ∃! φ : ℝ → EuclideanSpace ℝ (Fin (d + 1)),
      φ 0 = φ₀ ∧ ∀ t : ℝ, HasDerivAt φ (pathVectorField σ W (φ t) u₀) t := by
  refine ⟨pathConstantInputSolution hσ hW u₀ φ₀,
    ⟨pathConstantInputSolution_zero hσ hW u₀ φ₀,
      hasDerivAt_pathConstantInputSolution hσ hW u₀ φ₀⟩, ?_⟩
  rintro ψ ⟨hψ0, hψderiv⟩; funext t
  exact eq_pathConstantInputSolution_of_hasDerivAt hσ hW hψ0 hψderiv t

theorem pathConstantInputSolution_eq_add_integral (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {d : ℕ} (u₀ : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    pathConstantInputSolution hσ hW u₀ φ₀ t =
      φ₀ + ∫ s in (0 : ℝ)..t, pathVectorField σ W (pathConstantInputSolution hσ hW u₀ φ₀ s) u₀ :=
  TauCeti.flowOfLipschitz_eq_add_integral (lipschitzWith_pathVectorField_const hσ hW d u₀) φ₀ t

/-- Coordinate-wise integral equation for `pathConstantInputSolution`. -/
theorem pathConstantInputSolution_ofLp_eq_add_integral (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {d : ℕ} (u₀ : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) (m : Fin (d + 1)) :
    (pathConstantInputSolution hσ hW u₀ φ₀ t).ofLp m =
      φ₀.ofLp m + ∫ s in (0 : ℝ)..t,
        pathFieldComponent σ W (pathConstantInputSolution hσ hW u₀ φ₀ s) u₀ m := by
  have hsol_cont : Continuous (pathConstantInputSolution hσ hW u₀ φ₀) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_pathConstantInputSolution hσ hW u₀ φ₀ s).continuousAt
  have hcomp_cont : Continuous (fun s ↦
      pathFieldComponent σ W (pathConstantInputSolution hσ hW u₀ φ₀ s) u₀ m) :=
    (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.comp
      ((lipschitzWith_pathVectorField_const hσ hW d u₀).continuous.comp hsol_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_pathConstantInputSolution_ofLp hσ hW u₀ φ₀ s m)
    (hcomp_cont.intervalIntegrable 0 t)
  rw [hftc, pathConstantInputSolution_zero]; ring

/-- Bridge between the interconnected hardware ANN trajectory and `pathConstantInputSolution` when
the external input at `γ.inputIndex` equals a constant `u₀` throughout `uIcc 0 T`. -/
theorem extractPathFlux_hardwareFlux_eq_pathConstantInputSolution
    {L : ℕ} {n : Fin (L + 1) → ℕ} {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {γ : MemristorPath n ℓ k j}
    {S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ}
    (hS : IsPathSwitchSchedule γ S)
    (hS_meas : ∀ κ a b, IsLocallyBoundedMeasurable (fun t ↦ S κ t a b))
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    {u : ℝ → Fin (n 0) → ℝ} (hu_meas : ∀ i, IsLocallyBoundedMeasurable (fun t ↦ u t i))
    {u₀ T : ℝ} (hu₀ : ∀ t ∈ uIcc 0 T, u t γ.inputIndex = u₀) :
    extractPathFlux γ (fun κ ↦ hardwareFlux σ W φ₀ S u κ T) =
      pathConstantInputSolution hσ hW u₀ (extractPathFlux γ φ₀) T := by
  let φ_γ : ℝ → EuclideanSpace ℝ (Fin (ℓ.val + 1)) :=
    fun t ↦ extractPathFlux γ (fun κ ↦ hardwareFlux σ W φ₀ S u κ t)
  have hV_meas := isLocallyBoundedMeasurable_hardwareVoltage
    hσ.continuous hW.continuous φ₀ hS_meas hu_meas
  have hφ_cont : Continuous φ_γ := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (ℓ.val + 1) ↦ ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun m ↦ ?_
    let κ : Fin L := ⟨m.val, by omega⟩
    have hprod := (hS_meas κ (γ.vertex ⟨m.val + 1, by omega⟩) (γ.vertex ⟨m.val, by omega⟩)).mul
      (hV_meas κ.castSucc (γ.vertex ⟨m.val, by omega⟩))
    exact (continuous_const.add
      (intervalIntegral.continuous_primitive (fun x y ↦ hprod.intervalIntegrable x y) 0)).congr
      fun t ↦ (hardwareFlux_apply σ W φ₀ S u κ t _ _).symm
  let ψ_coord : ℝ → Fin (ℓ.val + 1) → ℝ := fun t m ↦
    (φ_γ 0).ofLp m + ∫ r in (0 : ℝ)..t, pathFieldComponent σ W (φ_γ r) u₀ m
  let ψ : ℝ → EuclideanSpace ℝ (Fin (ℓ.val + 1)) := fun t ↦ WithLp.toLp 2 (ψ_coord t)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (pathVectorField σ W (φ_γ t) u₀) t := fun t ↦ by
    have hpi : HasDerivAt ψ_coord (pathFieldComponent σ W (φ_γ t) u₀) t := by
      rw [hasDerivAt_pi]; intro m
      have hg_cont : Continuous (fun r ↦ pathFieldComponent σ W (φ_γ r) u₀ m) :=
        (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.comp
          ((lipschitzWith_pathVectorField_const hσ hW ℓ.val u₀).continuous.comp hφ_cont)
      exact (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
        hg_cont.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
        hg_cont.continuousAt).const_add ((φ_γ 0).ofLp m)
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (ℓ.val + 1) ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
  have heqOn : EqOn ψ φ_γ (uIcc 0 T) := fun t ht ↦ by
    ext m
    have hred := (hardwareOnPath_eq_pathFieldComponent hS σ W φ₀ u m t).2.2
    have hint_eq : (∫ r in (0 : ℝ)..t, pathFieldComponent σ W (φ_γ r) (u r γ.inputIndex) m) =
        ∫ r in (0 : ℝ)..t, pathFieldComponent σ W (φ_γ r) u₀ m :=
      intervalIntegral.integral_congr fun r hr ↦ by rw [hu₀ r (uIcc_subset_uIcc_left ht hr)]
    change ψ_coord t m = (φ_γ t).ofLp m; rw [hred, hint_eq]
  have hcurve : IsIntegralCurveOn φ_γ (fun _ y ↦ pathVectorField σ W y u₀) (uIcc 0 T) :=
    fun t ht ↦ (hψ_deriv t).hasDerivWithinAt.congr (fun s hs ↦ (heqOn hs).symm) (heqOn ht).symm
  have h0 : φ_γ 0 = extractPathFlux γ φ₀ := by ext m; simp [φ_γ]
  have hflow := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
    (lipschitzWith_pathVectorField_const hσ hW ℓ.val u₀) hcurve Subset.rfl
  rwa [h0] at hflow

end Lemma2AndLemma3

end Papers.arxiv_2507_15324
