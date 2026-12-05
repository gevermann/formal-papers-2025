module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2505_15618.OpenSSEP
public import Papers.arxiv_2505_15618.TiltedFluctuation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Quantum Dot (`L = 1`) and Exact Open ASEP/SSEP Current Symmetries (`arXiv:2505.15618v1`)

Formalization of Sections 3.1 (left-boundary current indicator), 3.2, 3.3, and 4.3 (open SSEP
two-heat-bath specialization) of Bernard Derrida, *Lecture notes on large deviations in
non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms:

- **Section 3.1** (`\label{curernt indicator quantity}`, lines 418–434, 523–531):
  `ssepLeftCurrentInd`, `asepLeftTiltedGenerator`, `ssepLeftTiltedGenerator`, Metzler preservation,
  and coincidence with `tiltedMatrix (asepGenerator ...)` for `2 ≤ L` (vs `M₁`-only tilting at
  `L = 1`).
- **Section 3.2** (`\label{quantumdot}`, lines 486–561):
  `finOneBoolEquiv`, `2 × 2` generators `qdotLeftGen`, `qdotRightGen`, `qdotRightGenPrinted`,
  `qdotGen`, tilted matrices `qdotLeftTilted` and `qdotRightTilted`, trace/det/charpoly coincidence,
  closed-form discriminant `qdotDiscr` and largest eigenvalue `qdotCGF`, bridge
  `ssepCurrentCGF 1 α β γ δ = qdotCGF α β γ δ`, and Gallavotti–Cohen CGF and rate symmetries.
- **Sections 3.3 & 4.3** (`\label{fluc-thm-q}`,
  lines 562–596, 683–696): diagonal weight `asepGCWeight`, exact `2^L × 2^L` similarity of
  `asepLeftTiltedGenerator` and `NormedSpace.exp (t • asepLeftTiltedGenerator ...)` for all `L ≥ 1`,
  `asepCurrentCGF` and `ssepCurrentCGF` fluctuation theorems, and two-heat-bath SSEP rate
  identities.

## Formalization Notes

- In Section 3.2 (`main.tex`, `arXiv:2505.15618v1`, lines 517–521),
  the right-reservoir `2 × 2` matrix `M_2` in `M = M_1 + M_2` is printed with entry rate `γ` as
  `![![-β, γ], ![β, -γ]]` (`qdotRightGenPrinted β γ`) rather than `![![-β, δ], ![β, -δ]]`
  (`qdotRightGen β δ`), whereas the Master equation (lines 500–503) and tilted matrices `M_λ` and
  `\widehat{M}_λ` (lines 525–539) use `δ`. Whenever `γ ≠ δ`,
  `qdotLeftGen α γ + qdotRightGenPrinted β γ ≠ qdotGen α β γ δ`
  (`qdotLeftGen_add_qdotRightGenPrinted_ne`, `qdotLeftGen_add_qdotRightGenPrinted_example_ne`); the
  intended decomposition holds with `qdotRightGen β δ` (`qdotGen_eq_add`).
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

open Filter MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Matrix Topology ENNReal NNReal

/-! ### Section 3.1: Left-Boundary Current Indicator and Tilted Open ASEP/SSEP Generators -/

section LeftCurrentTilted

/-- Left-boundary particle-current indicator `q(c', c)` on `Fin L → Bool`. -/
noncomputable def ssepLeftCurrentInd (L : ℕ) [NeZero L] (c' c : Fin L → Bool) : ℝ :=
  if c' = setCoord c 0 true ∧ c 0 = false then 1
  else if c' = setCoord c 0 false ∧ c 0 = true then -1 else 0

theorem ssepLeftCurrentInd_def (L : ℕ) [NeZero L] (c' c : Fin L → Bool) :
    ssepLeftCurrentInd L c' c =
      if c' = setCoord c 0 true ∧ c 0 = false then 1
      else if c' = setCoord c 0 false ∧ c 0 = true then -1 else 0 := rfl

/-- `ssepLeftCurrentInd` vanishes on the diagonal `c' = c`. -/
@[simp, grind =]
theorem ssepLeftCurrentInd_diag (L : ℕ) [NeZero L] (c : Fin L → Bool) :
    ssepLeftCurrentInd L c c = 0 := by
  have h1 : ¬ (c = setCoord c 0 true ∧ c 0 = false) := fun ⟨heq, hc0⟩ ↦ by
    have h0 := congrFun heq 0; simp [hc0] at h0
  have h2 : ¬ (c = setCoord c 0 false ∧ c 0 = true) := fun ⟨heq, hc0⟩ ↦ by
    have h0 := congrFun heq 0; simp [hc0] at h0
  simp [ssepLeftCurrentInd_def, h1, h2]

theorem ssepLeftCurrentInd_enter (L : ℕ) [NeZero L] {c : Fin L → Bool} (hc : c 0 = false) :
    ssepLeftCurrentInd L (setCoord c 0 true) c = 1 := by simp [ssepLeftCurrentInd_def, hc]

theorem ssepLeftCurrentInd_exit (L : ℕ) [NeZero L] {c : Fin L → Bool} (hc : c 0 = true) :
    ssepLeftCurrentInd L (setCoord c 0 false) c = -1 := by simp [ssepLeftCurrentInd_def, hc]

private theorem setCoord_zero_true_iff (L : ℕ) [NeZero L] (c' c : Fin L → Bool) :
    (c' = setCoord c 0 true ∧ c 0 = false) ↔ (c = setCoord c' 0 false ∧ c' 0 = true) := by
  constructor <;> rintro ⟨rfl, hc0⟩ <;> refine ⟨funext fun j ↦ ?_, by simp⟩
  · by_cases hj : j = 0
    · subst hj; simp [hc0]
    · simp [setCoord_of_ne _ _ hj]
  · by_cases hj : j = 0
    · subst hj; simp [hc0]
    · simp [setCoord_of_ne _ _ hj]

/-- Transition-reversal antisymmetry of `ssepLeftCurrentInd`. -/
theorem ssepLeftCurrentInd_swap (L : ℕ) [NeZero L] (c' c : Fin L → Bool) :
    ssepLeftCurrentInd L c c' = -ssepLeftCurrentInd L c' c := by
  have hiff1 := setCoord_zero_true_iff L c' c
  have hiff2 := (setCoord_zero_true_iff L c c').symm
  rw [ssepLeftCurrentInd_def, ssepLeftCurrentInd_def]
  by_cases h1 : c' = setCoord c 0 true ∧ c 0 = false
  · have h2 : c = setCoord c' 0 false ∧ c' 0 = true := hiff1.mp h1
    have hn : ¬ (c = setCoord c' 0 true ∧ c' 0 = false) := fun h ↦ by simp [h2.2] at h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true h2),
      ite_eq_left_of_eq_true _ _ (eq_true h1)]
  · by_cases h2 : c' = setCoord c 0 false ∧ c 0 = true
    · have h3 : c = setCoord c' 0 true ∧ c' 0 = false := hiff2.mp h2
      rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2), neg_neg]
    · have hn1 : ¬ (c = setCoord c' 0 true ∧ c' 0 = false) := fun h ↦ h2 (hiff2.mpr h)
      have hn2 : ¬ (c = setCoord c' 0 false ∧ c' 0 = true) := fun h ↦ h1 (hiff1.mpr h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hn1),
        ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2), neg_zero]

/-- Left-boundary current-tilted open ASEP generator on `Fin L → Bool`. -/
noncomputable def asepLeftTiltedGenerator (L : ℕ) [NeZero L] (r α β γ δ lam : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  asepBulkGenerator L r + tiltedMatrix (ssepLeftGenerator L α γ) (ssepLeftCurrentInd L) lam +
    ssepRightGenerator L β δ

theorem asepLeftTiltedGenerator_def (L : ℕ) [NeZero L] (r α β γ δ lam : ℝ) :
    asepLeftTiltedGenerator L r α β γ δ lam =
      asepBulkGenerator L r + tiltedMatrix (ssepLeftGenerator L α γ) (ssepLeftCurrentInd L) lam +
        ssepRightGenerator L β δ := rfl

/-- Left-boundary current-tilted open SSEP generator (`r = 1`) on `Fin L → Bool`. -/
noncomputable def ssepLeftTiltedGenerator (L : ℕ) [NeZero L] (α β γ δ lam : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ := asepLeftTiltedGenerator L 1 α β γ δ lam

theorem ssepLeftTiltedGenerator_def (L : ℕ) [NeZero L] (α β γ δ lam : ℝ) :
    ssepLeftTiltedGenerator L α β γ δ lam = asepLeftTiltedGenerator L 1 α β γ δ lam := rfl

@[simp, grind =]
theorem asepLeftTiltedGenerator_zero (L : ℕ) [NeZero L] (r α β γ δ : ℝ) :
    asepLeftTiltedGenerator L r α β γ δ 0 = asepGenerator L r α β γ δ := by
  rw [asepLeftTiltedGenerator_def, tiltedMatrix_zero, asepGenerator_def]

@[simp, grind =]
theorem ssepLeftTiltedGenerator_zero (L : ℕ) [NeZero L] (α β γ δ : ℝ) :
    ssepLeftTiltedGenerator L α β γ δ 0 = ssepGenerator L α β γ δ :=
  asepLeftTiltedGenerator_zero L 1 α β γ δ

/-- `asepLeftTiltedGenerator` is Metzler whenever `0 ≤ r, α, β, γ, δ`. -/
theorem isMetzler_asepLeftTiltedGenerator (L : ℕ) [NeZero L] {r α β γ δ : ℝ}
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (lam : ℝ) :
    (asepLeftTiltedGenerator L r α β γ δ lam).IsMetzler :=
  ((isColMarkovGenerator_asepBulkGenerator L hr).1.add
    (isMetzler_tiltedMatrix (isColMarkovGenerator_ssepLeftGenerator L hα hγ).1
      (ssepLeftCurrentInd L) lam)).add (isColMarkovGenerator_ssepRightGenerator L hβ hδ).1

/-- `ssepLeftTiltedGenerator` is Metzler whenever `0 ≤ α, β, γ, δ`. -/
theorem isMetzler_ssepLeftTiltedGenerator (L : ℕ) [NeZero L] {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (lam : ℝ) :
    (ssepLeftTiltedGenerator L α β γ δ lam).IsMetzler :=
  isMetzler_asepLeftTiltedGenerator L zero_le_one hα hβ hγ hδ lam

private theorem ssepLeftCurrentInd_eq_zero_of_occCount_eq (L : ℕ) [NeZero L]
    {c' c : Fin L → Bool} (hocc : occCount c' = occCount c) : ssepLeftCurrentInd L c' c = 0 := by
  have h1 : ¬ (c' = setCoord c 0 true ∧ c 0 = false) := by
    rintro ⟨rfl, hc0⟩; linarith [occCount_setCoord_true hc0]
  have h2 : ¬ (c' = setCoord c 0 false ∧ c 0 = true) := by
    rintro ⟨rfl, hc0⟩; linarith [occCount_setCoord_false hc0]
  simp [ssepLeftCurrentInd_def, h1, h2]

/-- For `2 ≤ L`, left-boundary tilting coincides with tilting the full generator
`asepGenerator L r α β γ δ` by `ssepLeftCurrentInd L`. -/
theorem asepLeftTiltedGenerator_eq_tiltedMatrix {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (r α β γ δ lam : ℝ) :
    asepLeftTiltedGenerator L r α β γ δ lam =
      tiltedMatrix (asepGenerator L r α β γ δ) (ssepLeftCurrentInd L) lam := by
  let last : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  have hlast0 : last ≠ 0 := fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega
  ext c' c
  have hbulk : Real.exp (lam * ssepLeftCurrentInd L c' c) * asepBulkGenerator L r c' c =
      asepBulkGenerator L r c' c := by
    rw [asepBulkGenerator_def, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let i : Fin L := ⟨k.1, by omega⟩; let j : Fin L := ⟨k.1 + 1, by omega⟩
    by_cases hcc : c' = c
    · subst hcc; simp
    · by_cases hsw : c' = swapCoord i j c
      · rw [ssepLeftCurrentInd_eq_zero_of_occCount_eq L (by rw [hsw, occCount_swapCoord])]; simp
      · rw [asepBondGenerator_of_ne L r i j hcc hsw, mul_zero]
  have hright : Real.exp (lam * ssepLeftCurrentInd L c' c) * ssepRightGenerator L β δ c' c =
      ssepRightGenerator L β δ c' c := by
    by_cases hcc : c' = c
    · subst hcc; simp
    · by_cases hfl : c' = setCoord c last (!c last)
      · have hne (b : Bool) : c' ≠ setCoord c 0 b := fun hb ↦ by
          have hval := congrFun (hfl.symm.trans hb) last
          simp [setCoord_of_ne _ _ hlast0] at hval
        simp [ssepLeftCurrentInd_def, hne true, hne false]
      · rw [ssepRightGenerator_of_ne L β δ hcc hfl, mul_zero]
  simp only [asepLeftTiltedGenerator_def, asepGenerator_def, tiltedMatrix_apply, Matrix.add_apply]
  linarith [hbulk, hright]

/-- For `2 ≤ L`, `ssepLeftTiltedGenerator` equals `tiltedMatrix (ssepGenerator L α β γ δ)`. -/
theorem ssepLeftTiltedGenerator_eq_tiltedMatrix {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (α β γ δ lam : ℝ) :
    ssepLeftTiltedGenerator L α β γ δ lam =
      tiltedMatrix (ssepGenerator L α β γ δ) (ssepLeftCurrentInd L) lam :=
  asepLeftTiltedGenerator_eq_tiltedMatrix hL 1 α β γ δ lam

end LeftCurrentTilted

/-! ### Section 3.2: `L = 1` Quantum Dot, Erratum 1, Closed-Form CGF, and Symmetry -/

section QuantumDot

/-- Basis equivalence `(Fin 1 → Bool) ≃ Fin 2` mapping `(fun _ ↦ true) ↦ 0` (`P₁`, occupied) and
`(fun _ ↦ false) ↦ 1` (`P₀`, empty). -/
def finOneBoolEquiv : (Fin 1 → Bool) ≃ Fin 2 where
  toFun c := if c 0 then 0 else 1
  invFun i := if i = 0 then fun _ ↦ true else fun _ ↦ false
  left_inv c := by ext j; rw [Subsingleton.elim j 0]; cases hc : c 0 <;> simp [hc]
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =] theorem finOneBoolEquiv_true : finOneBoolEquiv (fun _ ↦ true) = 0 := rfl
@[simp, grind =] theorem finOneBoolEquiv_false : finOneBoolEquiv (fun _ ↦ false) = 1 := rfl
@[simp, grind =] theorem finOneBoolEquiv_symm_zero : finOneBoolEquiv.symm 0 = fun _ ↦ true := rfl
@[simp, grind =] theorem finOneBoolEquiv_symm_one : finOneBoolEquiv.symm 1 = fun _ ↦ false := rfl

/-- Left-reservoir `2 × 2` quantum-dot generator `M₁` in the `(occupied, empty)` basis. -/
def qdotLeftGen (α γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-γ, α], ![γ, -α]]
theorem qdotLeftGen_def (α γ : ℝ) : qdotLeftGen α γ = Matrix.of ![![-γ, α], ![γ, -α]] := rfl

/-- Right-reservoir `2 × 2` quantum-dot generator `M₂` in the `(occupied, empty)` basis. -/
def qdotRightGen (β δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-β, δ], ![β, -δ]]
theorem qdotRightGen_def (β δ : ℝ) : qdotRightGen β δ = Matrix.of ![![-β, δ], ![β, -δ]] := rfl

/-- Right-reservoir `2 × 2` matrix `M₂` as printed on lines 517–521 (`γ` in place of `δ`). -/
def qdotRightGenPrinted (β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-β, γ], ![β, -γ]]
theorem qdotRightGenPrinted_def (β γ : ℝ) :
    qdotRightGenPrinted β γ = Matrix.of ![![-β, γ], ![β, -γ]] := rfl

/-- Total `2 × 2` quantum-dot Markov generator `M` (`main.tex` lines 500–503). -/
def qdotGen (α β γ δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(β + γ), α + δ], ![β + γ, -(α + δ)]]
theorem qdotGen_def (α β γ δ : ℝ) :
    qdotGen α β γ δ = Matrix.of ![![-(β + γ), α + δ], ![β + γ, -(α + δ)]] := rfl

/-- Decomposition `M = M₁ + M₂` (`qdotGen = qdotLeftGen + qdotRightGen`). -/
theorem qdotGen_eq_add (α β γ δ : ℝ) :
    qdotGen α β γ δ = qdotLeftGen α γ + qdotRightGen β δ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qdotGen, qdotLeftGen, qdotRightGen] <;> ring

private theorem reindex_ssepSiteGenerator_one (rIn rOut : ℝ) :
    Matrix.reindex finOneBoolEquiv finOneBoolEquiv (ssepSiteGenerator 1 0 rIn rOut) =
      Matrix.of ![![-rOut, rIn], ![rOut, -rIn]] := by
  have hTF : (fun _ : Fin 1 ↦ true) = setCoord (fun _ ↦ false) 0 true := by
    ext j; rw [Subsingleton.elim j 0]; simp
  have hFT : (fun _ : Fin 1 ↦ false) = setCoord (fun _ ↦ true) 0 false := by
    ext j; rw [Subsingleton.elim j 0]; simp
  ext i j; fin_cases i <;> fin_cases j <;>
    dsimp [Matrix.reindex_apply, Matrix.submatrix_apply, finOneBoolEquiv]
  · simp [ssepSiteGenerator_diag]
  · rw [hTF]; simpa using ssepSiteGenerator_flip 1 0 rIn rOut (fun _ ↦ false)
  · rw [hFT]; simpa using ssepSiteGenerator_flip 1 0 rIn rOut (fun _ ↦ true)
  · simp [ssepSiteGenerator_diag]

theorem reindex_ssepLeftGenerator_one (α γ : ℝ) :
    Matrix.reindex finOneBoolEquiv finOneBoolEquiv (ssepLeftGenerator 1 α γ) = qdotLeftGen α γ :=
  reindex_ssepSiteGenerator_one α γ

theorem reindex_ssepRightGenerator_one (β δ : ℝ) :
    Matrix.reindex finOneBoolEquiv finOneBoolEquiv (ssepRightGenerator 1 β δ) = qdotRightGen β δ :=
  reindex_ssepSiteGenerator_one δ β

/-- `ssepGenerator 1 α β γ δ` reindexed along `finOneBoolEquiv` equals `qdotGen α β γ δ`. -/
theorem reindex_ssepGenerator_one (α β γ δ : ℝ) :
    Matrix.reindex finOneBoolEquiv finOneBoolEquiv (ssepGenerator 1 α β γ δ) =
      qdotGen α β γ δ := by
  have hbulk : ssepBulkGenerator 1 = 0 := by ext; simp [ssepBulkGenerator_eq_sum]
  rw [ssepGenerator_eq_add, hbulk, zero_add, qdotGen_eq_add, ← reindex_ssepLeftGenerator_one,
    ← reindex_ssepRightGenerator_one]
  ext i j; rfl

theorem isColMarkovGenerator_qdotGen {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    IsColMarkovGenerator (qdotGen α β γ δ) := by
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [qdotGen] at hij ⊢ <;> linarith
  · fin_cases j <;> simp [qdotGen, Fin.sum_univ_two]

/-- **Erratum 1 discrepancy (`arXiv:2505.15618v1`, lines 517–521)**: when `γ ≠ δ`,
`qdotLeftGen α γ + qdotRightGenPrinted β γ ≠ qdotGen α β γ δ`. -/
theorem qdotLeftGen_add_qdotRightGenPrinted_ne {α β γ δ : ℝ} (hγδ : γ ≠ δ) :
    qdotLeftGen α γ + qdotRightGenPrinted β γ ≠ qdotGen α β γ δ := by
  intro heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
  simp only [Matrix.add_apply, qdotLeftGen, qdotRightGenPrinted, qdotGen, Matrix.of_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  exact hγδ (by linarith)

/-- Concrete positive-rate counterexample `(α, β, γ, δ) = (1, 1, 2, 3)` for Erratum 1. -/
theorem qdotLeftGen_add_qdotRightGenPrinted_example_ne :
    qdotLeftGen 1 2 + qdotRightGenPrinted 1 2 ≠ qdotGen 1 1 2 3 :=
  qdotLeftGen_add_qdotRightGenPrinted_ne (by norm_num)

/-- Left-bath current-tilted `2 × 2` quantum-dot matrix `M_λ` (`main.tex` lines 525–529). -/
noncomputable def qdotLeftTilted (α β γ δ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(β + γ), α * Real.exp lam + δ], ![β + γ * Real.exp (-lam), -(α + δ)]]

theorem qdotLeftTilted_def (α β γ δ lam : ℝ) :
    qdotLeftTilted α β γ δ lam =
      Matrix.of ![![-(β + γ), α * Real.exp lam + δ], ![β + γ * Real.exp (-lam), -(α + δ)]] := rfl

/-- Right-bath current-tilted `2 × 2` quantum-dot matrix `\widehat{M}_λ` (lines 535–539). -/
noncomputable def qdotRightTilted (α β γ δ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(β + γ), α + δ * Real.exp (-lam)], ![β * Real.exp lam + γ, -(α + δ)]]

theorem qdotRightTilted_def (α β γ δ lam : ℝ) :
    qdotRightTilted α β γ δ lam =
      Matrix.of ![![-(β + γ), α + δ * Real.exp (-lam)], ![β * Real.exp lam + γ, -(α + δ)]] := rfl

/-- `ssepLeftTiltedGenerator 1 α β γ δ lam` reindexed along `finOneBoolEquiv` equals
`qdotLeftTilted α β γ δ lam`. -/
theorem reindex_ssepLeftTiltedGenerator_one (α β γ δ lam : ℝ) :
    Matrix.reindex finOneBoolEquiv finOneBoolEquiv (ssepLeftTiltedGenerator 1 α β γ δ lam) =
      qdotLeftTilted α β γ δ lam := by
  have hbulk : asepBulkGenerator 1 1 = 0 := by ext; simp [asepBulkGenerator_def]
  have hTF : (fun _ : Fin 1 ↦ true) = setCoord (fun _ ↦ false) 0 true := by
    ext j; rw [Subsingleton.elim j 0]; simp
  have hFT : (fun _ : Fin 1 ↦ false) = setCoord (fun _ ↦ true) 0 false := by
    ext j; rw [Subsingleton.elim j 0]; simp
  have htilt : Matrix.reindex finOneBoolEquiv finOneBoolEquiv
      (tiltedMatrix (ssepLeftGenerator 1 α γ) (ssepLeftCurrentInd 1) lam) =
      Matrix.of ![![-γ, α * Real.exp lam], ![γ * Real.exp (-lam), -α]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp [Matrix.reindex_apply, Matrix.submatrix_apply, finOneBoolEquiv, tiltedMatrix_apply]
    · simp [ssepLeftGenerator_diag]
    · rw [hTF, ssepLeftCurrentInd_enter 1 rfl,
        show setCoord (fun _ : Fin 1 ↦ false) 0 true =
          setCoord (fun _ ↦ false) 0 (!(fun _ : Fin 1 ↦ false) 0) from rfl, ssepLeftGenerator_flip]
      simp [mul_comm]
    · rw [hFT, ssepLeftCurrentInd_exit 1 rfl,
        show setCoord (fun _ : Fin 1 ↦ true) 0 false =
          setCoord (fun _ ↦ true) 0 (!(fun _ : Fin 1 ↦ true) 0) from rfl, ssepLeftGenerator_flip]
      simp [mul_comm]
    · simp [ssepLeftGenerator_diag]
  have hadd : Matrix.reindex finOneBoolEquiv finOneBoolEquiv
      (tiltedMatrix (ssepLeftGenerator 1 α γ) (ssepLeftCurrentInd 1) lam +
        ssepRightGenerator 1 β δ) =
      Matrix.reindex finOneBoolEquiv finOneBoolEquiv
        (tiltedMatrix (ssepLeftGenerator 1 α γ) (ssepLeftCurrentInd 1) lam) +
      Matrix.reindex finOneBoolEquiv finOneBoolEquiv (ssepRightGenerator 1 β δ) := by ext; rfl
  rw [ssepLeftTiltedGenerator_def, asepLeftTiltedGenerator_def, hbulk, zero_add, hadd, htilt,
    reindex_ssepRightGenerator_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [qdotLeftTilted, qdotRightGen] <;> ring

/-- At `L = 1` with `δ ≠ 0` and `lam ≠ 0`, `ssepLeftTiltedGenerator 1` strictly differs from
tilting the combined generator `ssepGenerator 1` (`main.tex` lines 523–531). -/
theorem ssepLeftTiltedGenerator_one_ne_tiltedMatrix {α β γ δ lam : ℝ}
    (hδ : δ ≠ 0) (hlam : lam ≠ 0) :
    ssepLeftTiltedGenerator 1 α β γ δ lam ≠
      tiltedMatrix (ssepGenerator 1 α β γ δ) (ssepLeftCurrentInd 1) lam := by
  intro heq
  have hTF : (fun _ : Fin 1 ↦ true) = setCoord (fun _ ↦ false) 0 true := by
    ext j; rw [Subsingleton.elim j 0]; simp
  have hval := congrArg (fun M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ ↦
    M (fun _ ↦ true) (fun _ ↦ false)) heq
  have hlhs : ssepLeftTiltedGenerator 1 α β γ δ lam (fun _ ↦ true) (fun _ ↦ false) =
      α * Real.exp lam + δ := by
    simpa [qdotLeftTilted] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
      (reindex_ssepLeftTiltedGenerator_one α β γ δ lam)
  have hgen : ssepGenerator 1 α β γ δ (fun _ ↦ true) (fun _ ↦ false) = α + δ := by
    simpa [qdotGen] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
      (reindex_ssepGenerator_one α β γ δ)
  have hrhs : tiltedMatrix (ssepGenerator 1 α β γ δ) (ssepLeftCurrentInd 1) lam
      (fun _ ↦ true) (fun _ ↦ false) = Real.exp lam * (α + δ) := by
    rw [tiltedMatrix_apply, hgen]
    conv_lhs => arg 1; arg 1; arg 2; rw [hTF]
    rw [ssepLeftCurrentInd_enter 1 rfl, mul_one]
  rw [hlhs, hrhs] at hval
  have hexp : Real.exp lam = Real.exp 0 := by
    rw [Real.exp_zero]; exact mul_right_cancel₀ hδ (by linarith)
  exact hlam (Real.exp_injective hexp)

theorem trace_qdotLeftTilted (α β γ δ lam : ℝ) :
    (qdotLeftTilted α β γ δ lam).trace = -(α + β + γ + δ) := by
  simp [Matrix.trace, Fin.sum_univ_two, qdotLeftTilted]; ring

theorem trace_qdotRightTilted (α β γ δ lam : ℝ) :
    (qdotRightTilted α β γ δ lam).trace = -(α + β + γ + δ) := by
  simp [Matrix.trace, Fin.sum_univ_two, qdotRightTilted]; ring

/-- `qdotLeftTilted` and `qdotRightTilted` have the same trace (`main.tex` line 541). -/
theorem trace_qdotLeftTilted_eq_qdotRightTilted (α β γ δ lam : ℝ) :
    (qdotLeftTilted α β γ δ lam).trace = (qdotRightTilted α β γ δ lam).trace := by
  rw [trace_qdotLeftTilted, trace_qdotRightTilted]

theorem det_qdotLeftTilted (α β γ δ lam : ℝ) :
    (qdotLeftTilted α β γ δ lam).det =
      -(1 - Real.exp (-lam)) * (α * β * Real.exp lam - γ * δ) := by
  have hexp : Real.exp lam * Real.exp (-lam) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Matrix.det_fin_two]
  simp only [qdotLeftTilted, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  calc -(β + γ) * -(α + δ) - (α * Real.exp lam + δ) * (β + γ * Real.exp (-lam))
      = α * β + γ * δ - α * β * Real.exp lam - γ * δ * Real.exp (-lam) +
          α * γ * (1 - Real.exp lam * Real.exp (-lam)) := by ring
    _ = -(1 - Real.exp (-lam)) * (α * β * Real.exp lam - γ * δ) +
          (α * β + α * γ) * (1 - Real.exp lam * Real.exp (-lam)) := by ring
    _ = -(1 - Real.exp (-lam)) * (α * β * Real.exp lam - γ * δ) := by rw [hexp]; ring

theorem det_qdotRightTilted (α β γ δ lam : ℝ) :
    (qdotRightTilted α β γ δ lam).det =
      -(1 - Real.exp (-lam)) * (α * β * Real.exp lam - γ * δ) := by
  have hexp : Real.exp lam * Real.exp (-lam) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Matrix.det_fin_two]
  simp only [qdotRightTilted, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  calc -(β + γ) * -(α + δ) - (α + δ * Real.exp (-lam)) * (β * Real.exp lam + γ)
      = -(1 - Real.exp (-lam)) * (α * β * Real.exp lam - γ * δ) +
          (α * β + β * δ) * (1 - Real.exp lam * Real.exp (-lam)) := by ring
    _ = -(1 - Real.exp (-lam)) * (α * β * Real.exp lam - γ * δ) := by rw [hexp]; ring

/-- `qdotLeftTilted` and `qdotRightTilted` have the same determinant (`main.tex` line 541). -/
theorem det_qdotLeftTilted_eq_qdotRightTilted (α β γ δ lam : ℝ) :
    (qdotLeftTilted α β γ δ lam).det = (qdotRightTilted α β γ δ lam).det := by
  rw [det_qdotLeftTilted, det_qdotRightTilted]

/-- `qdotLeftTilted` and `qdotRightTilted` have the same characteristic polynomial. -/
theorem charpoly_qdotLeftTilted_eq_qdotRightTilted (α β γ δ lam : ℝ) :
    (qdotLeftTilted α β γ δ lam).charpoly = (qdotRightTilted α β γ δ lam).charpoly := by
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two,
    trace_qdotLeftTilted_eq_qdotRightTilted, det_qdotLeftTilted_eq_qdotRightTilted]

/-- Discriminant of the `L = 1` quantum-dot tilted generator (`\label{mu-qdot}`, line 559). -/
noncomputable def qdotDiscr (α β γ δ lam : ℝ) : ℝ :=
  (α + β + γ + δ) ^ 2 + 4 * (1 - Real.exp (-lam)) * (α * β * Real.exp lam - γ * δ)

theorem qdotDiscr_def (α β γ δ lam : ℝ) :
    qdotDiscr α β γ δ lam =
      (α + β + γ + δ) ^ 2 + 4 * (1 - Real.exp (-lam)) * (α * β * Real.exp lam - γ * δ) := rfl

/-- Closed-form scaled CGF `μ(λ)` of the `L = 1` quantum dot (`\label{mu-qdot}`, line 559). -/
noncomputable def qdotCGF (α β γ δ lam : ℝ) : ℝ :=
  (Real.sqrt (qdotDiscr α β γ δ lam) - (α + β + γ + δ)) / 2

theorem qdotCGF_def (α β γ δ lam : ℝ) :
    qdotCGF α β γ δ lam = (Real.sqrt (qdotDiscr α β γ δ lam) - (α + β + γ + δ)) / 2 := rfl

theorem qdotDiscr_eq_sq_add (α β γ δ lam : ℝ) :
    qdotDiscr α β γ δ lam =
      ((α + δ) - (β + γ)) ^ 2 + 4 * (α * Real.exp lam + δ) * (β + γ * Real.exp (-lam)) := by
  have hexp : Real.exp lam * Real.exp (-lam) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [qdotDiscr_def]
  calc (α + β + γ + δ) ^ 2 + 4 * (1 - Real.exp (-lam)) * (α * β * Real.exp lam - γ * δ)
      = ((α + δ) - (β + γ)) ^ 2 + 4 * (α * Real.exp lam + δ) * (β + γ * Real.exp (-lam)) +
          4 * (α * β + α * γ) * (1 - Real.exp lam * Real.exp (-lam)) := by ring
    _ = ((α + δ) - (β + γ)) ^ 2 + 4 * (α * Real.exp lam + δ) * (β + γ * Real.exp (-lam)) := by
          rw [hexp]; ring

theorem qdotDiscr_nonneg {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (lam : ℝ) :
    0 ≤ qdotDiscr α β γ δ lam := by
  rw [qdotDiscr_eq_sq_add]
  have h1 : 0 ≤ α * Real.exp lam + δ := add_nonneg (mul_nonneg hα (Real.exp_pos _).le) hδ
  have h2 : 0 ≤ β + γ * Real.exp (-lam) := add_nonneg hβ (mul_nonneg hγ (Real.exp_pos _).le)
  nlinarith [sq_nonneg ((α + δ) - (β + γ)), mul_nonneg h1 h2]

/-- `qdotDiscr` is strictly positive whenever `0 < α, β, γ, δ`. -/
theorem qdotDiscr_pos {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (lam : ℝ) :
    0 < qdotDiscr α β γ δ lam := by
  rw [qdotDiscr_eq_sq_add]
  have h1 : 0 < α * Real.exp lam + δ := add_pos (mul_pos hα (Real.exp_pos _)) hδ
  have h2 : 0 < β + γ * Real.exp (-lam) := add_pos hβ (mul_pos hγ (Real.exp_pos _))
  nlinarith [sq_nonneg ((α + δ) - (β + γ)), mul_pos h1 h2]

/-- At `lam = 0`, `qdotCGF α β γ δ 0 = 0` whenever `0 ≤ α + β + γ + δ`. -/
theorem qdotCGF_zero {α β γ δ : ℝ} (hsum : 0 ≤ α + β + γ + δ) :
    qdotCGF α β γ δ 0 = 0 := by simp [qdotCGF_def, qdotDiscr_def, Real.sqrt_sq hsum]

private theorem eval_charpoly_qdotLeftTilted (α β γ δ lam μ : ℝ) :
    (qdotLeftTilted α β γ δ lam).charpoly.eval μ =
      (μ + (α + β + γ + δ) / 2) ^ 2 - qdotDiscr α β γ δ lam / 4 := by
  rw [Matrix.charpoly_fin_two]
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C,
    trace_qdotLeftTilted, det_qdotLeftTilted, qdotDiscr_def]
  ring

/-- `qdotCGF α β γ δ lam` is a real root of `(qdotLeftTilted α β γ δ lam).charpoly`. -/
theorem isRoot_charpoly_qdotLeftTilted {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (lam : ℝ) :
    (qdotLeftTilted α β γ δ lam).charpoly.IsRoot (qdotCGF α β γ δ lam) := by
  rw [Polynomial.IsRoot.def, eval_charpoly_qdotLeftTilted, qdotCGF_def]
  linarith [Real.sq_sqrt (qdotDiscr_nonneg hα hβ hγ hδ lam)]

/-- `qdotCGF α β γ δ lam` is a real root of `(qdotRightTilted α β γ δ lam).charpoly`. -/
theorem isRoot_charpoly_qdotRightTilted {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (lam : ℝ) :
    (qdotRightTilted α β γ δ lam).charpoly.IsRoot (qdotCGF α β γ δ lam) := by
  rw [← charpoly_qdotLeftTilted_eq_qdotRightTilted]
  exact isRoot_charpoly_qdotLeftTilted hα hβ hγ hδ lam

/-- `qdotCGF α β γ δ lam` dominates every real root of `(qdotLeftTilted α β γ δ lam).charpoly`. -/
theorem le_qdotCGF_of_isRoot_charpoly_qdotLeftTilted {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) {lam μ : ℝ}
    (hroot : (qdotLeftTilted α β γ δ lam).charpoly.IsRoot μ) :
    μ ≤ qdotCGF α β γ δ lam := by
  rw [Polynomial.IsRoot.def, eval_charpoly_qdotLeftTilted] at hroot
  have hsq : (μ + (α + β + γ + δ) / 2) ^ 2 = (Real.sqrt (qdotDiscr α β γ δ lam) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (qdotDiscr_nonneg hα hβ hγ hδ lam)]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq <;> rw [qdotCGF_def]
  · linarith
  · linarith [Real.sqrt_nonneg (qdotDiscr α β γ δ lam)]

theorem det_qdotLeftTilted_eq_of_exp_eq {α β γ δ lam lam' : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hexp : Real.exp lam' = (γ * δ / (α * β)) * Real.exp (-lam)) :
    (qdotLeftTilted α β γ δ lam).det = (qdotLeftTilted α β γ δ lam').det := by
  have hn : Real.exp (-lam') = (α * β / (γ * δ)) * Real.exp lam := by
    rw [Real.exp_neg, hexp, mul_inv, inv_div, ← Real.exp_neg, neg_neg]
  rw [det_qdotLeftTilted, det_qdotLeftTilted, hexp, hn]
  field_simp [(mul_pos hα hβ).ne', (mul_pos hγ hδ).ne']; ring

/-- **Quantum-dot Gallavotti–Cohen CGF symmetry** (`\label{symetry}`, line 548). -/
theorem qdotCGF_symm_of_exp_eq {α β γ δ lam lam' : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hexp : Real.exp lam' = (γ * δ / (α * β)) * Real.exp (-lam)) :
    qdotCGF α β γ δ lam = qdotCGF α β γ δ lam' := by
  have hdet := det_qdotLeftTilted_eq_of_exp_eq hα hβ hγ hδ hexp
  rw [det_qdotLeftTilted, det_qdotLeftTilted] at hdet
  have hdisc : qdotDiscr α β γ δ lam = qdotDiscr α β γ δ lam' := by
    rw [qdotDiscr_def, qdotDiscr_def]; linarith
  rw [qdotCGF_def, qdotCGF_def, hdisc]

theorem qdotCGF_symm {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (lam : ℝ) :
    qdotCGF α β γ δ lam = qdotCGF α β γ δ (-lam - Real.log ((α * β) / (γ * δ))) := by
  refine qdotCGF_symm_of_exp_eq hα hβ hγ hδ ?_
  rw [Real.exp_sub, Real.exp_log (div_pos (mul_pos hα hβ) (mul_pos hγ hδ))]
  field_simp [hα.ne', hβ.ne', hγ.ne', hδ.ne']

/-- **Extended-real current rate symmetry for `qdotCGF`** (`\label{fluc-thm-q}`, line 572). -/
theorem currentRateEReal_qdotCGF_neg {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (q : ℝ) :
    currentRateEReal (qdotCGF α β γ δ) (-q) =
      currentRateEReal (qdotCGF α β γ δ) q +
        ((q * Real.log ((α * β) / (γ * δ)) : ℝ) : EReal) := by
  rw [currentRateEReal_neg_eq_add (qdotCGF_symm hα hβ hγ hδ) q, mul_comm]

/-- **Real current rate symmetry for `qdotCGF`** (`\label{fluc-thm-q}`, line 572). -/
theorem currentRate_qdotCGF_neg {α β γ δ q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * q - qdotCGF α β γ δ lam)) :
    currentRate (qdotCGF α β γ δ) (-q) =
      currentRate (qdotCGF α β γ δ) q + q * Real.log ((α * β) / (γ * δ)) := by
  rw [currentRate_neg_eq_add (qdotCGF_symm hα hβ hγ hδ) hbdd, mul_comm]

end QuantumDot

/-! ### Sections 3.3 & 4.3: Exact `2^L × 2^L` Open ASEP/SSEP Gallavotti–Cohen Similarity -/

section OpenASEPFluctuation

/-- Diagonal Gallavotti–Cohen conjugation weight on `Fin L → Bool`. -/
noncomputable def asepGCWeight (L : ℕ) (r β δ : ℝ) (c : Fin L → Bool) : ℝ :=
  Real.exp (occCount c * Real.log ((δ / β) * r ^ (L - 1)) - posMoment c * Real.log r)

theorem asepGCWeight_def (L : ℕ) (r β δ : ℝ) (c : Fin L → Bool) :
    asepGCWeight L r β δ c =
      Real.exp (occCount c * Real.log ((δ / β) * r ^ (L - 1)) - posMoment c * Real.log r) := rfl

theorem asepGCWeight_pos (L : ℕ) (r β δ : ℝ) (c : Fin L → Bool) :
    0 < asepGCWeight L r β δ c := Real.exp_pos _

private theorem asepGCWeight_eq_mul (L : ℕ) (r β δ : ℝ) (c a : Fin L → Bool) :
    asepGCWeight L r β δ c =
      Real.exp ((occCount c - occCount a) * Real.log ((δ / β) * r ^ (L - 1)) -
        (posMoment c - posMoment a) * Real.log r) * asepGCWeight L r β δ a := by
  rw [asepGCWeight_def, asepGCWeight_def, ← Real.exp_add]; congr 1; ring

/-- Equivalence between multiplicative (`main.tex` line 587) and additive involution forms of
`lam'` for the open ASEP. -/
theorem exp_eq_asepGC_iff (L : ℕ) {r α β γ δ : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (lam lam' : ℝ) :
    Real.exp lam' = r ^ (L - 1) * (γ * δ / (α * β)) * Real.exp (-lam) ↔
      lam' = -lam - (Real.log ((α * β) / (γ * δ)) - ((L - 1 : ℕ) : ℝ) * Real.log r) := by
  have hrhs : Real.exp (-lam - (Real.log ((α * β) / (γ * δ)) - ((L - 1 : ℕ) : ℝ) * Real.log r)) =
      r ^ (L - 1) * (γ * δ / (α * β)) * Real.exp (-lam) := by
    rw [show -lam - (Real.log ((α * β) / (γ * δ)) - ((L - 1 : ℕ) : ℝ) * Real.log r) =
      ((L - 1 : ℕ) : ℝ) * Real.log r + (-Real.log ((α * β) / (γ * δ))) + (-lam) by ring,
      Real.exp_add, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hr _), Real.exp_neg,
      Real.exp_log (div_pos (mul_pos hα hβ) (mul_pos hγ hδ)), inv_div]
  rw [← hrhs, Real.exp_eq_exp]

private theorem asepBondGenerator_mul_asepGCWeight (L : ℕ) {r : ℝ} (hr : 0 < r) (β δ : ℝ)
    (k : Fin (L - 1)) (c' c : Fin L → Bool) :
    let i : Fin L := ⟨k.1, by omega⟩; let j : Fin L := ⟨k.1 + 1, by omega⟩
    asepBondGenerator L r i j c' c * asepGCWeight L r β δ c =
      asepBondGenerator L r i j c c' * asepGCWeight L r β δ c' := by
  intro i j
  have hhop {a b : Fin L → Bool} (hab : b = swapCoord i j a) (ha : a i = true) (hb0 : a j = false) :
      asepBondGenerator L r i j b a * asepGCWeight L r β δ a =
        asepBondGenerator L r i j a b * asepGCWeight L r β δ b := by
    have hba : a = swapCoord i j b := by rw [hab, swapCoord_swapCoord]
    have h1 : asepBondGenerator L r i j b a = 1 := by
      rw [hab]; exact asepBondGenerator_swap_of_true_false L r i j ha hb0
    have h2 : asepBondGenerator L r i j a b = r := by
      rw [hba]
      exact asepBondGenerator_swap_of_false_true L r i j
        (by rw [hab, swapCoord_left]; exact hb0) (by rw [hab, swapCoord_right]; exact ha)
    have hocc : occCount b = occCount a := by rw [hab, occCount_swapCoord]
    have hpos : posMoment b = posMoment a + 1 := by
      rw [hab]; exact posMoment_swapCoord_succ k ha hb0
    have hw : asepGCWeight L r β δ a = r * asepGCWeight L r β δ b := by
      rw [asepGCWeight_eq_mul L r β δ a b, hocc, hpos,
        show (occCount a - occCount a) * Real.log ((δ / β) * r ^ (L - 1)) -
          (posMoment a - (posMoment a + 1)) * Real.log r = Real.log r by ring, Real.exp_log hr]
    rw [h1, h2, hw, one_mul]
  by_cases hcc' : c' = c
  · subst hcc'; rfl
  · by_cases hsw : c' = swapCoord i j c
    · cases hci : c i <;> cases hcj : c j
      · rw [asepBondGenerator_of_eq L r i j (hci.trans hcj.symm),
          asepBondGenerator_of_eq L r i j (by rw [hsw, swapCoord_left, swapCoord_right, hci, hcj]),
          zero_mul, zero_mul]
      · exact (hhop (by rw [hsw, swapCoord_swapCoord])
          (by rw [hsw, swapCoord_left]; exact hcj) (by rw [hsw, swapCoord_right]; exact hci)).symm
      · exact hhop hsw hci hcj
      · rw [asepBondGenerator_of_eq L r i j (hci.trans hcj.symm),
          asepBondGenerator_of_eq L r i j (by rw [hsw, swapCoord_left, swapCoord_right, hci, hcj]),
          zero_mul, zero_mul]
    · rw [asepBondGenerator_of_ne L r i j hcc' hsw,
        asepBondGenerator_of_ne L r i j (Ne.symm hcc')
          (fun h ↦ hsw (by rw [h, swapCoord_swapCoord])), zero_mul, zero_mul]

private theorem ssepRightGenerator_mul_asepGCWeight (L : ℕ) [NeZero L] {r β δ : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hδ : 0 < δ) (c' c : Fin L → Bool) :
    ssepRightGenerator L β δ c' c * asepGCWeight L r β δ c =
      ssepRightGenerator L β δ c c' * asepGCWeight L r β δ c' := by
  let last : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  have hflip_inv {a b : Fin L → Bool} (h : b = setCoord a last (!a last)) :
      a = setCoord b last (!b last) := by
    ext j; by_cases hj : j = last <;> simp [hj, h, setCoord_of_ne]
  have hstep {a b : Fin L → Bool} (hb : b = setCoord a last (!a last)) (ha : a last = false) :
      ssepRightGenerator L β δ b a * asepGCWeight L r β δ a =
        ssepRightGenerator L β δ a b * asepGCWeight L r β δ b := by
    have h1 : ssepRightGenerator L β δ b a = δ := by
      rw [hb]; simpa [last, ha] using ssepRightGenerator_flip L β δ a
    have h2 : ssepRightGenerator L β δ a b = β := by
      conv_lhs => rw [hflip_inv hb]
      simpa [last, hb, ha] using ssepRightGenerator_flip L β δ b
    have hocc : occCount b = occCount a + 1 := by rw [hb, ha]; exact occCount_setCoord_true ha
    have hpos : posMoment b = posMoment a + (L - 1 : ℝ) := by
      rw [hb, ha]; exact posMoment_setCoord_last_true ha
    have hcast : ((L - 1 : ℕ) : ℝ) = (L - 1 : ℝ) := by rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
    have hlog : Real.log ((δ / β) * r ^ (L - 1)) =
        Real.log (δ / β) + (L - 1 : ℝ) * Real.log r := by
      rw [Real.log_mul (div_pos hδ hβ).ne' (pow_pos hr _).ne', Real.log_pow, hcast]
    have hw : asepGCWeight L r β δ b = (δ / β) * asepGCWeight L r β δ a := by
      rw [asepGCWeight_eq_mul L r β δ b a, hocc, hpos, hlog,
        show (occCount a + 1 - occCount a) * (Real.log (δ / β) + (L - 1 : ℝ) * Real.log r) -
          (posMoment a + (L - 1 : ℝ) - posMoment a) * Real.log r = Real.log (δ / β) by ring,
        Real.exp_log (div_pos hδ hβ)]
    rw [h1, h2, hw]; field_simp [hβ.ne']
  by_cases hcc' : c' = c
  · subst hcc'; rfl
  · by_cases hfl : c' = setCoord c last (!c last)
    · cases hcl : c last
      · exact hstep hfl hcl
      · exact (hstep (hflip_inv hfl) (by simp [hfl, hcl])).symm
    · rw [ssepRightGenerator_of_ne L β δ hcc' hfl,
        ssepRightGenerator_of_ne L β δ (Ne.symm hcc') (fun h ↦ hfl (hflip_inv h)),
        zero_mul, zero_mul]

private theorem tilted_ssepLeftGenerator_mul_asepGCWeight (L : ℕ) [NeZero L]
    {r α β γ δ lam lam' : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hexp : Real.exp lam' = r ^ (L - 1) * (γ * δ / (α * β)) * Real.exp (-lam))
    (c' c : Fin L → Bool) :
    tiltedMatrix (ssepLeftGenerator L α γ) (ssepLeftCurrentInd L) lam c' c *
        asepGCWeight L r β δ c =
      tiltedMatrix (ssepLeftGenerator L α γ) (ssepLeftCurrentInd L) lam' c c' *
        asepGCWeight L r β δ c' := by
  have hflip_inv {a b : Fin L → Bool} (h : b = setCoord a 0 (!a 0)) :
      a = setCoord b 0 (!b 0) := by
    ext j; by_cases hj : j = 0 <;> simp [hj, h, setCoord_of_ne]
  have hstep {u v : ℝ} (huv : Real.exp v = r ^ (L - 1) * (γ * δ / (α * β)) * Real.exp (-u))
      {a b : Fin L → Bool} (hb : b = setCoord a 0 (!a 0)) (ha : a 0 = false) :
      tiltedMatrix (ssepLeftGenerator L α γ) (ssepLeftCurrentInd L) u b a *
          asepGCWeight L r β δ a =
        tiltedMatrix (ssepLeftGenerator L α γ) (ssepLeftCurrentInd L) v a b *
          asepGCWeight L r β δ b := by
    have hb0 : b 0 = true := by simp [hb, ha]
    have hq1 : ssepLeftCurrentInd L b a = 1 := by rw [hb, ha]; exact ssepLeftCurrentInd_enter L ha
    have hq2 : ssepLeftCurrentInd L a b = -1 := by
      conv_lhs => rw [hflip_inv hb]
      simpa [hb0] using ssepLeftCurrentInd_exit L hb0
    have hm1 : ssepLeftGenerator L α γ b a = α := by
      rw [hb]; simpa [ha] using ssepLeftGenerator_flip L α γ a
    have hm2 : ssepLeftGenerator L α γ a b = γ := by
      conv_lhs => rw [hflip_inv hb]
      simpa [hb0] using ssepLeftGenerator_flip L α γ b
    have hw : asepGCWeight L r β δ b = ((δ / β) * r ^ (L - 1)) * asepGCWeight L r β δ a := by
      rw [asepGCWeight_eq_mul L r β δ b a, show occCount b = occCount a + 1 by
          rw [hb, ha]; exact occCount_setCoord_true ha,
        show posMoment b = posMoment a by rw [hb, posMoment_setCoord_zero],
        show (occCount a + 1 - occCount a) * Real.log ((δ / β) * r ^ (L - 1)) -
          (posMoment a - posMoment a) * Real.log r = Real.log ((δ / β) * r ^ (L - 1)) by ring,
        Real.exp_log (mul_pos (div_pos hδ hβ) (pow_pos hr _))]
    rw [tiltedMatrix_apply, tiltedMatrix_apply, hq1, hq2, hm1, hm2, hw, mul_one, mul_neg_one,
      Real.exp_neg, huv, Real.exp_neg]
    field_simp [hα.ne', hβ.ne', hγ.ne', hδ.ne', (pow_pos hr (L - 1)).ne', (Real.exp_pos u).ne']
  by_cases hcc' : c' = c
  · subst hcc'; simp
  · by_cases hfl : c' = setCoord c 0 (!c 0)
    · cases hc0 : c 0
      · exact hstep hexp hfl hc0
      · have hexp_symm : Real.exp lam = r ^ (L - 1) * (γ * δ / (α * β)) * Real.exp (-lam') := by
          rw [Real.exp_neg, hexp, Real.exp_neg]
          field_simp [hα.ne', hβ.ne', hγ.ne', hδ.ne', (pow_pos hr (L - 1)).ne',
            (Real.exp_pos lam).ne']
        exact (hstep hexp_symm (hflip_inv hfl) (by simp [hfl, hc0])).symm
    · simp [tiltedMatrix_apply, ssepLeftGenerator_of_ne L α γ hcc' hfl,
        ssepLeftGenerator_of_ne L α γ (Ne.symm hcc') (fun h ↦ hfl (hflip_inv h))]

/-- **Entrywise Gallavotti–Cohen conjugation for `asepLeftTiltedGenerator`** across all `L ≥ 1`. -/
theorem asepLeftTiltedGenerator_mul_asepGCWeight (L : ℕ) [NeZero L] {r α β γ δ lam lam' : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hlam : lam' = -lam - (Real.log ((α * β) / (γ * δ)) - ((L - 1 : ℕ) : ℝ) * Real.log r))
    (c' c : Fin L → Bool) :
    asepLeftTiltedGenerator L r α β γ δ lam c' c * asepGCWeight L r β δ c =
      asepLeftTiltedGenerator L r α β γ δ lam' c c' * asepGCWeight L r β δ c' := by
  have hexp := (exp_eq_asepGC_iff L hr hα hβ hγ hδ lam lam').mpr hlam
  have hbulk : asepBulkGenerator L r c' c * asepGCWeight L r β δ c =
      asepBulkGenerator L r c c' * asepGCWeight L r β δ c' := by
    simp only [asepBulkGenerator_def, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ asepBondGenerator_mul_asepGCWeight L hr β δ k c' c
  simp only [asepLeftTiltedGenerator_def, Matrix.add_apply, add_mul]
  rw [hbulk, tilted_ssepLeftGenerator_mul_asepGCWeight L hr hα hβ hγ hδ hexp c' c,
    ssepRightGenerator_mul_asepGCWeight L hr hβ hδ c' c]

/-- **Matrix diagonal Gallavotti–Cohen similarity for `asepLeftTiltedGenerator`** across all
`L ≥ 1`. -/
theorem asepLeftTiltedGenerator_diagonal_conj (L : ℕ) [NeZero L] {r α β γ δ lam lam' : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hlam : lam' = -lam - (Real.log ((α * β) / (γ * δ)) - ((L - 1 : ℕ) : ℝ) * Real.log r)) :
    Matrix.diagonal (fun c ↦ (asepGCWeight L r β δ c)⁻¹) *
        asepLeftTiltedGenerator L r α β γ δ lam *
        Matrix.diagonal (asepGCWeight L r β δ) =
      (asepLeftTiltedGenerator L r α β γ δ lam')ᵀ := by
  ext c' c
  have hw : asepGCWeight L r β δ c' ≠ 0 := (asepGCWeight_pos L r β δ c').ne'
  have hstep := asepLeftTiltedGenerator_mul_asepGCWeight L hr hα hβ hγ hδ hlam c' c
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  rw [mul_assoc, hstep]
  field_simp [hw]

private theorem charpoly_conj_of_mul_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} (hQP : Q * P = 1) (A : Matrix S S ℝ) :
    (P * A * Q).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

private theorem perronRoot_eq_of_charpoly_eq {S : Type*} [Fintype S] [DecidableEq S]
    {A B : Matrix S S ℝ} (h : A.charpoly = B.charpoly) :
    Matrix.perronRoot A = Matrix.perronRoot B := by
  have hmap (M : Matrix S S ℝ) : M.map Complex.ofReal = M.map Complex.ofRealHom := rfl
  have hspec : spectrum ℂ (A.map Complex.ofReal) = spectrum ℂ (B.map Complex.ofReal) := by
    ext z
    rw [hmap A, hmap B, Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Matrix.charpoly_map, h]
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspec]

private theorem diagonal_asepGCWeight_mul_inv (L : ℕ) (r β δ : ℝ) :
    Matrix.diagonal (asepGCWeight L r β δ) *
      Matrix.diagonal (fun c ↦ (asepGCWeight L r β δ c)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext c' c
  by_cases h : c' = c
  · subst h; simp [(asepGCWeight_pos L r β δ _).ne']
  · simp [h]

private theorem inv_diagonal_asepGCWeight_mul (L : ℕ) (r β δ : ℝ) :
    Matrix.diagonal (fun c ↦ (asepGCWeight L r β δ c)⁻¹) *
      Matrix.diagonal (asepGCWeight L r β δ) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext c' c
  by_cases h : c' = c
  · subst h; simp [(asepGCWeight_pos L r β δ _).ne']
  · simp [h]

/-- **Characteristic polynomial symmetry of `asepLeftTiltedGenerator`** across all `L ≥ 1`. -/
theorem charpoly_asepLeftTiltedGenerator_eq (L : ℕ) [NeZero L] {r α β γ δ lam lam' : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hlam : lam' = -lam - (Real.log ((α * β) / (γ * δ)) - ((L - 1 : ℕ) : ℝ) * Real.log r)) :
    (asepLeftTiltedGenerator L r α β γ δ lam).charpoly =
      (asepLeftTiltedGenerator L r α β γ δ lam').charpoly := by
  rw [← Matrix.charpoly_transpose (asepLeftTiltedGenerator L r α β γ δ lam'),
    ← asepLeftTiltedGenerator_diagonal_conj L hr hα hβ hγ hδ hlam,
    charpoly_conj_of_mul_eq_one (diagonal_asepGCWeight_mul_inv L r β δ)]

/-- **Matrix-exponential Gallavotti–Cohen conjugation** across all `L ≥ 1` and `t : ℝ`. -/
theorem exp_smul_asepLeftTiltedGenerator_diagonal_conj (L : ℕ) [NeZero L]
    {r α β γ δ lam lam' : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hlam : lam' = -lam - (Real.log ((α * β) / (γ * δ)) - ((L - 1 : ℕ) : ℝ) * Real.log r))
    (t : ℝ) :
    Matrix.diagonal (fun c ↦ (asepGCWeight L r β δ c)⁻¹) *
        NormedSpace.exp (t • asepLeftTiltedGenerator L r α β γ δ lam) *
        Matrix.diagonal (asepGCWeight L r β δ) =
      (NormedSpace.exp (t • asepLeftTiltedGenerator L r α β γ δ lam'))ᵀ := by
  let U : (Matrix (Fin L → Bool) (Fin L → Bool) ℝ)ˣ :=
    ⟨Matrix.diagonal (asepGCWeight L r β δ),
      Matrix.diagonal (fun c ↦ (asepGCWeight L r β δ c)⁻¹),
      diagonal_asepGCWeight_mul_inv L r β δ, inv_diagonal_asepGCWeight_mul L r β δ⟩
  have hconj := Matrix.exp_units_conj' U (t • asepLeftTiltedGenerator L r α β γ δ lam)
  change (↑U⁻¹ : Matrix _ _ ℝ) * NormedSpace.exp (t • asepLeftTiltedGenerator L r α β γ δ lam) *
      (U : Matrix _ _ ℝ) = (NormedSpace.exp (t • asepLeftTiltedGenerator L r α β γ δ lam'))ᵀ
  rw [← hconj]
  change NormedSpace.exp (Matrix.diagonal (fun c ↦ (asepGCWeight L r β δ c)⁻¹) *
      (t • asepLeftTiltedGenerator L r α β γ δ lam) *
      Matrix.diagonal (asepGCWeight L r β δ)) = _
  rw [Matrix.mul_smul, Matrix.smul_mul,
    asepLeftTiltedGenerator_diagonal_conj L hr hα hβ hγ hδ hlam,
    ← Matrix.transpose_smul, Matrix.exp_transpose]

/-- **Perron-root invariance of the tilted ASEP propagator** across all `L ≥ 1` and `t : ℝ`. -/
theorem perronRoot_exp_smul_asepLeftTiltedGenerator_eq (L : ℕ) [NeZero L]
    {r α β γ δ lam lam' : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hlam : lam' = -lam - (Real.log ((α * β) / (γ * δ)) - ((L - 1 : ℕ) : ℝ) * Real.log r))
    (t : ℝ) :
    Matrix.perronRoot (NormedSpace.exp (t • asepLeftTiltedGenerator L r α β γ δ lam)) =
      Matrix.perronRoot (NormedSpace.exp (t • asepLeftTiltedGenerator L r α β γ δ lam')) := by
  refine perronRoot_eq_of_charpoly_eq ?_
  rw [← Matrix.charpoly_transpose (NormedSpace.exp (t • asepLeftTiltedGenerator L r α β γ δ lam')),
    ← exp_smul_asepLeftTiltedGenerator_diagonal_conj L hr hα hβ hγ hδ hlam t,
    charpoly_conj_of_mul_eq_one (diagonal_asepGCWeight_mul_inv L r β δ)]

/-- **Open ASEP scaled current CGF** on `Fin L → Bool`. -/
noncomputable def asepCurrentCGF (L : ℕ) [NeZero L] (r α β γ δ lam : ℝ) : ℝ :=
  Real.log (Matrix.perronRoot (NormedSpace.exp (asepLeftTiltedGenerator L r α β γ δ lam)))

theorem asepCurrentCGF_def (L : ℕ) [NeZero L] (r α β γ δ lam : ℝ) :
    asepCurrentCGF L r α β γ δ lam =
      Real.log (Matrix.perronRoot
        (NormedSpace.exp (asepLeftTiltedGenerator L r α β γ δ lam))) := rfl

/-- **Open SSEP scaled current CGF** (`r = 1`) on `Fin L → Bool`. -/
noncomputable def ssepCurrentCGF (L : ℕ) [NeZero L] (α β γ δ lam : ℝ) : ℝ :=
  asepCurrentCGF L 1 α β γ δ lam

theorem ssepCurrentCGF_def (L : ℕ) [NeZero L] (α β γ δ lam : ℝ) :
    ssepCurrentCGF L α β γ δ lam = asepCurrentCGF L 1 α β γ δ lam := rfl

private theorem perronRoot_eq_of_mulVec_pos {S : Type*} [Fintype S] [Nonempty S]
    {E : Matrix S S ℝ} (hE : E.IsEntrywiseNonneg) {u : S → ℝ} (hu : ∀ i, 0 < u i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hEu : E *ᵥ u = ρ • u) : Matrix.perronRoot E = ρ := by
  classical
  let E' : Matrix S S ℝ := Matrix.diagonal (fun i ↦ (u i)⁻¹) * E * Matrix.diagonal u
  have hQP : Matrix.diagonal u * Matrix.diagonal (fun i ↦ (u i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [(hu _).ne']
    · simp [h]
  have hnn : ∀ i j, 0 ≤ E' i j := fun i j ↦ by
    dsimp [E']; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hu i).le) (hE i j)) (hu j).le
  have hrow : ∀ i, ∑ j, E' i j = ρ := fun i ↦ by
    have hi := congrFun hEu i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    calc ∑ j, E' i j
        = ∑ j, (u i)⁻¹ * (E i j * u j) := Finset.sum_congr rfl fun j _ ↦ by
            dsimp [E']; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
      _ = (u i)⁻¹ * ∑ j, E i j * u j := (Finset.mul_sum _ _ _).symm
      _ = (u i)⁻¹ * (ρ * u i) := by rw [hi]
      _ = ρ := by field_simp [(hu i).ne']
  rw [(perronRoot_eq_of_charpoly_eq (charpoly_conj_of_mul_eq_one hQP E)).symm]
  refine le_antisymm ?_ (Matrix.le_perronRoot_of_le_rowSum hnn hρ fun i ↦ (hrow i).ge)
  by_contra hlt; rw [not_le] at hlt
  have hlt' := Matrix.perronRoot_lt_of_pow_rowSum_lt hnn Nat.one_pos
    (M := Matrix.perronRoot E') (fun i ↦ by rw [pow_one, hrow i]; exact hlt)
  rw [pow_one] at hlt'; exact lt_irrefl _ hlt'

private theorem exp_mulVec_eq_smul_of_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} {u : S → ℝ} {μ : ℝ} (hAu : A *ᵥ u = μ • u) :
    NormedSpace.exp A *ᵥ u = Real.exp μ • u := by
  let g : ℝ → S → ℝ := fun s c ↦ Real.exp (-(s * μ)) * (NormedSpace.exp (s • A) *ᵥ u) c
  have hcomm : ∀ s : ℝ, Commute (NormedSpace.exp (s • A)) A :=
    fun s ↦ ((Commute.refl A).smul_left s).exp_left
  have hderiv : ∀ s : ℝ, ∀ c : S, HasDerivAt (fun t ↦ g t c) 0 s := fun s c ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * μ)))
        (Real.exp (-(s * μ)) * (-μ)) s := by
      simpa using (((hasDerivAt_id s).mul_const μ).neg).exp
    have hd2 := hasDerivAt_exp_smul_mulVec A u s c
    have heig : (A *ᵥ (NormedSpace.exp (s • A) *ᵥ u)) c =
        μ * (NormedSpace.exp (s • A) *ᵥ u) c := by
      rw [Matrix.mulVec_mulVec, ← (hcomm s).eq, ← Matrix.mulVec_mulVec, hAu,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [heig] at hd2
    exact (hd1.mul hd2).congr_deriv (by ring)
  ext c
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s c).differentiableAt) (fun s ↦ (hderiv s c).deriv) 1 0
  dsimp [g] at hconst
  simp only [one_mul, one_smul, zero_mul, neg_zero, Real.exp_zero, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mulVec, one_mul] at hconst
  calc (NormedSpace.exp A *ᵥ u) c
      = Real.exp μ * (Real.exp (-μ) * (NormedSpace.exp A *ᵥ u) c) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp μ * u c := by rw [hconst]
    _ = (Real.exp μ • u) c := rfl

theorem asepCurrentCGF_zero (L : ℕ) [NeZero L] {r α β γ δ : ℝ}
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    asepCurrentCGF L r α β γ δ 0 = 0 := by
  have hstoch : IsColStochastic (NormedSpace.exp (asepGenerator L r α β γ δ)) := by
    simpa using (isColMarkovGenerator_asepGenerator L hr hα hβ hγ hδ).isColStochastic_exp_smul
      zero_le_one
  have h1 : (NormedSpace.exp (asepGenerator L r α β γ δ))ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) =
      (1 : ℝ) • (fun _ ↦ (1 : ℝ)) := by ext c; simp [Matrix.mulVec, dotProduct, hstoch.sum_col c]
  have hpr : Matrix.perronRoot (NormedSpace.exp (asepGenerator L r α β γ δ)) = 1 := by
    rw [← perronRoot_eq_of_charpoly_eq (Matrix.charpoly_transpose _)]
    exact perronRoot_eq_of_mulVec_pos hstoch.1.transpose (fun _ ↦ zero_lt_one) zero_le_one h1
  rw [asepCurrentCGF_def, asepLeftTiltedGenerator_zero, hpr, Real.log_one]

theorem ssepCurrentCGF_zero (L : ℕ) [NeZero L] {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    ssepCurrentCGF L α β γ δ 0 = 0 := asepCurrentCGF_zero L zero_le_one hα hβ hγ hδ

/-- For `L = 1` and `0 < α, β, γ, δ`, `ssepCurrentCGF 1 α β γ δ lam = qdotCGF α β γ δ lam`. -/
theorem ssepCurrentCGF_one_eq_qdotCGF {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (lam : ℝ) :
    ssepCurrentCGF 1 α β γ δ lam = qdotCGF α β γ δ lam := by
  let μ := qdotCGF α β γ δ lam
  let b := α * Real.exp lam + δ
  let v : Fin 2 → ℝ := ![b, μ + (β + γ)]
  have hb : 0 < b := add_pos (mul_pos hα (Real.exp_pos lam)) hδ
  have hc : 0 < β + γ * Real.exp (-lam) := add_pos hβ (mul_pos hγ (Real.exp_pos _))
  have hv1 : 0 < μ + (β + γ) := by
    have hgt : ((α + δ) - (β + γ)) ^ 2 < qdotDiscr α β γ δ lam := by
      rw [qdotDiscr_eq_sq_add]; linarith [mul_pos hb hc]
    have hlt : (α + δ) - (β + γ) < Real.sqrt (qdotDiscr α β γ δ lam) :=
      (le_abs_self _).trans_lt (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt)
    dsimp [μ]; rw [qdotCGF_def]; linarith
  have hv_pos : ∀ i : Fin 2, 0 < v i := fun i ↦ by fin_cases i <;> [exact hb; exact hv1]
  have hroot := isRoot_charpoly_qdotLeftTilted hα.le hβ.le hγ.le hδ.le lam
  rw [Polynomial.IsRoot.def, eval_charpoly_qdotLeftTilted, qdotDiscr_eq_sq_add] at hroot
  have hMv : qdotLeftTilted α β γ δ lam *ᵥ v = μ • v := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, qdotLeftTilted,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
        smul_eq_mul, v, b]
      ring
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, qdotLeftTilted,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
        smul_eq_mul, v, b]
      dsimp [μ] at hroot ⊢; linarith
  let u : (Fin 1 → Bool) → ℝ := v ∘ finOneBoolEquiv
  have hu : ssepLeftTiltedGenerator 1 α β γ δ lam *ᵥ u = μ • u := by
    ext x
    have hrow := congrFun hMv (finOneBoolEquiv x)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    refine Eq.trans ?_ hrow
    refine Fintype.sum_equiv finOneBoolEquiv _ _ fun y ↦ ?_
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M (finOneBoolEquiv x)
      (finOneBoolEquiv y)) (reindex_ssepLeftTiltedGenerator_one α β γ δ lam)
    dsimp [Matrix.reindex_apply, Matrix.submatrix_apply, u] at hentry ⊢
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hentry
    rw [hentry]
  have hexp_nn : (NormedSpace.exp (ssepLeftTiltedGenerator 1 α β γ δ lam)).IsEntrywiseNonneg := by
    simpa using (Matrix.isMetzler_iff_forall_exp_nonneg _).mp
      (isMetzler_ssepLeftTiltedGenerator 1 hα.le hβ.le hγ.le hδ.le lam) 1 zero_le_one
  have hpr := perronRoot_eq_of_mulVec_pos hexp_nn (fun x ↦ hv_pos (finOneBoolEquiv x))
    (Real.exp_pos μ).le (exp_mulVec_eq_smul_of_mulVec hu)
  rw [ssepCurrentCGF_def, asepCurrentCGF_def, ← ssepLeftTiltedGenerator_def, hpr, Real.log_exp]

/-- **Open ASEP Gallavotti–Cohen CGF symmetry (multiplicative form)** (`main.tex` line 587). -/
theorem asepCurrentCGF_symm_of_exp_eq (L : ℕ) [NeZero L] {r α β γ δ lam lam' : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hexp : Real.exp lam' = r ^ (L - 1) * (γ * δ / (α * β)) * Real.exp (-lam)) :
    asepCurrentCGF L r α β γ δ lam = asepCurrentCGF L r α β γ δ lam' := by
  have hlam := (exp_eq_asepGC_iff L hr hα hβ hγ hδ lam lam').mp hexp
  have hpr := perronRoot_exp_smul_asepLeftTiltedGenerator_eq L hr hα hβ hγ hδ hlam 1
  simp only [one_smul] at hpr; rw [asepCurrentCGF_def, asepCurrentCGF_def, hpr]

/-- **Open ASEP Gallavotti–Cohen CGF symmetry (additive form)** for all `L ≥ 1`. -/
theorem asepCurrentCGF_symm (L : ℕ) [NeZero L] {r α β γ δ : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (lam : ℝ) :
    asepCurrentCGF L r α β γ δ lam =
      asepCurrentCGF L r α β γ δ
        (-lam - (Real.log ((α * β) / (γ * δ)) - ((L - 1 : ℕ) : ℝ) * Real.log r)) :=
  asepCurrentCGF_symm_of_exp_eq L hr hα hβ hγ hδ
    ((exp_eq_asepGC_iff L hr hα hβ hγ hδ lam _).mpr rfl)

/-- **Open SSEP Gallavotti–Cohen CGF symmetry (multiplicative form)** for all
`L ≥ 1`. -/
theorem ssepCurrentCGF_symm_of_exp_eq (L : ℕ) [NeZero L] {α β γ δ lam lam' : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hexp : Real.exp lam' = (γ * δ / (α * β)) * Real.exp (-lam)) :
    ssepCurrentCGF L α β γ δ lam = ssepCurrentCGF L α β γ δ lam' :=
  asepCurrentCGF_symm_of_exp_eq L zero_lt_one hα hβ hγ hδ (by simpa using hexp)

/-- **Open SSEP Gallavotti–Cohen CGF symmetry (additive form)** for all `L ≥ 1`. -/
theorem ssepCurrentCGF_symm (L : ℕ) [NeZero L] {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (lam : ℝ) :
    ssepCurrentCGF L α β γ δ lam =
      ssepCurrentCGF L α β γ δ (-lam - Real.log ((α * β) / (γ * δ))) := by
  simpa [ssepCurrentCGF_def] using asepCurrentCGF_symm L zero_lt_one hα hβ hγ hδ lam

/-- **Open ASEP extended-real current rate Fluctuation Theorem**. -/
theorem currentRateEReal_asepCurrentCGF_neg (L : ℕ) [NeZero L] {r α β γ δ : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (q : ℝ) :
    currentRateEReal (asepCurrentCGF L r α β γ δ) (-q) =
      currentRateEReal (asepCurrentCGF L r α β γ δ) q +
        ((q * (Real.log ((α * β) / (γ * δ)) - ((L - 1 : ℕ) : ℝ) * Real.log r) : ℝ) : EReal) := by
  rw [currentRateEReal_neg_eq_add (asepCurrentCGF_symm L hr hα hβ hγ hδ) q, mul_comm]

/-- **Open ASEP real current rate Fluctuation Theorem**. -/
theorem currentRate_asepCurrentCGF_neg (L : ℕ) [NeZero L] {r α β γ δ q : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * q - asepCurrentCGF L r α β γ δ lam)) :
    currentRate (asepCurrentCGF L r α β γ δ) (-q) =
      currentRate (asepCurrentCGF L r α β γ δ) q +
        q * (Real.log ((α * β) / (γ * δ)) - ((L - 1 : ℕ) : ℝ) * Real.log r) := by
  rw [currentRate_neg_eq_add (asepCurrentCGF_symm L hr hα hβ hγ hδ) hbdd, mul_comm]

/-- **Open SSEP extended-real current rate Fluctuation Theorem**. -/
theorem currentRateEReal_ssepCurrentCGF_neg (L : ℕ) [NeZero L] {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (q : ℝ) :
    currentRateEReal (ssepCurrentCGF L α β γ δ) (-q) =
      currentRateEReal (ssepCurrentCGF L α β γ δ) q +
        ((q * Real.log ((α * β) / (γ * δ)) : ℝ) : EReal) := by
  rw [currentRateEReal_neg_eq_add (ssepCurrentCGF_symm L hα hβ hγ hδ) q, mul_comm]

/-- **Open SSEP real current rate Fluctuation Theorem**. -/
theorem currentRate_ssepCurrentCGF_neg (L : ℕ) [NeZero L] {α β γ δ q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * q - ssepCurrentCGF L α β γ δ lam)) :
    currentRate (ssepCurrentCGF L α β γ δ) (-q) =
      currentRate (ssepCurrentCGF L α β γ δ) q + q * Real.log ((α * β) / (γ * δ)) := by
  rw [currentRate_neg_eq_add (ssepCurrentCGF_symm L hα hβ hγ hδ) hbdd, mul_comm]

private theorem log_ssep_twoHeatBath_affinity {α β γ δ T₁ T₂ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ)
    (h₁ : α / γ = Real.exp (-1 / T₁)) (h₂ : δ / β = Real.exp (-1 / T₂)) :
    0 < α ∧ 0 < δ ∧ Real.log ((α * β) / (γ * δ)) = 1 / T₂ - 1 / T₁ := by
  have hα_eq : α = γ * Real.exp (-1 / T₁) := by rw [← h₁, mul_comm, div_mul_cancel₀ _ hγ.ne']
  have hδ_eq : δ = β * Real.exp (-1 / T₂) := by rw [← h₂, mul_comm, div_mul_cancel₀ _ hβ.ne']
  refine ⟨hα_eq ▸ mul_pos hγ (Real.exp_pos _), hδ_eq ▸ mul_pos hβ (Real.exp_pos _), ?_⟩
  have hrat : (α * β) / (γ * δ) = Real.exp (1 / T₂ - 1 / T₁) := by
    rw [show (α * β) / (γ * δ) = (α / γ) / (δ / β) by field_simp [hβ.ne', hγ.ne'],
      h₁, h₂, ← Real.exp_sub]
    congr 1; ring
  rw [hrat, Real.log_exp]

theorem ssepCurrentCGF_twoHeatBath_symm (L : ℕ) [NeZero L] {α β γ δ T₁ T₂ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ)
    (h₁ : α / γ = Real.exp (-1 / T₁)) (h₂ : δ / β = Real.exp (-1 / T₂)) (lam : ℝ) :
    ssepCurrentCGF L α β γ δ lam = ssepCurrentCGF L α β γ δ (-lam - (1 / T₂ - 1 / T₁)) := by
  obtain ⟨hα, hδ, hlog⟩ := log_ssep_twoHeatBath_affinity hβ hγ h₁ h₂
  rw [← hlog]; exact ssepCurrentCGF_symm L hα hβ hγ hδ lam

/-- **Two-heat-bath SSEP extended-real rate identity** (`\label{eqA}`, lines 686–694) for all
`L ≥ 1`. -/
theorem currentRateEReal_ssepCurrentCGF_twoHeatBath (L : ℕ) [NeZero L] {α β γ δ T₁ T₂ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ)
    (h₁ : α / γ = Real.exp (-1 / T₁)) (h₂ : δ / β = Real.exp (-1 / T₂)) (q : ℝ) :
    currentRateEReal (ssepCurrentCGF L α β γ δ) (-q) =
      currentRateEReal (ssepCurrentCGF L α β γ δ) q +
        ((q * (1 / T₂ - 1 / T₁) : ℝ) : EReal) := by
  obtain ⟨hα, hδ, hlog⟩ := log_ssep_twoHeatBath_affinity hβ hγ h₁ h₂
  rw [currentRateEReal_ssepCurrentCGF_neg L hα hβ hγ hδ q, hlog]

/-- **Two-heat-bath SSEP real rate identity** (`\label{eqA}`, lines 686–694) for all `L ≥ 1`. -/
theorem currentRate_ssepCurrentCGF_twoHeatBath (L : ℕ) [NeZero L] {α β γ δ T₁ T₂ q : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ)
    (h₁ : α / γ = Real.exp (-1 / T₁)) (h₂ : δ / β = Real.exp (-1 / T₂))
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * q - ssepCurrentCGF L α β γ δ lam)) :
    currentRate (ssepCurrentCGF L α β γ δ) (-q) =
      currentRate (ssepCurrentCGF L α β γ δ) q + q * (1 / T₂ - 1 / T₁) :=
  currentRate_twoHeatBath_symm (ssepCurrentCGF_twoHeatBath_symm L hβ hγ h₁ h₂) hbdd

/-- **Two-heat-bath SSEP real rate identity in common-denominator form** (`\label{eqA}`,
`T₁ ≠ 0, T₂ ≠ 0`) for all `L ≥ 1`. -/
theorem currentRate_ssepCurrentCGF_twoHeatBath_div (L : ℕ) [NeZero L] {α β γ δ T₁ T₂ q : ℝ}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hβ : 0 < β) (hγ : 0 < γ)
    (h₁ : α / γ = Real.exp (-1 / T₁)) (h₂ : δ / β = Real.exp (-1 / T₂))
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * q - ssepCurrentCGF L α β γ δ lam)) :
    currentRate (ssepCurrentCGF L α β γ δ) (-q) =
      currentRate (ssepCurrentCGF L α β γ δ) q + q * ((T₁ - T₂) / (T₁ * T₂)) := by
  rw [currentRate_ssepCurrentCGF_twoHeatBath L hβ hγ h₁ h₂ hbdd]
  congr 2; field_simp [hT₁, hT₂]

/-- **Two-heat-bath SSEP typical heat-flow direction** (`main.tex` line 695) for all `L ≥ 1`. -/
theorem ssepCurrentCGF_typical_current_sign (L : ℕ) [NeZero L] {α β γ δ T₁ T₂ qStar : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hβ : 0 < β) (hγ : 0 < γ)
    (h₁ : α / γ = Real.exp (-1 / T₁)) (h₂ : δ / β = Real.exp (-1 / T₂))
    (hbdd : ∀ q, BddAbove (Set.range fun lam : ℝ ↦ lam * q - ssepCurrentCGF L α β γ δ lam))
    (hqStar : currentRate (ssepCurrentCGF L α β γ δ) qStar = 0) :
    0 ≤ qStar * (T₁ - T₂) := by
  obtain ⟨hα, hδ, _⟩ := log_ssep_twoHeatBath_affinity hβ hγ h₁ h₂
  exact twoHeatBath_typical_current_sign
    (fun q ↦ currentRate_nonneg_of_zero
      (ssepCurrentCGF_zero L hα.le hβ.le hγ.le hδ.le).le (hbdd q))
    (fun q ↦ currentRate_ssepCurrentCGF_twoHeatBath L hβ hγ h₁ h₂ (hbdd q))
    hqStar hT₁ hT₂

end OpenASEPFluctuation

end Papers.arxiv_2505_15618
