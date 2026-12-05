module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mellaerts, "Quantum Prime
   Factorization: A Novel Approach Based on Fermat Method", arXiv:2508.10041,
   https://arxiv.org/abs/2508.10041. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10041.Defs
public import Papers.arxiv_2508_10041.FermatClassical

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ising–QUBO Equivalence and Base Fermat Objective (§4)

Formalizes the introductory optimization framework of Section 4 of Julien Mellaerts,
*Quantum Prime Factorization: A Novel Approach Based on Fermat Method* (`arXiv:2508.10041`):

- Spin-to-binary bijection `x_i = (1 + σ_i) / 2` between `{-1, +1}^n` and `{0, 1}^n`
  (`main.tex:330-335`).
- Exact equivalence (up to an explicit additive constant) between Ising Hamiltonians
  `H_ising(σ) = ∑ h_i σ_i + ∑_{i<j} J_{i,j} σ_i σ_j` and QUBO Hamiltonians
  `H_QUBO(x) = ∑ Q_i x_i + ∑_{i<j} Q_{i,j} x_i x_j`, preserving global minimizers
  (`main.tex:323-345`).
- Matrix quadratic form representation `x ⬝ᵥ Q.mulVec x` on binary vectors (`main.tex:341`) and
  exact QUBO compilation of any squared affine form `(c + ∑ a_i x_i)^2` on binary variables
  (`main.tex:405, 431`).
- Characterization of global minimizers of the Fermat objective `f(x, y) = (x^2 - y^2 - N)^2`
  (`main.tex:347-359`).
-/

public section

namespace Papers.arxiv_2508_10041

/-! ### Spin–Binary Bijection (`main.tex:330-335`) -/

/-- `spinToBinary` is a left inverse to `binaryToSpin`. -/
@[simp]
theorem spinToBinary_binaryToSpin {n : ℕ} (x : Fin n → ℝ) :
    spinToBinary (binaryToSpin x) = x := by
  funext i
  simp only [spinToBinary_apply, binaryToSpin_apply]
  ring

/-- `binaryToSpin` is a left inverse to `spinToBinary`. -/
@[simp]
theorem binaryToSpin_spinToBinary {n : ℕ} (σ : Fin n → ℝ) :
    binaryToSpin (spinToBinary σ) = σ := by
  funext i
  simp only [binaryToSpin_apply, spinToBinary_apply]
  ring

/-- `spinToBinary` maps Ising spin configurations `{-1, +1}^n` to binary configurations
`{0, 1}^n` (`main.tex:334`). -/
theorem isBinaryConfig_spinToBinary {n : ℕ} {σ : Fin n → ℝ} (hσ : IsSpinConfig σ) :
    IsBinaryConfig (spinToBinary σ) := by
  rw [isBinaryConfig_iff]
  intro i
  simp only [spinToBinary_apply]
  rcases (isSpinConfig_iff.1 hσ) i with h | h <;> rw [h] <;> norm_num

/-- `binaryToSpin` maps binary configurations `{0, 1}^n` to Ising spin configurations
`{-1, +1}^n` (`main.tex:334`). -/
theorem isSpinConfig_binaryToSpin {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryConfig x) :
    IsSpinConfig (binaryToSpin x) := by
  rw [isSpinConfig_iff]
  intro i
  simp only [binaryToSpin_apply]
  rcases (isBinaryConfig_iff.1 hx) i with h | h <;> rw [h] <;> norm_num

/-- `σ` is a spin configuration iff `spinToBinary σ` is a binary configuration. -/
theorem isSpinConfig_iff_spinToBinary {n : ℕ} {σ : Fin n → ℝ} :
    IsSpinConfig σ ↔ IsBinaryConfig (spinToBinary σ) :=
  ⟨isBinaryConfig_spinToBinary, fun h ↦ by
    simpa [binaryToSpin_spinToBinary] using isSpinConfig_binaryToSpin h⟩

/-- `x` is a binary configuration iff `binaryToSpin x` is a spin configuration. -/
theorem isBinaryConfig_iff_binaryToSpin {n : ℕ} {x : Fin n → ℝ} :
    IsBinaryConfig x ↔ IsSpinConfig (binaryToSpin x) :=
  ⟨isSpinConfig_binaryToSpin, fun h ↦ by
    simpa [spinToBinary_binaryToSpin] using isBinaryConfig_spinToBinary h⟩

/-! ### Double-Sum Index Helpers -/

private lemma sum_strict_upper_swap {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f i j) =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), f i j := by
  have h1 : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f i j) =
        ∑ j : Fin n, if i < j then f i j else 0 := fun i ↦ by
    rw [Finset.sum_filter]
  have h2 : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), f i j) =
        ∑ i : Fin n, if i < j then f i j else 0 := fun j ↦ by
    rw [Finset.sum_filter]
  simp_rw [h1, h2]
  exact Finset.sum_comm

private lemma double_sum_trichotomy {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, f i i) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f i j) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f j i) := by
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, f i j) =
        f i i +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), f i j) := by
    intro i
    have hpt : ∀ j : Fin n,
        f i j = (if j = i then f i j else 0) +
          (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
      intro j
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have hne : j ≠ i := ne_of_lt hlt
        have hnot : ¬ i < j := not_lt_of_gt hlt
        simp [hlt, hne, hnot]
      · simp
      · have hne : j ≠ i := ne_of_gt hgt
        have hnot : ¬ j < i := not_lt_of_gt hgt
        simp [hgt, hne, hnot]
    calc
      (∑ j : Fin n, f i j) =
          ∑ j : Fin n, ((if j = i then f i j else 0) +
            (if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
        Finset.sum_congr rfl fun j _ ↦ hpt j
      _ = (∑ j : Fin n, if j = i then f i j else 0) +
          (∑ j : Fin n, if i < j then f i j else 0) +
          (∑ j : Fin n, if j < i then f i j else 0) := by
        simp only [Finset.sum_add_distrib]
      _ = f i i +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f i j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), f i j) := by
        simp [Finset.sum_filter]
  calc
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
        (∑ i : Fin n, f i i) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f i j) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), f i j) := by
      simp_rw [hsplit, Finset.sum_add_distrib]
    _ = (∑ i : Fin n, f i i) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f i j) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f j i) := by
      congr 1
      have := (sum_strict_upper_swap (fun j i ↦ f i j)).symm
      exact this

/-! ### Exact Ising ↔ QUBO Transformation (`main.tex:323-345`) -/

/-- Convert an Ising model `M` to an equivalent QUBO model via `σ_i = 2 x_i - 1`
(§4, `main.tex:330-341`). -/
@[expose, simps]
def IsingModel.toQubo {n : ℕ} (M : IsingModel n) : QuboModel n where
  q := fun i ↦
    2 * M.h i -
      2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j) -
      2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), M.J j i)
  Q := Matrix.of fun i j ↦ 4 * M.J i j

/-- Additive energy offset `C` in `M.energy σ = M.toQubo.energy (spinToBinary σ) + C`. -/
def IsingModel.toQuboConst {n : ℕ} (M : IsingModel n) : ℝ :=
  -(∑ i : Fin n, M.h i) +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j

/-- Exact Ising-to-QUBO energy identity (`main.tex:325-339`): for every vector `σ`,
`M.energy σ = M.toQubo.energy (spinToBinary σ) + M.toQuboConst`. -/
theorem IsingModel.energy_eq_toQubo {n : ℕ} (M : IsingModel n) (σ : Fin n → ℝ) :
    M.energy σ = M.toQubo.energy (spinToBinary σ) + M.toQuboConst := by
  let x := spinToBinary σ
  have hσ : σ = binaryToSpin x := (binaryToSpin_spinToBinary σ).symm
  rw [hσ]
  simp only [IsingModel.energy_eq, QuboModel.energy_eq, IsingModel.toQubo, IsingModel.toQuboConst,
    binaryToSpin_apply, spinToBinary_binaryToSpin, Matrix.of_apply]
  have hlin :
      (∑ i : Fin n, M.h i * (2 * x i - 1)) =
        (∑ i : Fin n, 2 * M.h i * x i) - ∑ i : Fin n, M.h i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hquad :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          M.J i j * (2 * x i - 1) * (2 * x j - 1)) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          4 * M.J i j * x i * x j) -
        2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          M.J i j * x i) -
        2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          M.J i j * x j) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j := by
    have hpt : ∀ i j : Fin n,
        M.J i j * (2 * x i - 1) * (2 * x j - 1) =
          4 * M.J i j * x i * x j - 2 * (M.J i j * x i) - 2 * (M.J i j * x j) + M.J i j := by
      intro i j
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j * x j) =
        ∑ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), M.J j i) * x i := by
    rw [sum_strict_upper_swap (fun i j ↦ M.J i j * x j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  have hfact :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j * x i) =
        ∑ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j) * x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  have hqsum :
      (∑ i : Fin n,
          (2 * M.h i -
            2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j) -
            2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), M.J j i)) * x i) =
        (∑ i : Fin n, 2 * M.h i * x i) -
        2 * (∑ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j) * x i) -
        2 * (∑ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), M.J j i) * x i) := by
    have hpt : ∀ i : Fin n,
        (2 * M.h i -
          2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j) -
          2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), M.J j i)) * x i =
        2 * M.h i * x i -
          2 * ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j) * x i) -
          2 * ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), M.J j i) * x i) := by
      intro i
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlin, hquad, hswap, hfact, hqsum]
  ring

/-- Convert a QUBO model `M` to an equivalent Ising model via `x_i = (1 + σ_i) / 2`
(§4, `main.tex:330-341`). -/
@[expose, simps]
noncomputable def QuboModel.toIsing {n : ℕ} (M : QuboModel n) : IsingModel n where
  h := fun i ↦
    M.q i / 2 +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.Q i j) / 4 +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), M.Q j i) / 4
  J := Matrix.of fun i j ↦ M.Q i j / 4

/-- Additive energy offset `C'` in `M.energy x = M.toIsing.energy (binaryToSpin x) + C'`. -/
noncomputable def QuboModel.toIsingConst {n : ℕ} (M : QuboModel n) : ℝ :=
  (∑ i : Fin n, M.q i) / 2 +
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.Q i j) / 4

/-- Exact QUBO-to-Ising energy identity (`main.tex:325-339`): for every vector `x`,
`M.energy x = M.toIsing.energy (binaryToSpin x) + M.toIsingConst`. -/
theorem QuboModel.energy_eq_toIsing {n : ℕ} (M : QuboModel n) (x : Fin n → ℝ) :
    M.energy x = M.toIsing.energy (binaryToSpin x) + M.toIsingConst := by
  let σ := binaryToSpin x
  have hx : x = spinToBinary σ := (spinToBinary_binaryToSpin x).symm
  have h1 : M.toIsing.energy σ = M.toIsing.toQubo.energy (spinToBinary σ) + M.toIsing.toQuboConst :=
    M.toIsing.energy_eq_toQubo σ
  rw [← hx] at h1
  have hQeq : M.toIsing.toQubo = M := by
    ext i j
    · simp only [IsingModel.toQubo_q, QuboModel.toIsing_h, QuboModel.toIsing_J, Matrix.of_apply]
      have hs1 :
          (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), M.Q i k / 4) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), M.Q i k) / 4 := by
        rw [Finset.sum_div]
      have hs2 :
          (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), M.Q k i / 4) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), M.Q k i) / 4 := by
        rw [Finset.sum_div]
      rw [hs1, hs2]
      ring
    · simp only [IsingModel.toQubo_Q, QuboModel.toIsing_J, Matrix.of_apply]
      ring
  have hconst : M.toIsing.toQuboConst + M.toIsingConst = 0 := by
    simp only [IsingModel.toQuboConst, QuboModel.toIsingConst, QuboModel.toIsing_h,
      QuboModel.toIsing_J, Matrix.of_apply]
    have hs1 :
        (∑ i : Fin n,
          (M.q i / 2 +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.Q i j) / 4 +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), M.Q j i) / 4)) =
          (∑ i : Fin n, M.q i) / 2 +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.Q i j) / 4 +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), M.Q j i) / 4 := by
      simp only [Finset.sum_add_distrib, Finset.sum_div]
    have hs2 :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.Q i j / 4) =
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.Q i j) / 4 := by
      simp only [Finset.sum_div]
    have hsw :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), M.Q j i) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.Q i j :=
      (sum_strict_upper_swap (fun j i ↦ M.Q j i)).symm
    rw [hs1, hs2, hsw]
    ring
  rw [hQeq] at h1
  linarith

/-- Global minimizer equivalence from Ising to QUBO (`main.tex:330-341`): `σ` minimizes
`M.energy` over `{-1, +1}^n` iff `spinToBinary σ` minimizes `M.toQubo.energy` over `{0, 1}^n`. -/
theorem ising_globalMin_iff_toQubo {n : ℕ} (M : IsingModel n) (σ : Fin n → ℝ) :
    IsGlobalMinOn M.energy IsSpinConfig σ ↔
      IsGlobalMinOn M.toQubo.energy IsBinaryConfig (spinToBinary σ) := by
  simp only [isGlobalMinOn_iff]
  constructor
  · rintro ⟨hσ, hmin⟩
    refine ⟨isBinaryConfig_spinToBinary hσ, fun y hy ↦ ?_⟩
    have h1 := hmin (binaryToSpin y) (isSpinConfig_binaryToSpin hy)
    rw [M.energy_eq_toQubo σ, M.energy_eq_toQubo (binaryToSpin y),
      spinToBinary_binaryToSpin] at h1
    linarith
  · rintro ⟨hx, hmin⟩
    refine ⟨isSpinConfig_iff_spinToBinary.2 hx, fun τ hτ ↦ ?_⟩
    have h1 := hmin (spinToBinary τ) (isBinaryConfig_spinToBinary hτ)
    rw [M.energy_eq_toQubo σ, M.energy_eq_toQubo τ]
    linarith

/-- Global minimizer equivalence from QUBO to Ising (`main.tex:330-341`): `x` minimizes
`M.energy` over `{0, 1}^n` iff `binaryToSpin x` minimizes `M.toIsing.energy` over `{-1, +1}^n`. -/
theorem qubo_globalMin_iff_toIsing {n : ℕ} (M : QuboModel n) (x : Fin n → ℝ) :
    IsGlobalMinOn M.energy IsBinaryConfig x ↔
      IsGlobalMinOn M.toIsing.energy IsSpinConfig (binaryToSpin x) := by
  simp only [isGlobalMinOn_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨isSpinConfig_binaryToSpin hx, fun τ hτ ↦ ?_⟩
    have h1 := hmin (spinToBinary τ) (isBinaryConfig_spinToBinary hτ)
    rw [M.energy_eq_toIsing x, M.energy_eq_toIsing (spinToBinary τ),
      binaryToSpin_spinToBinary] at h1
    linarith
  · rintro ⟨hσ, hmin⟩
    refine ⟨isBinaryConfig_iff_binaryToSpin.2 hσ, fun y hy ↦ ?_⟩
    have h1 := hmin (binaryToSpin y) (isSpinConfig_binaryToSpin hy)
    rw [M.energy_eq_toIsing x, M.energy_eq_toIsing y]
    linarith

/-! ### Matrix Representation and Squared-Affine QUBO Compilation (`main.tex:339-341, 405, 431`) -/

/-- Upper-triangular `n × n` matrix representation of a QUBO model (`main.tex:341`), with
diagonal entries `Q_i` and strict upper-triangular entries `Q_{i,j}`. -/
def QuboModel.toUpperTriMatrix {n : ℕ} (M : QuboModel n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then M.q i else if i < j then M.Q i j else 0

/-- Matrix quadratic-form representation of QUBO energy on binary vectors (`main.tex:339-341`):
`M.energy x = x ⬝ᵥ M.toUpperTriMatrix.mulVec x` for all `x ∈ {0, 1}^n`. -/
theorem QuboModel.energy_eq_dotProduct_mulVec {n : ℕ} (M : QuboModel n) {x : Fin n → ℝ}
    (hx : IsBinaryConfig x) :
    M.energy x = dotProduct x (M.toUpperTriMatrix.mulVec x) := by
  rw [QuboModel.energy_eq]
  simp only [dotProduct, Matrix.mulVec, QuboModel.toUpperTriMatrix, Matrix.of_apply]
  have hrhs :
      (∑ i : Fin n, x i * ∑ j : Fin n, (if i =
        j then M.q i else if i < j then M.Q i j else 0) * x j) =
        ∑ i : Fin n, ∑ j : Fin n,
          x i * ((if i = j then M.q i else if i < j then M.Q i j else 0) * x j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hrhs, double_sum_trichotomy]
  have hdiag :
      (∑ i : Fin n, x i * ((if i = i then M.q i else if i < i then M.Q i i else 0) * x i)) =
        ∑ i : Fin n, M.q i * x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [↓reduceIte]
    have := hx.mul_self i
    calc
      x i * (M.q i * x i) = M.q i * (x i * x i) := by ring
      _ = M.q i * x i := by rw [this]
  have hupper :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        x i * ((if i = j then M.q i else if i < j then M.Q i j else 0) * x j)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.Q i j * x i * x j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : i < j := (Finset.mem_filter.1 hj).2
    have hne : i ≠ j := ne_of_lt hlt
    simp only [hne, ↓reduceIte, hlt]
    ring
  have hlower :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        x j * ((if j = i then M.q j else if j < i then M.Q j i else 0) * x i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hlt : i < j := (Finset.mem_filter.1 hj).2
    have hne : j ≠ i := ne_of_gt hlt
    have hnot : ¬ j < i := not_lt_of_gt hlt
    simp [hne, hnot]
  rw [hdiag, hupper, hlower, add_zero]

/-- Explicit QUBO model encoding `(c + ∑_i a_i x_i)^2 - c^2` on binary variables `x ∈ {0, 1}^n`
using only linear and quadratic terms (degree `≤ 2`, zero ancillary variables;
`main.tex:405, 431`). -/
@[expose, simps]
def QuboModel.ofAffineSq {n : ℕ} (c : ℝ) (a : Fin n → ℝ) : QuboModel n where
  q := fun i ↦ 2 * c * a i + a i ^ 2
  Q := Matrix.of fun i j ↦ 2 * a i * a j

/-- Exact QUBO representation of any squared affine linear form on binary variables:
`(c + ∑_i a_i x_i)^2 = (QuboModel.ofAffineSq c a).energy x + c^2` for all `x ∈ {0, 1}^n`. -/
theorem affineSq_eq_quboEnergy_add_const {n : ℕ} (c : ℝ) (a : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : IsBinaryConfig x) :
    (c + ∑ i : Fin n, a i * x i) ^ 2 = (QuboModel.ofAffineSq c a).energy x + c ^ 2 := by
  have hsq :
      (∑ i : Fin n, a i * x i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (a i * x i) * (a j * x j) := by
    rw [sq, Finset.sum_mul_sum]
  have hdecomp :
      (∑ i : Fin n, a i * x i) ^ 2 =
        (∑ i : Fin n, a i ^ 2 * x i) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          2 * a i * a j * x i * x j := by
    rw [hsq, double_sum_trichotomy]
    have hdiag : (∑ i : Fin n, (a i * x i) * (a i * x i)) = ∑ i : Fin n, a i ^ 2 * x i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        (a i * x i) * (a i * x i) = a i ^ 2 * (x i * x i) := by ring
        _ = a i ^ 2 * x i := by rw [hx.mul_self i]
    have hoff :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (a i * x i) * (a j * x j)) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (a j * x j) * (a i * x i)) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          2 * a i * a j * x i * x j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdiag, add_assoc, hoff]
  rw [QuboModel.energy_eq]
  simp only [QuboModel.ofAffineSq, Matrix.of_apply]
  have hlin :
      (∑ i : Fin n, (2 * c * a i + a i ^ 2) * x i) =
        2 * c * (∑ i : Fin n, a i * x i) + ∑ i : Fin n, a i ^ 2 * x i := by
    have hpt : ∀ i : Fin n, (2 * c * a i + a i ^ 2) * x i = 2 * c * (a i * x i) + a i ^ 2 * x i :=
      fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin]
  have hexp :
      (c + ∑ i : Fin n, a i * x i) ^ 2 =
        c ^ 2 + 2 * c * (∑ i : Fin n, a i * x i) + (∑ i : Fin n, a i * x i) ^ 2 := by
    ring
  rw [hexp, hdecomp]
  ring

/-! ### Base Fermat Objective Function (`main.tex:347-359`) -/

/-- `fermatObjective N x y = 0` iff `x^2 - y^2 = N` (`main.tex:350-358`). -/
theorem fermatObjective_eq_zero_iff (N : ℕ) (x y : ℝ) :
    fermatObjective N x y = 0 ↔ x ^ 2 - y ^ 2 = (N : ℝ) := by
  rw [fermatObjective_eq, sq_eq_zero_iff, sub_eq_zero]

/-- On natural numbers `y ≤ x`, `fermatObjective N x y = 0` iff `IsFermatRep N x y`
(`main.tex:348-358`). -/
theorem fermatObjective_nat_eq_zero_iff {N x y : ℕ} (hyx : y ≤ x) :
    fermatObjective N (x : ℝ) (y : ℝ) = 0 ↔ IsFermatRep N x y := by
  rw [fermatObjective_eq_zero_iff]
  refine ⟨fun h ↦ IsFermatRep.mk hyx ?_, fun h ↦ h.real_eq⟩
  have hle : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hyx 2
  have hint : ((x ^ 2 - y ^ 2 : ℕ) : ℝ) = (N : ℝ) := by
    rw [Nat.cast_sub hle]
    simpa using h
  exact_mod_cast hint

/-- For any odd `N`, the global minimizers of `fermatObjective N` over `{(x, y) ∈ ℕ × ℕ | y ≤ x}`
are precisely the Fermat representations `IsFermatRep N x y` (`main.tex:358`). -/
theorem fermatObjective_globalMin_iff_isFermatRep {N : ℕ} (hodd : Odd N) (x y : ℕ) :
    IsGlobalMinOn (fun p : ℕ × ℕ ↦ fermatObjective N (p.1 : ℝ) (p.2 : ℝ))
      (fun p ↦ p.2 ≤ p.1) (x, y) ↔ IsFermatRep N x y := by
  rw [isGlobalMinOn_iff]
  constructor
  · rintro ⟨hyx, hmin⟩
    have htriv := trivial_isFermatRep_of_odd hodd
    have h0 : fermatObjective N (((N + 1) / 2 : ℕ) : ℝ) (((N - 1) / 2 : ℕ) : ℝ) = 0 :=
      (fermatObjective_nat_eq_zero_iff htriv.le).2 htriv
    have hle : fermatObjective N (x : ℝ) (y : ℝ) ≤ 0 := by
      have := hmin ((N + 1) / 2, (N - 1) / 2) htriv.le
      linarith
    have heq : fermatObjective N (x : ℝ) (y : ℝ) = 0 :=
      le_antisymm hle (fermatObjective_nonneg N x y)
    exact (fermatObjective_nat_eq_zero_iff hyx).1 heq
  · intro hrep
    refine ⟨hrep.le, fun p _ ↦ ?_⟩
    rw [(fermatObjective_nat_eq_zero_iff hrep.le).2 hrep]
    exact fermatObjective_nonneg N p.1 p.2

/-! ### Non-Degenerate Joint Witness (§4) -/

/-- Non-degenerate 2-spin Ising–QUBO equivalence witness: for `h = ![1, -2]` and `J_{0,1} = 3`,
the ground state `σ = ![-1, 1]` maps to `x = ![0, 1]` and minimizes both Hamiltonians. -/
theorem ising_qubo_witness_two_spin :
    let M : IsingModel 2 := ⟨![1, -2], Matrix.of fun i j ↦ if i < j then (3 : ℝ) else 0⟩
    let σ : Fin 2 → ℝ := ![-1, 1]
    IsSpinConfig σ ∧ IsBinaryConfig (spinToBinary σ) ∧
      M.energy σ = -6 ∧ M.toQubo.energy (spinToBinary σ) + M.toQuboConst = -6 ∧
      IsGlobalMinOn M.energy IsSpinConfig σ ∧
      IsGlobalMinOn M.toQubo.energy IsBinaryConfig (spinToBinary σ) := by
  intro M σ
  have hσ : IsSpinConfig σ := by
    rw [isSpinConfig_iff]
    intro i
    fin_cases i <;> simp [σ]
  have hflt0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
  have hflt1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
  have hlt01 : (0 : Fin 2) < 1 := by decide
  have hE : M.energy σ = -6 := by
    simp only [M, σ, IsingModel.energy_eq, Fin.sum_univ_two, hflt0, hflt1, Finset.sum_singleton,
      Finset.sum_empty, Matrix.of_apply, hlt01, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]
    norm_num
  have hmin : IsGlobalMinOn M.energy IsSpinConfig σ := by
    rw [isGlobalMinOn_iff]
    refine ⟨hσ, fun τ hτ ↦ ?_⟩
    rw [hE]
    have h0 := (isSpinConfig_iff.1 hτ) 0
    have h1 := (isSpinConfig_iff.1 hτ) 1
    simp only [M, IsingModel.energy_eq, Fin.sum_univ_two, hflt0, hflt1, Finset.sum_singleton,
      Finset.sum_empty, Matrix.of_apply, hlt01, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
  refine ⟨hσ, isBinaryConfig_spinToBinary hσ, hE, ?_, hmin,
    (ising_globalMin_iff_toQubo M σ).1 hmin⟩
  rw [← M.energy_eq_toQubo σ, hE]

end Papers.arxiv_2508_10041
