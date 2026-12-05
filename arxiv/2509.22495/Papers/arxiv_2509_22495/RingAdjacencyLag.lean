module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Coombes, H G E Meijer, "Synchrony in
   firing rate neural networks with multiple delays: A harmonic balance approach",
   arXiv:2509.22495, https://arxiv.org/abs/2509.22495. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2509_22495.NetworkModel

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Circulant Ring Networks, Adjacency Lag Operator, and Fourier Mode Decoupling

This module formalizes Section 3 of S. Coombes and H. G. E. Meijer, *"Synchrony in firing rate
neural networks with multiple delays: A harmonic balance approach"* (`arXiv:2509.22495`), under
standard Lean axioms.

## Main declarations

1. **Ring distance & delay step**: `ringDist` (with `ringDist_symm`, `ringDist_self`,
   `ringDist_eq_zero_iff`, `two_mul_ringDist_le`, `ringDist_eq_ringDist_sub_zero`),
   `ringDelayProfile`, `ringDelayProfile_sub_eq_of_le_half`,
   `ringDelayProfile_sub_eq_neg_of_gt_half`, and `ringDelay_sub_counterexample_fin7`.
2. **Circulant ring networks & period-shift invariance**: `WilsonCowanNetwork.ofRing`,
   `WilsonCowanNetwork.ofRingDelayStep`, `ofRing_eq_ofRingDelayStep`, `ofRing_w_eq_rowCirculant`,
   `ofRing_w_isSymm`, `ofRing_τ_isSymm`, `ofRing_solves_synchronous_iff`, and
   `ofRingDelayStep_solves_add_period`.
3. **Variational linearization & Kronecker adjacency lag**: `ringUpsilon`, `ringSyncDriveU`,
   `ringSyncDriveV`, `ringVarBlock0`, `ringVarBlock`, `hasFDerivAt_ringNodeU`,
   `hasFDerivAt_ringNodeV`, `ringShiftMatrix` (`ringShiftMatrix_pow_eq_rowCirculant`,
   `ringShiftMatrix_pow_apply`, block lemmas), `SolvesRingVariationalComponentwise`,
   `SolvesRingVariationalKronecker`, and `ringVariational_componentwise_iff_kronecker`.
4. **Unitary Fourier diagonalization & mode decoupling**: `ringRootOfUnity`,
   `ringEigenMatrix` (`ringEigenMatrix_conjTranspose_mul_self`,
   `ringEigenMatrix_mul_conjTranspose_self`, `inv_ringEigenMatrix_mul_shift_pow_mul`),
   `SolvesRingVariationalKroneckerComplex`, `SolvesRingVariationalDiag`,
   `SolvesRingVariationalMode`, `ringVariational_kronecker_iff_diag`,
   `ringVariational_diag_iff_modeEquations`, `ringVariational_kronecker_iff_modeEquations`,
   `ringVariational_kroneckerComplex_ofReal_iff`, and
   `ringVariational_componentwise_iff_modeEquations`.

## Source correspondence

From `mnaHarmonicBalance.tex`, Section 3:
* `(3.1)`: `ringDist` and metric/shift lemmas.
* `(3.2)`–`(3.5)`: `WilsonCowanNetwork.ofRing`, circulant/symmetry properties, synchronous
  reduction.
* `(3.7)`–`(3.12)`: `ringUpsilon`, `ringVarBlock0`, `ringVarBlock`, `hasFDerivAt_ringNodeU`,
  `hasFDerivAt_ringNodeV`, `ringShiftMatrix`, `ringVariational_componentwise_iff_kronecker`.
* `(3.13)`–`(3.15)`: `ringRootOfUnity`, `ringEigenMatrix`, unitarity & simultaneous
  diagonalization, `ringVariational_kronecker_iff_modeEquations`,
  `ringVariational_componentwise_iff_modeEquations`.
* Section 3.3 (line 419) & Fig. 3 caption: `ringDelayProfile` first-difference lemmas,
  `ringDelay_sub_counterexample_fin7`, `WilsonCowanNetwork.ofRingDelayStep`,
  `ofRingDelayStep_solves_add_period`.

## Formalization Notes

In Section 3.3 (line 419), `τ_inter = τ_j - τ_{j-1}` is stated for all `j = 2, ..., N - 1`
with `τ_j = dist(j, 0) / c`. Because `dist(j, 0) = min(j, N - j)` wraps at `N / 2`,
`τ_j - τ_{j-1}` equals `+1 / c` for `2 ≤ j ≤ ⌊N / 2⌋`, `0` at `(N + 1) / 2` for odd `N`, and
`-1 / c` for `⌈N / 2⌉ + 1 ≤ j ≤ N - 1` (`ringDelay_sub_counterexample_fin7`). Defining
`τ_{ij} = dist(i, j) * τ_inter` (`WilsonCowanNetwork.ofRingDelayStep`) preserves delay
period-shift invariance (`ofRingDelayStep_solves_add_period`).
-/

@[expose] public section

namespace Papers.arxiv_2509_22495

open Filter Function Matrix Set Topology
open scoped Kronecker

/-! ### Ring distance and repaired inter-node delay step -/

/-- Shortest-path cyclic distance `min |i - j| (N - |i - j|)` between nodes `i` and `j` on an
`N`-node ring. -/
def ringDist (N : ℕ) (i j : Fin N) : ℕ :=
  min (Int.natAbs ((i : ℤ) - j)) (N - Int.natAbs ((i : ℤ) - j))

/-- Unfolding lemma for `ringDist`. -/
lemma ringDist_def (N : ℕ) (i j : Fin N) :
    ringDist N i j = min (Int.natAbs ((i : ℤ) - j)) (N - Int.natAbs ((i : ℤ) - j)) := rfl

/-- Cyclic ring distance is symmetric: `ringDist N i j = ringDist N j i`. -/
theorem ringDist_symm (N : ℕ) (i j : Fin N) : ringDist N i j = ringDist N j i := by
  have h : Int.natAbs ((i : ℤ) - j) = Int.natAbs ((j : ℤ) - i) := by omega
  simp only [ringDist_def, h]

/-- Cyclic ring distance from a node to itself vanishes: `ringDist N i i = 0`. -/
@[simp, grind =] theorem ringDist_self (N : ℕ) (i : Fin N) : ringDist N i i = 0 := by
  simp [ringDist_def]

/-- Cyclic ring distance vanishes if and only if the two node indices coincide. -/
@[simp, grind =] theorem ringDist_eq_zero_iff (N : ℕ) (i j : Fin N) :
    ringDist N i j = 0 ↔ i = j := by
  simp only [ringDist_def, Nat.min_eq_zero_iff, Fin.ext_iff]; omega

/-- Twice the cyclic ring distance is at most the ring size `N`. -/
theorem two_mul_ringDist_le (N : ℕ) (i j : Fin N) : 2 * ringDist N i j ≤ N := by
  simp only [ringDist_def]; omega

/-- Cyclic ring distance is invariant under index translation:
`ringDist N i j = ringDist N (j - i) 0`. -/
theorem ringDist_eq_ringDist_sub_zero (N : ℕ) [NeZero N] (i j : Fin N) :
    ringDist N i j = ringDist N (j - i) 0 := by
  simp only [ringDist_def, Fin.val_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast, Fin.val_sub]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · have hmod : ((N - (i : ℕ)) + (j : ℕ)) % N = (j : ℕ) - (i : ℕ) := by
      have h1 : (N - (i : ℕ)) + (j : ℕ) = ((j : ℕ) - (i : ℕ)) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega
  · have hmod : ((N - (i : ℕ)) + (j : ℕ)) % N = N - ((i : ℕ) - (j : ℕ)) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmod]; omega

/-- Conduction-speed ring delay profile `τ_k = dist(k, 0) / c` for node offset `k : Fin N`. -/
noncomputable def ringDelayProfile (N : ℕ) (c : ℝ) (k : Fin N) : ℝ :=
  (ringDist N k ⟨0, k.pos⟩ : ℝ) / c

/-- Unfolding lemma for `ringDelayProfile` when `[NeZero N]`. -/
lemma ringDelayProfile_def (N : ℕ) [NeZero N] (c : ℝ) (k : Fin N) :
    ringDelayProfile N c k = (ringDist N k 0 : ℝ) / c := rfl

/-- On the first half of the ring (`2 ≤ k` and `2 * k ≤ N`), consecutive delay differences equal
`1 / c`. -/
theorem ringDelayProfile_sub_eq_of_le_half {N : ℕ} {c : ℝ} (hc : c ≠ 0) {k : ℕ}
    (hk2 : 2 ≤ k) (hkN : 2 * k ≤ N) :
    ringDelayProfile N c ⟨k, by omega⟩ - ringDelayProfile N c ⟨k - 1, by omega⟩ = 1 / c := by
  simp only [ringDelayProfile, ringDist_def, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  field_simp [hc]; ring

/-- On the wrap-around second half of the ring (`N < 2 * k - 1` and `k < N`), consecutive delay
differences equal `-1 / c`. -/
theorem ringDelayProfile_sub_eq_neg_of_gt_half {N : ℕ} {c : ℝ} (hc : c ≠ 0) {k : ℕ}
    (hgt : N < 2 * k - 1) (hkN : k < N) :
    ringDelayProfile N c ⟨k, hkN⟩ - ringDelayProfile N c ⟨k - 1, by omega⟩ = -1 / c := by
  simp only [ringDelayProfile, ringDist_def, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
  rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  field_simp [hc]; ring

/-- Concrete `N = 7` counterexample to constant first differences `τ_j - τ_{j-1}`: on a 7-node
ring with `0 < c`, `τ_2 - τ_1 = 1 / c`, `τ_6 - τ_5 = -1 / c`, `τ_4 - τ_3 = 0`, and
`τ_2 - τ_1 ≠ τ_6 - τ_5`. -/
theorem ringDelay_sub_counterexample_fin7 {c : ℝ} (hc : 0 < c) :
    ringDelayProfile 7 c 2 - ringDelayProfile 7 c 1 = 1 / c ∧
      ringDelayProfile 7 c 6 - ringDelayProfile 7 c 5 = -1 / c ∧
      ringDelayProfile 7 c 4 - ringDelayProfile 7 c 3 = 0 ∧
      ringDelayProfile 7 c 2 - ringDelayProfile 7 c 1 ≠
        ringDelayProfile 7 c 6 - ringDelayProfile 7 c 5 := by
  have h21 : ringDelayProfile 7 c 2 - ringDelayProfile 7 c 1 = 1 / c :=
    ringDelayProfile_sub_eq_of_le_half hc.ne' (by decide) (by decide)
  have h65 : ringDelayProfile 7 c 6 - ringDelayProfile 7 c 5 = -1 / c :=
    ringDelayProfile_sub_eq_neg_of_gt_half hc.ne' (by decide) (by decide)
  have h43 : ringDelayProfile 7 c 4 - ringDelayProfile 7 c 3 = 0 := by
    simp only [ringDelayProfile_def]
    have hd4 : ringDist 7 4 0 = 3 := by decide
    have hd3 : ringDist 7 3 0 = 3 := by decide
    rw [hd4, hd3, sub_self]
  refine ⟨h21, h65, h43, ?_⟩
  rw [h21, h65]; intro heq
  have hpos : (0 : ℝ) < c⁻¹ := inv_pos.mpr hc
  rw [one_div, neg_div, one_div] at heq; linarith

/-! ### Circulant ring networks and delay period-shift invariance -/

namespace WilsonCowanNetwork

/-- Distance-dependent Wilson–Cowan ring network parameterized by conduction speed `c`. -/
noncomputable def ofRing (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) : WilsonCowanNetwork N where
  κ := κ; β := β; Iu := Iu; Iv := Iv; wuu := wuu; wvu := wvu; wuv := wuv; wvv := wvv
  τ₀ := τ₀; ε := ε
  w := Matrix.of fun i j ↦ wProf (ringDist N i j)
  τ := Matrix.of fun i j ↦ if i = j then τ₀ else (ringDist N i j : ℝ) / c

lemma ofRing_def (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) :
    ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf =
      { κ := κ, β := β, Iu := Iu, Iv := Iv, wuu := wuu, wvu := wvu, wuv := wuv, wvv := wvv,
        τ₀ := τ₀, ε := ε,
        w := Matrix.of fun i j ↦ wProf (ringDist N i j),
        τ := Matrix.of fun i j ↦ if i = j then τ₀ else (ringDist N i j : ℝ) / c } := rfl

@[simp, grind =] lemma ofRing_κ (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) : (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).κ = κ := rfl
@[simp, grind =] lemma ofRing_β (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) : (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).β = β := rfl
@[simp, grind =] lemma ofRing_Iu (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) : (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).Iu = Iu := rfl
@[simp, grind =] lemma ofRing_Iv (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) : (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).Iv = Iv := rfl
@[simp, grind =] lemma ofRing_wuu (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) : (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).wuu = wuu := rfl
@[simp, grind =] lemma ofRing_wvu (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) : (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).wvu = wvu := rfl
@[simp, grind =] lemma ofRing_wuv (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) : (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).wuv = wuv := rfl
@[simp, grind =] lemma ofRing_wvv (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) : (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).wvv = wvv := rfl
@[simp, grind =] lemma ofRing_τ₀ (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) : (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).τ₀ = τ₀ := rfl
@[simp, grind =] lemma ofRing_ε (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) : (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).ε = ε := rfl
@[simp, grind =] lemma ofRing_w (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) :
    (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).w =
      Matrix.of fun i j ↦ wProf (ringDist N i j) := rfl
@[simp, grind =] lemma ofRing_τ (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) :
    (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).τ =
      Matrix.of fun i j ↦ if i = j then τ₀ else (ringDist N i j : ℝ) / c := rfl

/-- Distance-dependent Wilson–Cowan ring network parameterized by inter-node delay step
`τInter`. -/
def ofRingDelayStep (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε τInter : ℝ)
    (wProf : ℕ → ℝ) : WilsonCowanNetwork N where
  κ := κ; β := β; Iu := Iu; Iv := Iv; wuu := wuu; wvu := wvu; wuv := wuv; wvv := wvv
  τ₀ := τ₀; ε := ε
  w := Matrix.of fun i j ↦ wProf (ringDist N i j)
  τ := Matrix.of fun i j ↦ if i = j then τ₀ else (ringDist N i j : ℝ) * τInter

/-- `ofRing` with conduction speed `c` coincides with `ofRingDelayStep` with `τInter = c⁻¹`. -/
theorem ofRing_eq_ofRingDelayStep (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) :
    ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf =
      ofRingDelayStep N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c⁻¹ wProf := by
  ext i j <;> simp [ofRing, ofRingDelayStep, div_eq_mul_inv]

/-- The connectivity matrix `(ofRing ...).w` is row-circulant with first row
`k ↦ wProf (ringDist N k 0)`. -/
theorem ofRing_w_eq_rowCirculant (N : ℕ) [NeZero N] (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) :
    (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).w =
      Matrix.rowCirculant (fun k : Fin N ↦ wProf (ringDist N k 0)) := by
  ext i j; simp only [ofRing, Matrix.of_apply, Matrix.rowCirculant_apply]
  rw [ringDist_eq_ringDist_sub_zero]

/-- The connectivity matrix `(ofRing ...).w` is symmetric. -/
theorem ofRing_w_isSymm (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) :
    (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).w.IsSymm := by
  ext i j; simp [ofRing, ringDist_symm]

/-- The delay matrix `(ofRing ...).τ` is symmetric. -/
theorem ofRing_τ_isSymm (N : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) :
    (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).τ.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ofRing, Matrix.of_apply, eq_comm (a := j) (b := i),
    ringDist_symm]

/-- Synchronous trajectories `(uBar, vBar)` solve the ring network if and only if they solve the
reduced single-node multi-delay system `SolvesSyncReduced`. -/
theorem ofRing_solves_synchronous_iff (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) :
    (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).Solves (fun _ ↦ uBar) (fun _ ↦ vBar) ↔
      SolvesSyncReduced κ β Iu Iv wuu wvu wuv wvv τ₀ ε
        (fun k ↦ wProf (ringDist N k 0))
        (fun k ↦ if k = 0 then τ₀ else (ringDist N k 0 : ℝ) / c) uBar vBar := by
  refine (ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).solves_synchronous_iff_of_perm
    (fun k ↦ wProf (ringDist N k 0))
    (fun k ↦ if k = 0 then τ₀ else (ringDist N k 0 : ℝ) / c) uBar vBar fun i ↦ ?_
  refine ⟨Equiv.subRight i, fun j ↦ ?_⟩
  simp only [ofRing, Matrix.of_apply, Equiv.subRight_apply]
  rw [ringDist_eq_ringDist_sub_zero]
  refine ⟨rfl, ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    simp [hij, hji]

private lemma periodic_sub_nat_mul {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T)
    (n : ℕ) (x : ℝ) : f (x - (n : ℝ) * T) = f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h : x - ((n + 1 : ℕ) : ℝ) * T = (x - T) - (n : ℝ) * T := by push_cast; ring
    rw [h, ih, ← hf (x - T), sub_add_cancel]

/-- Delay period-shift invariance (Figure 3 caption / Section 3.3.1): if `(u, v)` solves the
distance-step ring network with inter-node delay `τInter` and each `u j` is `T`-periodic, then
`(u, v)` also solves the ring network with shifted inter-node delay `τInter + T`. -/
theorem ofRingDelayStep_solves_add_period (N : ℕ)
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε τInter T : ℝ) (wProf : ℕ → ℝ)
    (u v : Fin N → ℝ → ℝ)
    (hsol : (ofRingDelayStep N κ β Iu Iv wuu wvu wuv wvv τ₀ ε τInter wProf).Solves u v)
    (hper : ∀ j : Fin N, Function.Periodic (u j) T) :
    (ofRingDelayStep N κ β Iu Iv wuu wvu wuv wvv τ₀ ε (τInter + T) wProf).Solves u v := by
  intro i t
  have hi := hsol i t
  simp only [ofRingDelayStep, Matrix.of_apply] at hi ⊢
  have hsum :
      ∑ j : Fin N, wProf (ringDist N i j) *
        u j (t - if i = j then τ₀ else (ringDist N i j : ℝ) * (τInter + T)) =
      ∑ j : Fin N, wProf (ringDist N i j) *
        u j (t - if i = j then τ₀ else (ringDist N i j : ℝ) * τInter) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hsub : t - (ringDist N i j : ℝ) * (τInter + T) =
          (t - (ringDist N i j : ℝ) * τInter) - (ringDist N i j : ℝ) * T := by ring
      rw [hsub, periodic_sub_nat_mul (hper j)]
  rwa [hsum]

end WilsonCowanNetwork

/-! ### Variational linearization and Kronecker adjacency lag operator -/

/-- Relative time-scale diagonal matrix `Υ = diag(1, κ⁻¹)`. -/
noncomputable def ringUpsilon (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, κ⁻¹]

/-- Unfolding lemma for `ringUpsilon`. -/
lemma ringUpsilon_def (κ : ℝ) : ringUpsilon κ = !![1, 0; 0, κ⁻¹] := rfl

@[simp, grind =] lemma ringUpsilon_zero_zero (κ : ℝ) : ringUpsilon κ 0 0 = 1 := rfl
@[simp, grind =] lemma ringUpsilon_zero_one (κ : ℝ) : ringUpsilon κ 0 1 = 0 := rfl
@[simp, grind =] lemma ringUpsilon_one_zero (κ : ℝ) : ringUpsilon κ 1 0 = 0 := rfl
@[simp, grind =] lemma ringUpsilon_one_one (κ : ℝ) : ringUpsilon κ 1 1 = κ⁻¹ := rfl

/-- Synchronous excitatory total synaptic drive `χ_{\overline{u}}(t)`. -/
noncomputable def ringSyncDriveU (N : ℕ) [NeZero N] (Iu wuu wvu τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (t : ℝ) : ℝ :=
  Iu + wuu * uBar (t - τ₀) - wvu * vBar (t - τ₀) +
    ε * ∑ j : Fin N, wProf (ringDist N j 0) *
      uBar (t - if j = 0 then τ₀ else (ringDist N j 0 : ℝ) / c)

/-- Unfolding lemma for `ringSyncDriveU`. -/
lemma ringSyncDriveU_def (N : ℕ) [NeZero N] (Iu wuu wvu τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (t : ℝ) :
    ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t =
      Iu + wuu * uBar (t - τ₀) - wvu * vBar (t - τ₀) +
        ε * ∑ j : Fin N, wProf (ringDist N j 0) *
          uBar (t - if j = 0 then τ₀ else (ringDist N j 0 : ℝ) / c) := rfl

/-- Synchronous inhibitory total synaptic drive `χ_{\overline{v}}(t)`. -/
def ringSyncDriveV (Iv wuv wvv τ₀ : ℝ) (uBar vBar : ℝ → ℝ) (t : ℝ) : ℝ :=
  Iv + wuv * uBar (t - τ₀) - wvv * vBar (t - τ₀)

/-- Unfolding lemma for `ringSyncDriveV`. -/
lemma ringSyncDriveV_def (Iv wuv wvv τ₀ : ℝ) (uBar vBar : ℝ → ℝ) (t : ℝ) :
    ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t =
      Iv + wuv * uBar (t - τ₀) - wvv * vBar (t - τ₀) := rfl

/-- Self-delay `2 × 2` variational Jacobian block `W_0(t)`. -/
noncomputable def ringVarBlock0 (N : ℕ) [NeZero N] (β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let f'u := deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t)
  let f'v := deriv (activation β) (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t)
  !![f'u * (wuu + ε * wProf 0), -f'u * wvu; f'v * wuv, -f'v * wvv]

/-- Unfolding lemma for `ringVarBlock0`. -/
lemma ringVarBlock0_def (N : ℕ) [NeZero N] (β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (t : ℝ) :
    ringVarBlock0 N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar t =
      let f'u := deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t)
      let f'v := deriv (activation β) (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t)
      !![f'u * (wuu + ε * wProf 0), -f'u * wvu; f'v * wuv, -f'v * wvv] := rfl

/-- Inter-node `2 × 2` variational Jacobian block `W_k(t)` for offset `k : Fin N`. -/
noncomputable def ringVarBlock (N : ℕ) [NeZero N] (β Iu wuu wvu τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (k : Fin N) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let f'u := deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t)
  !![ε * f'u * wProf (ringDist N k 0), 0; 0, 0]

/-- Unfolding lemma for `ringVarBlock`. -/
lemma ringVarBlock_def (N : ℕ) [NeZero N] (β Iu wuu wvu τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (k : Fin N) (t : ℝ) :
    ringVarBlock N β Iu wuu wvu τ₀ ε c wProf uBar vBar k t =
      let f'u := deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t)
      !![ε * f'u * wProf (ringDist N k 0), 0; 0, 0] := rfl

/-- Delay associated with ring offset `k : Fin N`: self-delay `τ₀` at `k = 0`, and
`dist(k, 0) / c` otherwise. -/
noncomputable def ringDelayAt (N : ℕ) [NeZero N] (τ₀ c : ℝ) (k : Fin N) : ℝ :=
  if k = 0 then τ₀ else (ringDist N k 0 : ℝ) / c

/-- Unfolding lemma for `ringDelayAt`. -/
lemma ringDelayAt_def (N : ℕ) [NeZero N] (τ₀ c : ℝ) (k : Fin N) :
    ringDelayAt N τ₀ c k = if k = 0 then τ₀ else (ringDist N k 0 : ℝ) / c := rfl

@[simp, grind =] lemma ringDelayAt_zero (N : ℕ) [NeZero N] (τ₀ c : ℝ) :
    ringDelayAt N τ₀ c 0 = τ₀ := by simp [ringDelayAt]

@[simp] lemma ringDelayAt_of_ne_zero (N : ℕ) [NeZero N] (τ₀ c : ℝ) {k : Fin N} (hk : k ≠ 0) :
    ringDelayAt N τ₀ c k = (ringDist N k 0 : ℝ) / c := by simp [ringDelayAt, hk]

/-- Combined `2 × 2` variational Jacobian block `W_k(t)` for `k : Fin N` (`W_0(t)` at `k = 0`). -/
noncomputable def ringVarBlockAt (N : ℕ) [NeZero N] (β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (k : Fin N) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k = 0 then ringVarBlock0 N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar t
  else ringVarBlock N β Iu wuu wvu τ₀ ε c wProf uBar vBar k t

@[simp, grind =] lemma ringVarBlockAt_zero (N : ℕ) [NeZero N] (β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (t : ℝ) :
    ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar 0 t =
      ringVarBlock0 N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar t := by
  simp [ringVarBlockAt]

@[simp] lemma ringVarBlockAt_of_ne_zero (N : ℕ) [NeZero N] (β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) {k : Fin N} (hk : k ≠ 0) (t : ℝ) :
    ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t =
      ringVarBlock N β Iu wuu wvu τ₀ ε c wProf uBar vBar k t := by
  simp [ringVarBlockAt, hk]

/-- Excitatory right-hand side of node `i` as a function of instantaneous and delayed states
`(u_i(t), u_i(t - τ_0), v_i(t - τ_0), (u_j(t - τ_{ij}))_j)`. -/
noncomputable def ringNodeU (N : ℕ) (β Iu wuu wvu ε : ℝ) (wProf : ℕ → ℝ) (i : Fin N)
    (x : ℝ × ℝ × ℝ × (Fin N → ℝ)) : ℝ :=
  -x.1 + activation β (Iu + wuu * x.2.1 - wvu * x.2.2.1 +
    ε * ∑ j : Fin N, wProf (ringDist N i j) * x.2.2.2 j)

/-- Unfolding lemma for `ringNodeU`. -/
lemma ringNodeU_def (N : ℕ) (β Iu wuu wvu ε : ℝ) (wProf : ℕ → ℝ) (i : Fin N)
    (x : ℝ × ℝ × ℝ × (Fin N → ℝ)) :
    ringNodeU N β Iu wuu wvu ε wProf i x =
      -x.1 + activation β (Iu + wuu * x.2.1 - wvu * x.2.2.1 +
        ε * ∑ j : Fin N, wProf (ringDist N i j) * x.2.2.2 j) := rfl

/-- Inhibitory right-hand side of a node as a function of `(v_i(t), u_i(t - τ_0), v_i(t - τ_0))`. -/
noncomputable def ringNodeV (κ β Iv wuv wvv : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  (-y.1 + activation β (Iv + wuv * y.2.1 - wvv * y.2.2)) / κ

/-- Unfolding lemma for `ringNodeV`. -/
lemma ringNodeV_def (κ β Iv wuv wvv : ℝ) (y : ℝ × ℝ × ℝ) :
    ringNodeV κ β Iv wuv wvv y = (-y.1 + activation β (Iv + wuv * y.2.1 - wvv * y.2.2)) / κ := rfl

/-- Continuous linear map extracting the synaptic drive perturbation for node `i`. -/
noncomputable def ringNodeUDriveLin (N : ℕ) (wuu wvu ε : ℝ) (wProf : ℕ → ℝ)
    (i : Fin N) : (ℝ × ℝ × ℝ × (Fin N → ℝ)) →L[ℝ] ℝ :=
  let pU := (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin N → ℝ))).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × (Fin N → ℝ)))
  let pV := (ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin N → ℝ))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × (Fin N → ℝ))))
  let pNet := (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin N → ℝ))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × (Fin N → ℝ))))
  wuu • pU - wvu • pV +
    ∑ j : Fin N, (ε * wProf (ringDist N i j)) •
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) j).comp pNet)

@[simp, grind =]
lemma ringNodeUDriveLin_apply (N : ℕ) (wuu wvu ε : ℝ) (wProf : ℕ → ℝ)
    (i : Fin N) (dx : ℝ × ℝ × ℝ × (Fin N → ℝ)) :
    ringNodeUDriveLin N wuu wvu ε wProf i dx =
      wuu * dx.2.1 - wvu * dx.2.2.1 +
        ε * ∑ j : Fin N, wProf (ringDist N i j) * dx.2.2.2 j := by
  simp only [ringNodeUDriveLin, add_apply, sub_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Fréchet linearization of `ringNodeU` around the synchronous trajectory `(uBar, vBar)` at time
`t`. -/
theorem hasFDerivAt_ringNodeU (N : ℕ) [NeZero N] (β Iu wuu wvu τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (i : Fin N) (t : ℝ) :
    let xBar : ℝ × ℝ × ℝ × (Fin N → ℝ) :=
      (uBar t, uBar (t - τ₀), vBar (t - τ₀),
        fun j ↦ uBar (t - if i = j then τ₀ else (ringDist N i j : ℝ) / c))
    let f'u := deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t)
    HasFDerivAt (ringNodeU N β Iu wuu wvu ε wProf i)
      (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × (Fin N → ℝ)) +
        f'u • ringNodeUDriveLin N wuu wvu ε wProf i)
      xBar := by
  intro xBar f'u
  have hdrive : Iu + wuu * xBar.2.1 - wvu * xBar.2.2.1 +
      ε * ∑ j : Fin N, wProf (ringDist N i j) * xBar.2.2.2 j =
      ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t := by
    simp only [xBar, ringSyncDriveU_def]; congr 2
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
    simp only [Equiv.subRight_apply]; rw [ringDist_eq_ringDist_sub_zero]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij); simp [hij, hji]
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦ -x.1)
      (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × (Fin N → ℝ))) xBar :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × (Fin N → ℝ))).hasFDerivAt.neg
  have harg : HasFDerivAt (fun x : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦
      Iu + wuu * x.2.1 - wvu * x.2.2.1 +
        ε * ∑ j : Fin N, wProf (ringDist N i j) * x.2.2.2 j)
      (ringNodeUDriveLin N wuu wvu ε wProf i) xBar := by
    have heq : (fun x : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦
        Iu + wuu * x.2.1 - wvu * x.2.2.1 +
          ε * ∑ j : Fin N, wProf (ringDist N i j) * x.2.2.2 j) =
        fun x ↦ Iu + ringNodeUDriveLin N wuu wvu ε wProf i x := by
      ext x; rw [ringNodeUDriveLin_apply]; ring
    rw [heq]; exact (ringNodeUDriveLin N wuu wvu ε wProf i).hasFDerivAt.const_add Iu
  have hd : HasDerivAt (activation β) f'u
      (Iu + wuu * xBar.2.1 - wvu * xBar.2.2.1 +
        ε * ∑ j : Fin N, wProf (ringDist N i j) * xBar.2.2.2 j) := by
    rw [hdrive]
    change HasDerivAt (activation β)
      (deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t))
      (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t)
    rw [deriv_activation]; exact hasDerivAt_activation β _
  exact h1.add (HasDerivAt.comp_hasFDerivAt (h₂ := activation β) xBar hd harg)

/-- Continuous linear map extracting the inhibitory synaptic drive perturbation. -/
noncomputable def ringNodeVDriveLin (wuv wvv : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  let pU := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let pV := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  wuv • pU - wvv • pV

@[simp, grind =]
lemma ringNodeVDriveLin_apply (wuv wvv : ℝ) (dy : ℝ × ℝ × ℝ) :
    ringNodeVDriveLin wuv wvv dy = wuv * dy.2.1 - wvv * dy.2.2 := by
  simp only [ringNodeVDriveLin, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]

/-- Fréchet linearization of `ringNodeV` around the synchronous trajectory `(uBar, vBar)` at time
`t`. -/
theorem hasFDerivAt_ringNodeV (κ β Iv wuv wvv τ₀ : ℝ) (uBar vBar : ℝ → ℝ) (t : ℝ) :
    let yBar : ℝ × ℝ × ℝ := (vBar t, uBar (t - τ₀), vBar (t - τ₀))
    let f'v := deriv (activation β) (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t)
    HasFDerivAt (ringNodeV κ β Iv wuv wvv)
      (κ⁻¹ • (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + f'v • ringNodeVDriveLin wuv wvv))
      yBar := by
  intro yBar f'v
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ -y.1) (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) yBar :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.neg
  have harg : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ Iv + wuv * y.2.1 - wvv * y.2.2)
      (ringNodeVDriveLin wuv wvv) yBar := by
    have heq : (fun y : ℝ × ℝ × ℝ ↦ Iv + wuv * y.2.1 - wvv * y.2.2) =
        fun y ↦ Iv + ringNodeVDriveLin wuv wvv y := by ext y; rw [ringNodeVDriveLin_apply]; ring
    rw [heq]; exact (ringNodeVDriveLin wuv wvv).hasFDerivAt.const_add Iv
  have hd : HasDerivAt (activation β) f'v (Iv + wuv * yBar.2.1 - wvv * yBar.2.2) := by
    change HasDerivAt (activation β)
      (deriv (activation β) (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t))
      (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t)
    rw [deriv_activation]; exact hasDerivAt_activation β _
  have hdiv : (ringNodeV κ β Iv wuv wvv) =
      fun y ↦ κ⁻¹ * (-y.1 + activation β (Iv + wuv * y.2.1 - wvv * y.2.2)) := by
    ext y; simp [ringNodeV, div_eq_inv_mul]
  rw [hdiv]
  exact (h1.add (HasDerivAt.comp_hasFDerivAt (h₂ := activation β) yBar hd harg)).const_smul κ⁻¹

/-- Cyclic forward-shift generator matrix `C` on `Fin N` (`C_{ij} = 1` iff `j - i = 1`). -/
def ringShiftMatrix : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ
  | 0 => 0
  | _ + 1 => Matrix.rowCirculant (Pi.single (1 : Fin _) (1 : ℝ))

/-- Unfolding lemma for `ringShiftMatrix` when `[NeZero N]`. -/
lemma ringShiftMatrix_def (N : ℕ) [NeZero N] :
    ringShiftMatrix N = Matrix.rowCirculant (Pi.single (1 : Fin N) (1 : ℝ)) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ _ => rfl

@[simp, grind =]
lemma ringShiftMatrix_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    ringShiftMatrix N i j = if j - i = 1 then 1 else 0 := by
  rw [ringShiftMatrix_def, Matrix.rowCirculant_apply, Pi.single_apply]

private lemma rowCirculant_single_mul_single (N : ℕ) [NeZero N] (a b : Fin N) :
    Matrix.rowCirculant (Pi.single a (1 : ℝ)) * Matrix.rowCirculant (Pi.single b (1 : ℝ)) =
      Matrix.rowCirculant (Pi.single (a + b) (1 : ℝ)) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.rowCirculant_apply]
  rw [Finset.sum_eq_single (i + a)]
  · have hsub : j - (i + a) = b ↔ j - i = a + b := by
      rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]; constructor <;> intro h <;> (rw [h]; abel)
    simp [Pi.single_apply, hsub]
  · intro l _ hne; have hli : l - i ≠ a := fun h ↦ hne (eq_add_of_sub_eq' h)
    simp [Pi.single_apply, hli]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma ringShiftMatrix_pow_nat (N : ℕ) [NeZero N] (m : ℕ) :
    ringShiftMatrix N ^ m = Matrix.rowCirculant (Pi.single (Fin.ofNat N m) (1 : ℝ)) := by
  induction m with
  | zero =>
    rw [pow_zero]; have h0 : Fin.ofNat N 0 = 0 := by ext; exact Nat.zero_mod N
    rw [h0]; exact (Matrix.rowCirculant_single_one (R := ℝ) (n := N)).symm
  | succ m ih =>
    rw [pow_succ, ih, ringShiftMatrix_def, rowCirculant_single_mul_single]
    congr 2; ext; simp [Fin.val_add]

/-- Every power `C ^ k` of `ringShiftMatrix N` is row-circulant with generator `Pi.single k 1`. -/
theorem ringShiftMatrix_pow_eq_rowCirculant (N : ℕ) [NeZero N] (k : Fin N) :
    ringShiftMatrix N ^ (k : ℕ) = Matrix.rowCirculant (Pi.single k (1 : ℝ)) := by
  have hk : Fin.ofNat N (k : ℕ) = k := by ext; exact Nat.mod_eq_of_lt k.isLt
  rw [ringShiftMatrix_pow_nat, hk]

/-- Entrywise formula `(C ^ k)_{ij} = if j - i = k then 1 else 0`. -/
theorem ringShiftMatrix_pow_apply (N : ℕ) [NeZero N] (k : ℕ) (i j : Fin N) :
    (ringShiftMatrix N ^ k) i j = if j - i = Fin.ofNat N k then 1 else 0 := by
  rw [ringShiftMatrix_pow_nat, Matrix.rowCirculant_apply, Pi.single_apply]

@[simp]
lemma ringShiftMatrix_pow_fin_apply (N : ℕ) [NeZero N] (k i j : Fin N) :
    (ringShiftMatrix N ^ (k : ℕ)) i j = if j - i = k then 1 else 0 := by
  have hk : Fin.ofNat N (k : ℕ) = k := by ext; exact Nat.mod_eq_of_lt k.isLt
  rw [ringShiftMatrix_pow_apply, hk]

private lemma fin_succ_succ_one_val (m : ℕ) : ((1 : Fin (m + 1 + 1)) : ℕ) = 1 :=
  (Fin.val_one' (m + 1 + 1)).trans (Nat.mod_eq_of_lt (by omega))

/-- Top-left block of `ringShiftMatrix (m + 1)` vanishes. -/
theorem ringShiftMatrix_succ_apply_topLeft (m : ℕ) (i : Fin m) :
    ringShiftMatrix (m + 1) i.castSucc 0 = 0 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have h : (0 - i.castSucc : Fin (m + 1 + 1)) ≠ 1 := by
      intro h1; rw [sub_eq_iff_eq_add, Fin.ext_iff] at h1
      have hi : (i : ℕ) < m + 1 := i.isLt
      simp only [Fin.val_zero, Fin.val_add, Fin.val_castSucc, fin_succ_succ_one_val] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    rw [ringShiftMatrix_apply]; split_ifs with h1 <;> [exact absurd h1 h; rfl]

/-- Top-right block of `ringShiftMatrix (m + 1)` is the `(m × m)` identity matrix `I_m`. -/
theorem ringShiftMatrix_succ_apply_topRight (m : ℕ) (i j : Fin m) :
    ringShiftMatrix (m + 1) i.castSucc j.succ = if i = j then 1 else 0 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [ringShiftMatrix_apply]
    have heq : (j.succ - i.castSucc : Fin (m + 1 + 1)) = 1 ↔ i = j := by
      rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.ext_iff]
      have hi : (i : ℕ) < m + 1 := i.isLt
      simp only [Fin.val_succ, Fin.val_add, Fin.val_castSucc, fin_succ_succ_one_val]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [heq]

/-- Bottom-left corner `(last m, 0)` of `ringShiftMatrix (m + 1)` equals `1`. -/
theorem ringShiftMatrix_succ_apply_bottomLeft (m : ℕ) :
    ringShiftMatrix (m + 1) (Fin.last m) 0 = 1 := by
  cases m with
  | zero => rfl
  | succ m =>
    have h : (0 - Fin.last (m + 1) : Fin (m + 1 + 1)) = 1 := by
      apply Fin.ext; rw [fin_succ_succ_one_val, Fin.val_sub]
      simp only [Fin.val_zero, Fin.val_last, add_zero]
      have hsub : m + 1 + 1 - (m + 1) = 1 := by omega
      rw [hsub]; exact Nat.mod_eq_of_lt (by omega)
    rw [ringShiftMatrix_apply]; simp [h]

/-- Bottom-right block of `ringShiftMatrix (m + 1)` vanishes. -/
theorem ringShiftMatrix_succ_apply_bottomRight (m : ℕ) (j : Fin m) :
    ringShiftMatrix (m + 1) (Fin.last m) j.succ = 0 := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    have h : (j.succ - Fin.last (m + 1) : Fin (m + 1 + 1)) ≠ 1 := by
      intro h1; rw [sub_eq_iff_eq_add, Fin.ext_iff] at h1
      have hj : (j : ℕ) < m + 1 := j.isLt
      simp only [Fin.val_succ, Fin.val_add, Fin.val_last, fin_succ_succ_one_val] at h1
      have hadd : 1 + (m + 1) = m + 1 + 1 := by omega
      rw [hadd, Nat.mod_self] at h1; omega
    rw [ringShiftMatrix_apply]; split_ifs with h1 <;> [exact absurd h1 h; rfl]

/-- Componentwise linearized variational DDE system along `(uBar, vBar)`. -/
def SolvesRingVariationalComponentwise (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ)
    (δu δv : Fin N → ℝ → ℝ) : Prop :=
  ∀ (i : Fin N) (t : ℝ),
    HasDerivAt (δu i)
      (-δu i t + deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t) *
        (wuu * δu i (t - τ₀) - wvu * δv i (t - τ₀) +
          ε * ∑ j : Fin N, wProf (ringDist N i j) *
            δu j (t - if i = j then τ₀ else (ringDist N i j : ℝ) / c))) t ∧
    HasDerivAt (fun s ↦ κ * δv i s)
      (-δv i t + deriv (activation β) (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t) *
        (wuv * δu i (t - τ₀) - wvv * δv i (t - τ₀))) t

/-- Pack `N` pairs `(u_i, v_i)` of real trajectories into `ℝ → Fin N × Fin 2 → ℝ`. -/
def ringStateVec (N : ℕ) (u v : Fin N → ℝ → ℝ) (t : ℝ) : Fin N × Fin 2 → ℝ :=
  fun p ↦ Fin.cases (u p.1 t) (fun _ ↦ v p.1 t) p.2

@[simp, grind =]
lemma ringStateVec_apply_zero (N : ℕ) (u v : Fin N → ℝ → ℝ) (t : ℝ) (i : Fin N) :
    ringStateVec N u v t (i, 0) = u i t :=
  rfl

@[simp, grind =]
lemma ringStateVec_apply_one (N : ℕ) (u v : Fin N → ℝ → ℝ) (t : ℝ) (i : Fin N) :
    ringStateVec N u v t (i, 1) = v i t :=
  rfl

/-- Kronecker adjacency-lag variational DDE system on `ℝ → Fin N × Fin 2 → ℝ`. -/
def SolvesRingVariationalKronecker (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ)
    (δY : ℝ → Fin N × Fin 2 → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt δY
      (-(((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ringUpsilon κ) *ᵥ δY t) +
        ∑ k : Fin N,
          ((ringShiftMatrix N ^ (k : ℕ)) ⊗ₖ
            (ringUpsilon κ *
              ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t)) *ᵥ
            δY (t - ringDelayAt N τ₀ c k)) t

private lemma hasDerivAt_pi_iff {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : 𝕜 → ι → F) (f' : ι → F) (t : 𝕜) :
    HasDerivAt f f' t ↔ ∀ i : ι, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  have hpi : ContinuousLinearMap.toSpanSingleton 𝕜 f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton 𝕜 (f' i) := by
    ext c; simp
  rw [hasDerivAt_iff_hasFDerivAt, hpi]
  exact hasFDerivAt_pi (φ := fun i s ↦ f s i)

private lemma forall_prod_iff {α β : Type*} (P : α × β → Prop) :
    (∀ x : α × β, P x) ↔ ∀ (a : α) (b : β), P (a, b) :=
  ⟨fun h a b ↦ h (a, b), fun h ⟨a, b⟩ ↦ h a b⟩

private lemma kronecker_one_upsilon_mulVec (N : ℕ) (κ : ℝ) (y : Fin N × Fin 2 → ℝ) (i : Fin N) :
    (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ringUpsilon κ) *ᵥ y) (i, 0) = y (i, 0) ∧
    (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ringUpsilon κ) *ᵥ y) (i, 1) = κ⁻¹ * y (i, 1) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker_apply, Matrix.one_apply, ringUpsilon_zero_zero, ringUpsilon_zero_one,
    ringUpsilon_one_zero, ringUpsilon_one_one, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  constructor <;> simp

private lemma kronecker_shift_mulVec_entry (N : ℕ) [NeZero N] (k : Fin N)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin N × Fin 2 → ℝ) (i : Fin N) (a : Fin 2) :
    (((ringShiftMatrix N ^ (k : ℕ)) ⊗ₖ B) *ᵥ z) (i, a) =
      (B *ᵥ fun b : Fin 2 ↦ z (i + k, b)) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    ringShiftMatrix_pow_fin_apply]
  rw [Finset.sum_eq_single (i + k)]
  · simp [Fin.sum_univ_two]
  · intro j _ hne; have hsub : j - i ≠ k := fun h ↦ hne (eq_add_of_sub_eq' h); simp [hsub]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sum_kronecker_shift_mulVec (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ)
    (δu δv : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    let rhs := ∑ k : Fin N,
      ((ringShiftMatrix N ^ (k : ℕ)) ⊗ₖ
        (ringUpsilon κ * ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t)) *ᵥ
        ringStateVec N δu δv (t - ringDelayAt N τ₀ c k)
    rhs (i, 0) =
      deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t) *
        (wuu * δu i (t - τ₀) - wvu * δv i (t - τ₀) +
          ε * ∑ j : Fin N, wProf (ringDist N i j) *
            δu j (t - if i = j then τ₀ else (ringDist N i j : ℝ) / c)) ∧
    rhs (i, 1) =
      κ⁻¹ * (deriv (activation β) (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t) *
        (wuv * δu i (t - τ₀) - wvv * δv i (t - τ₀))) := by
  intro rhs
  set f'u := deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t)
  set f'v := deriv (activation β) (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t)
  have hterm0 : ∀ k : Fin N,
      (((ringShiftMatrix N ^ (k : ℕ)) ⊗ₖ
        (ringUpsilon κ * ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t)) *ᵥ
        ringStateVec N δu δv (t - ringDelayAt N τ₀ c k)) (i, 0) =
      (if k = 0 then f'u * (wuu * δu i (t - τ₀) - wvu * δv i (t - τ₀)) else 0) +
        ε * f'u * wProf (ringDist N k 0) * δu (i + k) (t - ringDelayAt N τ₀ c k) := by
    intro k; rw [kronecker_shift_mulVec_entry]
    by_cases hk : k = 0
    · subst hk
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, ringVarBlock0_def, f'u]
      ring
    · simp [hk, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        ringVarBlock_def, f'u]
  have hterm1 : ∀ k : Fin N,
      (((ringShiftMatrix N ^ (k : ℕ)) ⊗ₖ
        (ringUpsilon κ * ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t)) *ᵥ
        ringStateVec N δu δv (t - ringDelayAt N τ₀ c k)) (i, 1) =
      if k = 0 then κ⁻¹ * (f'v * (wuv * δu i (t - τ₀) - wvv * δv i (t - τ₀))) else 0 := by
    intro k; rw [kronecker_shift_mulVec_entry]
    by_cases hk : k = 0
    · subst hk
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, ringVarBlock0_def, f'v]
      ring
    · simp [hk, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, ringVarBlock_def]
  constructor
  · simp only [rhs, Finset.sum_apply, hterm0, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hreidx :
        ∑ k : Fin N, ε * f'u * wProf (ringDist N k 0) *
          δu (i + k) (t - ringDelayAt N τ₀ c k) =
        f'u * (ε * ∑ j : Fin N, wProf (ringDist N i j) *
          δu j (t - if i = j then τ₀ else (ringDist N i j : ℝ) / c)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun k ↦ ?_
      simp only [Equiv.coe_addLeft]
      rw [ringDist_eq_ringDist_sub_zero N i (i + k), add_sub_cancel_left]
      by_cases hk : k = 0
      · subst hk; simp; ring
      · have hik : i ≠ i + k := fun h ↦ hk (add_left_cancel (by rw [← h, add_zero]))
        simp [hk, hik]; ring
    rw [hreidx]; ring
  · simp only [rhs, Finset.sum_apply, hterm1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Equivalence between the componentwise linearized ring equations and the Kronecker adjacency
lag variational equation. -/
theorem ringVariational_componentwise_iff_kronecker (N : ℕ) [NeZero N]
    {κ : ℝ} (hκ : κ ≠ 0) (β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (δu δv : Fin N → ℝ → ℝ) :
    SolvesRingVariationalComponentwise N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar
        δu δv ↔
      SolvesRingVariationalKronecker N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar
        (ringStateVec N δu δv) := by
  dsimp only [SolvesRingVariationalComponentwise, SolvesRingVariationalKronecker]
  rw [forall_comm]; refine forall_congr' fun t ↦ ?_
  rw [hasDerivAt_pi_iff, forall_prod_iff]; refine forall_congr' fun i ↦ ?_
  rw [Fin.forall_fin_two]
  have h1 := kronecker_one_upsilon_mulVec N κ (ringStateVec N δu δv t) i
  have h2 := sum_kronecker_shift_mulVec N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar
    δu δv i t
  simp only [Pi.add_apply, Pi.neg_apply, h1.1, h1.2, h2.1, h2.2,
    ringStateVec_apply_zero, ringStateVec_apply_one]
  change HasDerivAt (δu i) _ t ∧ HasDerivAt (fun s ↦ κ * δv i s) _ t ↔
    HasDerivAt (δu i) _ t ∧ HasDerivAt (δv i) _ t
  refine and_congr Iff.rfl ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hv' := hv.const_mul κ⁻¹
    have hfun : (fun s ↦ κ⁻¹ * (κ * δv i s)) = δv i := by
      ext s; exact inv_mul_cancel_left₀ hκ (δv i s)
    rw [hfun] at hv'; convert hv' using 1; ring
  · have hv' := hv.const_mul κ; convert hv' using 1; field_simp [hκ]

/-! ### Unitary Fourier diagonalization and mode decoupling -/

/-- Primitive `N`-th root of unity power `ω_q = exp(2π i q / N)` for mode index `q : Fin N`. -/
noncomputable def ringRootOfUnity (N : ℕ) (q : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ))

/-- Unfolding lemma for `ringRootOfUnity`. -/
lemma ringRootOfUnity_def (N : ℕ) (q : Fin N) :
    ringRootOfUnity N q = Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ)) := rfl

/-- `ringRootOfUnity N q` is the `q`-th power of the fundamental root `exp(2π i / N)`. -/
lemma ringRootOfUnity_eq_pow (N : ℕ) (q : Fin N) :
    ringRootOfUnity N q = (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^ (q : ℕ) := by
  rw [ringRootOfUnity_def, ← Complex.exp_nat_mul]; congr 1; ring

/-- Every `ringRootOfUnity N q` satisfies `ω_q ^ N = 1` for `[NeZero N]`. -/
theorem ringRootOfUnity_pow_eq_one (N : ℕ) [NeZero N] (q : Fin N) :
    ringRootOfUnity N q ^ N = 1 := by
  rw [ringRootOfUnity_def, ← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ)) =
      ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hN]
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

/-- Unitary `N × N` Fourier eigenvector matrix `P = N⁻¹/² [ω_q^j]` of the ring shift `C`. -/
noncomputable def ringEigenMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (Real.sqrt N : ℂ)⁻¹ •
    PaperLib.Matrix.fourierVandermonde (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)))

/-- Entrywise formula `P_{j q} = N⁻¹/² exp(2π i j q / N)`. -/
@[simp, grind =]
theorem ringEigenMatrix_apply (N : ℕ) (j q : Fin N) :
    ringEigenMatrix N j q =
      (Real.sqrt N : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (q : ℂ) / (N : ℂ)) := by
  rw [ringEigenMatrix, Matrix.smul_apply, PaperLib.Matrix.fourierVandermonde_apply, smul_eq_mul,
    ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

/-- `ringEigenMatrix N` is symmetric: `Pᵀ = P`. -/
theorem ringEigenMatrix_transpose (N : ℕ) :
    (ringEigenMatrix N)ᵀ = ringEigenMatrix N := by
  ext j q; simp only [Matrix.transpose_apply, ringEigenMatrix_apply]; ring_nf

private lemma star_ringEigenMatrix_apply (N : ℕ) (j q : Fin N) :
    star (ringEigenMatrix N j q) =
      (Real.sqrt N : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (q : ℂ) / (N : ℂ)) := by
  change starRingEnd ℂ (ringEigenMatrix N j q) = _
  rw [ringEigenMatrix_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_natCast,
    Complex.conj_I]
  ring

/-- Left unitarity `Pᴴ * P = 1` of the Fourier eigenvector matrix `ringEigenMatrix N`. -/
@[simp]
theorem ringEigenMatrix_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (ringEigenMatrix N)ᴴ * ringEigenMatrix N = 1 := by
  ext p q; rw [Matrix.mul_apply, Matrix.one_apply]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt : (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    simp only [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((q : ℂ) - (p : ℂ)) / (N : ℂ))
  have hterm : ∀ j : Fin N,
      (ringEigenMatrix N)ᴴ p j * ringEigenMatrix N j q = (N : ℂ)⁻¹ * ζ ^ (j : ℕ) := by
    intro j; rw [Matrix.conjTranspose_apply, star_ringEigenMatrix_apply, ringEigenMatrix_apply]
    have hmul :
        ((Real.sqrt N : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (p : ℂ) / (N : ℂ))) *
          ((Real.sqrt N : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (q : ℂ) / (N : ℂ))) =
        ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
          (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (p : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (q : ℂ) / (N : ℂ))) := by ring
    rw [hmul, hsqrt, ← Complex.exp_add, ← Complex.exp_nat_mul]; congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hpq : p = q
  · subst hpq; simp [ζ, hN_ne]
  · simp only [hpq, ↓reduceIte]
    have hζ_pow : ζ ^ N = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * ((q : ℂ) - (p : ℂ)) / (N : ℂ)) =
          (((q : ℤ) - (p : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
      have hdiv : ((q : ℤ) - (p : ℤ) : ℂ) = (((N : ℤ) * k : ℤ) : ℂ) := by
        have h1' := congrArg (· * (N : ℂ)) hk
        field_simp [hN_ne] at h1'
        push_cast; exact h1'
      have hdvd : (N : ℤ) ∣ (q : ℤ) - (p : ℤ) := ⟨k, by exact_mod_cast hdiv⟩
      have habs : ((q : ℤ) - (p : ℤ)).natAbs < (N : ℤ).natAbs := by
        have hp_lt := p.isLt; have hq_lt := q.isLt; omega
      have hzero : (q : ℤ) - (p : ℤ) = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd habs
      exact hpq (Fin.ext (by omega))
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]

/-- Right unitarity `P * Pᴴ = 1` of the Fourier eigenvector matrix `ringEigenMatrix N`. -/
@[simp]
theorem ringEigenMatrix_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    ringEigenMatrix N * (ringEigenMatrix N)ᴴ = 1 := by
  have htr : ((ringEigenMatrix N)ᴴ)ᵀ = (ringEigenMatrix N)ᴴ := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, ringEigenMatrix_apply]
    ring_nf
  have h := congrArg Matrix.transpose (ringEigenMatrix_conjTranspose_mul_self N)
  rwa [Matrix.transpose_mul, ringEigenMatrix_transpose, htr, Matrix.transpose_one] at h

/-- `ringEigenMatrix N` is invertible in `Matrix (Fin N) (Fin N) ℂ` for `[NeZero N]`. -/
theorem isUnit_ringEigenMatrix (N : ℕ) [NeZero N] :
    IsUnit (ringEigenMatrix N) :=
  ⟨⟨ringEigenMatrix N, (ringEigenMatrix N)ᴴ,
    ringEigenMatrix_mul_conjTranspose_self N, ringEigenMatrix_conjTranspose_mul_self N⟩, rfl⟩

/-- Explicit inverse `P⁻¹ = Pᴴ` of the unitary Fourier eigenvector matrix `ringEigenMatrix N`. -/
@[simp]
theorem inv_ringEigenMatrix_eq (N : ℕ) [NeZero N] :
    (ringEigenMatrix N)⁻¹ = (ringEigenMatrix N)ᴴ :=
  Matrix.inv_eq_right_inv (ringEigenMatrix_mul_conjTranspose_self N)

/-- Simultaneous diagonalization `P⁻¹ C^k P = diag(ω_0^k, ..., ω_{N-1}^k)` of all ring shift
powers by `ringEigenMatrix N`. -/
theorem inv_ringEigenMatrix_mul_shift_pow_mul (N : ℕ) [NeZero N] (k : Fin N) :
    (ringEigenMatrix N)⁻¹ * (ringShiftMatrix N ^ (k : ℕ)).map Complex.ofReal * ringEigenMatrix N =
      Matrix.diagonal (fun q : Fin N ↦ ringRootOfUnity N q ^ (k : ℕ)) := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  let c : Fin N → ℂ := fun r ↦ Pi.single (M := fun _ ↦ ℂ) k 1 (-r)
  have hshift : (ringShiftMatrix N ^ (k : ℕ)).map Complex.ofReal = Matrix.circulant c := by
    rw [ringShiftMatrix_pow_eq_rowCirculant, Matrix.map_rowCirculant,
      Matrix.rowCirculant_eq_circulant_neg]
    congr 1; ext r; simp only [c, Pi.single_apply]; split_ifs <;> simp
  have heig : PaperLib.Matrix.circulantEigenvalue c ω =
      fun q : Fin N ↦ ringRootOfUnity N q ^ (k : ℕ) := by
    ext q; rw [PaperLib.Matrix.circulantEigenvalue_def]
    have hterm : ∀ r : Fin N,
        c (-r) * ω ^ ((r : ℕ) * (q : ℕ)) =
          Pi.single (M := fun _ ↦ ℂ) k 1 r * ω ^ ((r : ℕ) * (q : ℕ)) := fun r ↦ by simp [c]
    simp_rw [hterm]
    rw [Finset.sum_eq_single k]
    · simp only [Pi.single_eq_same, one_mul, ringRootOfUnity_eq_pow, ← pow_mul]
      dsimp [ω]; ring_nf
    · intro r _ hrk; simp [hrk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hV := PaperLib.Matrix.inv_fourierVandermonde_mul_circulant_mul c hω
  rw [← hshift, heig] at hV
  set s : ℂ := (Real.sqrt N : ℂ)⁻¹
  have hs_ne : s ≠ 0 := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hN_pos))
  have hP_eq : ringEigenMatrix N = s • PaperLib.Matrix.fourierVandermonde ω := rfl
  have hPinv_eq : (ringEigenMatrix N)⁻¹ = s⁻¹ • (PaperLib.Matrix.fourierVandermonde ω)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hP_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hs_ne, one_smul,
      Matrix.mul_nonsing_inv _ (PaperLib.Matrix.isUnit_det_fourierVandermonde hω)]
  rw [hPinv_eq, hP_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ hs_ne, one_smul]
  exact hV

/-- Complexified Kronecker adjacency-lag variational DDE system on `ℝ → Fin N × Fin 2 → ℂ`. -/
def SolvesRingVariationalKroneckerComplex (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ)
    (δY : ℝ → Fin N × Fin 2 → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt δY
      (-(((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (ringUpsilon κ).map Complex.ofReal) *ᵥ δY t) +
        ∑ k : Fin N,
          (((ringShiftMatrix N ^ (k : ℕ)).map Complex.ofReal) ⊗ₖ
            ((ringUpsilon κ *
              ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map
              Complex.ofReal)) *ᵥ
            δY (t - ringDelayAt N τ₀ c k)) t

/-- Fourier-diagonalized Kronecker variational DDE system for `δZ(t) = (P ⊗ I_2)⁻¹ δY(t)`. -/
def SolvesRingVariationalDiag (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ)
    (δZ : ℝ → Fin N × Fin 2 → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt δZ
      (-(((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (ringUpsilon κ).map Complex.ofReal) *ᵥ δZ t) +
        ∑ k : Fin N,
          (Matrix.diagonal (fun q : Fin N ↦ ringRootOfUnity N q ^ (k : ℕ)) ⊗ₖ
            ((ringUpsilon κ *
              ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map
              Complex.ofReal)) *ᵥ
            δZ (t - ringDelayAt N τ₀ c k)) t

/-- Decoupled `2`-dimensional complex variational DDE system for Fourier mode `q : Fin N`. -/
def SolvesRingVariationalMode (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ)
    (q : Fin N) (ξ : ℝ → Fin 2 → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt ξ
      ((ringUpsilon κ).map Complex.ofReal *ᵥ
        (-ξ t + ∑ k : Fin N,
          ringRootOfUnity N q ^ (k : ℕ) •
            ((ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map
              Complex.ofReal *ᵥ
              ξ (t - ringDelayAt N τ₀ c k)))) t

private lemma hasDerivAt_matrix_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (f : ℝ → ι → ℂ) (f' : ι → ℂ) (t : ℝ)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ M *ᵥ f s) (M *ᵥ f') t := by
  rw [hasDerivAt_pi_iff] at hf ⊢
  intro i
  have hsum := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hf j).const_mul (M i j)
  have hfn : (∑ j : ι, fun s ↦ M i j * f s j) = fun s ↦ ∑ j : ι, M i j * f s j := by ext s; simp
  rw [hfn] at hsum; exact hsum

private noncomputable def ringKronRHS {R : Type*} [CommRing R] (N : ℕ)
    (A : Fin N → Matrix (Fin N) (Fin N) R) (Υ : Matrix (Fin 2) (Fin 2) R)
    (W : Fin N → Matrix (Fin 2) (Fin 2) R) (τ : Fin N → ℝ)
    (Y : ℝ → Fin N × Fin 2 → R) (t : ℝ) : Fin N × Fin 2 → R :=
  -(((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ Υ) *ᵥ Y t) +
    ∑ k : Fin N, ((A k) ⊗ₖ (Υ * W k)) *ᵥ Y (t - τ k)

/-- Equivalence between the complex Kronecker variational equation and the Fourier-diagonalized
system under `δZ(t) = (P⁻¹ ⊗ I_2) δY(t)`. -/
theorem ringVariational_kronecker_iff_diag (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (δY : ℝ → Fin N × Fin 2 → ℂ) :
    SolvesRingVariationalKroneckerComplex N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar δY ↔
      SolvesRingVariationalDiag N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar
        (fun t ↦ ((ringEigenMatrix N)⁻¹ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ δY t) := by
  set P := ringEigenMatrix N; set Pinv := (ringEigenMatrix N)⁻¹
  set I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  set Q := P ⊗ₖ I₂; set Qinv := Pinv ⊗ₖ I₂
  have hPinvP : Pinv * P = 1 := by
    dsimp [Pinv, P]; rw [inv_ringEigenMatrix_eq, ringEigenMatrix_conjTranspose_mul_self]
  have hPPinv : P * Pinv = 1 := by
    dsimp [P, Pinv]; rw [inv_ringEigenMatrix_eq, ringEigenMatrix_mul_conjTranspose_self]
  have hQQinv : Q * Qinv = 1 := by
    rw [← Matrix.mul_kronecker_mul, hPPinv, Matrix.mul_one, Matrix.one_kronecker_one]
  have hY_eq : ∀ s : ℝ, δY s = Q *ᵥ (Qinv *ᵥ δY s) := fun s ↦ by
    rw [Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
  have hconj_one : ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      Qinv * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ B) * Q =
        (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ B := fun B ↦ by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPinvP,
      Matrix.one_mul, Matrix.mul_one]
  have hconj_shift : ∀ (k : Fin N) (B : Matrix (Fin 2) (Fin 2) ℂ),
      Qinv * (((ringShiftMatrix N ^ (k : ℕ)).map Complex.ofReal) ⊗ₖ B) * Q =
        Matrix.diagonal (fun q : Fin N ↦ ringRootOfUnity N q ^ (k : ℕ)) ⊗ₖ B := fun k B ↦ by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      inv_ringEigenMatrix_mul_shift_pow_mul N k, Matrix.one_mul, Matrix.mul_one]
  have hrhs_eq : ∀ t : ℝ,
      Qinv *ᵥ ringKronRHS N (fun k ↦ (ringShiftMatrix N ^ (k : ℕ)).map Complex.ofReal)
        ((ringUpsilon κ).map Complex.ofReal)
        (fun k ↦ (ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map
          Complex.ofReal)
        (ringDelayAt N τ₀ c) δY t =
      ringKronRHS N (fun k ↦ Matrix.diagonal fun q ↦ ringRootOfUnity N q ^ (k : ℕ))
        ((ringUpsilon κ).map Complex.ofReal)
        (fun k ↦ (ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map
          Complex.ofReal)
        (ringDelayAt N τ₀ c) (fun s ↦ Qinv *ᵥ δY s) t := by
    intro t; simp only [ringKronRHS, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_sum]
    congr 1
    · conv_lhs => rw [hY_eq t]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj_one]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => rw [hY_eq (t - ringDelayAt N τ₀ c k)]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj_shift]
  have hmap : ∀ k t,
      (ringUpsilon κ *
        ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map
        Complex.ofReal =
      (ringUpsilon κ).map Complex.ofReal *
        (ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map
        Complex.ofReal := fun k t ↦ Matrix.map_mul (f := Complex.ofRealHom)
  rw [SolvesRingVariationalKroneckerComplex, SolvesRingVariationalDiag]
  simp_rw [hmap]
  refine forall_congr' fun t ↦ ⟨fun hY ↦ ?_, fun hZ ↦ ?_⟩
  · have hmul := hasDerivAt_matrix_mulVec Qinv δY _ t hY
    change HasDerivAt (fun s ↦ Qinv *ᵥ δY s) (Qinv *ᵥ ringKronRHS N _ _ _ _ δY t) t at hmul
    rwa [hrhs_eq t] at hmul
  · have hmul := hasDerivAt_matrix_mulVec Q (fun s ↦ Qinv *ᵥ δY s) _ t hZ
    have hfun : (fun s ↦ Q *ᵥ (Qinv *ᵥ δY s)) = δY := funext fun s ↦ (hY_eq s).symm
    rw [hfun] at hmul; convert hmul using 1
    change ringKronRHS N _ _ _ _ δY t = Q *ᵥ ringKronRHS N _ _ _ _ (fun s ↦ Qinv *ᵥ δY s) t
    rw [← hrhs_eq t, Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]

private lemma kronecker_diag_mulVec_entry (N : ℕ) (d : Fin N → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (z : Fin N × Fin 2 → ℂ) (q : Fin N) (a : Fin 2) :
    ((Matrix.diagonal d ⊗ₖ B) *ᵥ z) (q, a) =
      d q * (B *ᵥ (fun b : Fin 2 ↦ z (q, b))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single q]
  · simp [Fin.sum_univ_two]; ring
  · intro r _ hrq; simp [hrq.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma kronecker_one_mulVec_entry (N : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (z : Fin N × Fin 2 → ℂ) (q : Fin N) (a : Fin 2) :
    (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ B) *ᵥ z) (q, a) =
      (B *ᵥ (fun b : Fin 2 ↦ z (q, b))) a := by
  rw [← Matrix.diagonal_one]
  simpa using kronecker_diag_mulVec_entry N (fun _ ↦ 1) B z q a

/-- Equivalence between the Fourier-diagonalized variational equation and the `N` decoupled
`2`-dimensional complex mode equations (`Eq. (3.15)`). -/
theorem ringVariational_diag_iff_modeEquations (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (δZ : ℝ → Fin N × Fin 2 → ℂ) :
    SolvesRingVariationalDiag N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar δZ ↔
      ∀ q : Fin N,
        SolvesRingVariationalMode N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar q
          (fun t a ↦ δZ t (q, a)) := by
  dsimp only [SolvesRingVariationalDiag, SolvesRingVariationalMode]
  simp_rw [hasDerivAt_pi_iff, forall_prod_iff]; rw [forall_comm]
  refine forall_congr' fun q ↦ forall_congr' fun t ↦ forall_congr' fun a ↦ ?_
  set Υℂ := (ringUpsilon κ).map Complex.ofReal
  have h1 := kronecker_one_mulVec_entry N Υℂ (δZ t) q a
  have h2 : ∀ k : Fin N,
      ((Matrix.diagonal (fun r : Fin N ↦ ringRootOfUnity N r ^ (k : ℕ)) ⊗ₖ
        ((ringUpsilon κ *
          ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map
          Complex.ofReal)) *ᵥ δZ (t - ringDelayAt N τ₀ c k)) (q, a) =
      ringRootOfUnity N q ^ (k : ℕ) *
        (Υℂ *ᵥ ((ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map
          Complex.ofReal *ᵥ (fun b ↦ δZ (t - ringDelayAt N τ₀ c k) (q, b)))) a := by
    intro k; set Wk := ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t
    rw [kronecker_diag_mulVec_entry]; congr 1
    have hmap : (ringUpsilon κ * Wk).map Complex.ofReal = Υℂ * Wk.map Complex.ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [hmap, ← Matrix.mulVec_mulVec]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, h1, h2]
  rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_sum]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul]

/-- Complete Fourier mode decoupling equivalence: the `2N`-dimensional complex Kronecker
variational DDE holds if and only if each Fourier mode `q : Fin N` solves the decoupled
`2`-dimensional complex mode equation `SolvesRingVariationalMode`. -/
theorem ringVariational_kronecker_iff_modeEquations (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (δY : ℝ → Fin N × Fin 2 → ℂ) :
    SolvesRingVariationalKroneckerComplex N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar δY ↔
      ∀ q : Fin N,
        SolvesRingVariationalMode N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar q
          (fun t a ↦
            (((ringEigenMatrix N)⁻¹ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ δY t) (q, a)) :=
  (ringVariational_kronecker_iff_diag N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar
    δY).trans
    (ringVariational_diag_iff_modeEquations N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar
      (fun t ↦ ((ringEigenMatrix N)⁻¹ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ δY t))

private lemma hasDerivAt_ofReal_comp_iff (f : ℝ → ℝ) (f' t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' : ℂ) t ↔ HasDerivAt f f' t :=
  ⟨fun h ↦ by
      simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp t h.hasFDerivAt).hasDerivAt,
   fun h ↦ h.ofReal_comp⟩

private lemma matrix_map_ofReal_one (N : ℕ) :
    (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal = 1 :=
  Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)

private lemma kronecker_map_ofReal_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (v : m × n → ℝ) :
    ((A.map Complex.ofReal) ⊗ₖ (B.map Complex.ofReal)) *ᵥ (fun p ↦ (v p : ℂ)) =
      fun p ↦ (((A ⊗ₖ B) *ᵥ v) p : ℂ) := by
  ext p; simp [Matrix.mulVec, dotProduct]

/-- A real perturbation `δY : ℝ → Fin N × Fin 2 → ℝ` solves `SolvesRingVariationalKronecker` if
and only if its complexification `fun t p ↦ (δY t p : ℂ)` solves
`SolvesRingVariationalKroneckerComplex`. -/
theorem ringVariational_kroneckerComplex_ofReal_iff (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (δY : ℝ → Fin N × Fin 2 → ℝ) :
    SolvesRingVariationalKroneckerComplex N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar
        (fun t p ↦ (δY t p : ℂ)) ↔
      SolvesRingVariationalKronecker N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar δY := by
  dsimp only [SolvesRingVariationalKroneckerComplex, SolvesRingVariationalKronecker]
  refine forall_congr' fun t ↦ ?_
  rw [← matrix_map_ofReal_one N]
  simp_rw [kronecker_map_ofReal_mulVec]
  have hpi :
      -(fun p ↦ ((((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ringUpsilon κ) *ᵥ δY t) p : ℂ)) +
        ∑ k : Fin N, (fun p ↦ ((((ringShiftMatrix N ^ (k : ℕ)) ⊗ₖ (ringUpsilon κ *
          ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t)) *ᵥ
          δY (t - ringDelayAt N τ₀ c k)) p : ℂ)) =
      fun p ↦ ((-(((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ringUpsilon κ) *ᵥ δY t) +
        ∑ k : Fin N, ((ringShiftMatrix N ^ (k : ℕ)) ⊗ₖ (ringUpsilon κ *
          ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t)) *ᵥ
          δY (t - ringDelayAt N τ₀ c k)) p : ℂ) := by ext p; simp
  rw [hpi, hasDerivAt_pi_iff, hasDerivAt_pi_iff]
  exact forall_congr' fun p ↦ hasDerivAt_ofReal_comp_iff (fun s ↦ δY s p) _ t

/-- End-to-end Fourier mode decoupling for real perturbations `(δu, δv)` of the synchronous
ring trajectory `(uBar, vBar)`: `(δu, δv)` solves the `2N`-dimensional componentwise linearized
ring system if and only if its Fourier transform solves the `N` decoupled `2`-dimensional complex
mode equations `SolvesRingVariationalMode`. -/
theorem ringVariational_componentwise_iff_modeEquations (N : ℕ) [NeZero N]
    {κ : ℝ} (hκ : κ ≠ 0) (β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ)
    (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ) (δu δv : Fin N → ℝ → ℝ) :
    SolvesRingVariationalComponentwise N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar
        δu δv ↔
      ∀ q : Fin N,
        SolvesRingVariationalMode N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar q
          (fun t a ↦ (((ringEigenMatrix N)⁻¹ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
            fun p ↦ (ringStateVec N δu δv t p : ℂ)) (q, a)) :=
  (ringVariational_componentwise_iff_kronecker N hκ β Iu Iv wuu wvu wuv wvv τ₀ ε c
    wProf uBar vBar δu δv).trans
    ((ringVariational_kroneckerComplex_ofReal_iff N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c
      wProf uBar vBar (ringStateVec N δu δv)).symm.trans
      (ringVariational_kronecker_iff_modeEquations N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c
        wProf uBar vBar (fun t p ↦ (ringStateVec N δu δv t p : ℂ))))

end Papers.arxiv_2509_22495
