module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, "Observations on Recurrent
   Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion
   Equation", arXiv:2503.19036, https://arxiv.org/abs/2503.19036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Analysis.Fourier.CyclicPlancherel
import PaperLib.NumericalAnalysis.FiniteDifference.Propagator
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Periodic Spatial Collocation, Circulant Differentiation Matrix, and DFT Spectrum

This module formalizes the periodic spatial grid, odd-width centered local Lagrange collocation
stencils, circulant differentiation matrix, discrete Fourier unitary diagonalization, and sampled
aliased modal expansion for the periodic advection–diffusion equation under standard Lean axioms.

## Main declarations

* **Periodic grid & centered stencils**: `gridSpacing`, `gridNode`, `nodeSet`, `nodeSetPlus`,
  `nodeSetMinus`, `extendedNodeSet`, `localStencilNode`, `periodicStencilCol`,
  `strictMono_localStencilNode`, `abs_localStencilNode_sub_gridNode`, and
  `localStencilNode_mem_extendedNodeSet`.
* **Local Lagrange collocation weights**: `localLagrangeBasis`, `localInterpolant`,
  `unitCenteredStencil`, `lagrangeFirstDerivWeight`, `lagrangeSecondDerivWeight`,
  `combinedStencilWeight`, `stackedWeights`, `fstWeights`, `sndWeights`,
  `lagrangeBasis_deriv_iterate_eval_gridNode`, and advection–diffusion evaluation lemmas.
* **Circulant differentiation matrix & unitary DFT diagonalization**: `diffMatrix`,
  `diffMatrix_eq_circulant`, `diffMatrix_reindex_zmod_eq_circulant`, `dftModeVec`,
  `dftModeVec_add_mul`, `inner_dftModeVec`, `diffMatrixEigenvalue`, `diffMatrix_mulVec_dftModeVec`,
  `centeredFreqRep`, `dftUnitaryMatrix`, `dftUnitaryMatrix_mem_unitaryGroup`, and
  `dftUnitaryMatrix_diagonalize`.
* **Sampled aliased modal expansion**: `aliasedModalCoeff`,
  `sampledExactSolution_eq_sum_dftModeVec`, `sampledExactSolution_eq_sum_Icc_of_even`, and
  counterexample witnesses for eigenvector scaling and odd-grid symmetric index bounds.

## Source correspondence

`main.tex` (`arXiv:2503.19036`), Section "An Approach to
Approximating the Action of the Linear Operator": grid nodes,
periodic extensions, odd-width centered stencils, Lagrange interpolant, shift-invariant weights,
periodic circulant matrix, orthonormal DFT eigenvectors, eigenvalues, and aliased modal expansion.

## Formalization Notes

* In Section "An Approach to Approximating the Action of the Linear Operator", the eigenvector
  expansion omits the $\sqrt{N + 1}$ scaling factor when expressing $e^{2\pi i \eta k / (N + 1)}$
  in terms of $\mathbf{v}_\eta$ (`sampledInitial_missing_sqrt_witness`), and uses symmetric
  limits $-\lfloor N/2 \rfloor \le \eta \le \lfloor N/2 \rfloor$ that cover all $N + 1$ modes only
  when $N$ is even (`sampledInitial_odd_N_omission_witness`).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2503_19036

/-! ### 1. Uniform Periodic Grid, Periodic Extensions, and Centered Stencils -/

section PeriodicGrid

/-- Uniform grid spacing `h_x = P / (N + 1)` for `N + 1` computational nodes on `[0, P)`. -/
noncomputable def gridSpacing (P : ℝ) (N : ℕ) : ℝ := P / ((N + 1 : ℕ) : ℝ)
theorem gridSpacing_def (P : ℝ) (N : ℕ) : gridSpacing P N = P / ((N + 1 : ℕ) : ℝ) := rfl
theorem gridSpacing_pos {P : ℝ} (hP : 0 < P) (N : ℕ) : 0 < gridSpacing P N := by
  rw [gridSpacing_def]; positivity
theorem gridSpacing_ne_zero {P : ℝ} (hP : 0 < P) (N : ℕ) : gridSpacing P N ≠ 0 :=
  (gridSpacing_pos hP N).ne'

/-- Uniform computational node `x_k = k * h_x` indexed by `k : Fin (N + 1)`. -/
noncomputable def gridNode (P : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ := (k.1 : ℝ) * gridSpacing P N
theorem gridNode_def (P : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    gridNode P N k = (k.1 : ℝ) * gridSpacing P N := rfl
@[grind =]
theorem gridNode_apply (P : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    gridNode P N k = (k.1 : ℝ) * gridSpacing P N := rfl
@[simp]
theorem gridNode_zero (P : ℝ) (N : ℕ) : gridNode P N 0 = 0 := by simp [gridNode_apply]

/-- For `0 < P`, every computational node `gridNode P N k` lies in `[0, P)`. -/
theorem gridNode_mem_Ico {P : ℝ} (hP : 0 < P) (N : ℕ) (k : Fin (N + 1)) :
    gridNode P N k ∈ Set.Ico 0 P := by
  rw [Set.mem_Ico, gridNode_def, gridSpacing_def]; refine ⟨by positivity, ?_⟩
  have hk : (k.1 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr k.isLt
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  exact (mul_lt_mul_of_pos_right hk hP).trans_eq (mul_comm _ _)

theorem strictMono_gridNode {P : ℝ} (hP : 0 < P) (N : ℕ) : StrictMono (gridNode P N) :=
  fun _ _ hk ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) (gridSpacing_pos hP N)
theorem injective_gridNode {P : ℝ} (hP : 0 < P) (N : ℕ) : Function.Injective (gridNode P N) :=
  (strictMono_gridNode hP N).injective

/-- Primary computational node set `S ⊆ [0, P)`. -/
noncomputable def nodeSet (P : ℝ) (N : ℕ) : Set ℝ := Set.range (gridNode P N)
/-- Right-shifted periodic image node set `S⁺ = {x + P | x ∈ S}`. -/
noncomputable def nodeSetPlus (P : ℝ) (N : ℕ) : Set ℝ := (· + P) '' nodeSet P N
/-- Left-shifted periodic image node set `S⁻ = {x - P | x ∈ S}`. -/
noncomputable def nodeSetMinus (P : ℝ) (N : ℕ) : Set ℝ := (· - P) '' nodeSet P N
/-- Extended periodic collocation node set `S ∪ S⁺ ∪ S⁻`. -/
noncomputable def extendedNodeSet (P : ℝ) (N : ℕ) : Set ℝ :=
  nodeSet P N ∪ nodeSetPlus P N ∪ nodeSetMinus P N
theorem nodeSet_def (P : ℝ) (N : ℕ) : nodeSet P N = Set.range (gridNode P N) := rfl
theorem nodeSetPlus_def (P : ℝ) (N : ℕ) : nodeSetPlus P N = (· + P) '' nodeSet P N := rfl
theorem nodeSetMinus_def (P : ℝ) (N : ℕ) : nodeSetMinus P N = (· - P) '' nodeSet P N := rfl
theorem extendedNodeSet_def (P : ℝ) (N : ℕ) :
    extendedNodeSet P N = nodeSet P N ∪ nodeSetPlus P N ∪ nodeSetMinus P N := rfl
theorem nodeSet_subset_Ico {P : ℝ} (hP : 0 < P) (N : ℕ) : nodeSet P N ⊆ Set.Ico 0 P := by
  rintro x ⟨k, rfl⟩; exact gridNode_mem_Ico hP N k
@[simp, grind =] theorem mem_nodeSet_iff (P : ℝ) (N : ℕ) (x : ℝ) :
    x ∈ nodeSet P N ↔ ∃ k : Fin (N + 1), gridNode P N k = x := Iff.rfl
@[simp, grind =] theorem mem_nodeSetPlus_iff (P : ℝ) (N : ℕ) (x : ℝ) :
    x ∈ nodeSetPlus P N ↔ ∃ k : Fin (N + 1), gridNode P N k + P = x := by
  simp only [nodeSetPlus_def, nodeSet_def, Set.mem_image, Set.mem_range, exists_exists_eq_and]
@[simp, grind =] theorem mem_nodeSetMinus_iff (P : ℝ) (N : ℕ) (x : ℝ) :
    x ∈ nodeSetMinus P N ↔ ∃ k : Fin (N + 1), gridNode P N k - P = x := by
  simp only [nodeSetMinus_def, nodeSet_def, Set.mem_image, Set.mem_range, exists_exists_eq_and]

/-- Membership characterization for `extendedNodeSet`. -/
theorem mem_extendedNodeSet_iff (P : ℝ) (N : ℕ) (x : ℝ) :
    x ∈ extendedNodeSet P N ↔
      ∃ l : Fin (N + 1), x = gridNode P N l ∨ x = gridNode P N l + P ∨ x = gridNode P N l - P := by
  simp only [extendedNodeSet_def, Set.mem_union, mem_nodeSet_iff, mem_nodeSetPlus_iff,
    mem_nodeSetMinus_iff]
  constructor
  · rintro ((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩)
    · exact ⟨l, Or.inl rfl⟩
    · exact ⟨l, Or.inr (Or.inl rfl)⟩
    · exact ⟨l, Or.inr (Or.inr rfl)⟩
  · rintro ⟨l, h | h | h⟩
    · exact Or.inl (Or.inl ⟨l, h.symm⟩)
    · exact Or.inl (Or.inr ⟨l, h.symm⟩)
    · exact Or.inr ⟨l, h.symm⟩

/-- Centered odd-width local stencil `x_{k, j} = x_k + (j - m) * h_x` on `Fin (2 * m + 1)`. -/
noncomputable def localStencilNode (P : ℝ) (N m : ℕ) (k : Fin (N + 1))
    (j : Fin (2 * m + 1)) : ℝ := gridNode P N k + ((j.1 : ℝ) - (m : ℝ)) * gridSpacing P N
theorem localStencilNode_def (P : ℝ) (N m : ℕ) (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    localStencilNode P N m k j = gridNode P N k + ((j.1 : ℝ) - (m : ℝ)) * gridSpacing P N := rfl
@[grind =] theorem localStencilNode_apply (P : ℝ) (N m : ℕ) (k : Fin (N + 1))
    (j : Fin (2 * m + 1)) :
    localStencilNode P N m k j = gridNode P N k + ((j.1 : ℝ) - (m : ℝ)) * gridSpacing P N := rfl
@[simp] theorem localStencilNode_center (P : ℝ) (N m : ℕ) (k : Fin (N + 1)) :
    localStencilNode P N m k ⟨m, by omega⟩ = gridNode P N k := by simp [localStencilNode_apply]

/-- Ascending-order property: for `0 < P`, `localStencilNode P N m k` is strictly increasing. -/
theorem strictMono_localStencilNode {P : ℝ} (hP : 0 < P) (N m : ℕ) (k : Fin (N + 1)) :
    StrictMono (localStencilNode P N m k) := by
  intro j₁ j₂ hj
  have hdiff : ((j₁.1 : ℝ) - (m : ℝ)) < ((j₂.1 : ℝ) - (m : ℝ)) :=
    sub_lt_sub_right (Nat.cast_lt.mpr hj) (m : ℝ)
  have hm := mul_lt_mul_of_pos_right hdiff (gridSpacing_pos hP N)
  simp only [localStencilNode_def]; linarith

theorem injective_localStencilNode {P : ℝ} (hP : 0 < P) (N m : ℕ) (k : Fin (N + 1)) :
    Function.Injective (localStencilNode P N m k) :=
  (strictMono_localStencilNode hP N m k).injective

/-- Signed and unsigned shift-invariant displacements `x_{k, j} - x_k`, independent of `k`. -/
theorem localStencilNode_sub_gridNode (P : ℝ) (N m : ℕ) (k : Fin (N + 1))
    (j : Fin (2 * m + 1)) :
    localStencilNode P N m k j - gridNode P N k = ((j.1 : ℝ) - (m : ℝ)) * gridSpacing P N := by
  rw [localStencilNode_def, add_sub_cancel_left]
theorem abs_localStencilNode_sub_gridNode (P : ℝ) (N m : ℕ) (k : Fin (N + 1))
    (j : Fin (2 * m + 1)) :
    |localStencilNode P N m k j - gridNode P N k| = |(j.1 : ℝ) - (m : ℝ)| * |gridSpacing P N| := by
  rw [localStencilNode_sub_gridNode, abs_mul]

/-- Unique periodic column index in `Fin (N + 1)` congruent to `k + (j - m)` modulo `N + 1`. -/
def periodicStencilCol (N m : ℕ) (k : Fin (N + 1)) (j : Fin (2 * m + 1)) : Fin (N + 1) :=
  ⟨ZMod.val (((k.1 : ℤ) + ((j.1 : ℤ) - (m : ℤ)) : ℤ) : ZMod (N + 1)), ZMod.val_lt _⟩
theorem periodicStencilCol_def (N m : ℕ) (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    periodicStencilCol N m k j =
      ⟨ZMod.val (((k.1 : ℤ) + ((j.1 : ℤ) - (m : ℤ)) : ℤ) : ZMod (N + 1)), ZMod.val_lt _⟩ := rfl
theorem periodicStencilCol_zmod (N m : ℕ) (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    ((periodicStencilCol N m k j).1 : ZMod (N + 1)) =
      ((k.1 : ℤ) + ((j.1 : ℤ) - (m : ℤ)) : ℤ) := by simp [periodicStencilCol_def]
theorem periodicStencilCol_modEq (N m : ℕ) (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    ((periodicStencilCol N m k j).1 : ℤ) ≡ (k.1 : ℤ) + ((j.1 : ℤ) - (m : ℤ))
      [ZMOD ((N + 1 : ℕ) : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]; simpa using periodicStencilCol_zmod N m k j
@[simp] theorem periodicStencilCol_center (N m : ℕ) (k : Fin (N + 1)) :
    periodicStencilCol N m k ⟨m, by omega⟩ = k := by
  ext; simp [periodicStencilCol_def, ZMod.val_natCast_of_lt k.isLt]

/-- Whenever `2 * m + 1 ≤ N + 1`, `j ↦ periodicStencilCol N m k j` is injective. -/
theorem periodicStencilCol_injective {N m : ℕ} (hm : 2 * m + 1 ≤ N + 1) (k : Fin (N + 1)) :
    Function.Injective (periodicStencilCol N m k) := by
  intro j₁ j₂ hj
  have hz : ((periodicStencilCol N m k j₁).1 : ZMod (N + 1)) =
      ((periodicStencilCol N m k j₂).1 : ZMod (N + 1)) := by rw [hj]
  rw [periodicStencilCol_zmod, periodicStencilCol_zmod, ZMod.intCast_eq_intCast_iff] at hz
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hz.symm
  have hdiff : ((j₁.1 : ℤ) - (j₂.1 : ℤ)) = ((N + 1 : ℕ) : ℤ) * q := by linarith
  have hlt1 : (j₁.1 : ℤ) - (j₂.1 : ℤ) < ((N + 1 : ℕ) : ℤ) := by omega
  have hlt2 : -((N + 1 : ℕ) : ℤ) < (j₁.1 : ℤ) - (j₂.1 : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  subst hq0; exact Fin.ext (by omega)

/-- When `2 * m + 1 ≤ N + 1`, every `localStencilNode` equals `gridNode P N l` or
`gridNode P N l ± P` for `l = periodicStencilCol N m k j`. -/
theorem localStencilNode_mem_periodic_cases {N m : ℕ} (hm : 2 * m + 1 ≤ N + 1)
    (P : ℝ) (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    let l := periodicStencilCol N m k j
    localStencilNode P N m k j = gridNode P N l ∨
      localStencilNode P N m k j = gridNode P N l + P ∨
      localStencilNode P N m k j = gridNode P N l - P := by
  intro l
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (periodicStencilCol_modEq N m k j)
  set s : ℤ := (k.1 : ℤ) + ((j.1 : ℤ) - (m : ℤ))
  have hs_lo : -((N + 1 : ℕ) : ℤ) < s := by omega
  have hs_hi : s < 2 * ((N + 1 : ℕ) : ℤ) := by omega
  have hl_lo : (0 : ℤ) ≤ (l.1 : ℤ) := Int.natCast_nonneg _
  have hl_hi : (l.1 : ℤ) < ((N + 1 : ℕ) : ℤ) := Int.ofNat_lt.mpr l.isLt
  have hq_lo : -1 ≤ q := by nlinarith
  have hq_hi : q ≤ 1 := by nlinarith
  have hN_ne : (((N + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hmul : (((N + 1 : ℕ) : ℝ)) * gridSpacing P N = P := by
    rw [gridSpacing_def, mul_div_cancel₀ _ hN_ne]
  have hreal : (s : ℝ) = (l.1 : ℝ) + (q : ℝ) * ((N + 1 : ℕ) : ℝ) := by
    have hZ : s = (l.1 : ℤ) + q * ((N + 1 : ℕ) : ℤ) := by linarith
    exact_mod_cast hZ
  have hnode : localStencilNode P N m k j = gridNode P N l + (q : ℝ) * P := by
    rw [localStencilNode_def, gridNode_def, gridNode_def]
    calc (k.1 : ℝ) * gridSpacing P N + ((j.1 : ℝ) - (m : ℝ)) * gridSpacing P N
        = (s : ℝ) * gridSpacing P N := by simp [s]; ring
      _ = ((l.1 : ℝ) + (q : ℝ) * ((N + 1 : ℕ) : ℝ)) * gridSpacing P N := by rw [hreal]
      _ = (l.1 : ℝ) * gridSpacing P N + (q : ℝ) * P := by rw [add_mul, mul_assoc, hmul]
  interval_cases q
  · right; right; rw [hnode]; norm_num; ring
  · left; rw [hnode]; norm_num
  · right; left; rw [hnode]; norm_num

/-- Whenever `2 * m + 1 ≤ N + 1`, every local stencil node belongs to `extendedNodeSet P N`. -/
theorem localStencilNode_mem_extendedNodeSet {N m : ℕ} (hm : 2 * m + 1 ≤ N + 1)
    (P : ℝ) (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    localStencilNode P N m k j ∈ extendedNodeSet P N := by
  rw [mem_extendedNodeSet_iff]
  exact ⟨periodicStencilCol N m k j, localStencilNode_mem_periodic_cases hm P k j⟩

/-- Unique modular correspondence for `0 < P` and `2 * m + 1 ≤ N + 1`. -/
theorem localStencilNode_iff_periodicStencilCol {P : ℝ} (hP : 0 < P) {N m : ℕ}
    (hm : 2 * m + 1 ≤ N + 1) (k l : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    (localStencilNode P N m k j = gridNode P N l ∨
      localStencilNode P N m k j = gridNode P N l + P ∨
      localStencilNode P N m k j = gridNode P N l - P) ↔
      periodicStencilCol N m k j = l := by
  constructor
  · intro h
    have hsp := gridSpacing_ne_zero hP N
    have hN_ne : (((N + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hP_eq : P = ((N + 1 : ℕ) : ℝ) * gridSpacing P N := by
      rw [gridSpacing_def, mul_div_cancel₀ _ hN_ne]
    set s : ℤ := (k.1 : ℤ) + ((j.1 : ℤ) - (m : ℤ))
    have hs_eq : (s : ℝ) * gridSpacing P N =
        (k.1 : ℝ) * gridSpacing P N + ((j.1 : ℝ) - (m : ℝ)) * gridSpacing P N := by
      simp only [s]; push_cast; ring
    have hmod_real : ∃ δ : ℤ, (s : ℝ) * gridSpacing P N =
        ((l.1 : ℝ) + (δ : ℝ) * ((N + 1 : ℕ) : ℝ)) * gridSpacing P N := by
      rcases h with h0 | h1 | h2
      · refine ⟨0, ?_⟩; rw [localStencilNode_def, gridNode_def, gridNode_def] at h0
        simp only [Int.cast_zero, zero_mul, add_zero]; exact hs_eq.trans h0
      · refine ⟨1, ?_⟩; rw [localStencilNode_def, gridNode_def, gridNode_def] at h1
        have hsum := hs_eq.trans h1; simp only [Int.cast_one, one_mul, add_mul]; linarith
      · refine ⟨-1, ?_⟩; rw [localStencilNode_def, gridNode_def, gridNode_def] at h2
        have hsum := hs_eq.trans h2
        simp only [Int.cast_neg, Int.cast_one, neg_one_mul, add_mul]; linarith
    obtain ⟨δ, hδ⟩ := hmod_real
    have hreal : (s : ℝ) = (l.1 : ℝ) + (δ : ℝ) * ((N + 1 : ℕ) : ℝ) := mul_right_cancel₀ hsp hδ
    have hZ : s = (l.1 : ℤ) + δ * ((N + 1 : ℕ) : ℤ) := by exact_mod_cast hreal
    have hzmod : (s : ZMod (N + 1)) = ((l.1 : ℤ) : ZMod (N + 1)) := by rw [hZ]; push_cast; simp
    ext; change ZMod.val (s : ZMod (N + 1)) = l.1
    rw [hzmod]; simpa using ZMod.val_natCast_of_lt l.isLt
  · rintro rfl; exact localStencilNode_mem_periodic_cases hm P k j

end PeriodicGrid

/-! ### 2. Cardinal Lagrange Basis, Local Interpolant, and Shift-Invariant Weights -/

section LagrangeCollocation

/-- The `j`-th cardinal Lagrange basis polynomial on `localStencilNode P N m k`. -/
noncomputable def localLagrangeBasis (P : ℝ) (N m : ℕ) (k : Fin (N + 1))
    (j : Fin (2 * m + 1)) : ℝ[X] := Lagrange.basis Finset.univ (localStencilNode P N m k) j
/-- Local Lagrange polynomial interpolant `s_k` of degree `< 2 * m + 1` on
`localStencilNode P N m k`. -/
noncomputable def localInterpolant (P : ℝ) (N m : ℕ) (k : Fin (N + 1)) (u : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (localStencilNode P N m k)
    (fun j ↦ u (localStencilNode P N m k j))
theorem localLagrangeBasis_def (P : ℝ) (N m : ℕ) (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    localLagrangeBasis P N m k j = Lagrange.basis Finset.univ (localStencilNode P N m k) j := rfl
theorem localInterpolant_def (P : ℝ) (N m : ℕ) (k : Fin (N + 1)) (u : ℝ → ℝ) :
    localInterpolant P N m k u = Lagrange.interpolate Finset.univ (localStencilNode P N m k)
      (fun j ↦ u (localStencilNode P N m k j)) := rfl
theorem localInterpolant_eq_sum_basis (P : ℝ) (N m : ℕ) (k : Fin (N + 1)) (u : ℝ → ℝ) :
    localInterpolant P N m k u = ∑ j : Fin (2 * m + 1),
      Polynomial.C (u (localStencilNode P N m k j)) * localLagrangeBasis P N m k j :=
  Lagrange.interpolate_apply Finset.univ (localStencilNode P N m k) _

/-- Cardinal Kronecker-delta property of `localLagrangeBasis` for `0 < P`. -/
theorem localLagrangeBasis_eval_node {P : ℝ} (hP : 0 < P) (N m : ℕ) (k : Fin (N + 1))
    (j l : Fin (2 * m + 1)) :
    (localLagrangeBasis P N m k j).eval (localStencilNode P N m k l) = if l = j then 1 else 0 := by
  rw [localLagrangeBasis_def]; split_ifs with hlj
  · subst hlj
    exact Lagrange.eval_basis_self (injective_localStencilNode hP N m k).injOn (Finset.mem_univ l)
  · exact Lagrange.eval_basis_of_ne (Ne.symm hlj) (Finset.mem_univ l)

theorem localLagrangeBasis_natDegree {P : ℝ} (hP : 0 < P) (N m : ℕ) (k : Fin (N + 1))
    (j : Fin (2 * m + 1)) : (localLagrangeBasis P N m k j).natDegree = 2 * m := by
  rw [localLagrangeBasis_def,
    Lagrange.natDegree_basis (injective_localStencilNode hP N m k).injOn (Finset.mem_univ j),
    Finset.card_fin]; omega

theorem localInterpolant_degree_lt (P : ℝ) (N m : ℕ) (k : Fin (N + 1)) (u : ℝ → ℝ) :
    (localInterpolant P N m k u).degree < ((2 * m + 1 : ℕ) : WithBot ℕ) := by
  simpa [localInterpolant_def] using
    NumericalAnalysis.degree_lagrange_interpolate_lt (localStencilNode P N m k)
      (fun j ↦ u (localStencilNode P N m k j))

theorem localInterpolant_natDegree_le (P : ℝ) (N m : ℕ) (k : Fin (N + 1)) (u : ℝ → ℝ) :
    (localInterpolant P N m k u).natDegree ≤ 2 * m := by
  by_cases h0 : localInterpolant P N m k u = 0
  · simp [h0]
  · have hdeg := localInterpolant_degree_lt P N m k u
    rw [Polynomial.degree_eq_natDegree h0] at hdeg
    exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hdeg)

theorem localInterpolant_eval_node {P : ℝ} (hP : 0 < P) (N m : ℕ) (k : Fin (N + 1))
    (u : ℝ → ℝ) (j : Fin (2 * m + 1)) :
    (localInterpolant P N m k u).eval (localStencilNode P N m k j) =
      u (localStencilNode P N m k j) :=
  Lagrange.eval_interpolate_at_node _ (injective_localStencilNode hP N m k).injOn
    (Finset.mem_univ j)

/-- Exact polynomial reproduction for `p.degree < 2 * m + 1` when `0 < P`. -/
theorem localInterpolant_eq_of_degree_lt {P : ℝ} (hP : 0 < P) (N m : ℕ) (k : Fin (N + 1))
    {p : ℝ[X]} (hp : p.degree < ((2 * m + 1 : ℕ) : WithBot ℕ)) :
    localInterpolant P N m k (fun x ↦ p.eval x) = p := by
  let q : Polynomial.degreeLT ℝ (Fintype.card (Fin (2 * m + 1))) :=
    ⟨p, Polynomial.mem_degreeLT.mpr (by simpa using hp)⟩
  have h := congrArg Subtype.val
    (NumericalAnalysis.lagrangeInterpLinearMap_polyEval (injective_localStencilNode hP N m k) q)
  simpa [localInterpolant_def, q] using h

/-- Unit-spacing centered reference stencil `j ↦ j - m` on `Fin (2 * m + 1)`. -/
def unitCenteredStencil (m : ℕ) (j : Fin (2 * m + 1)) : ℝ := (j.1 : ℝ) - (m : ℝ)
theorem unitCenteredStencil_def (m : ℕ) :
    unitCenteredStencil m = fun j : Fin (2 * m + 1) ↦ (j.1 : ℝ) - (m : ℝ) := rfl
@[simp, grind =] theorem unitCenteredStencil_apply (m : ℕ) (j : Fin (2 * m + 1)) :
    unitCenteredStencil m j = (j.1 : ℝ) - (m : ℝ) := rfl
theorem strictMono_unitCenteredStencil (m : ℕ) : StrictMono (unitCenteredStencil m) :=
  fun _ _ hj ↦ sub_lt_sub_right (Nat.cast_lt.mpr hj) (m : ℝ)
theorem injective_unitCenteredStencil (m : ℕ) : Function.Injective (unitCenteredStencil m) :=
  (strictMono_unitCenteredStencil m).injective

/-- Unit-spacing Lagrange first-derivative collocation weight evaluated at `0`. -/
noncomputable def lagrangeFirstDerivWeight (m : ℕ) (j : Fin (2 * m + 1)) : ℝ :=
  (Polynomial.derivative (Lagrange.basis Finset.univ (unitCenteredStencil m) j)).eval 0
/-- Unit-spacing Lagrange second-derivative collocation weight evaluated at `0`. -/
noncomputable def lagrangeSecondDerivWeight (m : ℕ) (j : Fin (2 * m + 1)) : ℝ :=
  (Polynomial.derivative^[2] (Lagrange.basis Finset.univ (unitCenteredStencil m) j)).eval 0
theorem lagrangeFirstDerivWeight_def (m : ℕ) (j : Fin (2 * m + 1)) :
    lagrangeFirstDerivWeight m j =
      (Polynomial.derivative (Lagrange.basis Finset.univ (unitCenteredStencil m) j)).eval 0 := rfl
theorem lagrangeSecondDerivWeight_def (m : ℕ) (j : Fin (2 * m + 1)) :
    lagrangeSecondDerivWeight m j = (Polynomial.derivative^[2]
      (Lagrange.basis Finset.univ (unitCenteredStencil m) j)).eval 0 := rfl

theorem sum_lagrangeFirstDerivWeight (m : ℕ) :
    ∑ j : Fin (2 * m + 1), lagrangeFirstDerivWeight m j = 0 := by
  have h := NumericalAnalysis.fornbergDiffMatrix_row_sum_pos
    (injective_unitCenteredStencil m) zero_lt_one ⟨m, by omega⟩
  simpa [lagrangeFirstDerivWeight_def, NumericalAnalysis.fornbergDiffMatrix_apply,
    unitCenteredStencil_apply] using h

theorem sum_lagrangeSecondDerivWeight (m : ℕ) :
    ∑ j : Fin (2 * m + 1), lagrangeSecondDerivWeight m j = 0 := by
  have h := NumericalAnalysis.fornbergDiffMatrix_row_sum_pos
    (injective_unitCenteredStencil m) (by omega : 0 < 2) ⟨m, by omega⟩
  simpa [lagrangeSecondDerivWeight_def, NumericalAnalysis.fornbergDiffMatrix_apply,
    unitCenteredStencil_apply] using h

/-- Combined advection–diffusion collocation weight vector `-(c / h_x) w_1 + (ν / h_x^2) w_2`. -/
noncomputable def combinedStencilWeight {n : ℕ} (c ν hx : ℝ) (w₁ w₂ : Fin n → ℝ) : Fin n → ℝ :=
  -(c / hx) • w₁ + (ν / hx ^ 2) • w₂
theorem combinedStencilWeight_def {n : ℕ} (c ν hx : ℝ) (w₁ w₂ : Fin n → ℝ) :
    combinedStencilWeight c ν hx w₁ w₂ = -(c / hx) • w₁ + (ν / hx ^ 2) • w₂ := rfl
@[simp, grind =]
theorem combinedStencilWeight_apply {n : ℕ} (c ν hx : ℝ) (w₁ w₂ : Fin n → ℝ) (j : Fin n) :
    combinedStencilWeight c ν hx w₁ w₂ j = -(c / hx) * w₁ j + (ν / hx ^ 2) * w₂ j := rfl

/-- Stacked parameter vector `ω = [w_1; w_2] ∈ ℝ^{2n}`. -/
def stackedWeights {n : ℕ} (w₁ w₂ : Fin n → ℝ) : Fin (2 * n) → ℝ :=
  fun i ↦ if h : i.1 < n then w₁ ⟨i.1, h⟩ else w₂ ⟨i.1 - n, by omega⟩
/-- First `n`-entry weight block `w_1` extracted from `ω = [w_1; w_2]`. -/
def fstWeights {n : ℕ} (ω : Fin (2 * n) → ℝ) : Fin n → ℝ := fun j ↦ ω ⟨j.1, by omega⟩
/-- Second `n`-entry weight block `w_2` extracted from `ω = [w_1; w_2]`. -/
def sndWeights {n : ℕ} (ω : Fin (2 * n) → ℝ) : Fin n → ℝ := fun j ↦ ω ⟨n + j.1, by omega⟩
theorem stackedWeights_def {n : ℕ} (w₁ w₂ : Fin n → ℝ) :
    stackedWeights w₁ w₂ =
      fun i : Fin (2 * n) ↦ if h : i.1 < n then w₁ ⟨i.1, h⟩ else w₂ ⟨i.1 - n, by omega⟩ := rfl
@[simp, grind =] theorem fstWeights_stackedWeights {n : ℕ} (w₁ w₂ : Fin n → ℝ) :
    fstWeights (stackedWeights w₁ w₂) = w₁ := by ext j; simp [fstWeights, stackedWeights, j.isLt]
@[simp, grind =] theorem sndWeights_stackedWeights {n : ℕ} (w₁ w₂ : Fin n → ℝ) :
    sndWeights (stackedWeights w₁ w₂) = w₂ := by ext j; simp [sndWeights, stackedWeights]
@[simp] theorem stackedWeights_fstWeights_sndWeights {n : ℕ} (ω : Fin (2 * n) → ℝ) :
    stackedWeights (fstWeights ω) (sndWeights ω) = ω := by
  ext i; dsimp only [stackedWeights]; split_ifs with h
  · simp [fstWeights]
  · simp only [sndWeights]; congr 1; ext; dsimp; omega
@[simp, grind =] theorem stackedWeights_fst_apply {n : ℕ} (w₁ w₂ : Fin n → ℝ) (j : Fin n) :
    stackedWeights w₁ w₂ ⟨j.1, by omega⟩ = w₁ j := congrFun (fstWeights_stackedWeights w₁ w₂) j
@[simp, grind =] theorem stackedWeights_snd_apply {n : ℕ} (w₁ w₂ : Fin n → ℝ) (j : Fin n) :
    stackedWeights w₁ w₂ ⟨n + j.1, by omega⟩ = w₂ j :=
  congrFun (sndWeights_stackedWeights w₁ w₂) j
theorem stackedWeights_injective (n : ℕ) :
    Function.Injective (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ stackedWeights p.1 p.2) := by
  rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ h
  have h1 := congrArg fstWeights h; have h2 := congrArg sndWeights h
  simp only [fstWeights_stackedWeights, sndWeights_stackedWeights] at h1 h2; exact Prod.ext h1 h2

/-- Translation invariance and grid-spacing scaling of arbitrary-order Lagrange basis derivatives at
each computational node `x_k`. -/
theorem lagrangeBasis_deriv_iterate_eval_gridNode {P : ℝ} (hP : 0 < P) (N m r : ℕ)
    (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    (Polynomial.derivative^[r] (localLagrangeBasis P N m k j)).eval (gridNode P N k) =
      (gridSpacing P N)⁻¹ ^ r * (Polynomial.derivative^[r]
        (Lagrange.basis Finset.univ (unitCenteredStencil m) j)).eval 0 := by
  have hstencil : localStencilNode P N m k =
      fun i ↦ (gridSpacing P N • unitCenteredStencil m) i + gridNode P N k := by
    ext i; simp [localStencilNode_apply, unitCenteredStencil_apply, mul_comm, add_comm]
  have hh := gridSpacing_ne_zero hP N
  have hsmul_inj : Function.Injective (gridSpacing P N • unitCenteredStencil m) :=
    fun _ _ h ↦ injective_unitCenteredStencil m (mul_left_cancel₀ hh h)
  have hmat : NumericalAnalysis.fornbergDiffMatrix (localStencilNode P N m k) r =
      ((gridSpacing P N)⁻¹ ^ r) •
        NumericalAnalysis.fornbergDiffMatrix (unitCenteredStencil m) r := by
    rw [hstencil, NumericalAnalysis.fornbergDiffMatrix_add_const hsmul_inj (gridNode P N k) r,
      NumericalAnalysis.fornbergDiffMatrix_smul (injective_unitCenteredStencil m) hh r]
  simpa [NumericalAnalysis.fornbergDiffMatrix_apply, localLagrangeBasis_def,
    unitCenteredStencil_apply, localStencilNode_center] using
    congrFun (congrFun hmat ⟨m, by omega⟩) j

theorem lagrangeBasis_deriv_eval_gridNode {P : ℝ} (hP : 0 < P) (N m : ℕ)
    (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    (Polynomial.derivative (localLagrangeBasis P N m k j)).eval (gridNode P N k) =
      (gridSpacing P N)⁻¹ * lagrangeFirstDerivWeight m j := by
  simpa [Function.iterate_one, lagrangeFirstDerivWeight_def] using
    lagrangeBasis_deriv_iterate_eval_gridNode hP N m 1 k j

theorem lagrangeBasis_deriv_two_eval_gridNode {P : ℝ} (hP : 0 < P) (N m : ℕ)
    (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    (Polynomial.derivative^[2] (localLagrangeBasis P N m k j)).eval (gridNode P N k) =
      (gridSpacing P N)⁻¹ ^ 2 * lagrangeSecondDerivWeight m j := by
  simpa [lagrangeSecondDerivWeight_def] using
    lagrangeBasis_deriv_iterate_eval_gridNode hP N m 2 k j

/-- Exact advection–diffusion action on `localLagrangeBasis P N m k j` at `x_k`, showing the
collocation weights are independent of `k`. -/
theorem advectionDiffusionOp_localLagrangeBasis_eval {P : ℝ} (hP : 0 < P) (c ν : ℝ)
    (N m : ℕ) (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    -c * (Polynomial.derivative (localLagrangeBasis P N m k j)).eval (gridNode P N k) +
        ν * (Polynomial.derivative^[2] (localLagrangeBasis P N m k j)).eval (gridNode P N k) =
      combinedStencilWeight c ν (gridSpacing P N)
        (lagrangeFirstDerivWeight m) (lagrangeSecondDerivWeight m) j := by
  rw [lagrangeBasis_deriv_eval_gridNode hP N m k j,
    lagrangeBasis_deriv_two_eval_gridNode hP N m k j, combinedStencilWeight_apply]; ring

theorem advectionDiffusionOp_localLagrangeBasis_analytic {P : ℝ} (hP : 0 < P) (c ν : ℝ)
    (N m : ℕ) (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    -c * deriv (fun x ↦ (localLagrangeBasis P N m k j).eval x) (gridNode P N k) +
        ν * iteratedDeriv 2 (fun x ↦ (localLagrangeBasis P N m k j).eval x) (gridNode P N k) =
      combinedStencilWeight c ν (gridSpacing P N)
        (lagrangeFirstDerivWeight m) (lagrangeSecondDerivWeight m) j := by
  rw [Polynomial.deriv, NumericalAnalysis.iteratedDeriv_polynomial_eval]
  exact advectionDiffusionOp_localLagrangeBasis_eval hP c ν N m k j

/-- Local collocation formula for `-c ∂_x s_k + ν ∂_x^2 s_k` at `x_k` with shift-invariant
weights independent of `k`. -/
theorem advectionDiffusionOp_localInterpolant_eval {P : ℝ} (hP : 0 < P) (c ν : ℝ)
    (N m : ℕ) (k : Fin (N + 1)) (u : ℝ → ℝ) :
    -c * (Polynomial.derivative (localInterpolant P N m k u)).eval (gridNode P N k) +
        ν * (Polynomial.derivative^[2] (localInterpolant P N m k u)).eval (gridNode P N k) =
      ∑ j : Fin (2 * m + 1), combinedStencilWeight c ν (gridSpacing P N)
        (lagrangeFirstDerivWeight m) (lagrangeSecondDerivWeight m) j *
          u (localStencilNode P N m k j) := by
  have hd1 := NumericalAnalysis.lagrangeInterpLinearMap_derivative_iterate_eval
    (localStencilNode P N m k) (fun j ↦ u (localStencilNode P N m k j)) 1 (gridNode P N k)
  have hd2 := NumericalAnalysis.lagrangeInterpLinearMap_derivative_iterate_eval
    (localStencilNode P N m k) (fun j ↦ u (localStencilNode P N m k j)) 2 (gridNode P N k)
  simp only [NumericalAnalysis.lagrangeInterpLinearMap_apply, Function.iterate_one,
    ← localLagrangeBasis_def, ← localInterpolant_def] at hd1 hd2
  rw [hd1, hd2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← advectionDiffusionOp_localLagrangeBasis_eval hP c ν N m k j]; ring

end LagrangeCollocation

/-! ### 3. Periodic Differentiation Matrix, Circulant Structure, and DFT Spectrum -/

section DiffMatrixAndSpectrum

/-- The `(N + 1) × (N + 1)` periodic differentiation matrix `D` generated by `w`. -/
def diffMatrix (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun k l ↦ ∑ j : Fin (2 * m + 1), if periodicStencilCol N m k j = l then w j else 0
theorem diffMatrix_def (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) : diffMatrix N m w = Matrix.of
    fun k l ↦ ∑ j : Fin (2 * m + 1), if periodicStencilCol N m k j = l then w j else 0 := rfl
@[simp, grind =] theorem diffMatrix_apply (N m : ℕ) (w : Fin (2 * m + 1) → ℝ)
    (k l : Fin (N + 1)) : diffMatrix N m w k l =
    ∑ j : Fin (2 * m + 1), if periodicStencilCol N m k j = l then w j else 0 := rfl

theorem diffMatrix_mulVec (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) (u : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) :
    (diffMatrix N m w *ᵥ u) k = ∑ j : Fin (2 * m + 1), w j * u (periodicStencilCol N m k j) := by
  simp only [Matrix.mulVec, dotProduct, diffMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem diffMatrix_map_ofReal_mulVec (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) (u : Fin (N + 1) → ℂ)
    (k : Fin (N + 1)) :
    ((diffMatrix N m w).map Complex.ofReal *ᵥ u) k =
      ∑ j : Fin (2 * m + 1), (w j : ℂ) * u (periodicStencilCol N m k j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, diffMatrix_apply, Complex.ofReal_sum,
    apply_ite Complex.ofReal, Complex.ofReal_zero, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem diffMatrix_add (N m : ℕ) (w₁ w₂ : Fin (2 * m + 1) → ℝ) :
    diffMatrix N m (w₁ + w₂) = diffMatrix N m w₁ + diffMatrix N m w₂ := by
  ext k l; simp only [diffMatrix_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

theorem diffMatrix_smul (N m : ℕ) (a : ℝ) (w : Fin (2 * m + 1) → ℝ) :
    diffMatrix N m (a • w) = a • diffMatrix N m w := by
  ext k l; simp only [diffMatrix_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

@[simp] theorem diffMatrix_zero (N m : ℕ) : diffMatrix N m 0 = 0 := by
  ext k l; simp [diffMatrix_apply]
theorem diffMatrix_neg (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) :
    diffMatrix N m (-w) = -diffMatrix N m w := by simpa using diffMatrix_smul N m (-1) w

/-- When `2 * m + 1 ≤ N + 1`, column `periodicStencilCol N m k j` carries `w j`. -/
theorem diffMatrix_apply_of_periodicStencilCol {N m : ℕ} (hm : 2 * m + 1 ≤ N + 1)
    (w : Fin (2 * m + 1) → ℝ) (k : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    diffMatrix N m w k (periodicStencilCol N m k j) = w j := by
  rw [diffMatrix_apply, Fintype.sum_eq_single j]
  · simp
  · intro j' hj'; split_ifs with heq
    · exact absurd (periodicStencilCol_injective hm k heq) hj'
    · rfl

theorem diffMatrix_apply_eq_zero_of_forall_ne (N m : ℕ) (w : Fin (2 * m + 1) → ℝ)
    (k l : Fin (N + 1)) (hl : ∀ j : Fin (2 * m + 1), periodicStencilCol N m k j ≠ l) :
    diffMatrix N m w k l = 0 := by
  rw [diffMatrix_apply]; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (hl j)

/-- Piecewise entry formula for `diffMatrix` whenever `2 * m + 1 ≤ N + 1` and `0 < P`. -/
theorem diffMatrix_apply_of_extendedNode {P : ℝ} (hP : 0 < P) {N m : ℕ}
    (hm : 2 * m + 1 ≤ N + 1) (w : Fin (2 * m + 1) → ℝ) (k l : Fin (N + 1)) :
    (∀ j : Fin (2 * m + 1), (localStencilNode P N m k j = gridNode P N l ∨
        localStencilNode P N m k j = gridNode P N l + P ∨
        localStencilNode P N m k j = gridNode P N l - P) → diffMatrix N m w k l = w j) ∧
    ((∀ j : Fin (2 * m + 1), ¬ (localStencilNode P N m k j = gridNode P N l ∨
        localStencilNode P N m k j = gridNode P N l + P ∨
        localStencilNode P N m k j = gridNode P N l - P)) → diffMatrix N m w k l = 0) := by
  constructor
  · intro j hj; rw [← (localStencilNode_iff_periodicStencilCol hP hm k l j).mp hj]
    exact diffMatrix_apply_of_periodicStencilCol hm w k j
  · intro hnone; exact diffMatrix_apply_eq_zero_of_forall_ne N m w k l fun j hcol ↦
      hnone j ((localStencilNode_iff_periodicStencilCol hP hm k l j).mpr hcol)

private lemma fin_sub_zmod (N : ℕ) (k l : Fin (N + 1)) :
    ((k - l : Fin (N + 1)).1 : ZMod (N + 1)) =
      (k.1 : ZMod (N + 1)) - (l.1 : ZMod (N + 1)) := by
  have hcoe : ∀ x : Fin (N + 1), (x.1 : ZMod (N + 1)) = (ZMod.finEquiv (N + 1)) x := fun x ↦
    ZMod.natCast_zmod_val ((ZMod.finEquiv (N + 1)) x)
  rw [hcoe, hcoe, hcoe, (ZMod.finEquiv (N + 1)).map_sub]

private lemma periodicStencilCol_sub_iff (N m : ℕ) (k l : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    periodicStencilCol N m k j = l ↔ periodicStencilCol N m (k - l) j = 0 := by
  constructor
  · intro h
    have hz : ((periodicStencilCol N m k j).1 : ZMod (N + 1)) = (l.1 : ZMod (N + 1)) := by rw [h]
    rw [periodicStencilCol_zmod] at hz; push_cast at hz
    ext; simp only [Fin.val_zero, periodicStencilCol_def, ZMod.val_eq_zero]
    push_cast; rw [fin_sub_zmod]; linear_combination hz
  · intro h
    have hz : ((periodicStencilCol N m (k - l) j).1 : ZMod (N + 1)) = 0 := by
      rw [h, Fin.val_zero, Nat.cast_zero]
    rw [periodicStencilCol_zmod] at hz; push_cast at hz; rw [fin_sub_zmod] at hz
    have hcol : ((periodicStencilCol N m k j).1 : ZMod (N + 1)) = (l.1 : ZMod (N + 1)) := by
      rw [periodicStencilCol_zmod]; push_cast; linear_combination hz
    ext; simpa [periodicStencilCol_def, ZMod.val_natCast_of_lt l.isLt] using congrArg ZMod.val hcol

/-- Circulant structure of `diffMatrix` on `Fin (N + 1)` and reindexed onto `ZMod (N + 1)`. -/
theorem diffMatrix_eq_circulant (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) :
    diffMatrix N m w = Matrix.circulant (fun d : Fin (N + 1) ↦ diffMatrix N m w d 0) := by
  ext k l; simp only [Matrix.circulant_apply, diffMatrix_apply, periodicStencilCol_sub_iff N m k l]

theorem diffMatrix_reindex_zmod_eq_circulant (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) :
    Matrix.reindex (ZMod.finEquiv (N + 1)).toEquiv (ZMod.finEquiv (N + 1)).toEquiv
        (diffMatrix N m w) =
      Matrix.circulant (fun d : ZMod (N + 1) ↦
        diffMatrix N m w ((ZMod.finEquiv (N + 1)).symm d) 0) := by
  have hcirc := diffMatrix_eq_circulant N m w; ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.circulant_apply]
  change diffMatrix N m w ((ZMod.finEquiv (N + 1)).symm a) ((ZMod.finEquiv (N + 1)).symm b) =
    diffMatrix N m w ((ZMod.finEquiv (N + 1)).symm (a - b)) 0
  rw [congrFun (congrFun hcirc _) _, Matrix.circulant_apply,
    ← (ZMod.finEquiv (N + 1)).symm.map_sub a b]

/-- Transpose duality for `diffMatrix`: transposing reverses the stencil weights via `Fin.rev`. -/
theorem diffMatrix_transpose (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) :
    (diffMatrix N m w)ᵀ = diffMatrix N m (w ∘ Fin.rev) := by
  ext k l; simp only [Matrix.transpose_apply, diffMatrix_apply, Function.comp_apply]
  refine (Equiv.sum_comp (Function.Involutive.toPerm Fin.rev Fin.rev_involutive) _).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrev : periodicStencilCol N m l (Fin.rev j) = k ↔ periodicStencilCol N m k j = l := by
    have hr : (Fin.rev j).1 = 2 * m + 1 - (j.1 + 1) := Fin.val_rev j
    have hle : j.1 ≤ 2 * m := Nat.le_of_lt_succ j.isLt
    have hrZ : (((Fin.rev j).1 : ZMod (N + 1)) - (m : ZMod (N + 1))) =
        -(((j.1 : ZMod (N + 1)) - (m : ZMod (N + 1)))) := by
      have h : ((Fin.rev j).1 : ℤ) - (m : ℤ) = -((j.1 : ℤ) - (m : ℤ)) := by omega
      have hz := congrArg (Int.cast : ℤ → ZMod (N + 1)) h; push_cast at hz; exact hz
    constructor <;> intro h <;> have hz := congrArg (fun x : Fin (N + 1) ↦ (x.1 : ZMod (N + 1))) h
    · rw [periodicStencilCol_zmod] at hz; push_cast at hz; rw [hrZ] at hz
      have hcol : ((periodicStencilCol N m k j).1 : ZMod (N + 1)) = (l.1 : ZMod (N + 1)) := by
        rw [periodicStencilCol_zmod]; push_cast; linear_combination -hz
      ext; simpa [periodicStencilCol_def, ZMod.val_natCast_of_lt l.isLt] using
        congrArg ZMod.val hcol
    · rw [periodicStencilCol_zmod] at hz; push_cast at hz
      have hcol : ((periodicStencilCol N m l (Fin.rev j)).1 : ZMod (N + 1)) =
          (k.1 : ZMod (N + 1)) := by
        rw [periodicStencilCol_zmod]; push_cast; rw [hrZ]; linear_combination -hz
      ext; simpa [periodicStencilCol_def, ZMod.val_natCast_of_lt k.isLt] using
        congrArg ZMod.val hcol
  have hjrev : (Function.Involutive.toPerm Fin.rev Fin.rev_involutive) j = Fin.rev j := rfl
  simp only [hjrev, hrev]

/-- Normalized complex DFT mode eigenvector `v_η` on `Fin (N + 1)`. -/
noncomputable def dftModeVec (N : ℕ) (η : ℤ) (k : Fin (N + 1)) : ℂ :=
  (1 / (Real.sqrt (N + 1 : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (k.1 : ℂ) / (N + 1 : ℂ))
theorem dftModeVec_def (N : ℕ) (η : ℤ) : dftModeVec N η = fun k : Fin (N + 1) ↦
    (1 / (Real.sqrt (N + 1 : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (k.1 : ℂ) / (N + 1 : ℂ)) := rfl
@[simp, grind =] theorem dftModeVec_apply (N : ℕ) (η : ℤ) (k : Fin (N + 1)) : dftModeVec N η k =
    (1 / (Real.sqrt (N + 1 : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (k.1 : ℂ) / (N + 1 : ℂ)) := rfl

private lemma exp_two_pi_I_mul_int_div (N : ℕ) (η : ℤ) (k : ZMod (N + 1)) :
    Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (k.val : ℂ) / (N + 1 : ℂ)) =
      ZMod.stdAddChar ((η : ZMod (N + 1)) * k) := by
  have hk : k = ((k.val : ℤ) : ZMod (N + 1)) := by simp
  conv_rhs => rw [hk, ← Int.cast_mul, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma exp_two_pi_I_mul_int_div_fin (N : ℕ) (η : ℤ) (k : Fin (N + 1)) :
    Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (k.1 : ℂ) / (N + 1 : ℂ)) =
      ZMod.stdAddChar ((η : ZMod (N + 1)) * (k.1 : ZMod (N + 1))) := by
  have hval : ((k.1 : ZMod (N + 1))).val = k.1 := ZMod.val_natCast_of_lt k.isLt
  simpa [hval] using exp_two_pi_I_mul_int_div N η (k.1 : ZMod (N + 1))

theorem dftModeVec_add_mul (N : ℕ) (η ψ : ℤ) :
    dftModeVec N (η + (N + 1 : ℤ) * ψ) = dftModeVec N η := by
  ext k; rw [dftModeVec_apply, dftModeVec_apply, exp_two_pi_I_mul_int_div_fin,
    exp_two_pi_I_mul_int_div_fin]
  have hz : ((η + (N + 1 : ℤ) * ψ : ℤ) : ZMod (N + 1)) = (η : ZMod (N + 1)) := by
    push_cast; simp [show ((N : ZMod (N + 1)) + 1) = 0 from by
      norm_cast; exact ZMod.natCast_self (N + 1)]
  rw [hz]

theorem dftModeVec_eq_of_zmod (N : ℕ) {η₁ η₂ : ℤ}
    (hη : (η₁ : ZMod (N + 1)) = (η₂ : ZMod (N + 1))) : dftModeVec N η₁ = dftModeVec N η₂ := by
  ext k; rw [dftModeVec_apply, dftModeVec_apply, exp_two_pi_I_mul_int_div_fin,
    exp_two_pi_I_mul_int_div_fin, hη]

/-- Pairwise orthonormality of DFT mode eigenvectors in `EuclideanSpace ℂ (Fin (N + 1))`. -/
theorem inner_dftModeVec (N : ℕ) (η₁ η₂ : ℤ) :
    inner ℂ (WithLp.toLp 2 (dftModeVec N η₁)) (WithLp.toLp 2 (dftModeVec N η₂)) =
      if (η₁ : ZMod (N + 1)) = (η₂ : ZMod (N + 1)) then 1 else 0 := by
  rw [PiLp.inner_apply]
  have hsq : ((Real.sqrt (N + 1 : ℝ) : ℂ) * (Real.sqrt (N + 1 : ℝ) : ℂ)) = (N + 1 : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (by positivity)
  have hN_ne : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  have hterm : ∀ k : Fin (N + 1), inner ℂ (dftModeVec N η₁ k) (dftModeVec N η₂ k) =
      (N + 1 : ℂ)⁻¹ *
        ZMod.stdAddChar (((η₂ - η₁ : ℤ) : ZMod (N + 1)) * (k.1 : ZMod (N + 1))) := by
    intro k; rw [RCLike.inner_apply, dftModeVec_apply, dftModeVec_apply,
      exp_two_pi_I_mul_int_div_fin, exp_two_pi_I_mul_int_div_fin]
    simp only [map_mul, map_div₀, map_one, Complex.conj_ofReal]
    have hnorm := (ZMod.stdAddChar (N := N + 1)).norm_apply
      ((η₁ : ZMod (N + 1)) * (k.1 : ZMod (N + 1)))
    have hmul : ZMod.stdAddChar ((η₁ : ZMod (N + 1)) * (k.1 : ZMod (N + 1))) *
        starRingEnd ℂ (ZMod.stdAddChar ((η₁ : ZMod (N + 1)) * (k.1 : ZMod (N + 1)))) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    have hconj := (eq_inv_of_mul_eq_one_right hmul).trans
      ((ZMod.stdAddChar (N := N + 1)).map_neg_eq_inv _).symm
    have hadd : ZMod.stdAddChar (-((η₁ : ZMod (N + 1)) * (k.1 : ZMod (N + 1)))) *
        ZMod.stdAddChar ((η₂ : ZMod (N + 1)) * (k.1 : ZMod (N + 1))) =
        ZMod.stdAddChar (((η₂ - η₁ : ℤ) : ZMod (N + 1)) * (k.1 : ZMod (N + 1))) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; push_cast; ring
    rw [hconj, show 1 / (Real.sqrt (N + 1 : ℝ) : ℂ) *
          ZMod.stdAddChar ((η₂ : ZMod (N + 1)) * (k.1 : ZMod (N + 1))) *
          (1 / (Real.sqrt (N + 1 : ℝ) : ℂ) *
            ZMod.stdAddChar (-((η₁ : ZMod (N + 1)) * (k.1 : ZMod (N + 1))))) =
        (1 / ((Real.sqrt (N + 1 : ℝ) : ℂ) * (Real.sqrt (N + 1 : ℝ) : ℂ))) *
          (ZMod.stdAddChar (-((η₁ : ZMod (N + 1)) * (k.1 : ZMod (N + 1)))) *
            ZMod.stdAddChar ((η₂ : ZMod (N + 1)) * (k.1 : ZMod (N + 1)))) by ring,
      hsq, one_div, hadd]
  have hsum : (∑ k : Fin (N + 1), inner ℂ (dftModeVec N η₁ k) (dftModeVec N η₂ k)) =
      (N + 1 : ℂ)⁻¹ * ∑ k : ZMod (N + 1),
        ZMod.stdAddChar (((η₂ - η₁ : ℤ) : ZMod (N + 1)) * k) := by
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    refine Fintype.sum_equiv (ZMod.finEquiv (N + 1)).toEquiv _ _ fun k ↦ ?_
    have hcoe : (k.1 : ZMod (N + 1)) = (ZMod.finEquiv (N + 1)).toEquiv k :=
      ZMod.natCast_zmod_val ((ZMod.finEquiv (N + 1)) k)
    rw [hcoe]
  rw [hsum]; by_cases hmod : (η₁ : ZMod (N + 1)) = (η₂ : ZMod (N + 1))
  · have hzero : ((η₂ - η₁ : ℤ) : ZMod (N + 1)) = 0 := by push_cast; rw [hmod, sub_self]
    simp only [hmod, ite_true, hzero, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]; push_cast; exact inv_mul_cancel₀ hN_ne
  · have hne : ((η₂ - η₁ : ℤ) : ZMod (N + 1)) ≠ 0 := fun h0 ↦ by
      push_cast at h0; exact hmod (sub_eq_zero.mp h0).symm
    have hsum0 : (∑ k : ZMod (N + 1),
        ZMod.stdAddChar (((η₂ - η₁ : ℤ) : ZMod (N + 1)) * k)) = 0 := by
      simpa using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (N + 1) hne)
    rw [hsum0, mul_zero, ite_eq_right hmod]

/-- Closed-form eigenvalue `λ_η = ∑_j w_j exp(2π i (j - m) η / (N + 1))` of `diffMatrix`. -/
noncomputable def diffMatrixEigenvalue (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) (η : ℤ) : ℂ :=
  ∑ j : Fin (2 * m + 1), (w j : ℂ) * Complex.exp
    (2 * Real.pi * Complex.I * (((j.1 : ℤ) - (m : ℤ) : ℤ) : ℂ) * (η : ℂ) / (N + 1 : ℂ))
theorem diffMatrixEigenvalue_def (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) (η : ℤ) :
    diffMatrixEigenvalue N m w η = ∑ j : Fin (2 * m + 1), (w j : ℂ) * Complex.exp
      (2 * Real.pi * Complex.I * (((j.1 : ℤ) - (m : ℤ) : ℤ) : ℂ) * (η : ℂ) / (N + 1 : ℂ)) := rfl
theorem diffMatrixEigenvalue_add (N m : ℕ) (w₁ w₂ : Fin (2 * m + 1) → ℝ) (η : ℤ) :
    diffMatrixEigenvalue N m (w₁ + w₂) η =
      diffMatrixEigenvalue N m w₁ η + diffMatrixEigenvalue N m w₂ η := by
  simp only [diffMatrixEigenvalue_def, Pi.add_apply, Complex.ofReal_add, add_mul,
    Finset.sum_add_distrib]
theorem diffMatrixEigenvalue_smul (N m : ℕ) (a : ℝ) (w : Fin (2 * m + 1) → ℝ) (η : ℤ) :
    diffMatrixEigenvalue N m (a • w) η = (a : ℂ) * diffMatrixEigenvalue N m w η := by
  simp only [diffMatrixEigenvalue_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
    Finset.mul_sum]
theorem diffMatrixEigenvalue_add_mul (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) (η ψ : ℤ) :
    diffMatrixEigenvalue N m w (η + (N + 1 : ℤ) * ψ) = diffMatrixEigenvalue N m w η := by
  simp only [diffMatrixEigenvalue_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  have hcast : ∀ a : ℤ, Complex.exp (2 * Real.pi * Complex.I *
      (((j.1 : ℤ) - (m : ℤ) : ℤ) : ℂ) * (a : ℂ) / (N + 1 : ℂ)) =
      ZMod.stdAddChar ((((j.1 : ℤ) - (m : ℤ) : ℤ) * a : ℤ) : ZMod (N + 1)) := fun a ↦ by
    rw [ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  rw [hcast, hcast]; congr 1; push_cast
  simp [show ((N : ZMod (N + 1)) + 1) = 0 from by norm_cast; exact ZMod.natCast_self (N + 1)]

/-- Exact eigenvector equation for `diffMatrix`: `D *ᵥ v_η = λ_η • v_η`. -/
theorem diffMatrix_mulVec_dftModeVec (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) (η : ℤ) :
    (diffMatrix N m w).map Complex.ofReal *ᵥ dftModeVec N η =
      diffMatrixEigenvalue N m w η • dftModeVec N η := by
  ext k; rw [diffMatrix_map_ofReal_mulVec, Pi.smul_apply, smul_eq_mul, diffMatrixEigenvalue_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [dftModeVec_apply, dftModeVec_apply]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) *
        ((periodicStencilCol N m k j).1 : ℂ) / (N + 1 : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℤ) - (m : ℤ) : ℤ) : ℂ) *
        (η : ℂ) / (N + 1 : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (k.1 : ℂ) / (N + 1 : ℂ)) := by
    rw [exp_two_pi_I_mul_int_div_fin, exp_two_pi_I_mul_int_div_fin, periodicStencilCol_zmod]
    have hlhs : (η : ZMod (N + 1)) * (((k.1 : ℤ) + ((j.1 : ℤ) - (m : ℤ)) : ℤ) : ZMod (N + 1)) =
        ((((j.1 : ℤ) - (m : ℤ) : ℤ) * η : ℤ) : ZMod (N + 1)) +
          ((η : ZMod (N + 1)) * (k.1 : ZMod (N + 1))) := by push_cast; ring
    rw [hlhs, AddChar.map_add_eq_mul]; congr 1
    rw [ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Canonical centered frequency representative `r ↦ r - ⌊N / 2⌋` on `Fin (N + 1)`. -/
def centeredFreqRep (N : ℕ) (r : Fin (N + 1)) : ℤ := (r.1 : ℤ) - ((N / 2 : ℕ) : ℤ)
theorem centeredFreqRep_def (N : ℕ) (r : Fin (N + 1)) :
    centeredFreqRep N r = (r.1 : ℤ) - ((N / 2 : ℕ) : ℤ) := rfl
@[simp, grind =] theorem centeredFreqRep_apply (N : ℕ) (r : Fin (N + 1)) :
    centeredFreqRep N r = (r.1 : ℤ) - ((N / 2 : ℕ) : ℤ) := rfl
theorem strictMono_centeredFreqRep (N : ℕ) : StrictMono (centeredFreqRep N) := by
  intro r₁ r₂ hr; simp only [centeredFreqRep_apply]; omega
theorem centeredFreqRep_zmod_injective (N : ℕ) :
    Function.Injective (fun r : Fin (N + 1) ↦ (centeredFreqRep N r : ZMod (N + 1))) := by
  intro r₁ r₂ hr; rw [ZMod.intCast_eq_intCast_iff] at hr
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hr.symm
  have hdiff : (r₁.1 : ℤ) - (r₂.1 : ℤ) = ((N + 1 : ℕ) : ℤ) * q := by
    simp only [centeredFreqRep_apply] at hq; linarith
  have hlt1 : (r₁.1 : ℤ) - (r₂.1 : ℤ) < ((N + 1 : ℕ) : ℤ) := by omega
  have hlt2 : -((N + 1 : ℕ) : ℤ) < (r₁.1 : ℤ) - (r₂.1 : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  subst hq0; exact Fin.ext (by omega)
theorem centeredFreqRep_even_image {N : ℕ} (hN : Even N) :
    Finset.image (centeredFreqRep N) Finset.univ =
      Finset.Icc (-((N / 2 : ℕ) : ℤ)) ((N / 2 : ℕ) : ℤ) := by
  obtain ⟨k, rfl⟩ := hN; have hhalf : (k + k) / 2 = k := by omega
  ext η; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc,
    centeredFreqRep_apply, hhalf]
  constructor
  · rintro ⟨r, rfl⟩; omega
  · intro ⟨hlo, hhi⟩; have hn : 0 ≤ η + (k : ℤ) := by omega
    refine ⟨⟨(η + k).toNat, by omega⟩, ?_⟩; rw [Fin.val_mk, Int.toNat_of_nonneg hn]; omega

/-- The `(N + 1) × (N + 1)` unitary DFT eigenvector matrix `V`. -/
noncomputable def dftUnitaryMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun k r ↦ dftModeVec N (centeredFreqRep N r) k
theorem dftUnitaryMatrix_def (N : ℕ) :
    dftUnitaryMatrix N = Matrix.of fun k r ↦ dftModeVec N (centeredFreqRep N r) k := rfl
@[simp, grind =] theorem dftUnitaryMatrix_apply (N : ℕ) (k r : Fin (N + 1)) :
    dftUnitaryMatrix N k r = dftModeVec N (centeredFreqRep N r) k := rfl
theorem orthonormal_dftModeVec (N : ℕ) :
    Orthonormal ℂ (fun r : Fin (N + 1) ↦ WithLp.toLp 2 (dftModeVec N (centeredFreqRep N r))) := by
  rw [orthonormal_iff_ite]; intro r₁ r₂
  simp only [inner_dftModeVec, (centeredFreqRep_zmod_injective N).eq_iff]
theorem dftUnitaryMatrix_conjTranspose_mul_self (N : ℕ) :
    (dftUnitaryMatrix N)ᴴ * dftUnitaryMatrix N = 1 := by
  ext r₁ r₂; rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner := inner_dftModeVec N (centeredFreqRep N r₁) (centeredFreqRep N r₂)
  simp only [PiLp.inner_apply, (centeredFreqRep_zmod_injective N).eq_iff] at hinner
  calc ∑ k : Fin (N + 1), (dftUnitaryMatrix N)ᴴ r₁ k * dftUnitaryMatrix N k r₂
      = ∑ k : Fin (N + 1), inner ℂ (dftModeVec N (centeredFreqRep N r₁) k)
          (dftModeVec N (centeredFreqRep N r₂) k) := Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.conjTranspose_apply, dftUnitaryMatrix_apply, dftUnitaryMatrix_apply,
          RCLike.inner_apply, mul_comm]; rfl
    _ = if r₁ = r₂ then 1 else 0 := hinner
theorem dftUnitaryMatrix_mem_unitaryGroup (N : ℕ) :
    dftUnitaryMatrix N ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact dftUnitaryMatrix_conjTranspose_mul_self N
theorem dftUnitaryMatrix_mul_conjTranspose (N : ℕ) :
    dftUnitaryMatrix N * (dftUnitaryMatrix N)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff.mp (dftUnitaryMatrix_mem_unitaryGroup N))

/-- Unitary diagonalization of `diffMatrix`:
`Vᴴ * D * V = diagonal (fun r ↦ diffMatrixEigenvalue N m w (centeredFreqRep N r))`. -/
theorem dftUnitaryMatrix_diagonalize (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) :
    (dftUnitaryMatrix N)ᴴ * (diffMatrix N m w).map Complex.ofReal * dftUnitaryMatrix N =
      Matrix.diagonal (fun r ↦ diffMatrixEigenvalue N m w (centeredFreqRep N r)) := by
  have hmul : (diffMatrix N m w).map Complex.ofReal * dftUnitaryMatrix N = dftUnitaryMatrix N *
      Matrix.diagonal (fun r ↦ diffMatrixEigenvalue N m w (centeredFreqRep N r)) := by
    ext k r; have heig := congrFun (diffMatrix_mulVec_dftModeVec N m w (centeredFreqRep N r)) k
    simp only [Matrix.mul_apply, dftUnitaryMatrix_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using heig
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, dftUnitaryMatrix_conjTranspose_mul_self,
    Matrix.one_mul]

theorem diffMatrix_mul_dftUnitaryMatrix (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) :
    (diffMatrix N m w).map Complex.ofReal * dftUnitaryMatrix N = dftUnitaryMatrix N *
      Matrix.diagonal (fun r ↦ diffMatrixEigenvalue N m w (centeredFreqRep N r)) := by
  have h := congrArg (fun M ↦ dftUnitaryMatrix N * M) (dftUnitaryMatrix_diagonalize N m w)
  simpa only [← Matrix.mul_assoc, dftUnitaryMatrix_mul_conjTranspose, Matrix.one_mul] using h

theorem diffMatrix_eq_dftUnitaryMatrix_conj (N m : ℕ) (w : Fin (2 * m + 1) → ℝ) :
    (diffMatrix N m w).map Complex.ofReal = dftUnitaryMatrix N *
      Matrix.diagonal (fun r ↦ diffMatrixEigenvalue N m w (centeredFreqRep N r)) *
      (dftUnitaryMatrix N)ᴴ := by
  have h := congrArg (fun M ↦ M * (dftUnitaryMatrix N)ᴴ) (diffMatrix_mul_dftUnitaryMatrix N m w)
  simpa only [Matrix.mul_assoc, dftUnitaryMatrix_mul_conjTranspose, Matrix.mul_one] using h

end DiffMatrixAndSpectrum

/-! ### 4. Sampled Aliased Modal Expansion and Normalization / Parity Analysis -/

section SampledModalExpansion

private def freqSplitEquiv (N : ℕ) : Fin (N + 1) × ℤ ≃ ℤ where
  toFun p := centeredFreqRep N p.1 + (N + 1 : ℤ) * p.2
  invFun η :=
    let m : ℤ := η + ((N / 2 : ℕ) : ℤ)
    let rem : ℤ := m % ((N + 1 : ℕ) : ℤ)
    let hrem0 : 0 ≤ rem := Int.emod_nonneg m (by positivity)
    let hremN : rem < ((N + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos m (by positivity)
    (⟨rem.toNat, by omega⟩, m / ((N + 1 : ℕ) : ℤ))
  left_inv p := by
    rcases p with ⟨r, ψ⟩
    have hm : centeredFreqRep N r + (N + 1 : ℤ) * ψ + ((N / 2 : ℕ) : ℤ) =
        (r.1 : ℤ) + ((N + 1 : ℕ) : ℤ) * ψ := by simp only [centeredFreqRep_apply]; push_cast; ring
    have hpos : (0 : ℤ) < ((N + 1 : ℕ) : ℤ) := by positivity
    have hr0 : (0 : ℤ) ≤ (r.1 : ℤ) := Int.natCast_nonneg _
    have hrN : (r.1 : ℤ) < ((N + 1 : ℕ) : ℤ) := Int.ofNat_lt.mpr r.isLt
    have hmod : ((r.1 : ℤ) + ((N + 1 : ℕ) : ℤ) * ψ) % ((N + 1 : ℕ) : ℤ) = (r.1 : ℤ) := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrN]
    have hdiv : ((r.1 : ℤ) + ((N + 1 : ℕ) : ℤ) * ψ) / ((N + 1 : ℕ) : ℤ) = ψ := by
      rw [Int.add_mul_ediv_left _ _ hpos.ne', Int.ediv_eq_zero_of_lt hr0 hrN, zero_add]
    simp only [hm, hmod, hdiv]; ext <;> simp
  right_inv η := by
    dsimp only; set m : ℤ := η + ((N / 2 : ℕ) : ℤ)
    have hde : m % ((N + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ) * (m / ((N + 1 : ℕ) : ℤ)) = m :=
      Int.emod_add_mul_ediv m ((N + 1 : ℕ) : ℤ)
    have hrem0 : 0 ≤ m % ((N + 1 : ℕ) : ℤ) := Int.emod_nonneg m (by positivity)
    have hN : (N + 1 : ℤ) = ((N + 1 : ℕ) : ℤ) := by omega
    simp only [centeredFreqRep_apply]; rw [Int.toNat_of_nonneg hrem0, hN]; linarith

/-- Aliased modal amplitude `β_η(t) = ∑' ψ, b_{η + (N + 1) ψ}(0) exp(...)`. -/
noncomputable def aliasedModalCoeff (P : ℝ) (N : ℕ) (c ν : ℝ)
    (b₀ : ℤ → ℂ) (η : ℤ) (t : ℝ) : ℂ :=
  ∑' ψ : ℤ, b₀ (η + (N + 1 : ℤ) * ψ) *
    Complex.exp (-Complex.I * (2 * Real.pi * ((η + (N + 1 : ℤ) * ψ : ℤ) : ℂ) / P) * c * t -
      (2 * Real.pi * ((η + (N + 1 : ℤ) * ψ : ℤ) : ℂ) / P) ^ 2 * ν * t)
theorem aliasedModalCoeff_def (P : ℝ) (N : ℕ) (c ν : ℝ) (b₀ : ℤ → ℂ) (η : ℤ) (t : ℝ) :
    aliasedModalCoeff P N c ν b₀ η t = ∑' ψ : ℤ, b₀ (η + (N + 1 : ℤ) * ψ) *
      Complex.exp (-Complex.I * (2 * Real.pi * ((η + (N + 1 : ℤ) * ψ : ℤ) : ℂ) / P) * c * t -
        (2 * Real.pi * ((η + (N + 1 : ℤ) * ψ : ℤ) : ℂ) / P) ^ 2 * ν * t) := rfl
@[simp] theorem aliasedModalCoeff_zero (P : ℝ) (N : ℕ) (c ν : ℝ) (b₀ : ℤ → ℂ) (η : ℤ) :
    aliasedModalCoeff P N c ν b₀ η 0 = ∑' ψ : ℤ, b₀ (η + (N + 1 : ℤ) * ψ) := by
  simp [aliasedModalCoeff_def]
theorem aliasedModalCoeff_add_mul (P : ℝ) (N : ℕ) (c ν : ℝ) (b₀ : ℤ → ℂ) (η φ : ℤ) (t : ℝ) :
    aliasedModalCoeff P N c ν b₀ (η + (N + 1 : ℤ) * φ) t =
      aliasedModalCoeff P N c ν b₀ η t := by
  simp only [aliasedModalCoeff_def]
  refine (Equiv.tsum_eq (Equiv.subRight φ) _).symm.trans (tsum_congr fun ψ ↦ ?_)
  have hid : η + (N + 1 : ℤ) * φ + (N + 1 : ℤ) * ((Equiv.subRight φ) ψ) =
      η + (N + 1 : ℤ) * ψ := by simp [Equiv.subRight_apply]; ring
  rw [hid]

private lemma norm_advectionDiffusion_factor_le_one (P c ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (η : ℤ) :
    ‖Complex.exp (-Complex.I * (2 * Real.pi * (η : ℂ) / P) * c * t -
        (2 * Real.pi * (η : ℂ) / P) ^ 2 * ν * t)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hreal : (2 * Real.pi * (η : ℂ) / (P : ℂ) : ℂ) =
      ((2 * Real.pi * (η : ℝ) / P : ℝ) : ℂ) := by push_cast; rfl
  have hre : (-Complex.I * (2 * Real.pi * (η : ℂ) / P) * c * t -
      (2 * Real.pi * (η : ℂ) / P) ^ 2 * ν * t).re =
      -((2 * Real.pi * (η : ℝ) / P) ^ 2 * ν * t) := by
    rw [hreal, ← Complex.ofReal_pow]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hre, Real.exp_le_one_iff]
  have hnonneg : 0 ≤ (2 * Real.pi * (η : ℝ) / P) ^ 2 * ν * t := by positivity
  linarith

theorem summable_sampledExactSolution_term (P c ν t : ℝ) (N : ℕ) {b₀ : ℤ → ℂ}
    (hb₀ : Summable b₀) (hν : 0 ≤ ν) (ht : 0 ≤ t) (k : Fin (N + 1)) :
    Summable fun η : ℤ ↦ b₀ η *
      Complex.exp (-Complex.I * (2 * Real.pi * (η : ℂ) / P) * c * t -
        (2 * Real.pi * (η : ℂ) / P) ^ 2 * ν * t) *
      Complex.exp (Complex.I * (2 * Real.pi * (η : ℂ) / P) * gridNode P N k) := by
  refine Summable.of_norm_bounded hb₀.norm fun η ↦ ?_
  have hnorm1 := norm_advectionDiffusion_factor_le_one P c ν t hν ht η
  have harg : Complex.I * (2 * Real.pi * (η : ℂ) / (P : ℂ)) * (gridNode P N k : ℂ) =
      ((2 * Real.pi * (η : ℝ) / P * gridNode P N k : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hnorm2 : ‖Complex.exp (Complex.I * (2 * Real.pi * (η : ℂ) / P) * gridNode P N k)‖ = 1 := by
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hnorm2, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) hnorm1

/-- Exact sampled aliased modal expansion on any grid size `N + 1` (even or odd `N`), including
the `√(N + 1)` eigenvector normalization factor. -/
theorem sampledExactSolution_eq_sum_dftModeVec {P : ℝ} (hP : 0 < P) (N : ℕ) (c ν t : ℝ)
    {b₀ : ℤ → ℂ} (hb₀ : Summable b₀) (hν : 0 ≤ ν) (ht : 0 ≤ t) (k : Fin (N + 1)) :
    (∑' η : ℤ, b₀ η * Complex.exp (-Complex.I * (2 * Real.pi * (η : ℂ) / P) * c * t -
        (2 * Real.pi * (η : ℂ) / P) ^ 2 * ν * t) *
        Complex.exp (Complex.I * (2 * Real.pi * (η : ℂ) / P) * gridNode P N k)) =
      ∑ r : Fin (N + 1), aliasedModalCoeff P N c ν b₀ (centeredFreqRep N r) t *
        ((Real.sqrt (N + 1 : ℝ) : ℂ) * dftModeVec N (centeredFreqRep N r) k) := by
  have hsum := summable_sampledExactSolution_term P c ν t N hb₀ hν ht k
  have hsum_prod : Summable (fun p : Fin (N + 1) × ℤ ↦ b₀ (freqSplitEquiv N p) *
      Complex.exp (-Complex.I * (2 * Real.pi * ((freqSplitEquiv N p : ℤ) : ℂ) / P) * c * t -
        (2 * Real.pi * ((freqSplitEquiv N p : ℤ) : ℂ) / P) ^ 2 * ν * t) *
      Complex.exp (Complex.I * (2 * Real.pi * ((freqSplitEquiv N p : ℤ) : ℂ) / P) *
        gridNode P N k)) := (Equiv.summable_iff (freqSplitEquiv N)).mpr hsum
  rw [← Equiv.tsum_eq (freqSplitEquiv N), Summable.tsum_prod' hsum_prod
      (fun r ↦ hsum_prod.comp_injective (fun _ _ h ↦ by simpa using h)), tsum_fintype]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsqrt_ne : (Real.sqrt (N + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < N + 1)).ne'
  have hP_ne : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hmode : ∀ ψ : ℤ, Complex.exp (Complex.I * (2 * Real.pi *
      ((centeredFreqRep N r + (N + 1 : ℤ) * ψ : ℤ) : ℂ) / P) * gridNode P N k) =
      (Real.sqrt (N + 1 : ℝ) : ℂ) * dftModeVec N (centeredFreqRep N r) k := fun ψ ↦ by
    have hgrid : Complex.I * (2 * Real.pi *
        ((centeredFreqRep N r + (N + 1 : ℤ) * ψ : ℤ) : ℂ) / P) * (gridNode P N k : ℂ) =
        2 * Real.pi * Complex.I * ((centeredFreqRep N r + (N + 1 : ℤ) * ψ : ℤ) : ℂ) *
          (k.1 : ℂ) / (N + 1 : ℂ) := by
      simp only [gridNode_def, gridSpacing_def]; push_cast; field_simp [hP_ne]
    have hdft := congrFun (dftModeVec_add_mul N (centeredFreqRep N r) ψ) k
    conv_lhs at hdft => rw [dftModeVec_apply]
    rw [hgrid]
    calc Complex.exp (2 * Real.pi * Complex.I *
          ((centeredFreqRep N r + (N + 1 : ℤ) * ψ : ℤ) : ℂ) * (k.1 : ℂ) / (N + 1 : ℂ))
        = (Real.sqrt (N + 1 : ℝ) : ℂ) * ((1 / (Real.sqrt (N + 1 : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((centeredFreqRep N r + (N + 1 : ℤ) * ψ : ℤ) : ℂ) * (k.1 : ℂ) /
              (N + 1 : ℂ))) := by rw [← mul_assoc, mul_one_div_cancel hsqrt_ne, one_mul]
      _ = (Real.sqrt (N + 1 : ℝ) : ℂ) * dftModeVec N (centeredFreqRep N r) k := by rw [hdft]
  have hfreq : ∀ ψ : ℤ, freqSplitEquiv N (r, ψ) = centeredFreqRep N r + (N + 1 : ℤ) * ψ :=
    fun _ ↦ rfl
  simp_rw [hfreq, hmode, tsum_mul_right, aliasedModalCoeff_def]

theorem sampledExactSolution_eq_sum_dftModeVec_zero {P : ℝ} (hP : 0 < P) (N : ℕ)
    {b₀ : ℤ → ℂ} (hb₀ : Summable b₀) (k : Fin (N + 1)) :
    (∑' η : ℤ,
        b₀ η * Complex.exp (Complex.I * (2 * Real.pi * (η : ℂ) / P) * gridNode P N k)) =
      ∑ r : Fin (N + 1), (∑' ψ : ℤ, b₀ (centeredFreqRep N r + (N + 1 : ℤ) * ψ)) *
        ((Real.sqrt (N + 1 : ℝ) : ℂ) * dftModeVec N (centeredFreqRep N r) k) := by
  simpa using sampledExactSolution_eq_sum_dftModeVec hP N 0 0 0 hb₀ le_rfl le_rfl k

/-- Symmetric interval form of the sampled aliased modal expansion when `N` is even. -/
theorem sampledExactSolution_eq_sum_Icc_of_even {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : Even N)
    (c ν t : ℝ) {b₀ : ℤ → ℂ} (hb₀ : Summable b₀) (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (k : Fin (N + 1)) :
    (∑' η : ℤ, b₀ η * Complex.exp (-Complex.I * (2 * Real.pi * (η : ℂ) / P) * c * t -
        (2 * Real.pi * (η : ℂ) / P) ^ 2 * ν * t) *
        Complex.exp (Complex.I * (2 * Real.pi * (η : ℂ) / P) * gridNode P N k)) =
      ∑ η ∈ Finset.Icc (-((N / 2 : ℕ) : ℤ)) ((N / 2 : ℕ) : ℤ),
        aliasedModalCoeff P N c ν b₀ η t * ((Real.sqrt (N + 1 : ℝ) : ℂ) * dftModeVec N η k) := by
  rw [sampledExactSolution_eq_sum_dftModeVec hP N c ν t hb₀ hν ht k,
    ← centeredFreqRep_even_image hN,
    Finset.sum_image (fun r₁ _ r₂ _ h ↦ (strictMono_centeredFreqRep N).injective h)]

/-- Counterexample witness for the omitted `√(N + 1)` scaling factor at `N = 2`. -/
theorem sampledInitial_missing_sqrt_witness (P c ν : ℝ) :
    let b₀ : ℤ → ℂ := Pi.single 0 1
    let u0_exact : Fin 3 → ℂ := fun k ↦
      ∑' η : ℤ, b₀ η * Complex.exp (Complex.I * (2 * Real.pi * (η : ℂ) / P) * gridNode P 2 k)
    let u0_unscaled : Fin 3 → ℂ := fun k ↦
      ∑ η ∈ Finset.Icc (-1 : ℤ) 1, aliasedModalCoeff P 2 c ν b₀ η 0 * dftModeVec 2 η k
    u0_exact 0 = 1 ∧ u0_unscaled 0 = 1 / (Real.sqrt 3 : ℂ) ∧ u0_unscaled 0 ≠ u0_exact 0 := by
  intro b₀ u0_exact u0_unscaled
  have hexact : u0_exact 0 = 1 := by
    dsimp [u0_exact]; rw [tsum_eq_single 0]; · simp [b₀]
    · intro η hη; simp [b₀, Pi.single_eq_of_ne hη]
  have hal0 : aliasedModalCoeff P 2 c ν b₀ 0 0 = 1 := by
    rw [aliasedModalCoeff_zero, tsum_eq_single 0]; · simp [b₀]
    · intro ψ hψ; exact Pi.single_eq_of_ne (by omega) _
  have hal_neg : aliasedModalCoeff P 2 c ν b₀ (-1) 0 = 0 := by
    rw [aliasedModalCoeff_zero, tsum_eq_single 0]
    · exact Pi.single_eq_of_ne (by omega) _
    · intro ψ _; exact Pi.single_eq_of_ne (by omega) _
  have hal_pos : aliasedModalCoeff P 2 c ν b₀ 1 0 = 0 := by
    rw [aliasedModalCoeff_zero, tsum_eq_single 0]
    · exact Pi.single_eq_of_ne (by omega) _
    · intro ψ _; exact Pi.single_eq_of_ne (by omega) _
  have hunscaled : u0_unscaled 0 = 1 / (Real.sqrt 3 : ℂ) := by
    have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    dsimp [u0_unscaled]; rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hal_neg, hal0, hal_pos]; simp; norm_num
  have hne : (1 / (Real.sqrt 3 : ℂ)) ≠ 1 := by
    intro heq
    have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have hreal : Real.sqrt 3 = 1 := by exact_mod_cast ((div_eq_one_iff_eq hsqrt_ne).mp heq).symm
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hreal; rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨hexact, hunscaled, by rw [hexact, hunscaled]; exact hne⟩

/-- Counterexample witness for odd `N = 1`: symmetric bounds `Icc (-⌊1/2⌋) ⌊1/2⌋ = {0}` miss the
alternating mode `η = 1`. -/
theorem sampledInitial_odd_N_omission_witness {P : ℝ} (hP : 0 < P) (c ν : ℝ) :
    let b₀ : ℤ → ℂ := Pi.single 1 1
    let u0_exact : Fin 2 → ℂ := fun k ↦
      ∑' η : ℤ, b₀ η * Complex.exp (Complex.I * (2 * Real.pi * (η : ℂ) / P) * gridNode P 1 k)
    let u0_symm : Fin 2 → ℂ := fun k ↦
      ∑ η ∈ Finset.Icc (-((1 / 2 : ℕ) : ℤ)) ((1 / 2 : ℕ) : ℤ),
        aliasedModalCoeff P 1 c ν b₀ η 0 * ((Real.sqrt 2 : ℂ) * dftModeVec 1 η k)
    u0_exact 0 = 1 ∧ u0_exact 1 = -1 ∧ u0_symm 0 = 0 ∧ u0_symm 1 = 0 ∧ u0_symm ≠ u0_exact := by
  intro b₀ u0_exact u0_symm
  have hP_ne : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hex0 : u0_exact 0 = 1 := by
    dsimp [u0_exact]; rw [tsum_eq_single 1]; · simp [b₀]
    · intro η hη; simp [b₀, Pi.single_eq_of_ne hη]
  have hex1 : u0_exact 1 = -1 := by
    dsimp [u0_exact]; rw [tsum_eq_single 1]
    · have harg : Complex.I * (2 * Real.pi * ((1 : ℤ) : ℂ) / P) *
          ((((1 : ℕ) : ℝ) * gridSpacing P 1 : ℝ) : ℂ) = Real.pi * Complex.I := by
        simp only [gridSpacing_def]; push_cast; field_simp [hP_ne]
      simp only [b₀, Pi.single_eq_same, one_mul, gridNode_apply, Fin.val_one]
      rw [harg, Complex.exp_pi_mul_I]
    · intro η hη; simp [b₀, Pi.single_eq_of_ne hη]
  have hal0 : aliasedModalCoeff P 1 c ν b₀ 0 0 = 0 := by
    rw [aliasedModalCoeff_zero, tsum_eq_single 0]
    · exact Pi.single_eq_of_ne (by omega) _
    · intro ψ _; exact Pi.single_eq_of_ne (by omega) _
  have hIcc : Finset.Icc (-((1 / 2 : ℕ) : ℤ)) ((1 / 2 : ℕ) : ℤ) = {0} := by decide
  have hsym0 : u0_symm 0 = 0 := by
    dsimp only [u0_symm]; rw [hIcc, Finset.sum_singleton, hal0, zero_mul]
  have hsym1 : u0_symm 1 = 0 := by
    dsimp only [u0_symm]; rw [hIcc, Finset.sum_singleton, hal0, zero_mul]
  exact ⟨hex0, hex1, hsym0, hsym1,
    fun h ↦ (zero_ne_one (α := ℂ)) (by simpa [hsym0, hex0] using congrFun h (0 : Fin 2))⟩

end SampledModalExpansion

end Papers.arxiv_2503_19036
