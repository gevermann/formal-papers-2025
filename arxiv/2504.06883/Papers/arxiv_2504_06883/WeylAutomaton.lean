module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Thomas Elze, "The Dirac Equation, Mass
   and Arithmetic by Permutations of Automaton States", arXiv:2504.06883 (v1),
   https://arxiv.org/abs/2504.06883v1, DOI: https://doi.org/10.3390/e27040395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06883.SpinChain
public import Papers.arxiv_2504_06883.DiscreteDirac
public import PaperLib.Analysis.Fourier.BandLimited

import PaperLib.Analysis.WaveletMRA.ShannonSampling
import PaperLib.Analysis.WaveletMRA.ShiftOrthogonality
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Massless Chiral Weyl Automaton and Shannon Sampling Continuum Bridge

Formalizes Section 2.1 (lines 265--327) of Hans-Thomas Elze, *The Dirac Equation, Mass and
Arithmetic by Permutations of Automaton States* (`arXiv:2504.06883v1`). All results are proved
unconditionally from the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Chiral spin and sublattice grouping**: `chiralConfigEquiv` splitting `Fin (2 * S) → Bool`
   into odd and even sublattices, `leftMoverSpin`, `rightMoverSpin`, `ket_eq_iff_chiralSpin`, and
   `leftMoverSpinOrbit`, `rightMoverSpinOrbit`.
2. **Exact $l$-step discrete Weyl and block-number equations**: `leftMoverSpinOrbit_add_sub`,
   `rightMoverSpinOrbit_add_sub`, massless step `chiralSpinOrbit_succ_eq_discreteDiracStep_zero`,
   and $r$-fold block equations `leftBlockOrbit_add_sub`, `rightBlockOrbit_add_sub`.
3. **Continuum left/right Weyl equations and symmetries**: `pauliXMat_map_ofReal_eq_pauli`,
   `weylSpinor`, `weylSpinorLinearEquiv`, `IsLeftWeylSolution`, `IsRightWeylSolution`, massless
   Dirac bridge `isLeftWeylSolution_weylSpinor_iff_continuumDirac_zero`, and all three chiral
   equivalences (`spatialReflect`, mover swap, and `reverseChainPerm` / `periodicReflectPerm`).
4. **Whittaker--Shannon--Kotelnikov continuum bridge and $T \to 0$ limit**: `ultravioletCutoff`,
   `hasSum_shannon_real_scale`, `eq_tsum_shannon_real_scale`, 1D/2D band-limited uniqueness
   `spacetime_eq_iff_lattice_samples_eq`, discrete-to-continuum shift equivalence, $C^2$ Taylor
   expansion with $O(T)$ second-derivative correction, $T \to 0$ limit `tendsto_leftWeylStencil`,
   and smooth non-zero band-limited witness `sincLeftWeylWitness`.

## Main declarations

- `Papers.arxiv_2504_06883.chiralConfigEquiv`, `Papers.arxiv_2504_06883.leftMoverSpin`,
  `Papers.arxiv_2504_06883.rightMoverSpin`, `Papers.arxiv_2504_06883.leftMoverSpinOrbit`,
  `Papers.arxiv_2504_06883.rightMoverSpinOrbit`
- `Papers.arxiv_2504_06883.leftMoverSpinOrbit_add_sub`,
  `Papers.arxiv_2504_06883.rightMoverSpinOrbit_add_sub`,
  `Papers.arxiv_2504_06883.chiralSpinOrbit_succ_eq_discreteDiracStep_zero`,
  `Papers.arxiv_2504_06883.leftBlockOrbit`, `Papers.arxiv_2504_06883.rightBlockOrbit`
- `Papers.arxiv_2504_06883.weylSpinor`, `Papers.arxiv_2504_06883.weylSpinorLinearEquiv`,
  `Papers.arxiv_2504_06883.IsLeftWeylSolution`, `Papers.arxiv_2504_06883.IsRightWeylSolution`,
  `Papers.arxiv_2504_06883.reverseChainPerm`, `Papers.arxiv_2504_06883.periodicReflectPerm`
- `Papers.arxiv_2504_06883.ultravioletCutoff`,
  `Papers.arxiv_2504_06883.IsSpacetimeBandLimited`,
  `Papers.arxiv_2504_06883.eq_tsum_shannon_real_scale`,
  `Papers.arxiv_2504_06883.spacetime_eq_iff_lattice_samples_eq`,
  `Papers.arxiv_2504_06883.sincLeftWeylWitness`

## Source correspondence

- `entropy-3548001.tex` (`arXiv:2504.06883v1`):
  - `\label{psinew}`, `\label{psinew1}` (Eqs. (1)--(2), lines 269--278): `chiralConfigEquiv`,
    `leftMoverSpin`, `rightMoverSpin`, `leftMoverSpin_eq_one_or_neg_one`,
    `rightMoverSpin_eq_one_or_neg_one`, `chiralSpinPair_injective`, `ket_eq_iff_chiralSpin`,
    `leftMoverSpinOrbit`, `rightMoverSpinOrbit`.
  - `\label{Lmover}`, `\label{Rmover}` (Eqs. (3)--(4), lines 279--296): `leftMoverSpinOrbit_add`,
    `rightMoverSpinOrbit_add`, `leftMoverSpinOrbit_add_sub`, `rightMoverSpinOrbit_add_sub`,
    `chiralSpinOrbit_succ_eq_discreteDiracStep_zero`,
    `chiralSpinOrbit_eq_discreteDiracOrbit_zero`, `leftBlockOrbit`, `rightBlockOrbit`,
    `leftBlockOrbit_add_sub`, `rightBlockOrbit_add_sub`.
  - `\label{LWeyl}`, `\label{RWeyl}` (Eqs. (5)--(6), lines 297--313):
    `pauliXMat_map_ofReal_eq_pauli`, `weylSpinor`, `weylSpinorLinearEquiv`, `sigmaBarZero`,
    `sigmaBarOne`, `sigmaZero`, `sigmaOne`, `IsLeftWeylSolution`, `IsRightWeylSolution`,
    `isLeftWeylSolution_weylSpinor_iff`, `isRightWeylSolution_weylSpinor_iff`,
    `isLeftWeylSolution_weylSpinor_iff_continuumDirac_zero`,
    `isRightWeylSolution_spatialReflect_iff`, `isRightWeylSolution_weylSpinor_swap_iff`,
    `reverseChainPerm`, `chainUpdateConfig_comp_reverseChainPerm`, `periodicReflectPerm`,
    `reversedChainUpdateConfig`.
  - Sampling-theory continuum bridge and $T \to 0$ expansion (lines 314--321):
    `ultravioletCutoff`, `hasSum_shannon_real_scale`, `eq_tsum_shannon_real_scale`,
    `eq_of_samples_eq_real_scale`, `IsSpacetimeBandLimited`,
    `spacetime_eq_iff_lattice_samples_eq`, `leftMover_lattice_diff_iff_continuum`,
    `rightMover_lattice_diff_iff_continuum`, `forwardDiffT_taylor_isLittleO`,
    `forwardDiffX_taylor_isLittleO`, `tendsto_forwardDiffT`, `tendsto_forwardDiffX`,
    `tendsto_leftWeylStencil`, `sincLeftWeylWitness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_06883

open Matrix Complex Filter MeasureTheory
open scoped Topology ContDiff

/-! ### 1. Chiral Sublattice Grouping and Spin Variables -/

section ChiralGrouping

/-- Decomposition of a $2S$-site Boolean spin configuration into odd (left-moving) and even
(right-moving) sublattices on $\mathrm{ZMod}\,S$. -/
def chiralConfigEquiv (S : ℕ) [NeZero S] :
    (Fin (2 * S) → Bool) ≃ (ZMod S → Bool) × (ZMod S → Bool) where
  toFun x := (fun k ↦ x (oddChainSite S k), fun k ↦ x (evenChainSite S k))
  invFun p i := if i.val % 2 = 0 then p.1 ((i.val / 2 : ℕ) : ZMod S)
    else p.2 ((i.val / 2 : ℕ) : ZMod S)
  left_inv x := by
    ext i; rcases eq_oddChainSite_or_evenChainSite S i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      simp [Nat.mul_add_div]
  right_inv p := by rcases p with ⟨xL, xR⟩; ext k <;> simp [Nat.mul_add_div]

lemma chiralConfigEquiv_def (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) :
    chiralConfigEquiv S x =
      (fun k ↦ x (oddChainSite S k), fun k ↦ x (evenChainSite S k)) := by rfl
@[simp, grind =] lemma chiralConfigEquiv_apply (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) :
    chiralConfigEquiv S x =
      (fun k ↦ x (oddChainSite S k), fun k ↦ x (evenChainSite S k)) := by rfl
@[simp, grind =] lemma chiralConfigEquiv_symm_oddChainSite (S : ℕ) [NeZero S]
    (p : (ZMod S → Bool) × (ZMod S → Bool)) (k : ZMod S) :
    (chiralConfigEquiv S).symm p (oddChainSite S k) = p.1 k :=
  congr_fun (congr_arg Prod.fst ((chiralConfigEquiv S).apply_symm_apply p)) k
@[simp, grind =] lemma chiralConfigEquiv_symm_evenChainSite (S : ℕ) [NeZero S]
    (p : (ZMod S → Bool) × (ZMod S → Bool)) (k : ZMod S) :
    (chiralConfigEquiv S).symm p (evenChainSite S k) = p.2 k :=
  congr_fun (congr_arg Prod.snd ((chiralConfigEquiv S).apply_symm_apply p)) k

/-- Left-moving Ising spin variable $s^L(k) := s(2k - 1) \in \{-1, +1\}$ at odd site $k$. -/
def leftMoverSpin (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) (k : ZMod S) : ℝ :=
  QuantumInformation.bitSpin (x (oddChainSite S k))
lemma leftMoverSpin_def (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) (k : ZMod S) :
    leftMoverSpin S x k = QuantumInformation.bitSpin (x (oddChainSite S k)) := by rfl
@[simp, grind =] lemma leftMoverSpin_apply (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool)
    (k : ZMod S) : leftMoverSpin S x k = QuantumInformation.bitSpin (x (oddChainSite S k)) := by
  rfl

/-- Right-moving Ising spin variable $s^R(k) := s(2k) \in \{-1, +1\}$ at even site $k$. -/
def rightMoverSpin (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) (k : ZMod S) : ℝ :=
  QuantumInformation.bitSpin (x (evenChainSite S k))
lemma rightMoverSpin_def (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) (k : ZMod S) :
    rightMoverSpin S x k = QuantumInformation.bitSpin (x (evenChainSite S k)) := by rfl
@[simp, grind =] lemma rightMoverSpin_apply (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool)
    (k : ZMod S) : rightMoverSpin S x k = QuantumInformation.bitSpin (x (evenChainSite S k)) := by
  rfl

/-- Every left-mover spin variable takes values in $\{+1, -1\}$. -/
theorem leftMoverSpin_eq_one_or_neg_one (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) (k : ZMod S) :
    leftMoverSpin S x k = 1 ∨ leftMoverSpin S x k = -1 := by
  rw [leftMoverSpin_apply]; cases x (oddChainSite S k) <;> simp
/-- Every right-mover spin variable takes values in $\{+1, -1\}$. -/
theorem rightMoverSpin_eq_one_or_neg_one (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool)
    (k : ZMod S) : rightMoverSpin S x k = 1 ∨ rightMoverSpin S x k = -1 := by
  rw [rightMoverSpin_apply]; cases x (evenChainSite S k) <;> simp

private lemma bitSpin_injective : Function.Injective QuantumInformation.bitSpin := by
  intro a b h; cases a <;> cases b <;> first | rfl | norm_num at h
/-- A spin-chain configuration is uniquely determined by its chiral spin pair $(s^L, s^R)$. -/
theorem chiralSpinPair_injective (S : ℕ) [NeZero S] :
    Function.Injective
      (fun x : Fin (2 * S) → Bool ↦ (leftMoverSpin S x, rightMoverSpin S x)) := by
  intro x y hxy; apply (chiralConfigEquiv S).injective; ext k
  · exact bitSpin_injective (congr_fun (congr_arg Prod.fst hxy) k)
  · exact bitSpin_injective (congr_fun (congr_arg Prod.snd hxy) k)
/-- Ontological basis states $|x\rangle$ and $|y\rangle$ coincide iff their chiral spins agree. -/
theorem ket_eq_iff_chiralSpin (S : ℕ) [NeZero S] (x y : Fin (2 * S) → Bool) :
    QuantumInformation.ket x = QuantumInformation.ket y ↔
      leftMoverSpin S x = leftMoverSpin S y ∧ rightMoverSpin S x = rightMoverSpin S y := by
  rw [QuantumInformation.ket_inj, ← (chiralSpinPair_injective S).eq_iff, Prod.mk.injEq]

/-- Time-stepped left-mover spin trajectory $s^L_n(k)$ under `chainUpdateConfig S`. -/
def leftMoverSpinOrbit (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool) (n : ℕ) (k : ZMod S) : ℝ :=
  leftMoverSpin S ((chainUpdateConfig S)^[n] x₀) k
lemma leftMoverSpinOrbit_def (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool) (n : ℕ) (k : ZMod S) :
    leftMoverSpinOrbit S x₀ n k = leftMoverSpin S ((chainUpdateConfig S)^[n] x₀) k := by rfl
@[simp, grind =] lemma leftMoverSpinOrbit_zero (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool)
    (k : ZMod S) : leftMoverSpinOrbit S x₀ 0 k = leftMoverSpin S x₀ k := by rfl
/-- Time-stepped right-mover spin trajectory $s^R_n(k)$ under `chainUpdateConfig S`. -/
def rightMoverSpinOrbit (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool) (n : ℕ) (k : ZMod S) : ℝ :=
  rightMoverSpin S ((chainUpdateConfig S)^[n] x₀) k
lemma rightMoverSpinOrbit_def (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool) (n : ℕ) (k : ZMod S) :
    rightMoverSpinOrbit S x₀ n k = rightMoverSpin S ((chainUpdateConfig S)^[n] x₀) k := by rfl
@[simp, grind =] lemma rightMoverSpinOrbit_zero (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool)
    (k : ZMod S) : rightMoverSpinOrbit S x₀ 0 k = rightMoverSpin S x₀ k := by rfl
/-- Along any automaton trajectory, left-mover spins remain valued in $\{+1, -1\}$. -/
theorem leftMoverSpinOrbit_eq_one_or_neg_one (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool)
    (n : ℕ) (k : ZMod S) : leftMoverSpinOrbit S x₀ n k = 1 ∨ leftMoverSpinOrbit S x₀ n k = -1 :=
  leftMoverSpin_eq_one_or_neg_one S _ k
/-- Along any automaton trajectory, right-mover spins remain valued in $\{+1, -1\}$. -/
theorem rightMoverSpinOrbit_eq_one_or_neg_one (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool)
    (n : ℕ) (k : ZMod S) : rightMoverSpinOrbit S x₀ n k = 1 ∨ rightMoverSpinOrbit S x₀ n k = -1 :=
  rightMoverSpin_eq_one_or_neg_one S _ k

end ChiralGrouping

/-! ### 2. Exact $l$-Step Discrete Weyl Finite-Difference Equations and Block Orbits -/

section DiscreteWeylEquations

/-- Exact $l$-step decoupled left-mover transport $s^L_{n+l}(k) = s^L_n(k + l)$. -/
theorem leftMoverSpinOrbit_add (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool) (n l : ℕ)
    (k : ZMod S) : leftMoverSpinOrbit S x₀ (n + l) k = leftMoverSpinOrbit S x₀ n (k + l) := by
  rw [leftMoverSpinOrbit_def, leftMoverSpinOrbit_def, Nat.add_comm, Function.iterate_add_apply,
    leftMoverSpin_apply, iterate_chainUpdateConfig_oddChainSite, leftMoverSpin_apply]
/-- Exact $l$-step decoupled right-mover transport $s^R_{n+l}(k) = s^R_n(k - l)$. -/
theorem rightMoverSpinOrbit_add (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool) (n l : ℕ)
    (k : ZMod S) : rightMoverSpinOrbit S x₀ (n + l) k = rightMoverSpinOrbit S x₀ n (k - l) := by
  rw [rightMoverSpinOrbit_def, rightMoverSpinOrbit_def, Nat.add_comm, Function.iterate_add_apply,
    rightMoverSpin_apply, iterate_chainUpdateConfig_evenChainSite, rightMoverSpin_apply]
/-- Exact $l$-step discrete finite-difference equation for left-movers. -/
theorem leftMoverSpinOrbit_add_sub (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool) (n l : ℕ)
    (k : ZMod S) : leftMoverSpinOrbit S x₀ (n + l) k - leftMoverSpinOrbit S x₀ n k =
      leftMoverSpinOrbit S x₀ n (k + l) - leftMoverSpinOrbit S x₀ n k := by
  rw [leftMoverSpinOrbit_add]
/-- Exact $l$-step discrete finite-difference equation for right-movers. -/
theorem rightMoverSpinOrbit_add_sub (S : ℕ) [NeZero S] (x₀ : Fin (2 * S) → Bool) (n l : ℕ)
    (k : ZMod S) : rightMoverSpinOrbit S x₀ (n + l) k - rightMoverSpinOrbit S x₀ n k =
      rightMoverSpinOrbit S x₀ n (k - l) - rightMoverSpinOrbit S x₀ n k := by
  rw [rightMoverSpinOrbit_add]

/-- At $l = 1$, chiral spin evolution coincides with `discreteDiracStep S (0 : ℝ)`. -/
theorem chiralSpinOrbit_succ_eq_discreteDiracStep_zero (S : ℕ) [NeZero S]
    (x₀ : Fin (2 * S) → Bool) (n : ℕ) :
    (leftMoverSpinOrbit S x₀ (n + 1), rightMoverSpinOrbit S x₀ (n + 1)) =
      discreteDiracStep S (0 : ℝ) (leftMoverSpinOrbit S x₀ n, rightMoverSpinOrbit S x₀ n) := by
  ext k
  · simpa using leftMoverSpinOrbit_add S x₀ n 1 k
  · simpa using rightMoverSpinOrbit_add S x₀ n 1 k
/-- The chiral spin trajectory equals `discreteDiracOrbit S (0 : ℝ)` for every $n \in \mathbb{N}$.
-/
theorem chiralSpinOrbit_eq_discreteDiracOrbit_zero (S : ℕ) [NeZero S]
    (x₀ : Fin (2 * S) → Bool) (n : ℕ) :
    (leftMoverSpinOrbit S x₀ n, rightMoverSpinOrbit S x₀ n) =
      discreteDiracOrbit S (0 : ℝ) (leftMoverSpin S x₀, rightMoverSpin S x₀) n := by
  induction n with
  | zero => rw [discreteDiracOrbit_zero]; rfl
  | succ n ih => rw [chiralSpinOrbit_succ_eq_discreteDiracStep_zero, ih, discreteDiracOrbit_succ]

/-- Odd-sublattice $r$-fold block-number trajectory $\tilde n^{(r), L}_n(k)$. -/
noncomputable def leftBlockOrbit (S : ℕ) [NeZero S] (r : ℕ) (x₀ : Fin (2 * S) → Bool)
    (n : ℕ) (k : ZMod S) : ℝ :=
  iteratedBlock S r (chainOccupation S ((chainUpdateConfig S)^[n] x₀)) (oddChainSite S k)
lemma leftBlockOrbit_def (S : ℕ) [NeZero S] (r : ℕ) (x₀ : Fin (2 * S) → Bool) (n : ℕ)
    (k : ZMod S) : leftBlockOrbit S r x₀ n k =
      iteratedBlock S r (chainOccupation S ((chainUpdateConfig S)^[n] x₀)) (oddChainSite S k) :=
  by rfl
@[simp, grind =] lemma leftBlockOrbit_apply (S : ℕ) [NeZero S] (r : ℕ) (x₀ : Fin (2 * S) → Bool)
    (n : ℕ) (k : ZMod S) : leftBlockOrbit S r x₀ n k =
      iteratedBlock S r (chainOccupation S ((chainUpdateConfig S)^[n] x₀)) (oddChainSite S k) :=
  by rfl
/-- Even-sublattice $r$-fold block-number trajectory $\tilde n^{(r), R}_n(k)$. -/
noncomputable def rightBlockOrbit (S : ℕ) [NeZero S] (r : ℕ) (x₀ : Fin (2 * S) → Bool)
    (n : ℕ) (k : ZMod S) : ℝ :=
  iteratedBlock S r (chainOccupation S ((chainUpdateConfig S)^[n] x₀)) (evenChainSite S k)
lemma rightBlockOrbit_def (S : ℕ) [NeZero S] (r : ℕ) (x₀ : Fin (2 * S) → Bool) (n : ℕ)
    (k : ZMod S) : rightBlockOrbit S r x₀ n k =
      iteratedBlock S r (chainOccupation S ((chainUpdateConfig S)^[n] x₀)) (evenChainSite S k) :=
  by rfl
@[simp, grind =] lemma rightBlockOrbit_apply (S : ℕ) [NeZero S] (r : ℕ) (x₀ : Fin (2 * S) → Bool)
    (n : ℕ) (k : ZMod S) : rightBlockOrbit S r x₀ n k =
      iteratedBlock S r (chainOccupation S ((chainUpdateConfig S)^[n] x₀)) (evenChainSite S k) :=
  by rfl

/-- Exact $l$-step transport of left-moving $r$-fold block numbers. -/
theorem leftBlockOrbit_add (S : ℕ) [NeZero S] (r : ℕ) (x₀ : Fin (2 * S) → Bool) (n l : ℕ)
    (k : ZMod S) : leftBlockOrbit S r x₀ (n + l) k = leftBlockOrbit S r x₀ n (k + l) := by
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, leftBlockOrbit_def, Function.iterate_succ_apply',
      iteratedBlock_chainUpdateConfig_oddChainSite, ← leftBlockOrbit_def, ih (k + 1),
      Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1 (l : ZMod S)]
/-- Exact $l$-step transport of right-moving $r$-fold block numbers. -/
theorem rightBlockOrbit_add (S : ℕ) [NeZero S] (r : ℕ) (x₀ : Fin (2 * S) → Bool) (n l : ℕ)
    (k : ZMod S) : rightBlockOrbit S r x₀ (n + l) k = rightBlockOrbit S r x₀ n (k - l) := by
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, rightBlockOrbit_def, Function.iterate_succ_apply',
      iteratedBlock_chainUpdateConfig_evenChainSite, ← rightBlockOrbit_def, ih (k - 1),
      Nat.cast_add, Nat.cast_one, sub_sub, add_comm 1 (l : ZMod S)]
/-- Exact $l$-step discrete Weyl finite-difference equation for left-moving block numbers. -/
theorem leftBlockOrbit_add_sub (S : ℕ) [NeZero S] (r : ℕ) (x₀ : Fin (2 * S) → Bool) (n l : ℕ)
    (k : ZMod S) : leftBlockOrbit S r x₀ (n + l) k - leftBlockOrbit S r x₀ n k =
      leftBlockOrbit S r x₀ n (k + l) - leftBlockOrbit S r x₀ n k := by rw [leftBlockOrbit_add]
/-- Exact $l$-step discrete Weyl finite-difference equation for right-moving block numbers. -/
theorem rightBlockOrbit_add_sub (S : ℕ) [NeZero S] (r : ℕ) (x₀ : Fin (2 * S) → Bool) (n l : ℕ)
    (k : ZMod S) : rightBlockOrbit S r x₀ (n + l) k - rightBlockOrbit S r x₀ n k =
      rightBlockOrbit S r x₀ n (k - l) - rightBlockOrbit S r x₀ n k := by rw [rightBlockOrbit_add]
/-- Every $r$-fold block variable along `leftBlockOrbit` and `rightBlockOrbit` lies in
$\{0, \dots, 2^r\}$. -/
theorem exists_nat_le_two_pow_blockOrbit (S : ℕ) [NeZero S] (r : ℕ) (x₀ : Fin (2 * S) → Bool)
    (n : ℕ) (k : ZMod S) :
    (∃ mL : ℕ, mL ≤ 2 ^ r ∧ leftBlockOrbit S r x₀ n k = (mL : ℝ)) ∧
      (∃ mR : ℕ, mR ≤ 2 ^ r ∧ rightBlockOrbit S r x₀ n k = (mR : ℝ)) :=
  ⟨exists_nat_le_two_pow_iteratedBlock S r _ (oddChainSite S k),
    exists_nat_le_two_pow_iteratedBlock S r _ (evenChainSite S k)⟩

end DiscreteWeylEquations

/-! ### 3. Continuum Left-Handed and Right-Handed Weyl Equations and Symmetries -/

section ContinuumWeyl

/-- Consistency between `QuantumInformation.pauliXMat` and `TauCeti.pauli ![1, 0, 0]`. -/
theorem pauliXMat_map_ofReal_eq_pauli :
    QuantumInformation.pauliXMat.map Complex.ofReal = TauCeti.pauli ![1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Two-component real Weyl spinor $\Psi(p) = (s^L(p) + s^R(p),\, s^L(p) - s^R(p))^T$. -/
def weylSpinor (sL sR : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 2 → ℝ := ![sL p + sR p, sL p - sR p]
lemma weylSpinor_def (sL sR : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    weylSpinor sL sR p = ![sL p + sR p, sL p - sR p] := by rfl
@[simp, grind =] lemma weylSpinor_apply_zero (sL sR : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    weylSpinor sL sR p 0 = sL p + sR p := by rfl
@[simp, grind =] lemma weylSpinor_apply_one (sL sR : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    weylSpinor sL sR p 1 = sL p - sR p := by rfl

/-- Linear equivalence $(s^L, s^R) \mapsto (s^L + s^R, s^L - s^R)$ onto two-component spinors. -/
noncomputable def weylSpinorLinearEquiv :
    ((ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) ≃ₗ[ℝ] (ℝ × ℝ → (Fin 2 → ℝ)) where
  toFun pq := weylSpinor pq.1 pq.2
  map_add' p q := by ext x i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext x i; fin_cases i <;> simp <;> ring
  invFun Ψ := (fun p ↦ (Ψ p 0 + Ψ p 1) / 2, fun p ↦ (Ψ p 0 - Ψ p 1) / 2)
  left_inv pq := by rcases pq with ⟨sL, sR⟩; ext p <;> simp
  right_inv Ψ := by ext p i; fin_cases i <;> simp <;> ring
@[simp, grind =] lemma weylSpinorLinearEquiv_apply (pq : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :
    weylSpinorLinearEquiv pq = weylSpinor pq.1 pq.2 := by rfl
@[simp, grind =] lemma weylSpinorLinearEquiv_symm_apply (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) :
    weylSpinorLinearEquiv.symm Ψ =
      (fun p ↦ (Ψ p 0 + Ψ p 1) / 2, fun p ↦ (Ψ p 0 - Ψ p 1) / 2) := by rfl

/-- Temporal matrix $\bar\sigma^0 := \mathbf{1}_2$ for the left-handed Weyl equation. -/
def sigmaBarZero : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Spatial matrix $\bar\sigma^1 := -\sigma_x$ for the left-handed Weyl equation. -/
def sigmaBarOne : Matrix (Fin 2) (Fin 2) ℝ := -QuantumInformation.pauliXMat
/-- Temporal matrix $\sigma^0 := \mathbf{1}_2$ for the right-handed Weyl equation. -/
def sigmaZero : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Spatial matrix $\sigma^1 := +\sigma_x$ for the right-handed Weyl equation. -/
def sigmaOne : Matrix (Fin 2) (Fin 2) ℝ := QuantumInformation.pauliXMat
lemma sigmaBarZero_def : sigmaBarZero = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
lemma sigmaBarOne_def : sigmaBarOne = -QuantumInformation.pauliXMat := by rfl
lemma sigmaZero_def : sigmaZero = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
lemma sigmaOne_def : sigmaOne = QuantumInformation.pauliXMat := by rfl

/-- Continuum left-handed Weyl equation $\bar\sigma^\mu \partial_\mu \Psi_L = 0$. -/
def IsLeftWeylSolution (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) : Prop :=
  Differentiable ℝ Ψ ∧
    ∀ x t : ℝ, sigmaBarZero *ᵥ (fun i ↦ partialT (fun p ↦ Ψ p i) x t) +
      sigmaBarOne *ᵥ (fun i ↦ partialX (fun p ↦ Ψ p i) x t) = 0
@[simp, grind =] lemma isLeftWeylSolution_iff (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) :
    IsLeftWeylSolution Ψ ↔ Differentiable ℝ Ψ ∧
      ∀ x t : ℝ, sigmaBarZero *ᵥ (fun i ↦ partialT (fun p ↦ Ψ p i) x t) +
        sigmaBarOne *ᵥ (fun i ↦ partialX (fun p ↦ Ψ p i) x t) = 0 := by rfl
/-- Explicit Pauli-matrix form $(\mathbf{1}_2 \partial_t - \sigma_x \partial_x)\Psi_L = 0$. -/
theorem isLeftWeylSolution_iff_pauliX (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) :
    IsLeftWeylSolution Ψ ↔ Differentiable ℝ Ψ ∧
      ∀ x t : ℝ, (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun i ↦ partialT (fun p ↦ Ψ p i) x t) -
        QuantumInformation.pauliXMat *ᵥ (fun i ↦ partialX (fun p ↦ Ψ p i) x t) = 0 := by
  simp [sigmaBarZero_def, sigmaBarOne_def, Matrix.neg_mulVec, sub_eq_add_neg]

/-- Continuum right-handed Weyl equation $\sigma^\mu \partial_\mu \Psi_R = 0$. -/
def IsRightWeylSolution (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) : Prop :=
  Differentiable ℝ Ψ ∧
    ∀ x t : ℝ, sigmaZero *ᵥ (fun i ↦ partialT (fun p ↦ Ψ p i) x t) +
      sigmaOne *ᵥ (fun i ↦ partialX (fun p ↦ Ψ p i) x t) = 0
@[simp, grind =] lemma isRightWeylSolution_iff (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) :
    IsRightWeylSolution Ψ ↔ Differentiable ℝ Ψ ∧
      ∀ x t : ℝ, sigmaZero *ᵥ (fun i ↦ partialT (fun p ↦ Ψ p i) x t) +
        sigmaOne *ᵥ (fun i ↦ partialX (fun p ↦ Ψ p i) x t) = 0 := by rfl
/-- Explicit Pauli-matrix form $(\mathbf{1}_2 \partial_t + \sigma_x \partial_x)\Psi_R = 0$. -/
theorem isRightWeylSolution_iff_pauliX (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) :
    IsRightWeylSolution Ψ ↔ Differentiable ℝ Ψ ∧
      ∀ x t : ℝ, (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun i ↦ partialT (fun p ↦ Ψ p i) x t) +
        QuantumInformation.pauliXMat *ᵥ (fun i ↦ partialX (fun p ↦ Ψ p i) x t) = 0 := by
  simp [sigmaZero_def, sigmaOne_def]

private lemma differentiable_weylSpinor_iff (sL sR : ℝ × ℝ → ℝ) :
    Differentiable ℝ (weylSpinor sL sR) ↔ Differentiable ℝ sL ∧ Differentiable ℝ sR := by
  rw [differentiable_pi, Fin.forall_fin_two]
  simp only [weylSpinor_apply_zero, weylSpinor_apply_one]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨hL, hR⟩ ↦ ⟨hL.add hR, hL.sub hR⟩⟩
  have hsL : sL = fun p ↦ (1 / 2 : ℝ) * ((sL p + sR p) + (sL p - sR p)) := by ext p; ring
  have hsR : sR = fun p ↦ (1 / 2 : ℝ) * ((sL p + sR p) - (sL p - sR p)) := by ext p; ring
  exact ⟨by rw [hsL]; exact (h0.add h1).const_mul _, by rw [hsR]; exact (h0.sub h1).const_mul _⟩

private lemma weylSpinor_partials {sL sR : ℝ × ℝ → ℝ} (hL : Differentiable ℝ sL)
    (hR : Differentiable ℝ sR) (x t : ℝ) :
    partialT (fun p ↦ weylSpinor sL sR p 0) x t = partialT sL x t + partialT sR x t ∧
    partialT (fun p ↦ weylSpinor sL sR p 1) x t = partialT sL x t - partialT sR x t ∧
    partialX (fun p ↦ weylSpinor sL sR p 0) x t = partialX sL x t + partialX sR x t ∧
    partialX (fun p ↦ weylSpinor sL sR p 1) x t = partialX sL x t - partialX sR x t := by
  have hLt := ((hL (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).differentiableAt.hasDerivAt
  have hRt := ((hR (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).differentiableAt.hasDerivAt
  have hLx := ((hL (x, t)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).differentiableAt.hasDerivAt
  have hRx := ((hR (x, t)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).differentiableAt.hasDerivAt
  simp only [partialT_def, partialX_def, weylSpinor_apply_zero, weylSpinor_apply_one]
  exact ⟨(hLt.add hRt).deriv, (hLt.sub hRt).deriv, (hLx.add hRx).deriv, (hLx.sub hRx).deriv⟩

/-- Chiral characterization of `IsLeftWeylSolution` ($\partial_t s^L = \partial_x s^L$,
$\partial_t s^R = -\partial_x s^R$). -/
theorem isLeftWeylSolution_weylSpinor_iff (sL sR : ℝ × ℝ → ℝ) :
    IsLeftWeylSolution (weylSpinor sL sR) ↔ Differentiable ℝ sL ∧ Differentiable ℝ sR ∧
      ∀ x t : ℝ, partialT sL x t = partialX sL x t ∧ partialT sR x t = -partialX sR x t := by
  rw [isLeftWeylSolution_iff_pauliX, differentiable_weylSpinor_iff, and_assoc]
  refine and_congr_right fun hL ↦ and_congr_right fun hR ↦ forall₂_congr fun x t ↦ ?_
  obtain ⟨ht0, ht1, hx0, hx1⟩ := weylSpinor_partials hL hR x t
  rw [Matrix.one_mulVec, funext_iff, Fin.forall_fin_two]
  simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    QuantumInformation.pauliXMat_apply_zero_zero, QuantumInformation.pauliXMat_apply_zero_one,
    QuantumInformation.pauliXMat_apply_one_zero, QuantumInformation.pauliXMat_apply_one_one,
    ht0, ht1, hx0, hx1]
  constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨by linarith, by linarith⟩

/-- Chiral characterization of `IsRightWeylSolution` ($\partial_t s^L = -\partial_x s^L$,
$\partial_t s^R = \partial_x s^R$). -/
theorem isRightWeylSolution_weylSpinor_iff (sL sR : ℝ × ℝ → ℝ) :
    IsRightWeylSolution (weylSpinor sL sR) ↔ Differentiable ℝ sL ∧ Differentiable ℝ sR ∧
      ∀ x t : ℝ, partialT sL x t = -partialX sL x t ∧ partialT sR x t = partialX sR x t := by
  rw [isRightWeylSolution_iff_pauliX, differentiable_weylSpinor_iff, and_assoc]
  refine and_congr_right fun hL ↦ and_congr_right fun hR ↦ forall₂_congr fun x t ↦ ?_
  obtain ⟨ht0, ht1, hx0, hx1⟩ := weylSpinor_partials hL hR x t
  rw [Matrix.one_mulVec, funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    QuantumInformation.pauliXMat_apply_zero_zero, QuantumInformation.pauliXMat_apply_zero_one,
    QuantumInformation.pauliXMat_apply_one_zero, QuantumInformation.pauliXMat_apply_one_one,
    ht0, ht1, hx0, hx1]
  constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨by linarith, by linarith⟩
/-- Equivalence between `IsLeftWeylSolution (weylSpinor sL sR)` and massless
`SatisfiesContinuumDirac 0`. -/
theorem isLeftWeylSolution_weylSpinor_iff_continuumDirac_zero (sL sR : ℝ × ℝ → ℝ) :
    IsLeftWeylSolution (weylSpinor sL sR) ↔
      SatisfiesContinuumDirac 0 (fun p ↦ ![sL p, sR p]) := by
  have hdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ ![sL p, sR p]) ↔
      Differentiable ℝ sL ∧ Differentiable ℝ sR := by
    rw [differentiable_pi, Fin.forall_fin_two]; rfl
  rw [isLeftWeylSolution_weylSpinor_iff]
  by_cases hd : Differentiable ℝ sL ∧ Differentiable ℝ sR
  · rw [satisfiesContinuumDirac_iff_components 0 (hdiff.mpr hd)]; simp [hd.1, hd.2]
  · refine ⟨fun h ↦ (hd ⟨h.1, h.2.1⟩).elim,
      fun h ↦ (hd (hdiff.mp ((satisfiesContinuumDirac_iff 0 _).mp h).1)).elim⟩
/-- Spatial parity reflection $(x, t) \mapsto (-x, t)$ of any spacetime field. -/
def spatialReflect {α : Type*} (f : ℝ × ℝ → α) (p : ℝ × ℝ) : α := f (-p.1, p.2)
lemma spatialReflect_def {α : Type*} (f : ℝ × ℝ → α) (p : ℝ × ℝ) :
    spatialReflect f p = f (-p.1, p.2) := by rfl
@[simp, grind =] lemma spatialReflect_apply {α : Type*} (f : ℝ × ℝ → α) (p : ℝ × ℝ) :
    spatialReflect f p = f (-p.1, p.2) := by rfl
@[simp] lemma spatialReflect_spatialReflect {α : Type*} (f : ℝ × ℝ → α) :
    spatialReflect (spatialReflect f) = f := by ext ⟨x, t⟩; simp
/-- **First chiral equivalence**: spatial reflection $x \mapsto -x$ maps left-handed Weyl
solutions onto right-handed Weyl solutions. -/
theorem isRightWeylSolution_spatialReflect_iff (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) :
    IsRightWeylSolution (spatialReflect Ψ) ↔ IsLeftWeylSolution Ψ := by
  have hrefl : Differentiable ℝ fun p : ℝ × ℝ ↦ (-p.1, p.2) :=
    differentiable_fst.neg.prodMk differentiable_snd
  have hdiff : Differentiable ℝ (spatialReflect Ψ) ↔ Differentiable ℝ Ψ :=
    ⟨fun h ↦ by
      have hc : (spatialReflect Ψ ∘ fun p : ℝ × ℝ ↦ (-p.1, p.2)) = Ψ := by ext ⟨x, t⟩; simp
      rw [← hc]; exact h.comp hrefl, fun h ↦ h.comp hrefl⟩
  rw [isRightWeylSolution_iff_pauliX, isLeftWeylSolution_iff_pauliX, hdiff]
  refine and_congr_right fun hΨ ↦ ?_
  have hpX : ∀ (i : Fin 2) (x t : ℝ),
      partialX (fun p ↦ Ψ (-p.1, p.2) i) x t = -partialX (fun p ↦ Ψ p i) (-x) t := by
    intro i x t
    have hneg_id := ((hasDerivAt_id x).neg).congr_of_eventuallyEq (f := fun x' : ℝ ↦ -x')
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h1 := (((differentiable_pi.mp hΨ i) (-x, t)).hasFDerivAt.comp_hasDerivAt x
      (hneg_id.prodMk (hasDerivAt_const x t))).deriv
    have h2 := (((differentiable_pi.mp hΨ i) (-x, t)).hasFDerivAt.comp_hasDerivAt (-x)
      ((hasDerivAt_id (-x)).prodMk (hasDerivAt_const (-x) t))).deriv
    have hneg : fderiv ℝ (fun p ↦ Ψ p i) (-x, t) (-1, 0) =
        -fderiv ℝ (fun p ↦ Ψ p i) (-x, t) (1, 0) := by
      rw [show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_neg]
    rw [partialX_def, partialX_def]; exact h1.trans (hneg.trans (neg_inj.mpr h2.symm))
  have hpT : ∀ (i : Fin 2) (x t : ℝ),
      partialT (fun p ↦ Ψ (-p.1, p.2) i) x t = partialT (fun p ↦ Ψ p i) (-x) t := by
    intro i x t; rw [partialT_def, partialT_def]
  constructor <;> intro h x t <;> ext i
  · have hi := congr_fun (h (-x) t) i
    fin_cases i <;>
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hpX, hpT] at hi ⊢; linarith
  · have hi := congr_fun (h (-x) t) i
    fin_cases i <;>
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hpX, hpT] at hi ⊢; linarith

/-- **Second chiral equivalence**: exchanging $(s^L, s^R) \leftrightarrow (s^R, s^L)$ swaps
left-handed and right-handed Weyl equations. -/
theorem isRightWeylSolution_weylSpinor_swap_iff (sL sR : ℝ × ℝ → ℝ) :
    IsRightWeylSolution (weylSpinor sR sL) ↔ IsLeftWeylSolution (weylSpinor sL sR) := by
  rw [isRightWeylSolution_weylSpinor_iff, isLeftWeylSolution_weylSpinor_iff]
  exact ⟨fun ⟨hR, hL, h⟩ ↦ ⟨hL, hR, fun x t ↦ (h x t).symm⟩,
    fun ⟨hL, hR, h⟩ ↦ ⟨hR, hL, fun x t ↦ (h x t).symm⟩⟩

/-- Order-reversing permutation $i \mapsto 2S - 1 - i$ numbering the $2S$ sites right to left. -/
def reverseChainPerm (S : ℕ) : Equiv.Perm (Fin (2 * S)) where
  toFun i := ⟨2 * S - 1 - i.val, by have := i.isLt; omega⟩
  invFun i := ⟨2 * S - 1 - i.val, by have := i.isLt; omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega
@[simp, grind =] lemma val_reverseChainPerm (S : ℕ) (i : Fin (2 * S)) :
    (reverseChainPerm S i).val = 2 * S - 1 - i.val := by rfl

private lemma val_neg_one_sub_zmod (S : ℕ) [NeZero S] (k : ZMod S) :
    (-1 - k).val = S - 1 - k.val := by
  have hk := ZMod.val_lt k
  have heq : (-1 - k : ZMod S) = ((S - 1 - k.val : ℕ) : ZMod S) := by
    apply add_right_cancel (b := 1 + k)
    have hnat : (S - 1 - k.val) + (1 + k.val) = S := by omega
    calc
      (-1 - k) + (1 + k) = (0 : ZMod S) := by ring
      _ = (S : ZMod S) := (ZMod.natCast_self S).symm
      _ = (((S - 1 - k.val) + (1 + k.val) : ℕ) : ZMod S) := congr_arg Nat.cast hnat.symm
      _ = ((S - 1 - k.val : ℕ) : ZMod S) + (1 + k) := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast_of_lt (by omega)]
/-- `reverseChainPerm S` swaps `oddChainSite S k` with `evenChainSite S (-1 - k)`. -/
@[simp] theorem reverseChainPerm_oddChainSite (S : ℕ) [NeZero S] (k : ZMod S) :
    reverseChainPerm S (oddChainSite S k) = evenChainSite S (-1 - k) := by
  ext; have := ZMod.val_lt k
  rw [val_reverseChainPerm, val_oddChainSite, val_evenChainSite, val_neg_one_sub_zmod]; omega
/-- `reverseChainPerm S` swaps `evenChainSite S k` with `oddChainSite S (-1 - k)`. -/
@[simp] theorem reverseChainPerm_evenChainSite (S : ℕ) [NeZero S] (k : ZMod S) :
    reverseChainPerm S (evenChainSite S k) = oddChainSite S (-1 - k) := by
  ext; have := ZMod.val_lt k
  rw [val_reverseChainPerm, val_evenChainSite, val_oddChainSite, val_neg_one_sub_zmod]; omega
/-- Reversing `Fin (2 * S)` reflects $k \mapsto -1 - k$ and exchanges `leftMoverSpin` with
`rightMoverSpin`. -/
theorem chiralSpin_comp_reverseChainPerm (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool)
    (k : ZMod S) :
    leftMoverSpin S (x ∘ reverseChainPerm S) k = rightMoverSpin S x (-1 - k) ∧
      rightMoverSpin S (x ∘ reverseChainPerm S) k = leftMoverSpin S x (-1 - k) := by
  simp [Function.comp_apply]
/-- `chainUpdateConfig S` commutes with `reverseChainPerm S` (simultaneous reflection and mover
swap). -/
theorem chainUpdateConfig_comp_reverseChainPerm (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) :
    chainUpdateConfig S (x ∘ reverseChainPerm S) =
      (chainUpdateConfig S x) ∘ reverseChainPerm S := by
  ext i; rcases eq_oddChainSite_or_evenChainSite S i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    · simp only [Function.comp_apply, chainUpdateConfig_oddChainSite,
        chainUpdateConfig_evenChainSite, reverseChainPerm_oddChainSite,
        reverseChainPerm_evenChainSite]; congr 2; ring

/-- Periodic ring-reversal permutation $i \mapsto (-i) \bmod 2S$ preserving sublattice parity. -/
def periodicReflectPerm (S : ℕ) : Equiv.Perm (Fin (2 * S)) where
  toFun i := if h0 : i.val = 0 then i else ⟨2 * S - i.val, by have := i.isLt; omega⟩
  invFun i := if h0 : i.val = 0 then i else ⟨2 * S - i.val, by have := i.isLt; omega⟩
  left_inv i := by
    by_cases h0 : i.val = 0
    · simp [h0]
    · have hne : 2 * S - i.val ≠ 0 := by have := i.isLt; omega
      simp only [h0, ↓reduceDIte, hne]; ext; simp; omega
  right_inv i := by
    by_cases h0 : i.val = 0
    · simp [h0]
    · have hne : 2 * S - i.val ≠ 0 := by have := i.isLt; omega
      simp only [h0, ↓reduceDIte, hne]; ext; simp; omega
private lemma val_periodicReflectPerm (S : ℕ) (i : Fin (2 * S)) :
    (periodicReflectPerm S i).val = if i.val = 0 then 0 else 2 * S - i.val := by
  by_cases h : i.val = 0 <;>
    simp only [periodicReflectPerm, Equiv.coe_fn_mk, h, ↓reduceDIte, ↓reduceIte]
private lemma val_neg_zmod_of_ne (S : ℕ) [NeZero S] {k : ZMod S} (hk : k.val ≠ 0) :
    (-k).val = S - k.val := by
  have hlt := ZMod.val_lt k
  have heq : (-k : ZMod S) = ((S - k.val : ℕ) : ZMod S) := by
    apply add_right_cancel (b := k)
    have hnat : (S - k.val) + k.val = S := by omega
    calc
      -k + k = (0 : ZMod S) := neg_add_cancel k
      _ = (S : ZMod S) := (ZMod.natCast_self S).symm
      _ = (((S - k.val) + k.val : ℕ) : ZMod S) := congr_arg Nat.cast hnat.symm
      _ = ((S - k.val : ℕ) : ZMod S) + k := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast_of_lt (by omega)]
@[simp] theorem periodicReflectPerm_oddChainSite (S : ℕ) [NeZero S] (k : ZMod S) :
    periodicReflectPerm S (oddChainSite S k) = oddChainSite S (-k) := by
  by_cases hk : k = 0
  · subst hk; ext; rw [val_periodicReflectPerm, val_oddChainSite]; simp
  · have hkv : k.val ≠ 0 := fun h ↦ hk (ZMod.val_injective S (by simpa using h))
    have hlt := ZMod.val_lt k
    ext
    rw [val_periodicReflectPerm, val_oddChainSite, val_oddChainSite, val_neg_zmod_of_ne S hkv]
    split_ifs <;> omega
@[simp] theorem periodicReflectPerm_evenChainSite (S : ℕ) [NeZero S] (k : ZMod S) :
    periodicReflectPerm S (evenChainSite S k) = evenChainSite S (-1 - k) := by
  have hk := ZMod.val_lt k
  ext; rw [val_periodicReflectPerm, val_evenChainSite, val_evenChainSite, val_neg_one_sub_zmod]
  split_ifs <;> omega

/-- Configuration update conjugated by right-to-left numbering `periodicReflectPerm S`. -/
def reversedChainUpdateConfig (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) : Fin (2 * S) → Bool :=
  (chainUpdateConfig S (x ∘ periodicReflectPerm S)) ∘ periodicReflectPerm S
lemma reversedChainUpdateConfig_def (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) :
    reversedChainUpdateConfig S x =
      (chainUpdateConfig S (x ∘ periodicReflectPerm S)) ∘ periodicReflectPerm S := by rfl
@[simp, grind =] lemma reversedChainUpdateConfig_apply (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool)
    (i : Fin (2 * S)) : reversedChainUpdateConfig S x i =
      chainUpdateConfig S (x ∘ periodicReflectPerm S) (periodicReflectPerm S i) := by rfl

/-- **Third chiral equivalence (discrete chain reversal)**: conjugating `chainUpdateConfig S` by
right-to-left periodic numbering flips both odd and even transport directions. -/
theorem reversedChainUpdateConfig_chiral (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool)
    (k : ZMod S) :
    reversedChainUpdateConfig S x (oddChainSite S k) = x (oddChainSite S (k - 1)) ∧
      reversedChainUpdateConfig S x (evenChainSite S k) = x (evenChainSite S (k + 1)) := by
  refine ⟨?_, ?_⟩
  · simp only [reversedChainUpdateConfig_apply, Function.comp_apply,
      periodicReflectPerm_oddChainSite, chainUpdateConfig_oddChainSite]; congr 2; ring
  · simp only [reversedChainUpdateConfig_apply, Function.comp_apply,
      periodicReflectPerm_evenChainSite, chainUpdateConfig_evenChainSite]; congr 2; ring

end ContinuumWeyl

/-! ### 4. Sampling Theory Continuum Bridge and Ultraviolet $T \to 0$ Limit -/

section SamplingContinuumBridge

/-- Ultraviolet angular-frequency cutoff $\Omega_T := \pi / T$ for lattice scale $T$. -/
noncomputable def ultravioletCutoff (T : ℝ) : ℝ := Real.pi / T
lemma ultravioletCutoff_def (T : ℝ) : ultravioletCutoff T = Real.pi / T := by rfl
/-- Positivity of `ultravioletCutoff T` for every positive lattice spacing $T > 0$. -/
theorem ultravioletCutoff_pos {T : ℝ} (hT : 0 < T) : 0 < ultravioletCutoff T :=
  div_pos Real.pi_pos hT

/-- Real Whittaker--Shannon--Kotelnikov sampling (`HasSum` form) at lattice spacing $T > 0$. -/
theorem hasSum_shannon_real_scale {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : IsRealBandLimited (ultravioletCutoff T) f) (x : ℝ) :
    HasSum
      (fun n : ℤ ↦ f ((n : ℝ) * T) * Real.sinc (ultravioletCutoff T * x - (n : ℝ) * Real.pi))
      (f x) := by
  have hc := Complex.reCLM.hasSum (hf.toIsBandLimited.hasSum_shannon (ultravioletCutoff_pos hT)
    (Complex.continuous_ofReal.comp hf_cont) x)
  have hscale : ∀ n : ℤ, (n : ℝ) * Real.pi / ultravioletCutoff T = (n : ℝ) * T := fun n ↦ by
    rw [ultravioletCutoff_def]; field_simp [Real.pi_ne_zero, hT.ne']
  simpa only [Complex.reCLM_apply, Function.comp_apply, ← Complex.ofReal_mul,
    Complex.ofReal_re, hscale] using hc
/-- Real Whittaker--Shannon--Kotelnikov `tsum` reconstruction at lattice spacing $T > 0$. -/
theorem eq_tsum_shannon_real_scale {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : IsRealBandLimited (ultravioletCutoff T) f) (x : ℝ) :
    f x = ∑' n : ℤ, f ((n : ℝ) * T) * Real.sinc (ultravioletCutoff T * x - (n : ℝ) * Real.pi) :=
  (hasSum_shannon_real_scale hT hf_cont hf x).tsum_eq.symm
/-- Every continuous `(ultravioletCutoff T)`-band-limited real function is $C^\infty$ smooth. -/
theorem contDiff_of_isRealBandLimited_ultravioletCutoff {T : ℝ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited (ultravioletCutoff T) f) :
    ContDiff ℝ ∞ f :=
  contDiff_infty.mpr fun k ↦ hf.contDiff_of_continuous hf_cont k
/-- 1D lattice-to-continuum uniqueness for `(ultravioletCutoff T)`-band-limited functions. -/
theorem eq_of_samples_eq_real_scale {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited (ultravioletCutoff T) f)
    (hg_cont : Continuous g) (hg : IsRealBandLimited (ultravioletCutoff T) g) :
    f = g ↔ ∀ n : ℤ, f ((n : ℝ) * T) = g ((n : ℝ) * T) := by
  refine ⟨fun h n ↦ congr_fun h _, fun hsamples ↦ funext fun x ↦ ?_⟩
  rw [eq_tsum_shannon_real_scale hT hf_cont hf x, eq_tsum_shannon_real_scale hT hg_cont hg x]
  simp_rw [hsamples]

private lemma isRealBandLimited_add_right {σ : ℝ} {f : ℝ → ℝ} (hf : IsRealBandLimited σ f)
    (a : ℝ) : IsRealBandLimited σ (fun x ↦ f (x + a)) := by
  rw [isRealBandLimited_iff]
  have hg2 : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume := hf.toIsBandLimited.memLp_two
  have hlp := (Lp.isBandLimited_iff (f := hg2.toLp _)).mp hf.toIsBandLimited.lp_isBandLimited
  have htr_bl : Lp.IsBandLimited σ (Gabor.translateLp (-a) (hg2.toLp _)) := by
    rw [Lp.isBandLimited_iff]
    filter_upwards [bochnerPlancherelEquiv_translateLp (-a) (hg2.toLp _), hlp] with ξ hξ hvan hlt
    rw [hξ, hvan hlt, mul_zero]
  refine htr_bl.isBandLimited_coeFn.of_ae_eq ?_
  filter_upwards [Gabor.coeFn_translateLp_toLp (-a) hg2] with x hx
  simpa [Gabor.translateFun_apply, sub_neg_eq_add] using hx

/-- Continuous $1+1$D spacetime scalar field band-limited by `ultravioletCutoff T` in $x$ and $t$.
-/
def IsSpacetimeBandLimited (T : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  Continuous u ∧
    (∀ t : ℝ, IsRealBandLimited (ultravioletCutoff T) (fun x ↦ u (x, t))) ∧
    (∀ x : ℝ, IsRealBandLimited (ultravioletCutoff T) (fun t ↦ u (x, t)))
@[simp, grind =] lemma isSpacetimeBandLimited_iff (T : ℝ) (u : ℝ × ℝ → ℝ) :
    IsSpacetimeBandLimited T u ↔ Continuous u ∧
      (∀ t : ℝ, IsRealBandLimited (ultravioletCutoff T) (fun x ↦ u (x, t))) ∧
      (∀ x : ℝ, IsRealBandLimited (ultravioletCutoff T) (fun t ↦ u (x, t))) := by rfl
/-- Spacetime shifts preserve `IsSpacetimeBandLimited T`. -/
theorem IsSpacetimeBandLimited.shift {T : ℝ} {u : ℝ × ℝ → ℝ} (hu : IsSpacetimeBandLimited T u)
    (dx dt : ℝ) : IsSpacetimeBandLimited T (fun p ↦ u (p.1 + dx, p.2 + dt)) :=
  ⟨hu.1.comp ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)),
    fun t ↦ isRealBandLimited_add_right (hu.2.1 (t + dt)) dx,
    fun x ↦ isRealBandLimited_add_right (hu.2.2 (x + dx)) dt⟩
/-- Pointwise subtraction preserves `IsSpacetimeBandLimited T`. -/
theorem IsSpacetimeBandLimited.sub {T : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : IsSpacetimeBandLimited T u) (hv : IsSpacetimeBandLimited T v) :
    IsSpacetimeBandLimited T (fun p ↦ u p - v p) :=
  ⟨hu.1.sub hv.1, fun t ↦ (hu.2.1 t).sub (hv.2.1 t), fun x ↦ (hu.2.2 x).sub (hv.2.2 x)⟩

/-- **2D spacetime lattice-to-continuum correspondence**: `(ultravioletCutoff T)`-band-limited
spacetime fields agree on $\mathbb{R} \times \mathbb{R}$ iff they agree on $\{(kT, nT)\}$. -/
theorem spacetime_eq_iff_lattice_samples_eq {T : ℝ} (hT : 0 < T) {u v : ℝ × ℝ → ℝ}
    (hu : IsSpacetimeBandLimited T u) (hv : IsSpacetimeBandLimited T v) :
    u = v ↔ ∀ k n : ℤ, u ((k : ℝ) * T, (n : ℝ) * T) = v ((k : ℝ) * T, (n : ℝ) * T) := by
  refine ⟨fun h k n ↦ congr_fun h _, fun hlat ↦ funext fun ⟨x, t⟩ ↦ ?_⟩
  have hslice : ∀ n : ℤ, u (x, (n : ℝ) * T) = v (x, (n : ℝ) * T) := fun n ↦
    congr_fun ((eq_of_samples_eq_real_scale hT
      (hu.1.comp (continuous_id.prodMk continuous_const)) (hu.2.1 ((n : ℝ) * T))
      (hv.1.comp (continuous_id.prodMk continuous_const)) (hv.2.1 ((n : ℝ) * T))).mpr
      (fun k ↦ hlat k n)) x
  exact congr_fun ((eq_of_samples_eq_real_scale hT
    (hu.1.comp (continuous_const.prodMk continuous_id)) (hu.2.2 x)
    (hv.1.comp (continuous_const.prodMk continuous_id)) (hv.2.2 x)).mpr hslice) t
/-- One-to-one correspondence between discrete and continuum $l$-step left-mover equations. -/
theorem leftMover_lattice_diff_iff_continuum {T : ℝ} (hT : 0 < T) {sL : ℝ × ℝ → ℝ}
    (hsL : IsSpacetimeBandLimited T sL) (l : ℤ) :
    (∀ k n : ℤ,
        sL ((k : ℝ) * T, ((n + l : ℤ) : ℝ) * T) - sL ((k : ℝ) * T, (n : ℝ) * T) =
          sL (((k + l : ℤ) : ℝ) * T, (n : ℝ) * T) - sL ((k : ℝ) * T, (n : ℝ) * T)) ↔
      ∀ x t : ℝ, sL (x, t + (l : ℝ) * T) - sL (x, t) = sL (x + (l : ℝ) * T, t) - sL (x, t) := by
  have heq := spacetime_eq_iff_lattice_samples_eq hT
    ((hsL.shift 0 ((l : ℝ) * T)).sub hsL) ((hsL.shift ((l : ℝ) * T) 0).sub hsL)
  rw [funext_iff, Prod.forall] at heq; dsimp only at heq; simp only [add_zero] at heq
  exact (forall₂_congr fun k n ↦ by simp only [Int.cast_add, add_mul]).trans heq.symm
/-- One-to-one correspondence between discrete and continuum $l$-step right-mover equations. -/
theorem rightMover_lattice_diff_iff_continuum {T : ℝ} (hT : 0 < T) {sR : ℝ × ℝ → ℝ}
    (hsR : IsSpacetimeBandLimited T sR) (l : ℤ) :
    (∀ k n : ℤ,
        sR ((k : ℝ) * T, ((n + l : ℤ) : ℝ) * T) - sR ((k : ℝ) * T, (n : ℝ) * T) =
          sR (((k - l : ℤ) : ℝ) * T, (n : ℝ) * T) - sR ((k : ℝ) * T, (n : ℝ) * T)) ↔
      ∀ x t : ℝ, sR (x, t + (l : ℝ) * T) - sR (x, t) = sR (x - (l : ℝ) * T, t) - sR (x, t) := by
  have heq := spacetime_eq_iff_lattice_samples_eq hT
    ((hsR.shift 0 ((l : ℝ) * T)).sub hsR) ((hsR.shift (-(l : ℝ) * T) 0).sub hsR)
  rw [funext_iff, Prod.forall] at heq; dsimp only at heq
  simp only [add_zero, neg_mul, ← sub_eq_add_neg] at heq
  refine (forall₂_congr fun k n ↦ ?_).trans heq.symm
  simp only [Int.cast_add, Int.cast_sub, add_mul, sub_mul]

private lemma forward_diff_taylor_1d {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s₀ : ℝ) :
    (fun T : ℝ ↦ (f (s₀ + T) - f s₀) / T - deriv f s₀ - (T / 2) * deriv (deriv f) s₀) =o[𝓝[≠] 0]
      id := by
  have hlim : Tendsto (fun T : ℝ ↦ s₀ + T) (𝓝 0) (𝓝 s₀) := by
    simpa using (show Continuous fun T : ℝ ↦ s₀ + T from
      continuous_const.add continuous_id).tendsto 0
  have ho := (taylor_isLittleO_univ (f := f) (x₀ := s₀) (n := 2) hf).comp_tendsto hlim
  rw [Asymptotics.isLittleO_iff] at ho ⊢; intro c hc
  filter_upwards [(ho hc).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with T hT hTne
  have hT0 : T ≠ 0 := hTne
  have halg : (f (s₀ + T) - f s₀) / T - deriv f s₀ - (T / 2) * deriv (deriv f) s₀ =
      (f (s₀ + T) - taylorWithinEval f 2 Set.univ s₀ (s₀ + T)) / T := by
    rw [TauCeti.taylorWithinEval_univ_two, eq_div_iff hT0, sub_mul, sub_mul,
      div_mul_cancel₀ _ hT0]; ring
  have hsq : ‖(s₀ + T - s₀) ^ 2‖ = ‖T‖ * ‖T‖ := by rw [add_sub_cancel_left, norm_pow, sq]
  rw [halg, norm_div, id_eq, div_le_iff₀ (norm_pos_iff.mpr hT0)]
  rw [Function.comp_apply, Function.comp_apply, hsq, ← mul_assoc] at hT; exact hT

/-- Second-order Taylor expansion of the temporal forward quotient isolating
$\frac{T}{2}\partial_t^2 u$. -/
theorem forwardDiffT_taylor_isLittleO {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x t : ℝ) :
    (fun T : ℝ ↦
        (u (x, t + T) - u (x, t)) / T - partialT u x t -
          (T / 2) * partialT (fun p ↦ partialT u p.1 p.2) x t) =o[𝓝[≠] 0] id := by
  have hut : ContDiff ℝ 2 (fun t' : ℝ ↦ u (x, t')) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hp : (fun t' ↦ partialT u x t') = deriv fun t' ↦ u (x, t') :=
    funext fun t' ↦ partialT_def u x t'
  simpa only [partialT_def, hp] using forward_diff_taylor_1d hut t
/-- Second-order Taylor expansion of the spatial forward quotient isolating
$\frac{T}{2}\partial_x^2 u$. -/
theorem forwardDiffX_taylor_isLittleO {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x t : ℝ) :
    (fun T : ℝ ↦
        (u (x + T, t) - u (x, t)) / T - partialX u x t -
          (T / 2) * partialX (fun p ↦ partialX u p.1 p.2) x t) =o[𝓝[≠] 0] id := by
  have hux : ContDiff ℝ 2 (fun x' : ℝ ↦ u (x', t)) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hp : (fun x' ↦ partialX u x' t) = deriv fun x' ↦ u (x', t) :=
    funext fun x' ↦ partialX_def u x' t
  simpa only [partialX_def, hp] using forward_diff_taylor_1d hux x

private lemma tendsto_of_forwardDiff_isLittleO {q : ℝ → ℝ} {d₁ d₂ : ℝ}
    (ho : (fun T : ℝ ↦ q T - d₁ - (T / 2) * d₂) =o[𝓝[≠] 0] id) : Tendsto q (𝓝[≠] 0) (𝓝 d₁) := by
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[≠] 0) (𝓝 0) :=
    continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hcorr : Tendsto (fun T : ℝ ↦ (T / 2) * d₂) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (show Continuous fun T : ℝ ↦ (T / 2) * d₂ from
      (continuous_id.div_const 2).mul continuous_const).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  simpa using (((ho.trans_tendsto hid).add hcorr).add (tendsto_const_nhds (x := d₁))).congr
    fun T ↦ by ring
/-- Ultraviolet $T \to 0$ ($T \ne 0$) convergence of the temporal forward-difference quotient. -/
theorem tendsto_forwardDiffT {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x t : ℝ) :
    Tendsto (fun T : ℝ ↦ (u (x, t + T) - u (x, t)) / T) (𝓝[≠] 0) (𝓝 (partialT u x t)) :=
  tendsto_of_forwardDiff_isLittleO (forwardDiffT_taylor_isLittleO hu x t)
/-- Ultraviolet $T \to 0$ ($T \ne 0$) convergence of the spatial forward-difference quotient. -/
theorem tendsto_forwardDiffX {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x t : ℝ) :
    Tendsto (fun T : ℝ ↦ (u (x + T, t) - u (x, t)) / T) (𝓝[≠] 0) (𝓝 (partialX u x t)) :=
  tendsto_of_forwardDiff_isLittleO (forwardDiffX_taylor_isLittleO hu x t)

/-- Finite-difference left-handed Weyl stencil at lattice spacing $T$. -/
noncomputable def leftWeylStencil (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) (x t T : ℝ) : Fin 2 → ℝ :=
  sigmaBarZero *ᵥ (fun i ↦ (Ψ (x, t + T) i - Ψ (x, t) i) / T) +
    sigmaBarOne *ᵥ (fun i ↦ (Ψ (x + T, t) i - Ψ (x, t) i) / T)
lemma leftWeylStencil_def (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) (x t T : ℝ) :
    leftWeylStencil Ψ x t T = sigmaBarZero *ᵥ (fun i ↦ (Ψ (x, t + T) i - Ψ (x, t) i) / T) +
      sigmaBarOne *ᵥ (fun i ↦ (Ψ (x + T, t) i - Ψ (x, t) i) / T) := by rfl
/-- As $T \to 0$ ($T \ne 0$), `leftWeylStencil` converges to the continuum Weyl operator. -/
theorem tendsto_leftWeylStencil {Ψ : ℝ × ℝ → (Fin 2 → ℝ)} (hΨ : ContDiff ℝ 2 Ψ)
    (x t : ℝ) (i : Fin 2) :
    Tendsto (fun T : ℝ ↦ leftWeylStencil Ψ x t T i) (𝓝[≠] 0)
      (𝓝 ((sigmaBarZero *ᵥ (fun j ↦ partialT (fun p ↦ Ψ p j) x t) +
        sigmaBarOne *ᵥ (fun j ↦ partialX (fun p ↦ Ψ p j) x t)) i)) := by
  have hT0 := tendsto_forwardDiffT (contDiff_pi.mp hΨ 0) x t
  have hT1 := tendsto_forwardDiffT (contDiff_pi.mp hΨ 1) x t
  have hX0 := tendsto_forwardDiffX (contDiff_pi.mp hΨ 0) x t
  have hX1 := tendsto_forwardDiffX (contDiff_pi.mp hΨ 1) x t
  fin_cases i
  · simpa [leftWeylStencil, sigmaBarZero_def, sigmaBarOne_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ← sub_eq_add_neg] using hT0.sub hX1
  · simpa [leftWeylStencil, sigmaBarZero_def, sigmaBarOne_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ← sub_eq_add_neg] using hT1.sub hX0

/-- Smooth, `1`-band-limited left-moving chiral wave $s^L(x, t) = \mathrm{sinc}(x + t)$. -/
noncomputable def sincLeftMover (p : ℝ × ℝ) : ℝ := Real.sinc (p.1 + p.2)
@[simp, grind =] lemma sincLeftMover_apply (p : ℝ × ℝ) :
    sincLeftMover p = Real.sinc (p.1 + p.2) := by rfl
/-- Smooth, `1`-band-limited right-moving chiral wave $s^R(x, t) = \mathrm{sinc}(x - t)$. -/
noncomputable def sincRightMover (p : ℝ × ℝ) : ℝ := Real.sinc (p.1 - p.2)
@[simp, grind =] lemma sincRightMover_apply (p : ℝ × ℝ) :
    sincRightMover p = Real.sinc (p.1 - p.2) := by rfl
/-- Concrete $C^\infty$ band-limited two-component traveling-wave solution of the left-handed Weyl
equation and all $l$-step finite-difference equations. -/
noncomputable def sincLeftWeylWitness : ℝ × ℝ → (Fin 2 → ℝ) :=
  weylSpinor sincLeftMover sincRightMover
lemma sincLeftWeylWitness_def : sincLeftWeylWitness = weylSpinor sincLeftMover sincRightMover :=
  by rfl

/-- Joint verification of `sincLeftWeylWitness`: non-zero, $C^\infty$ smooth, band-limited by
`ultravioletCutoff T` for $0 < T \le \pi$, solving `IsLeftWeylSolution` and all $l$-step shifts.
-/
theorem sincLeftWeylWitness_properties :
    sincLeftWeylWitness ≠ 0 ∧ ContDiff ℝ ∞ sincLeftWeylWitness ∧
      IsLeftWeylSolution sincLeftWeylWitness ∧
      (∀ {T : ℝ}, 0 < T → T ≤ Real.pi →
        IsSpacetimeBandLimited T sincLeftMover ∧ IsSpacetimeBandLimited T sincRightMover) ∧
      (∀ (l : ℤ) (T x t : ℝ),
        sincLeftMover (x, t + (l : ℝ) * T) - sincLeftMover (x, t) =
          sincLeftMover (x + (l : ℝ) * T, t) - sincLeftMover (x, t) ∧
        sincRightMover (x, t + (l : ℝ) * T) - sincRightMover (x, t) =
          sincRightMover (x - (l : ℝ) * T, t) - sincRightMover (x, t)) := by
  have hsinc_smooth : ContDiff ℝ ∞ Real.sinc := contDiff_infty.mpr fun k ↦
    isRealBandLimited_sinc.contDiff_of_continuous Real.continuous_sinc k
  have hL_smooth : ContDiff ℝ ∞ sincLeftMover :=
    hsinc_smooth.comp (contDiff_fst.add contDiff_snd)
  have hR_smooth : ContDiff ℝ ∞ sincRightMover :=
    hsinc_smooth.comp (contDiff_fst.sub contDiff_snd)
  have hW_smooth : ContDiff ℝ ∞ sincLeftWeylWitness :=
    contDiff_pi.mpr (Fin.forall_fin_two.mpr ⟨hL_smooth.add hR_smooth, hL_smooth.sub hR_smooth⟩)
  refine ⟨?_, hW_smooth, ?_, ?_, ?_⟩
  · intro h0; have hv := congr_fun (congr_fun h0 (0, 0)) 0
    simp [sincLeftWeylWitness_def] at hv
  · rw [sincLeftWeylWitness_def, isLeftWeylSolution_weylSpinor_iff]
    refine ⟨hL_smooth.differentiable (by simp), hR_smooth.differentiable (by simp), fun x t ↦ ?_⟩
    have hd := hsinc_smooth.differentiable (by simp)
    have hLt : partialT sincLeftMover x t = deriv Real.sinc (x + t) * 1 := by
      rw [partialT_def]
      exact ((hd (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)).deriv
    have hLx : partialX sincLeftMover x t = deriv Real.sinc (x + t) * 1 := by
      rw [partialX_def]
      exact ((hd (x + t)).hasDerivAt.comp x ((hasDerivAt_id x).add_const t)).deriv
    have hRt : partialT sincRightMover x t = deriv Real.sinc (x - t) * (-1) := by
      rw [partialT_def]
      exact ((hd (x - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub x)).deriv
    have hRx : partialX sincRightMover x t = deriv Real.sinc (x - t) * 1 := by
      rw [partialX_def]
      exact ((hd (x - t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t)).deriv
    exact ⟨by linarith, by linarith⟩
  · intro T hT0 hTpi
    have hcut : (1 : ℝ) ≤ ultravioletCutoff T := by
      rw [ultravioletCutoff_def, one_le_div hT0]; exact hTpi
    have hbl_shift : ∀ a : ℝ,
        IsRealBandLimited (ultravioletCutoff T) (fun u ↦ Real.sinc (u + a)) :=
      fun a ↦ (isRealBandLimited_add_right isRealBandLimited_sinc a).mono hcut
    refine ⟨⟨hL_smooth.continuous, fun t ↦ hbl_shift t, fun x ↦ ?_⟩,
      ⟨hR_smooth.continuous, fun t ↦ ?_, fun x ↦ ?_⟩⟩
    · have heq : (fun t ↦ sincLeftMover (x, t)) = fun t ↦ Real.sinc (t + x) := by
        ext t; simp [add_comm]
      rw [heq]; exact hbl_shift x
    · have heq : (fun x ↦ sincRightMover (x, t)) = fun x ↦ Real.sinc (x + -t) := by
        ext x; simp [sub_eq_add_neg]
      rw [heq]; exact hbl_shift (-t)
    · have heq : (fun t ↦ sincRightMover (x, t)) = fun t ↦ Real.sinc (t + -x) := by
        ext t; rw [sincRightMover_apply, show x - t = -(t + -x) by ring, Real.sinc_neg]
      rw [heq]; exact hbl_shift (-x)
  · intro l T x t; refine ⟨?_, ?_⟩ <;> simp only [sincLeftMover_apply, sincRightMover_apply] <;>
      congr 2 <;> ring

end SamplingContinuumBridge

end Papers.arxiv_2504_06883
