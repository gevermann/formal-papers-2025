module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Intoccia, U. Chirico, G. Pepe, S. Cuomo,
   "Quantum-Enhanced Spectral Solution of the Poisson Equation", arXiv:2506.07743 (v1),
   https://arxiv.org/abs/2506.07743. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitGates
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Quantum Register Encoding and Quantum Fourier Transform

This module formalizes the uniform spatial grid discretization, single- and two-register
coordinate Hilbert spaces, row-major register flattening isometry, computational basis kets,
algebraic tensor-product isomorphisms, one- and two-dimensional Quantum Fourier Transform
unitaries, and canonical bridges to `QuantumInformation.QubitSpace` from G. Intoccia,
U. Chirico, G. Pepe, and S. Cuomo, *"Quantum-Enhanced Spectral Solution of the Poisson Equation"*
(`arXiv:2506.07743v1`), proved unconditionally under standard Lean axioms.

## Main declarations

- **Spatial grid discretization and register Hilbert spaces**:
  `gridCoord`, `gridCoord_mono`, `gridCoord_strictMono`, `gridCoord_mem_Icc`, `gridCoord_mem_Ico`,
  `RegisterSpace`, `GridStateSpace`, `FlatStateSpace`, `gridFlatEquiv`,
  `gridFlatLinearIsometryEquiv`.
- **Computational basis kets and tensor-product isomorphisms**:
  `basisKet`, `inner_basisKet`, `isNormalizedState_basisKet`, `basisKet2D`, `inner_basisKet2D`,
  `isNormalizedState_basisKet2D`, `gridState_eq_sum_basisKet2D`, `norm_sq_gridState`,
  `registerTensorGridEquiv`, `registerTensorFlatEquiv`.
- **Canonical multi-qubit `QuantumInformation.QubitSpace` bridges**:
  `qubitRegisterEquiv`, `qubitRegisterEquiv_apply`, `qubitRegisterEquiv_symm_apply`,
  `qubitRegisterEquiv_ket`, `qubitTensorGridEquiv`, `qubitTensorGridEquiv_tmul_ket`,
  `qubitTensorFlatEquiv`.
- **One- and two-dimensional Quantum Fourier Transform**:
  `qft1D`, `qft1D_apply`, `qft1D_symm_apply`, `qft1D_basisKet`, `norm_qft1D`,
  `isNormalizedState_qft1D_iff`, `qft2D`, `qft2D_apply`, `qft2D_symm_apply`,
  `qft2D_eq_sum_basisKet2D`, `qft2D_tmul`, `qft2D_comp_registerTensorGridEquiv`,
  `qft2D_basisKet2D`, `norm_qft2D`, `isNormalizedState_qft2D_iff`.

## Source correspondence

All references are to `main.tex` (`arXiv:2506.07743v1`):
- Section 2, spatial grid discretization (`lines 108–114`):
  `gridCoord`, `gridCoord_def`, `gridCoord_zero`, `gridCoord_two_pow`, `gridCoord_mono`,
  `gridCoord_strictMono`, `gridCoord_mem_Icc`, `gridCoord_mem_Ico`.
- Section 2, Eq. (5) and register flattening (`lines 115–149`):
  `RegisterSpace`, `GridStateSpace`, `FlatStateSpace`, `gridFlatEquiv`, `gridFlatEquiv_apply_val`,
  `gridFlatEquiv_symm_apply`, `gridFlatLinearIsometryEquiv`, `gridFlatLinearIsometryEquiv_apply`,
  `gridFlatLinearIsometryEquiv_symm_apply`, `gridFlatLinearIsometryEquiv_apply_gridFlatEquiv`,
  `basisKet`, `basisKet_def`, `basisKet_apply`, `inner_basisKet`, `norm_basisKet`,
  `isNormalizedState_basisKet`, `basisKet2D`, `basisKet2D_def`, `basisKet2D_apply`,
  `inner_basisKet2D`, `norm_basisKet2D`, `isNormalizedState_basisKet2D`, `registerTensorGridEquiv`,
  `registerTensorGridEquiv_tmul`, `registerTensorGridEquiv_tmul_apply`,
  `registerTensorGridEquiv_tmul_basisKet`, `registerTensorGridEquiv_symm_apply`,
  `registerTensorGridEquiv_symm_basisKet2D`, `registerTensorFlatEquiv`,
  `registerTensorFlatEquiv_def`, `registerTensorFlatEquiv_tmul_basisKet`,
  `gridState_eq_sum_basisKet2D`, `norm_sq_gridState`, `qubitRegisterEquiv`,
  `qubitTensorGridEquiv`, `qubitTensorFlatEquiv`.
- Section 2.1, Eqs. (7)–(9), 1D and 2D Quantum Fourier Transform (`lines 153–178`):
  `qft1D`, `qft1D_def`, `qft1D_apply`, `qft1D_symm_apply`, `qft1D_basisKet`, `norm_qft1D`,
  `isNormalizedState_qft1D_iff`, `qft2D`, `qft2D_apply`, `qft2D_symm_apply`,
  `qft2D_eq_sum_basisKet2D`, `qft2D_tmul`, `qft2D_comp_registerTensorGridEquiv`, `qft2D_basisKet2D`,
  `norm_qft2D`, `isNormalizedState_qft2D_iff`.
-/

public section

namespace Papers.arxiv_2506_07743

open scoped BigOperators TensorProduct InnerProductSpace

/-! ### Spatial grid discretization and register Hilbert spaces -/

/-- Uniform grid coordinate $x_i = i \cdot (L / 2^n)$ on $[0, L]$ at $n$-qubit resolution. -/
noncomputable def gridCoord (L : ℝ) (n : ℕ) (i : ℕ) : ℝ :=
  (i : ℝ) * (L / (2 ^ n : ℝ))

/-- Definitional expansion of `gridCoord`. -/
theorem gridCoord_def (L : ℝ) (n i : ℕ) : gridCoord L n i = (i : ℝ) * (L / (2 ^ n : ℝ)) := by rfl

/-- The zeroth grid coordinate lies at the left endpoint $0$. -/
@[simp, grind =]
theorem gridCoord_zero (L : ℝ) (n : ℕ) : gridCoord L n 0 = 0 := by simp [gridCoord]

/-- At index $i = 2^n$, the uniform grid coordinate reaches the right endpoint $L$. -/
theorem gridCoord_two_pow (L : ℝ) (n : ℕ) : gridCoord L n (2 ^ n) = L := by
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [gridCoord_def, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel₀ L hpow

/-- For $L \ge 0$, the uniform grid coordinate map $i \mapsto x_i$ is monotone. -/
theorem gridCoord_mono {L : ℝ} (hL : 0 ≤ L) (n : ℕ) : Monotone (gridCoord L n) := by
  intro i j hij
  rw [gridCoord_def, gridCoord_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg hL (by positivity))

/-- For $L > 0$, the uniform grid coordinate map $i \mapsto x_i$ is strictly monotone. -/
theorem gridCoord_strictMono {L : ℝ} (hL : 0 < L) (n : ℕ) : StrictMono (gridCoord L n) := by
  intro i j hij
  rw [gridCoord_def, gridCoord_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (div_pos hL (by positivity))

/-- Every grid node with $i \le 2^n$ on $[0, L]$ ($L \ge 0$) belongs to $\mathrm{Icc}\,0\,L$. -/
theorem gridCoord_mem_Icc {L : ℝ} {n i : ℕ} (hL : 0 ≤ L) (hi : i ≤ 2 ^ n) :
    gridCoord L n i ∈ Set.Icc 0 L :=
  ⟨by simpa [gridCoord_zero] using gridCoord_mono hL n (Nat.zero_le i),
   by simpa [gridCoord_two_pow] using gridCoord_mono hL n hi⟩

/-- Every grid node with $i < 2^n$ on $[0, L]$ ($L > 0$) belongs to $\mathrm{Ico}\,0\,L$. -/
theorem gridCoord_mem_Ico {L : ℝ} {n i : ℕ} (hL : 0 < L) (hi : i < 2 ^ n) :
    gridCoord L n i ∈ Set.Ico 0 L :=
  ⟨by simpa [gridCoord_zero] using gridCoord_mono (le_of_lt hL) n (Nat.zero_le i),
   by simpa [gridCoord_two_pow] using gridCoord_strictMono hL n hi⟩

/-- Hilbert space $\mathbb{C}^{2^n}$ of an $n$-qubit spatial coordinate register. -/
abbrev RegisterSpace (n : ℕ) : Type := EuclideanSpace ℂ (Fin (2 ^ n))

/-- Two-register grid Hilbert space $\ell^2(\mathrm{Fin}\,2^n \times \mathrm{Fin}\,2^m, \mathbb{C})$
indexing amplitudes $\psi_{ij}$ over the $2^n \times 2^m$ spatial grid. -/
abbrev GridStateSpace (n m : ℕ) : Type := EuclideanSpace ℂ (Fin (2 ^ n) × Fin (2 ^ m))

/-- Flattened $(n + m)$-qubit state space $\mathbb{C}^{2^{n+m}}$. -/
abbrev FlatStateSpace (n m : ℕ) : Type := EuclideanSpace ℂ (Fin (2 ^ (n + m)))

private lemma gridFlat_index_lt {n m : ℕ} (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    p.1.val * 2 ^ m + p.2.val < 2 ^ (n + m) := by
  have hi : p.1.val + 1 ≤ 2 ^ n := Nat.succ_le_of_lt p.1.isLt
  calc p.1.val * 2 ^ m + p.2.val
      < p.1.val * 2 ^ m + 2 ^ m := Nat.add_lt_add_left p.2.isLt _
    _ = (p.1.val + 1) * 2 ^ m := by ring
    _ ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hi
    _ = 2 ^ (n + m) := (Nat.pow_add 2 n m).symm

/-- Row-major bijection $(i, j) \mapsto i \cdot 2^m + j$ between the $2^n \times 2^m$ grid indices
and the flattened $(n + m)$-qubit register indices $\mathrm{Fin}\,2^{n+m}$. -/
def gridFlatEquiv (n m : ℕ) : Fin (2 ^ n) × Fin (2 ^ m) ≃ Fin (2 ^ (n + m)) where
  toFun p := ⟨p.1.val * 2 ^ m + p.2.val, gridFlat_index_lt p⟩
  invFun r :=
    (⟨r.val / 2 ^ m, by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m), ← Nat.pow_add]; exact r.isLt⟩,
     ⟨r.val % 2 ^ m, by exact Nat.mod_lt r.val (Nat.two_pow_pos m)⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hm : 0 < 2 ^ m := Nat.two_pow_pos m
    ext
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  right_inv r := by
    ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]

/-- Flattened index value of `gridFlatEquiv` in row-major order. -/
@[simp, grind =]
theorem gridFlatEquiv_apply_val (n m : ℕ) (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    (gridFlatEquiv n m p).val = p.1.val * 2 ^ m + p.2.val := by rfl

/-- Inverse of `gridFlatEquiv` recovers row quotient $r / 2^m$ and column remainder
$r \bmod 2^m$. -/
@[simp, grind =]
theorem gridFlatEquiv_symm_apply (n m : ℕ) (r : Fin (2 ^ (n + m))) :
    (gridFlatEquiv n m).symm r =
      (⟨r.val / 2 ^ m, by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m), ← Nat.pow_add]; exact r.isLt⟩,
       ⟨r.val % 2 ^ m, by exact Nat.mod_lt r.val (Nat.two_pow_pos m)⟩) := by rfl

/-- Unitary $\mathbb{C}$-linear isometry equivalence flattening a 2D grid state vector in
`GridStateSpace n m` into `FlatStateSpace n m` in row-major order. -/
noncomputable def gridFlatLinearIsometryEquiv (n m : ℕ) :
    GridStateSpace n m ≃ₗᵢ[ℂ] FlatStateSpace n m := by
  let fwd : GridStateSpace n m →ₗ[ℂ] FlatStateSpace n m :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun r ↦ ψ ((gridFlatEquiv n m).symm r))
      map_add' := fun ψ φ ↦ by ext r; simp
      map_smul' := fun c ψ ↦ by ext r; simp }
  let bwd : FlatStateSpace n m →ₗ[ℂ] GridStateSpace n m :=
    { toFun := fun φ ↦ WithLp.toLp 2 (fun p ↦ φ (gridFlatEquiv n m p))
      map_add' := fun ψ φ ↦ by ext p; simp
      map_smul' := fun c ψ ↦ by ext p; simp }
  refine
    { toLinearEquiv := LinearEquiv.mk fwd bwd
        (fun ψ ↦ by
          ext p
          change ψ ((gridFlatEquiv n m).symm (gridFlatEquiv n m p)) = ψ p
          rw [Equiv.symm_apply_apply])
        (fun φ ↦ by
          ext r
          change φ (gridFlatEquiv n m ((gridFlatEquiv n m).symm r)) = φ r
          rw [Equiv.apply_symm_apply])
      norm_map' := fun ψ ↦ ?_ }
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp (gridFlatEquiv n m).symm (fun p ↦ ‖ψ p‖ ^ 2)

/-- Evaluating `gridFlatLinearIsometryEquiv` at flat index `r` reads `ψ` at the corresponding
2D grid pair. -/
@[simp, grind =]
theorem gridFlatLinearIsometryEquiv_apply (n m : ℕ) (ψ : GridStateSpace n m)
    (r : Fin (2 ^ (n + m))) :
    gridFlatLinearIsometryEquiv n m ψ r = ψ ((gridFlatEquiv n m).symm r) := by rfl

/-- Evaluating the inverse of `gridFlatLinearIsometryEquiv` at grid pair `p` reads the flat state
at `gridFlatEquiv n m p`. -/
@[simp, grind =]
theorem gridFlatLinearIsometryEquiv_symm_apply (n m : ℕ) (φ : FlatStateSpace n m)
    (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    (gridFlatLinearIsometryEquiv n m).symm φ p = φ (gridFlatEquiv n m p) := by rfl

/-- Evaluating the flattened state at `gridFlatEquiv n m p` recovers `ψ p`. -/
@[grind =]
theorem gridFlatLinearIsometryEquiv_apply_gridFlatEquiv (n m : ℕ) (ψ : GridStateSpace n m)
    (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    gridFlatLinearIsometryEquiv n m ψ (gridFlatEquiv n m p) = ψ p := by
  rw [gridFlatLinearIsometryEquiv_apply, Equiv.symm_apply_apply]

/-! ### Computational basis kets and genuine tensor-product isomorphism -/

/-- Computational basis ket $|i\rangle \in \mathbb{C}^{2^n}$ of an $n$-qubit coordinate register. -/
noncomputable def basisKet (n : ℕ) (i : Fin (2 ^ n)) : RegisterSpace n :=
  EuclideanSpace.single i 1

/-- Definitional expansion of `basisKet`. -/
theorem basisKet_def (n : ℕ) (i : Fin (2 ^ n)) : basisKet n i = EuclideanSpace.single i 1 := by
  rfl

/-- Coordinate evaluation of the 1D computational basis ket $|i\rangle$. -/
@[simp, grind =]
theorem basisKet_apply (n : ℕ) (i i' : Fin (2 ^ n)) :
    basisKet n i i' = if i' = i then 1 else 0 := by
  simp [basisKet, EuclideanSpace.single]

/-- Every 1D computational basis ket $|i\rangle$ has unit Euclidean norm. -/
@[simp]
theorem norm_basisKet (n : ℕ) (i : Fin (2 ^ n)) : ‖basisKet n i‖ = 1 := by simp [basisKet]

/-- Orthonormality $\langle i, i' \rangle = \delta_{i, i'}$ of 1D computational basis kets. -/
theorem inner_basisKet (n : ℕ) (i i' : Fin (2 ^ n)) :
    ⟪basisKet n i, basisKet n i'⟫_ℂ = if i = i' then 1 else 0 := by
  by_cases h : i = i'
  · subst h
    simp [inner_self_eq_norm_sq_to_K, norm_basisKet]
  · simp only [h, ↓reduceIte, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x = i
    · subst hx; simp [basisKet_apply, h]
    · simp [basisKet_apply, hx]

/-- Every 1D computational basis ket $|i\rangle$ is a normalized quantum state. -/
theorem isNormalizedState_basisKet (n : ℕ) (i : Fin (2 ^ n)) :
    QuantumInformation.IsNormalizedState (basisKet n i) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_basisKet]

private lemma register_eq_sum_basisKet {n : ℕ} (u : RegisterSpace n) :
    u = ∑ i : Fin (2 ^ n), u i • basisKet n i := by
  ext i'; simp [Finset.sum_apply, basisKet_apply]

/-- Computational basis ket $|i, j\rangle$ on `GridStateSpace n m`. -/
noncomputable def basisKet2D (n m : ℕ) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) : GridStateSpace n m :=
  EuclideanSpace.single (i, j) 1

/-- Definitional expansion of `basisKet2D`. -/
theorem basisKet2D_def (n m : ℕ) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    basisKet2D n m i j = EuclideanSpace.single (i, j) 1 := by rfl

/-- Coordinate evaluation of the 2D computational basis ket $|i, j\rangle$. -/
@[simp, grind =]
theorem basisKet2D_apply (n m : ℕ) (i : Fin (2 ^ n)) (j : Fin (2 ^ m))
    (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    basisKet2D n m i j p = if p = (i, j) then 1 else 0 := by
  simp [basisKet2D, EuclideanSpace.single]

/-- Every 2D computational basis ket $|i, j\rangle$ has unit Euclidean norm. -/
@[simp]
theorem norm_basisKet2D (n m : ℕ) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    ‖basisKet2D n m i j‖ = 1 := by simp [basisKet2D]

/-- Orthonormality $\langle (i, j), (i', j') \rangle = \delta_{i,i'} \delta_{j,j'}$ of 2D
computational basis kets. -/
theorem inner_basisKet2D (n m : ℕ) (i i' : Fin (2 ^ n)) (j j' : Fin (2 ^ m)) :
    ⟪basisKet2D n m i j, basisKet2D n m i' j'⟫_ℂ = if i = i' ∧ j = j' then 1 else 0 := by
  by_cases h : i = i' ∧ j = j'
  · rcases h with ⟨rfl, rfl⟩
    simp [inner_self_eq_norm_sq_to_K, norm_basisKet2D]
  · simp only [h, ↓reduceIte, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p = (i, j)
    · subst hp
      have hne : (i, j) ≠ (i', j') := fun heq ↦ h (Prod.mk.inj heq)
      simp [basisKet2D_apply, hne]
    · simp [basisKet2D_apply, hp]

/-- Every 2D computational basis ket $|i, j\rangle$ is a normalized quantum state. -/
theorem isNormalizedState_basisKet2D (n m : ℕ) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    QuantumInformation.IsNormalizedState (basisKet2D n m i j) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_basisKet2D]

/-- Expansion $|\psi\rangle = \sum_{i=0}^{2^n - 1} \sum_{j=0}^{2^m - 1} \psi_{ij} |i, j\rangle$ of
every two-register grid state in the computational basis. -/
theorem gridState_eq_sum_basisKet2D {n m : ℕ} (ψ : GridStateSpace n m) :
    ψ = ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ m), ψ (i, j) • basisKet2D n m i j := by
  rw [← Fintype.sum_prod_type']
  ext p
  simp [Finset.sum_apply, basisKet2D_apply]

/-- Parseval norm-squared identity $\|\psi\|^2 = \sum_{i,j} |\psi_{ij}|^2$ on
`GridStateSpace n m`. -/
theorem norm_sq_gridState {n m : ℕ} (ψ : GridStateSpace n m) :
    ‖ψ‖ ^ 2 = ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ m), ‖ψ (i, j)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

private noncomputable def registerTensorGridFwd (n m : ℕ) :
    (RegisterSpace n ⊗[ℂ] RegisterSpace m) →ₗ[ℂ] GridStateSpace n m :=
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ WithLp.toLp 2 (fun p ↦ u p.1 * v p.2)
          map_add' := fun v₁ v₂ ↦ by ext p; simp [mul_add]
          map_smul' := fun c v ↦ by ext p; simp [mul_left_comm] }
      map_add' := fun u₁ u₂ ↦ by ext v p; simp [add_mul]
      map_smul' := fun c u ↦ by ext v p; simp [mul_assoc] }

private noncomputable def registerTensorGridBwd (n m : ℕ) :
    GridStateSpace n m →ₗ[ℂ] (RegisterSpace n ⊗[ℂ] RegisterSpace m) where
  toFun ψ := ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ m), ψ (i, j) • (basisKet n i ⊗ₜ[ℂ] basisKet m j)
  map_add' ψ φ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_smul, Finset.smul_sum]

/-- Algebraic $\mathbb{C}$-linear isomorphism
$\mathcal{H}_x \otimes_{\mathbb{C}} \mathcal{H}_y \simeq_{\mathbb{C}} \mathrm{GridStateSpace}\,n\,m$
mapping pure tensors $u \otimes v$ to $(i, j) \mapsto u_i v_j$. -/
noncomputable def registerTensorGridEquiv (n m : ℕ) :
    (RegisterSpace n ⊗[ℂ] RegisterSpace m) ≃ₗ[ℂ] GridStateSpace n m :=
  LinearEquiv.mk (registerTensorGridFwd n m) (registerTensorGridBwd n m)
    (fun t ↦ by
      have hleft_map : (registerTensorGridBwd n m).comp (registerTensorGridFwd n m) =
          LinearMap.id := by
        apply TensorProduct.ext'
        intro u v
        simp only [LinearMap.comp_apply, LinearMap.id_apply, registerTensorGridFwd,
          registerTensorGridBwd, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
        have hsmul : ∀ (i : Fin (2 ^ n)) (j : Fin (2 ^ m)),
            (u i * v j) • (basisKet n i ⊗ₜ[ℂ] basisKet m j) =
              (u i • basisKet n i) ⊗ₜ[ℂ] (v j • basisKet m j) :=
          fun i j ↦ (TensorProduct.smul_tmul_smul (u i) (v j) (basisKet n i) (basisKet m j)).symm
        simp_rw [hsmul, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
        rw [← register_eq_sum_basisKet u, ← register_eq_sum_basisKet v]
      exact DFunLike.congr_fun hleft_map t)
    (fun ψ ↦ by
      have hbasis : ∀ (i : Fin (2 ^ n)) (j : Fin (2 ^ m)),
          registerTensorGridFwd n m (basisKet n i ⊗ₜ[ℂ] basisKet m j) = basisKet2D n m i j := by
        intro i j
        ext ⟨i', j'⟩
        simp only [registerTensorGridFwd, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, basisKet_apply, basisKet2D_apply, Prod.mk.injEq, ite_mul, one_mul,
          zero_mul]
        by_cases hi : i' = i <;> simp [hi]
      change registerTensorGridFwd n m (registerTensorGridBwd n m ψ) = ψ
      rw [show registerTensorGridBwd n m ψ =
          ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ m), ψ (i, j) • (basisKet n i ⊗ₜ[ℂ] basisKet m j)
          from rfl, map_sum]
      simp_rw [map_sum, map_smul, hbasis]
      exact (gridState_eq_sum_basisKet2D ψ).symm)

/-- Pure tensors $u \otimes v$ map under `registerTensorGridEquiv` to $(i, j) \mapsto u_i v_j$. -/
theorem registerTensorGridEquiv_tmul (n m : ℕ) (u : RegisterSpace n) (v : RegisterSpace m) :
    registerTensorGridEquiv n m (u ⊗ₜ[ℂ] v) = WithLp.toLp 2 (fun p ↦ u p.1 * v p.2) := by
  simp [registerTensorGridEquiv, registerTensorGridFwd]

/-- Coordinate evaluation of `registerTensorGridEquiv` on a pure tensor $u \otimes v$. -/
@[simp, grind =]
theorem registerTensorGridEquiv_tmul_apply (n m : ℕ) (u : RegisterSpace n) (v : RegisterSpace m)
    (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    registerTensorGridEquiv n m (u ⊗ₜ[ℂ] v) p = u p.1 * v p.2 := by
  rw [registerTensorGridEquiv_tmul]

/-- Tensor product $|i\rangle \otimes |j\rangle$ of 1D computational basis kets maps to the 2D
computational basis ket $|i, j\rangle$. -/
@[simp, grind =]
theorem registerTensorGridEquiv_tmul_basisKet (n m : ℕ) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    registerTensorGridEquiv n m (basisKet n i ⊗ₜ[ℂ] basisKet m j) = basisKet2D n m i j := by
  ext ⟨i', j'⟩
  simp only [registerTensorGridEquiv_tmul_apply, basisKet_apply, basisKet2D_apply, Prod.mk.injEq,
    ite_mul, one_mul, zero_mul]
  by_cases hi : i' = i <;> simp [hi]

/-- Inverse of `registerTensorGridEquiv` expands a 2D grid state into
$\sum_{i, j} \psi_{ij} |i\rangle \otimes |j\rangle$. -/
theorem registerTensorGridEquiv_symm_apply (n m : ℕ) (ψ : GridStateSpace n m) :
    (registerTensorGridEquiv n m).symm ψ =
      ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ m), ψ (i, j) • (basisKet n i ⊗ₜ[ℂ] basisKet m j) := by rfl

/-- Inverse of `registerTensorGridEquiv` maps $|i, j\rangle$ to $|i\rangle \otimes |j\rangle$. -/
@[simp, grind =]
theorem registerTensorGridEquiv_symm_basisKet2D (n m : ℕ) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    (registerTensorGridEquiv n m).symm (basisKet2D n m i j) =
      basisKet n i ⊗ₜ[ℂ] basisKet m j := by
  rw [← registerTensorGridEquiv_tmul_basisKet, LinearEquiv.symm_apply_apply]

/-- Algebraic $\mathbb{C}$-linear isomorphism
$\mathcal{H}_x \otimes_{\mathbb{C}} \mathcal{H}_y \simeq_{\mathbb{C}} \mathbb{C}^{2^{n+m}}$
identifying the two-register tensor product with the flattened $(n + m)$-qubit state space. -/
noncomputable def registerTensorFlatEquiv (n m : ℕ) :
    (RegisterSpace n ⊗[ℂ] RegisterSpace m) ≃ₗ[ℂ] FlatStateSpace n m :=
  (registerTensorGridEquiv n m).trans (gridFlatLinearIsometryEquiv n m).toLinearEquiv

/-- Definitional factorization of `registerTensorFlatEquiv`. -/
theorem registerTensorFlatEquiv_def (n m : ℕ) :
    registerTensorFlatEquiv n m =
      (registerTensorGridEquiv n m).trans (gridFlatLinearIsometryEquiv n m).toLinearEquiv := by rfl

/-- Under `registerTensorFlatEquiv`, $|i\rangle \otimes |j\rangle$ maps to the standard basis ket
at row-major index $i \cdot 2^m + j$. -/
theorem registerTensorFlatEquiv_tmul_basisKet (n m : ℕ) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    registerTensorFlatEquiv n m (basisKet n i ⊗ₜ[ℂ] basisKet m j) =
      EuclideanSpace.single (gridFlatEquiv n m (i, j)) 1 := by
  ext r
  rw [registerTensorFlatEquiv_def, LinearEquiv.trans_apply, registerTensorGridEquiv_tmul_basisKet,
    LinearIsometryEquiv.coe_toLinearEquiv, gridFlatLinearIsometryEquiv_apply, basisKet2D_apply]
  have hiff : ((gridFlatEquiv n m).symm r = (i, j)) ↔ (r = gridFlatEquiv n m (i, j)) :=
    Equiv.symm_apply_eq (gridFlatEquiv n m)
  simp only [hiff]
  simp [EuclideanSpace.single]

/-! ### Canonical bridges to `QuantumInformation.QubitSpace` -/

/-- Canonical unitary $\mathbb{C}$-linear isometry equivalence identifying the $n$-qubit register
`QuantumInformation.QubitSpace n` (indexed by bitstrings `Fin n → Bool`) with `RegisterSpace n`
(indexed by `Fin (2 ^ n)`) via `QuantumInformation.bitsFinEquiv n`. -/
noncomputable def qubitRegisterEquiv (n : ℕ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] RegisterSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (QuantumInformation.bitsFinEquiv n)

/-- Coordinate evaluation of `qubitRegisterEquiv` at index `i : Fin (2 ^ n)`. -/
@[simp, grind =]
theorem qubitRegisterEquiv_apply (n : ℕ) (ψ : QuantumInformation.QubitSpace n) (i : Fin (2 ^ n)) :
    qubitRegisterEquiv n ψ i = ψ ((QuantumInformation.bitsFinEquiv n).symm i) := by
  rfl

/-- Inverse coordinate evaluation of `qubitRegisterEquiv` at bitstring `x : Fin n → Bool`. -/
@[simp, grind =]
theorem qubitRegisterEquiv_symm_apply (n : ℕ) (ψ : RegisterSpace n) (x : Fin n → Bool) :
    (qubitRegisterEquiv n).symm ψ x = ψ (QuantumInformation.bitsFinEquiv n x) := by
  simp [qubitRegisterEquiv]

/-- `qubitRegisterEquiv` maps the multi-qubit computational basis ket `QuantumInformation.ket x`
to `basisKet n (QuantumInformation.bitsFinEquiv n x)`. -/
@[simp, grind =]
theorem qubitRegisterEquiv_ket (n : ℕ) (x : Fin n → Bool) :
    qubitRegisterEquiv n (QuantumInformation.ket x) =
      basisKet n (QuantumInformation.bitsFinEquiv n x) := by
  ext i
  simp [qubitRegisterEquiv_apply, basisKet_apply, QuantumInformation.ket_apply,
    Equiv.symm_apply_eq]

/-- Canonical $\mathbb{C}$-linear isomorphism identifying the algebraic tensor product
`QuantumInformation.QubitSpace n ⊗[ℂ] QuantumInformation.QubitSpace m` with `GridStateSpace n m`. -/
noncomputable def qubitTensorGridEquiv (n m : ℕ) :
    (QuantumInformation.QubitSpace n ⊗[ℂ] QuantumInformation.QubitSpace m) ≃ₗ[ℂ]
      GridStateSpace n m :=
  (TensorProduct.congr (qubitRegisterEquiv n).toLinearEquiv
    (qubitRegisterEquiv m).toLinearEquiv).trans (registerTensorGridEquiv n m)

/-- Under `qubitTensorGridEquiv`, the tensor product
`QuantumInformation.ket x ⊗ₜ QuantumInformation.ket y` maps to the 2D computational basis ket at
`(bitsFinEquiv n x, bitsFinEquiv m y)`. -/
@[simp, grind =]
theorem qubitTensorGridEquiv_tmul_ket (n m : ℕ) (x : Fin n → Bool) (y : Fin m → Bool) :
    qubitTensorGridEquiv n m (QuantumInformation.ket x ⊗ₜ[ℂ] QuantumInformation.ket y) =
      basisKet2D n m (QuantumInformation.bitsFinEquiv n x)
        (QuantumInformation.bitsFinEquiv m y) := by
  simp [qubitTensorGridEquiv]

/-- Canonical $\mathbb{C}$-linear isomorphism identifying the algebraic tensor product
`QuantumInformation.QubitSpace n ⊗[ℂ] QuantumInformation.QubitSpace m` with the flattened
$(n + m)$-qubit state space `FlatStateSpace n m`. -/
noncomputable def qubitTensorFlatEquiv (n m : ℕ) :
    (QuantumInformation.QubitSpace n ⊗[ℂ] QuantumInformation.QubitSpace m) ≃ₗ[ℂ]
      FlatStateSpace n m :=
  (qubitTensorGridEquiv n m).trans (gridFlatLinearIsometryEquiv n m).toLinearEquiv

/-! ### One-dimensional and two-dimensional Quantum Fourier Transform -/

/-- One-dimensional $n$-qubit Quantum Fourier Transform unitary on `RegisterSpace n`. -/
noncomputable def qft1D (n : ℕ) : RegisterSpace n ≃ₗᵢ[ℂ] RegisterSpace n :=
  QuantumQuery.qftUnitary (Nat.one_le_two_pow (n := n))

/-- Definitional identification of `qft1D` with `QuantumQuery.qftUnitary` at $M = 2^n$. -/
theorem qft1D_def (n : ℕ) : qft1D n = QuantumQuery.qftUnitary (Nat.one_le_two_pow (n := n)) := by
  rfl

private lemma qftPhase_two_pow_eq (n : ℕ) (k j : Fin (2 ^ n)) :
    QuantumQuery.qftPhase (2 ^ n) k.val j.val =
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (2 ^ n : ℂ)) := by
  rw [QuantumQuery.qftPhase_def]; congr 1; push_cast; ring

private lemma star_qftPhase_two_pow_eq (n : ℕ) (k j : Fin (2 ^ n)) :
    star (QuantumQuery.qftPhase (2 ^ n) k.val j.val) =
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (2 ^ n : ℂ)) := by
  rw [← QuantumQuery.qftPhase_neg_left, QuantumQuery.qftPhase_def]; congr 1; push_cast; ring

/-- Amplitude formula $(\mathrm{QFT}_n \psi)_j = 2^{-n/2} \sum_{k=0}^{2^n-1} \psi_k
\exp(2\pi i k j / 2^n)$ for the 1D Quantum Fourier Transform. -/
theorem qft1D_apply (n : ℕ) (ψ : RegisterSpace n) (j : Fin (2 ^ n)) :
    qft1D n ψ j =
      (1 / Real.sqrt (2 ^ n) : ℂ) *
        ∑ k : Fin (2 ^ n),
          ψ k *
            Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (2 ^ n : ℂ)) := by
  have h := QuantumQuery.qftUnitary_apply (Nat.one_le_two_pow (n := n)) ψ j
  rw [← qft1D_def] at h
  refine h.trans ?_
  congr 1
  · push_cast; rw [one_div]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [qftPhase_two_pow_eq, mul_comm]

/-- Amplitude formula $(\mathrm{QFT}_n^{-1} \psi)_k = 2^{-n/2} \sum_{j=0}^{2^n-1} \psi_j
\exp(-2\pi i k j / 2^n)$ for the inverse 1D Quantum Fourier Transform. -/
theorem qft1D_symm_apply (n : ℕ) (ψ : RegisterSpace n) (k : Fin (2 ^ n)) :
    (qft1D n).symm ψ k =
      (1 / Real.sqrt (2 ^ n) : ℂ) *
        ∑ j : Fin (2 ^ n),
          ψ j *
            Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (2 ^ n : ℂ)) := by
  have h := QuantumQuery.qftUnitary_symm_apply (Nat.one_le_two_pow (n := n)) ψ k
  rw [← qft1D_def] at h
  refine h.trans ?_
  congr 1
  · push_cast; rw [one_div]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [star_qftPhase_two_pow_eq, mul_comm]

/-- Action $\mathrm{QFT}_n |k\rangle = 2^{-n/2} \sum_{j=0}^{2^n-1} e^{2\pi i k j / 2^n} |j\rangle$
of the 1D Quantum Fourier Transform on a computational basis ket. -/
theorem qft1D_basisKet (n : ℕ) (k : Fin (2 ^ n)) :
    qft1D n (basisKet n k) =
      (1 / Real.sqrt (2 ^ n) : ℂ) •
        ∑ j : Fin (2 ^ n),
          Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (2 ^ n : ℂ)) •
            basisKet n j := by
  ext j
  rw [qft1D_apply]
  simp [Finset.sum_apply, basisKet_apply]

/-- The 1D Quantum Fourier Transform preserves Euclidean norm. -/
theorem norm_qft1D (n : ℕ) (ψ : RegisterSpace n) : ‖qft1D n ψ‖ = ‖ψ‖ := (qft1D n).norm_map ψ

/-- The 1D Quantum Fourier Transform preserves normalized quantum states. -/
theorem isNormalizedState_qft1D_iff (n : ℕ) (ψ : RegisterSpace n) :
    QuantumInformation.IsNormalizedState (qft1D n ψ) ↔
      QuantumInformation.IsNormalizedState ψ := by
  simp [QuantumInformation.isNormalizedState_iff]

/-- Partial QFT along the $x$-register (`Fin (2 ^ n)`) of `GridStateSpace n m`. -/
private noncomputable def qft2DX (n m : ℕ) : GridStateSpace n m ≃ₗᵢ[ℂ] GridStateSpace n m := by
  let slice (ψ : GridStateSpace n m) (j : Fin (2 ^ m)) : RegisterSpace n :=
    WithLp.toLp 2 (fun w ↦ ψ (w, j))
  have hslice_add : ∀ (ψ φ : GridStateSpace n m) (j : Fin (2 ^ m)),
      slice (ψ + φ) j = slice ψ j + slice φ j := fun ψ φ j ↦ by ext w; simp [slice]
  have hslice_smul : ∀ (c : ℂ) (ψ : GridStateSpace n m) (j : Fin (2 ^ m)),
      slice (c • ψ) j = c • slice ψ j := fun c ψ j ↦ by ext w; simp [slice]
  let fwd : GridStateSpace n m →ₗ[ℂ] GridStateSpace n m :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun p ↦ qft1D n (slice ψ p.2) p.1)
      map_add' := fun ψ φ ↦ by ext p; simp [hslice_add]
      map_smul' := fun c ψ ↦ by ext p; simp [hslice_smul] }
  let bwd : GridStateSpace n m →ₗ[ℂ] GridStateSpace n m :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun p ↦ (qft1D n).symm (slice ψ p.2) p.1)
      map_add' := fun ψ φ ↦ by ext p; simp [hslice_add]
      map_smul' := fun c ψ ↦ by ext p; simp [hslice_smul] }
  have hleft : Function.LeftInverse bwd fwd := fun ψ ↦ by
    ext ⟨w, j⟩
    have hcol : slice (fwd ψ) j = qft1D n (slice ψ j) := by ext k; rfl
    simp [bwd, hcol, slice]
  have hright : Function.RightInverse bwd fwd := fun ψ ↦ by
    ext ⟨k, j⟩
    have hcol : slice (bwd ψ) j = (qft1D n).symm (slice ψ j) := by ext w; rfl
    simp [fwd, hcol, slice]
  refine { toLinearEquiv := LinearEquiv.mk fwd bwd hleft hright, norm_map' := fun ψ ↦ ?_ }
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_gridState, norm_sq_gridState]
  calc ∑ k : Fin (2 ^ n), ∑ j : Fin (2 ^ m), ‖qft1D n (slice ψ j) k‖ ^ 2
      = ∑ j : Fin (2 ^ m), ∑ k : Fin (2 ^ n), ‖qft1D n (slice ψ j) k‖ ^ 2 := Finset.sum_comm
    _ = ∑ j : Fin (2 ^ m), ‖qft1D n (slice ψ j)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ (EuclideanSpace.norm_sq_eq _).symm
    _ = ∑ j : Fin (2 ^ m), ‖slice ψ j‖ ^ 2 := by simp
    _ = ∑ j : Fin (2 ^ m), ∑ w : Fin (2 ^ n), ‖ψ (w, j)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ EuclideanSpace.norm_sq_eq _
    _ = ∑ w : Fin (2 ^ n), ∑ j : Fin (2 ^ m), ‖ψ (w, j)‖ ^ 2 := Finset.sum_comm

/-- Partial QFT along the $y$-register (`Fin (2 ^ m)`) of `GridStateSpace n m`. -/
private noncomputable def qft2DY (n m : ℕ) : GridStateSpace n m ≃ₗᵢ[ℂ] GridStateSpace n m := by
  let slice (ψ : GridStateSpace n m) (k : Fin (2 ^ n)) : RegisterSpace m :=
    WithLp.toLp 2 (fun j ↦ ψ (k, j))
  have hslice_add : ∀ (ψ φ : GridStateSpace n m) (k : Fin (2 ^ n)),
      slice (ψ + φ) k = slice ψ k + slice φ k := fun ψ φ k ↦ by ext j; simp [slice]
  have hslice_smul : ∀ (c : ℂ) (ψ : GridStateSpace n m) (k : Fin (2 ^ n)),
      slice (c • ψ) k = c • slice ψ k := fun c ψ k ↦ by ext j; simp [slice]
  let fwd : GridStateSpace n m →ₗ[ℂ] GridStateSpace n m :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun p ↦ qft1D m (slice ψ p.1) p.2)
      map_add' := fun ψ φ ↦ by ext p; simp [hslice_add]
      map_smul' := fun c ψ ↦ by ext p; simp [hslice_smul] }
  let bwd : GridStateSpace n m →ₗ[ℂ] GridStateSpace n m :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun p ↦ (qft1D m).symm (slice ψ p.1) p.2)
      map_add' := fun ψ φ ↦ by ext p; simp [hslice_add]
      map_smul' := fun c ψ ↦ by ext p; simp [hslice_smul] }
  have hleft : Function.LeftInverse bwd fwd := fun ψ ↦ by
    ext ⟨k, j⟩
    have hrow : slice (fwd ψ) k = qft1D m (slice ψ k) := by ext l; rfl
    simp [bwd, hrow, slice]
  have hright : Function.RightInverse bwd fwd := fun ψ ↦ by
    ext ⟨k, l⟩
    have hrow : slice (bwd ψ) k = (qft1D m).symm (slice ψ k) := by ext j; rfl
    simp [fwd, hrow, slice]
  refine { toLinearEquiv := LinearEquiv.mk fwd bwd hleft hright, norm_map' := fun ψ ↦ ?_ }
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_gridState, norm_sq_gridState]
  calc ∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m), ‖qft1D m (slice ψ k) l‖ ^ 2
      = ∑ k : Fin (2 ^ n), ‖qft1D m (slice ψ k)‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ (EuclideanSpace.norm_sq_eq _).symm
    _ = ∑ k : Fin (2 ^ n), ‖slice ψ k‖ ^ 2 := by simp
    _ = ∑ k : Fin (2 ^ n), ∑ j : Fin (2 ^ m), ‖ψ (k, j)‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ EuclideanSpace.norm_sq_eq _

/-- Two-dimensional Quantum Fourier Transform unitary on `GridStateSpace n m`, applying the
$n$-qubit QFT along the $x$-register followed by the $m$-qubit QFT along the $y$-register. -/
noncomputable def qft2D (n m : ℕ) : GridStateSpace n m ≃ₗᵢ[ℂ] GridStateSpace n m :=
  (qft2DX n m).trans (qft2DY n m)

private lemma inv_sqrt_two_pow_mul (n m : ℕ) :
    (1 / Real.sqrt (2 ^ m) : ℂ) * (1 / Real.sqrt (2 ^ n) : ℂ) =
      (1 / Real.sqrt (2 ^ (n + m)) : ℂ) := by
  have hreal :
      (1 / Real.sqrt ((2 : ℝ) ^ m)) * (1 / Real.sqrt ((2 : ℝ) ^ n)) =
        1 / Real.sqrt ((2 : ℝ) ^ (n + m)) := by
    rw [one_div_mul_one_div, ← Real.sqrt_mul (by positivity), ← pow_add, add_comm m n]
  exact_mod_cast hreal

/-- Explicit 2D discrete Fourier transform amplitude formula
$\tilde{\psi}_{kl} = 2^{-(n+m)/2} \sum_{w=0}^{2^n-1} \sum_{j=0}^{2^m-1} \psi_{wj}
e^{2\pi i w k / 2^n} e^{2\pi i j l / 2^m}$ for `qft2D`. -/
theorem qft2D_apply (n m : ℕ) (ψ : GridStateSpace n m) (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    qft2D n m ψ p =
      (1 / Real.sqrt (2 ^ (n + m)) : ℂ) *
        ∑ w : Fin (2 ^ n), ∑ j : Fin (2 ^ m),
          ψ (w, j) *
            Complex.exp (2 * Real.pi * Complex.I * ((w.val : ℂ) * (p.1.val : ℂ) / (2 ^ n : ℂ))) *
            Complex.exp
              (2 * Real.pi * Complex.I * ((j.val : ℂ) * (p.2.val : ℂ) / (2 ^ m : ℂ))) := by
  rcases p with ⟨k, l⟩
  change qft1D m (WithLp.toLp 2 (fun j ↦ qft2DX n m ψ (k, j))) l = _
  rw [qft1D_apply]
  have hsum :
      (∑ j : Fin (2 ^ m),
        (WithLp.toLp 2 (fun j ↦ qft2DX n m ψ (k, j)) : RegisterSpace m) j *
          Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ))) =
      (1 / Real.sqrt (2 ^ n) : ℂ) *
        ∑ w : Fin (2 ^ n), ∑ j : Fin (2 ^ m),
          ψ (w, j) *
            Complex.exp (2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ))) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (WithLp.toLp 2 (fun j ↦ qft2DX n m ψ (k, j)) : RegisterSpace m) j =
        qft1D n (WithLp.toLp 2 (fun w ↦ ψ (w, j))) k := rfl
    rw [hj, qft1D_apply, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hexp₁ : 2 * Real.pi * Complex.I * (w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ) =
        2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ)) := by ring
    have hexp₂ : 2 * Real.pi * Complex.I * (j.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ) =
        2 * Real.pi * Complex.I * ((j.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ)) := by ring
    rw [hexp₁, hexp₂]
  rw [hsum, ← mul_assoc, inv_sqrt_two_pow_mul]

/-- Inverse 2D Quantum Fourier Transform amplitude formula with negative Fourier phases. -/
theorem qft2D_symm_apply (n m : ℕ) (ψ : GridStateSpace n m) (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    (qft2D n m).symm ψ p =
      (1 / Real.sqrt (2 ^ (n + m)) : ℂ) *
        ∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m),
          ψ (k, l) *
            Complex.exp (-2 * Real.pi * Complex.I * ((p.1.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ))) *
            Complex.exp
              (-2 * Real.pi * Complex.I * ((p.2.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ))) := by
  rcases p with ⟨w, j⟩
  change (qft1D n).symm (WithLp.toLp 2 (fun k ↦ (qft2DY n m).symm ψ (k, j))) w = _
  rw [qft1D_symm_apply]
  have hsum :
      (∑ k : Fin (2 ^ n),
        (WithLp.toLp 2 (fun k ↦ (qft2DY n m).symm ψ (k, j)) : RegisterSpace n) k *
          Complex.exp (-2 * Real.pi * Complex.I * (w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ))) =
      (1 / Real.sqrt (2 ^ m) : ℂ) *
        ∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m),
          ψ (k, l) *
            Complex.exp (-2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * ((j.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (WithLp.toLp 2 (fun k ↦ (qft2DY n m).symm ψ (k, j)) : RegisterSpace n) k =
        (qft1D m).symm (WithLp.toLp 2 (fun l ↦ ψ (k, l))) j := rfl
    rw [hk, qft1D_symm_apply, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hexp₁ : -2 * Real.pi * Complex.I * (w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ) =
        -2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ)) := by ring
    have hexp₂ : -2 * Real.pi * Complex.I * (j.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ) =
        -2 * Real.pi * Complex.I * ((j.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ)) := by ring
    rw [hexp₁, hexp₂]
    change ψ (k, l) * _ * _ = ψ (k, l) * _ * _
    ring
  rw [hsum, ← mul_assoc, mul_comm (1 / Real.sqrt (2 ^ n) : ℂ), inv_sqrt_two_pow_mul]

/-- Expansion $|\tilde{\psi}\rangle = \sum_{k=0}^{2^n-1} \sum_{l=0}^{2^m-1} \tilde{\psi}_{kl}
|k, l\rangle$ of the 2D Quantum Fourier Transform output state in the computational basis. -/
theorem qft2D_eq_sum_basisKet2D (n m : ℕ) (ψ : GridStateSpace n m) :
    qft2D n m ψ = ∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m), qft2D n m ψ (k, l) • basisKet2D n m k l :=
  gridState_eq_sum_basisKet2D (qft2D n m ψ)

/-- On pure tensor states $u \otimes v$, `qft2D` factors into `qft1D n u ⊗ₜ qft1D m v`. -/
theorem qft2D_tmul (n m : ℕ) (u : RegisterSpace n) (v : RegisterSpace m) :
    qft2D n m (registerTensorGridEquiv n m (u ⊗ₜ[ℂ] v)) =
      registerTensorGridEquiv n m (qft1D n u ⊗ₜ[ℂ] qft1D m v) := by
  ext ⟨k, l⟩
  rw [registerTensorGridEquiv_tmul_apply]
  change qft1D m
    (WithLp.toLp 2 (fun j ↦ qft2DX n m (registerTensorGridEquiv n m (u ⊗ₜ[ℂ] v)) (k, j))) l = _
  have hx : ∀ j : Fin (2 ^ m),
      qft2DX n m (registerTensorGridEquiv n m (u ⊗ₜ[ℂ] v)) (k, j) = v j * qft1D n u k := by
    intro j
    have hslice : WithLp.toLp 2 (fun w ↦ registerTensorGridEquiv n m (u ⊗ₜ[ℂ] v) (w, j)) =
        v j • u := by ext w; simp [registerTensorGridEquiv_tmul_apply, mul_comm]
    change qft1D n (WithLp.toLp 2 (fun w ↦ registerTensorGridEquiv n m (u ⊗ₜ[ℂ] v) (w, j))) k = _
    rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul]
  have hrow : WithLp.toLp 2
      (fun j ↦ qft2DX n m (registerTensorGridEquiv n m (u ⊗ₜ[ℂ] v)) (k, j)) =
        (qft1D n u k) • v := by ext j; simp [hx, mul_comm]
  rw [hrow, map_smul, PiLp.smul_apply, smul_eq_mul]

/-- Tensor-product factorization $|\tilde{\psi}\rangle = (\mathrm{QFT}_n \otimes \mathrm{QFT}_m)
|\psi\rangle$ on the full tensor product $\mathcal{H}_x \otimes_{\mathbb{C}} \mathcal{H}_y$. -/
theorem qft2D_comp_registerTensorGridEquiv (n m : ℕ)
    (t : RegisterSpace n ⊗[ℂ] RegisterSpace m) :
    qft2D n m (registerTensorGridEquiv n m t) =
      registerTensorGridEquiv n m
        (TensorProduct.map (qft1D n).toLinearMap (qft1D m).toLinearMap t) := by
  let lhs : (RegisterSpace n ⊗[ℂ] RegisterSpace m) →ₗ[ℂ] GridStateSpace n m :=
    (qft2D n m).toLinearMap.comp (registerTensorGridEquiv n m).toLinearMap
  let rhs : (RegisterSpace n ⊗[ℂ] RegisterSpace m) →ₗ[ℂ] GridStateSpace n m :=
    (registerTensorGridEquiv n m).toLinearMap.comp
      (TensorProduct.map (qft1D n).toLinearMap (qft1D m).toLinearMap)
  have heq : lhs = rhs := TensorProduct.ext' fun u v ↦ qft2D_tmul n m u v
  exact DFunLike.congr_fun heq t

/-- Action of `qft2D` on a computational basis ket $|w, j\rangle$ factors as the tensor product
of `qft1D` on $|w\rangle$ and $|j\rangle$. -/
theorem qft2D_basisKet2D (n m : ℕ) (w : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    qft2D n m (basisKet2D n m w j) =
      registerTensorGridEquiv n m (qft1D n (basisKet n w) ⊗ₜ[ℂ] qft1D m (basisKet m j)) := by
  rw [← registerTensorGridEquiv_tmul_basisKet, qft2D_tmul]

/-- Unitarity of `qft2D`: Euclidean norm is preserved on `GridStateSpace n m`. -/
theorem norm_qft2D (n m : ℕ) (ψ : GridStateSpace n m) : ‖qft2D n m ψ‖ = ‖ψ‖ :=
  (qft2D n m).norm_map ψ

/-- A state on `GridStateSpace n m` is normalized after `qft2D` if and only if it is normalized
before `qft2D`. -/
theorem isNormalizedState_qft2D_iff (n m : ℕ) (ψ : GridStateSpace n m) :
    QuantumInformation.IsNormalizedState (qft2D n m ψ) ↔
      QuantumInformation.IsNormalizedState ψ := by
  simp [QuantumInformation.isNormalizedState_iff]

end Papers.arxiv_2506_07743
