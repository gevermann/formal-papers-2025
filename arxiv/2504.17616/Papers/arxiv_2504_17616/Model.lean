module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Akin, "One-dimensional $q$-state
   modified Potts model and its thermodynamic functions", arXiv:2504.17616 (v1),
   https://arxiv.org/abs/2504.17616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import PaperLib.Dynamics.ThermodynamicFormalism.TransferOperator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# 1D $q$-State Modified Potts Model: Hamiltonian, Partition Functions, and Transfer Matrix

This module formalizes Section 2 of Hasan Akın,
*One-dimensional $q$-state modified Potts model and its thermodynamic functions*
(`arXiv:2504.17616v1`), defining the pair interaction $\cos(\pi \delta_{\sigma_1, \sigma_2})$,
the Hamiltonian `hamiltonian`, the rescaled finite-chain interaction energy `interactionEnergy`,
the periodic-boundary partition function `periodicPartitionFn`, the transfer matrix
`transferMatrix`, and the open-chain partial partition function recursion `partialPartitionVec`.

## Main declarations

- `Papers.arxiv_2504_17616.pairCosDelta`: nearest-neighbor interaction
  $\cos(\pi \delta_{\sigma_1, \sigma_2})$ on `Fin q`.
- `Papers.arxiv_2504_17616.hamiltonian`,
  `Papers.arxiv_2504_17616.interactionEnergy`: periodic 1D chain Hamiltonians (`HAM-1` and
  `Interac-Ener`) and their exact field-rescaling identity `interactionEnergy_eq_hamiltonian`.
- `Papers.arxiv_2504_17616.boltzmannWeight`,
  `Papers.arxiv_2504_17616.periodicPartitionFn`: Boltzmann weight and periodic partition
  function (`PF-1`, `Tot-PF-2`), bridged to `MeasureTheory.gibbsPartition`.
- `Papers.arxiv_2504_17616.transferMatrix`,
  `Papers.arxiv_2504_17616.transferMatrix_eq_ruelleMatrix`: $q \times q$ symmetric transfer
  matrix (`Matrix1`), bridged to `Matrix.ruelleMatrix`.
- `Papers.arxiv_2504_17616.periodicPartitionFn_eq_trace_pow`: trace identity
  $Z^{(N)} = \mathrm{Tr}((\mathbf{M}^{(q)})^N)$ for $N \ge 1$.
- `Papers.arxiv_2504_17616.partialPartitionVec`,
  `Papers.arxiv_2504_17616.openPartitionFn`: partial partition function recursion (`PPF-1`) and
  open-chain total partition function (`Matrix.ruellePartitionFunction` bridge), together with the
  finite-$N$ discrepancy `periodicPartitionFn_one_ne_openPartitionFn`.

## Source correspondence

Corresponds to `Modified-Potts-Model-JSTAT.tex`, Section 2:
- `\eqref{HAM-1}`: `hamiltonian`.
- `\eqref{Interac-Ener}`: `interactionEnergy`, `interactionEnergy_eq_hamiltonian`.
- `\eqref{PF-1}`, `\eqref{Tot-PF-2}`: `boltzmannWeight`, `periodicPartitionFn`,
  `periodicPartitionFn_eq_gibbsPartition`, `periodicPartitionFn_eq_trace_pow`.
- `\eqref{PPF-1}`: `partialPartitionVec`, `partialPartitionVec_succ`,
  `partialPartitionVec_succ_apply`.
- `\eqref{Matrix1}`: `transferMatrix`, `transferMatrix_apply_eq`, `transferMatrix_apply_ne`.

## Formalization Notes

See `README.md#formalization-notes`: `\eqref{Tot-PF-2}` equates the periodic-boundary
partition function `periodicPartitionFn` with the sum of open-chain partial partition functions
`openPartitionFn`, which differ for finite $N \ge 1$ when $q \ge 2$
(`periodicPartitionFn_one_ne_openPartitionFn`), while sharing the same bulk free-energy limit.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17616

open MeasureTheory
open scoped Matrix

/-! ### 1. Spin States and Nearest-Neighbor Pair Interaction -/

section PairInteraction

/-- Cyclic next-neighbor index on a periodic chain of `N` sites (`σ_{N+1} = σ_1`). -/
def cyclicNext {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.1 + 1) % N, Nat.mod_lt _ i.pos⟩

/-- Definitional unfolding of `cyclicNext`. -/
lemma cyclicNext_def {N : ℕ} (i : Fin N) :
    cyclicNext i = ⟨(i.1 + 1) % N, Nat.mod_lt _ i.pos⟩ := by rfl

/-- Coordinate value of `cyclicNext i`. -/
@[simp, grind =]
theorem val_cyclicNext {N : ℕ} (i : Fin N) : (cyclicNext i).1 = (i.1 + 1) % N := by rfl

/-- When `[NeZero N]`, `cyclicNext i` agrees with `i + 1` in `Fin N`. -/
theorem cyclicNext_eq_add_one {N : ℕ} [NeZero N] (i : Fin N) : cyclicNext i = i + 1 := by
  ext
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    cases m with
    | zero =>
      fin_cases i
      simp [cyclicNext_def]
    | succ k =>
      simp [cyclicNext_def, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 2)]

/-- The modified Potts nearest-neighbor interaction factor
$\cos(\pi \delta_{a, b})$ on `Fin q`, evaluating to `-1` when `a = b` and `1` when `a ≠ b`. -/
def pairCosDelta {q : ℕ} (a b : Fin q) : ℝ :=
  Real.cos (Real.pi * if a = b then 1 else 0)

/-- Definitional unfolding of `pairCosDelta`. -/
lemma pairCosDelta_def {q : ℕ} (a b : Fin q) :
    pairCosDelta a b = Real.cos (Real.pi * if a = b then 1 else 0) := by rfl

/-- When adjacent spins agree, `pairCosDelta a a = -1`. -/
@[simp, grind =]
theorem pairCosDelta_self {q : ℕ} (a : Fin q) : pairCosDelta a a = -1 := by
  simp [pairCosDelta_def]

/-- When adjacent spins differ, `pairCosDelta a b = 1`. -/
@[simp]
theorem pairCosDelta_of_ne {q : ℕ} {a b : Fin q} (hab : a ≠ b) : pairCosDelta a b = 1 := by
  simp [pairCosDelta_def, hab]

/-- Symmetry of `pairCosDelta` in its two spin arguments. -/
theorem pairCosDelta_comm {q : ℕ} (a b : Fin q) : pairCosDelta a b = pairCosDelta b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · simp [hab, Ne.symm hab]

/-- Case characterization of `J * pairCosDelta a b` matching Section 2. -/
theorem mul_pairCosDelta_eq_ite {q : ℕ} (J : ℝ) (a b : Fin q) :
    J * pairCosDelta a b = if a = b then -J else J := by
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

end PairInteraction

/-! ### 2. Hamiltonians, Interaction Energy, and Partition Function -/

section PartitionFunction

/-- The modified Potts Hamiltonian (`HAM-1`) on a periodic 1D chain of length `N` with couplings
`J` and `h`. -/
def hamiltonian {q N : ℕ} (h J : ℝ) (σ : Fin N → Fin q) : ℝ :=
  -J * (∑ i : Fin N, pairCosDelta (σ i) (σ (cyclicNext i))) -
    h * (∑ i : Fin N, pairCosDelta (σ i) (σ (cyclicNext i)))

/-- Definitional unfolding of `hamiltonian`. -/
lemma hamiltonian_def {q N : ℕ} (h J : ℝ) (σ : Fin N → Fin q) :
    hamiltonian h J σ =
      -J * (∑ i : Fin N, pairCosDelta (σ i) (σ (cyclicNext i))) -
        h * (∑ i : Fin N, pairCosDelta (σ i) (σ (cyclicNext i))) := by rfl

/-- The finite-chain interaction energy `E^{(N)}` (`Interac-Ener`) at inverse temperature `β`,
using the rescaled external field coefficient `h / β`. -/
def interactionEnergy {q N : ℕ} (β h J : ℝ) (σ : Fin N → Fin q) : ℝ :=
  -J * (∑ i : Fin N, pairCosDelta (σ i) (σ (cyclicNext i))) -
    (h / β) * (∑ i : Fin N, pairCosDelta (σ i) (σ (cyclicNext i)))

/-- Definitional unfolding of `interactionEnergy`. -/
lemma interactionEnergy_def {q N : ℕ} (β h J : ℝ) (σ : Fin N → Fin q) :
    interactionEnergy β h J σ =
      -J * (∑ i : Fin N, pairCosDelta (σ i) (σ (cyclicNext i))) -
        (h / β) * (∑ i : Fin N, pairCosDelta (σ i) (σ (cyclicNext i))) := by rfl

/-- `interactionEnergy β h J` equals `hamiltonian (h / β) J`. -/
theorem interactionEnergy_eq_hamiltonian {q N : ℕ} (β h J : ℝ) (σ : Fin N → Fin q) :
    interactionEnergy β h J σ = hamiltonian (h / β) J σ := by rfl

/-- For `β ≠ 0`, `β ≠ 1`, `h ≠ 0`, `1 ≤ q`, and `1 ≤ N`, the unrescaled `hamiltonian h J`
differs from `interactionEnergy β h J` on the uniform configuration. -/
theorem hamiltonian_ne_interactionEnergy_const {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) {h : ℝ} (hh : h ≠ 0) (J : ℝ) :
    let σ : Fin N → Fin q := fun _ ↦ ⟨0, hq⟩
    hamiltonian h J σ ≠ interactionEnergy β h J σ := by
  intro σ heq
  have hsum : ∑ i : Fin N, pairCosDelta (σ i) (σ (cyclicNext i)) = -(N : ℝ) := by
    simp [σ]
  rw [hamiltonian_def, interactionEnergy_def, hsum] at heq
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : h / β = h := by
    apply mul_right_cancel₀ hN0
    linarith
  rw [div_eq_iff hβ0] at hdiv
  have h1 : h * 1 = h * β := by linarith
  exact hβ1 (mul_left_cancel₀ hh h1).symm

/-- The periodic Boltzmann weight $\exp((\beta J + h) \sum_{i=1}^N \cos(\pi \delta_{\sigma_i,
\sigma_{i+1}}))$ of a spin configuration `σ : Fin N → Fin q`. -/
def boltzmannWeight {q N : ℕ} (β h J : ℝ) (σ : Fin N → Fin q) : ℝ :=
  Real.exp ((β * J + h) * ∑ i : Fin N, pairCosDelta (σ i) (σ (cyclicNext i)))

/-- Definitional unfolding of `boltzmannWeight`. -/
lemma boltzmannWeight_def {q N : ℕ} (β h J : ℝ) (σ : Fin N → Fin q) :
    boltzmannWeight β h J σ =
      Real.exp ((β * J + h) * ∑ i : Fin N, pairCosDelta (σ i) (σ (cyclicNext i))) := by rfl

/-- Strict positivity of `boltzmannWeight`. -/
theorem boltzmannWeight_pos {q N : ℕ} (β h J : ℝ) (σ : Fin N → Fin q) :
    0 < boltzmannWeight β h J σ := by
  rw [boltzmannWeight_def]
  exact Real.exp_pos _

/-- For `β ≠ 0`, `boltzmannWeight β h J σ` equals `Real.exp (-(β * interactionEnergy β h J σ))`
(`PF-1`). -/
theorem boltzmannWeight_eq_exp_neg_mul_interactionEnergy {q N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (h J : ℝ) (σ : Fin N → Fin q) :
    boltzmannWeight β h J σ = Real.exp (-(β * interactionEnergy β h J σ)) := by
  rw [boltzmannWeight_def, interactionEnergy_def]
  congr 1
  field_simp [hβ]
  ring

/-- The total partition function `Z^{(N)}(β, h, J)` on a periodic 1D chain of `N` sites with `q`
spin states (`PF-1`, `Tot-PF-2`). -/
def periodicPartitionFn (q N : ℕ) (β h J : ℝ) : ℝ :=
  ∑ σ : Fin N → Fin q, boltzmannWeight β h J σ

/-- Definitional unfolding of `periodicPartitionFn`. -/
lemma periodicPartitionFn_def (q N : ℕ) (β h J : ℝ) :
    periodicPartitionFn q N β h J = ∑ σ : Fin N → Fin q, boltzmannWeight β h J σ := by rfl

/-- When `1 ≤ q`, `periodicPartitionFn q N β h J` is strictly positive. -/
theorem periodicPartitionFn_pos {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (β h J : ℝ) :
    0 < periodicPartitionFn q N β h J := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [periodicPartitionFn_def]
  exact Finset.sum_pos (fun σ _ ↦ boltzmannWeight_pos β h J σ) Finset.univ_nonempty

/-- For `β ≠ 0`, `periodicPartitionFn` equals `MeasureTheory.gibbsPartition Measure.count β`
applied to `interactionEnergy`. -/
theorem periodicPartitionFn_eq_gibbsPartition (q N : ℕ) {β : ℝ} (hβ : β ≠ 0) (h J : ℝ) :
    periodicPartitionFn q N β h J =
      MeasureTheory.gibbsPartition Measure.count β (@interactionEnergy q N β h J) := by
  rw [periodicPartitionFn_def, MeasureTheory.gibbsPartition_def, MeasureTheory.integral_count]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact boltzmannWeight_eq_exp_neg_mul_interactionEnergy hβ h J σ

end PartitionFunction

/-! ### 3. Transfer Matrix and Trace Representation -/

section TransferMatrix

/-- Pair potential $\varphi(a, b) = (\beta J + h) \cos(\pi \delta_{a, b})$ on `Fin q × Fin q`. -/
def pairPotential (q : ℕ) (β h J : ℝ) : Fin q × Fin q → ℝ :=
  fun p ↦ (β * J + h) * pairCosDelta p.1 p.2

/-- Definitional unfolding of `pairPotential`. -/
lemma pairPotential_def (q : ℕ) (β h J : ℝ) (p : Fin q × Fin q) :
    pairPotential q β h J p = (β * J + h) * pairCosDelta p.1 p.2 := by rfl

/-- The `q × q` all-ones adjacency matrix on `Fin q`. -/
def onesMatrix (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `onesMatrix`. -/
lemma onesMatrix_def (q : ℕ) : onesMatrix q = Matrix.of fun _ _ : Fin q ↦ (1 : ℝ) := by rfl

/-- Entrywise evaluation of `onesMatrix`. -/
@[simp, grind =]
theorem onesMatrix_apply (q : ℕ) (a b : Fin q) : onesMatrix q a b = 1 := by rfl

/-- The $q \times q$ transfer matrix $\mathbf{M}^{(q)}$ (`Matrix1`) with entries
$\exp((\beta J + h)\cos(\pi \delta_{a, b}))$. -/
def transferMatrix (q : ℕ) (β h J : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b ↦ Real.exp (pairPotential q β h J (a, b))

/-- Definitional unfolding of `transferMatrix`. -/
lemma transferMatrix_def (q : ℕ) (β h J : ℝ) :
    transferMatrix q β h J = Matrix.of fun a b ↦ Real.exp (pairPotential q β h J (a, b)) := by rfl

/-- Entrywise evaluation of `transferMatrix`. -/
@[simp, grind =]
theorem transferMatrix_apply (q : ℕ) (β h J : ℝ) (a b : Fin q) :
    transferMatrix q β h J a b = Real.exp ((β * J + h) * pairCosDelta a b) := by rfl

/-- Diagonal entries of `transferMatrix` equal $\exp(-h - J \beta)$. -/
theorem transferMatrix_apply_eq (q : ℕ) (β h J : ℝ) {a b : Fin q} (hab : a = b) :
    transferMatrix q β h J a b = Real.exp (-h - J * β) := by
  subst hab
  rw [transferMatrix_apply, pairCosDelta_self]
  congr 1
  ring

/-- Off-diagonal entries of `transferMatrix` equal $\exp(h + J \beta)$. -/
theorem transferMatrix_apply_ne (q : ℕ) (β h J : ℝ) {a b : Fin q} (hab : a ≠ b) :
    transferMatrix q β h J a b = Real.exp (h + J * β) := by
  rw [transferMatrix_apply, pairCosDelta_of_ne hab]
  congr 1
  ring

/-- `transferMatrix` is the Ruelle transfer matrix of `onesMatrix q` with potential
`pairPotential q β h J`. -/
theorem transferMatrix_eq_ruelleMatrix (q : ℕ) (β h J : ℝ) :
    transferMatrix q β h J = Matrix.ruelleMatrix (onesMatrix q) (pairPotential q β h J) := by
  ext a b
  simp [Matrix.ruelleMatrix_apply, onesMatrix_apply, pairPotential_def]

/-- `transferMatrix` is symmetric (`(M)ᵀ = M`). -/
theorem isSymm_transferMatrix (q : ℕ) (β h J : ℝ) : (transferMatrix q β h J).IsSymm := by
  ext a b
  simp [Matrix.transpose_apply, transferMatrix_apply, pairCosDelta_comm]

/-- `transferMatrix` is real Hermitian (`Mᴴ = M`). -/
theorem isHermitian_transferMatrix (q : ℕ) (β h J : ℝ) :
    (transferMatrix q β h J).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_transferMatrix q β h J)

/-- Every entry of `transferMatrix` is strictly positive. -/
theorem transferMatrix_pos (q : ℕ) (β h J : ℝ) (a b : Fin q) :
    0 < transferMatrix q β h J a b := by
  rw [transferMatrix_apply]
  exact Real.exp_pos _

private theorem pow_succ_apply_eq_sum_prod {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) :
    ∀ (m : ℕ) (i j : α),
      (A ^ (m + 1)) i j =
        ∑ τ : Fin m → α,
          ∏ k : Fin (m + 1),
            A (Fin.cons (α := fun _ ↦ α) i τ k)
              (Fin.snoc (α := fun _ ↦ α) τ j k)
  | 0, i, j => by
    rw [pow_one, Fintype.sum_unique, Fin.prod_univ_one]
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [Fin.cons_zero, h0, Fin.snoc_last]
  | m + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    trans ∑ x : α,
      (∑ τ : Fin m → α,
        ∏ k : Fin (m + 1),
          A (Fin.cons (α := fun _ ↦ α) i τ k) (Fin.snoc (α := fun _ ↦ α) τ x k)) * A x j
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ_apply_eq_sum_prod A m i x]
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      let e : ((Fin m → α) × α) ≃ (Fin (m + 1) → α) :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ α) p.1 p.2
          invFun := fun σ ↦ (Fin.init σ, σ (Fin.last m))
          left_inv := fun p ↦ by
            ext <;> simp [Fin.init, Fin.snoc_castSucc, Fin.snoc_last]
          right_inv := fun σ ↦ Fin.snoc_init_self σ }
      refine Fintype.sum_equiv e _ _ fun p ↦ ?_
      dsimp [e]
      conv_rhs => rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have h1 :
            Fin.cons (α := fun _ ↦ α) i (Fin.snoc (α := fun _ ↦ α) p.1 p.2) k.castSucc =
              Fin.cons (α := fun _ ↦ α) i p.1 k := by
          cases k using Fin.cases with
          | zero => simp
          | succ k₀ =>
            simp only [Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
        have h2 :
            Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) p.1 p.2) j k.castSucc =
              Fin.snoc (α := fun _ ↦ α) p.1 p.2 k := by
          simp [Fin.snoc_castSucc]
        rw [h1, h2]
      · simp [Fin.snoc_last]

private theorem trace_pow_succ_eq_sum_prod {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (m : ℕ) :
    (A ^ (m + 1)).trace =
      ∑ σ : Fin (m + 1) → α, ∏ k : Fin (m + 1), A (σ k) (σ (cyclicNext k)) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, pow_succ_apply_eq_sum_prod A m]
  let e : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) :=
    { toFun := fun p ↦ Fin.cons (α := fun _ ↦ α) p.1 p.2
      invFun := fun σ ↦ (σ 0, Fin.tail σ)
      left_inv := fun p ↦ by
        ext <;> simp [Fin.tail]
      right_inv := fun σ ↦ Fin.cons_self_tail σ }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  dsimp [e]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hnext :
      Fin.snoc (α := fun _ ↦ α) p.2 p.1 k =
        Fin.cons (α := fun _ ↦ α) p.1 p.2 (cyclicNext k) := by
    cases k using Fin.lastCases with
    | last =>
      have hlast : cyclicNext (Fin.last m : Fin (m + 1)) = 0 := by
        ext
        simp [cyclicNext_def]
      rw [hlast, Fin.cons_zero, Fin.snoc_last]
    | cast k₀ =>
      have hadd : cyclicNext k₀.castSucc = k₀.succ := by
        ext
        simp [cyclicNext_def, Nat.mod_eq_of_lt (by omega : k₀.1 + 1 < m + 1)]
      rw [hadd, Fin.cons_succ, Fin.snoc_castSucc]
  rw [hnext]

/-- For `N ≥ 1`, the periodic-boundary partition function `periodicPartitionFn q N β h J` equals
$\mathrm{Tr}((\mathbf{M}^{(q)})^N)$ (lines 293–297 and Section 3). -/
theorem periodicPartitionFn_eq_trace_pow (q : ℕ) {N : ℕ} (hN : 1 ≤ N) (β h J : ℝ) :
    periodicPartitionFn q N β h J = ((transferMatrix q β h J) ^ N).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [trace_pow_succ_eq_sum_prod, periodicPartitionFn_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [boltzmannWeight_def, Finset.mul_sum, Real.exp_sum]
  rfl

end TransferMatrix

/-! ### 4. Partial Partition Function Recursion and Open-Chain Sum (`PPF-1`, `Tot-PF-2`) -/

section PartialPartition

/-- The partial partition function vector $Z^{(N)}(\beta, h, J) = (\mathbf{M}^{(q)})^N v_0$
obtained by iterating the recurrence (`PPF-1`) from a boundary-site vector `v₀ : Fin q → ℝ`. -/
def partialPartitionVec (q : ℕ) (β h J : ℝ) (v₀ : Fin q → ℝ) (N : ℕ) : Fin q → ℝ :=
  (transferMatrix q β h J ^ N) *ᵥ v₀

/-- Definitional unfolding of `partialPartitionVec`. -/
lemma partialPartitionVec_def (q : ℕ) (β h J : ℝ) (v₀ : Fin q → ℝ) (N : ℕ) :
    partialPartitionVec q β h J v₀ N = (transferMatrix q β h J ^ N) *ᵥ v₀ := by rfl

/-- Base case `N = 0` of `partialPartitionVec`. -/
@[simp, grind =]
theorem partialPartitionVec_zero (q : ℕ) (β h J : ℝ) (v₀ : Fin q → ℝ) :
    partialPartitionVec q β h J v₀ 0 = v₀ := by
  simp [partialPartitionVec_def]

/-- Matrix-vector step relation $Z^{(N+1)} = \mathbf{M}^{(q)} Z^{(N)}$ (`PPF-1`). -/
theorem partialPartitionVec_succ (q : ℕ) (β h J : ℝ) (v₀ : Fin q → ℝ) (N : ℕ) :
    partialPartitionVec q β h J v₀ (N + 1) =
      transferMatrix q β h J *ᵥ partialPartitionVec q β h J v₀ N := by
  rw [partialPartitionVec_def, pow_succ', ← Matrix.mulVec_mulVec, partialPartitionVec_def]

/-- Coordinatewise recurrence relation (`PPF-1`):
$Z_x^{(N+1)} = \sum_y \exp(\beta J \cos(\pi \delta_{x, y}) + h \cos(\pi \delta_{x, y})) Z_y^{(N)}$.
-/
theorem partialPartitionVec_succ_apply (q : ℕ) (β h J : ℝ) (v₀ : Fin q → ℝ) (N : ℕ)
    (x : Fin q) :
    partialPartitionVec q β h J v₀ (N + 1) x =
      ∑ y : Fin q,
        Real.exp (β * J * pairCosDelta x y + h * pairCosDelta x y) *
          partialPartitionVec q β h J v₀ N y := by
  rw [partialPartitionVec_succ, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [transferMatrix_apply, add_mul]

/-- The open-chain total partition function obtained by summing the partial partition functions
with uniform unit boundary weights $v_0 = \mathbf{1}$ over the root spin state. -/
def openPartitionFn (q N : ℕ) (β h J : ℝ) : ℝ :=
  ∑ x : Fin q, partialPartitionVec q β h J (fun _ ↦ 1) N x

/-- Definitional unfolding of `openPartitionFn`. -/
lemma openPartitionFn_def (q N : ℕ) (β h J : ℝ) :
    openPartitionFn q N β h J = ∑ x : Fin q, partialPartitionVec q β h J (fun _ ↦ 1) N x := by rfl

/-- `openPartitionFn q N β h J` equals the `N`-step Ruelle partition function
`Matrix.ruellePartitionFunction (onesMatrix q) (pairPotential q β h J) N`. -/
theorem openPartitionFn_eq_ruellePartitionFunction (q N : ℕ) (β h J : ℝ) :
    openPartitionFn q N β h J =
      Matrix.ruellePartitionFunction (onesMatrix q) (pairPotential q β h J) N := by
  rw [openPartitionFn_def, Matrix.ruellePartitionFunction_def, ← transferMatrix_eq_ruelleMatrix]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [partialPartitionVec_def, Matrix.mulVec, dotProduct]

/-- For `2 ≤ q`, `periodicPartitionFn` (periodic BC) and `openPartitionFn` (open BC with unit
boundary vector) are already unequal at `N = 1`, showing that `\eqref{Tot-PF-2}` cannot hold
as a finite-`N` equality between periodic and open partial sums. -/
theorem periodicPartitionFn_one_ne_openPartitionFn {q : ℕ} (hq : 2 ≤ q) (β h J : ℝ) :
    periodicPartitionFn q 1 β h J ≠ openPartitionFn q 1 β h J := by
  have hper : periodicPartitionFn q 1 β h J = (q : ℝ) * Real.exp (-h - J * β) := by
    rw [periodicPartitionFn_eq_trace_pow q (by omega) β h J, pow_one, Matrix.trace]
    have hdiag : ∀ x : Fin q, transferMatrix q β h J x x = Real.exp (-h - J * β) := fun x ↦
      transferMatrix_apply_eq q β h J rfl
    simp_rw [Matrix.diag_apply, hdiag]
    simp
  have hopen : openPartitionFn q 1 β h J =
      (q : ℝ) * (Real.exp (-h - J * β) + ((q : ℝ) - 1) * Real.exp (h + J * β)) := by
    rw [openPartitionFn_def]
    have hrow (x : Fin q) :
        partialPartitionVec q β h J (fun _ ↦ 1) 1 x =
          Real.exp (-h - J * β) + ((q : ℝ) - 1) * Real.exp (h + J * β) := by
      rw [partialPartitionVec_def, pow_one, Matrix.mulVec, dotProduct]
      simp_rw [mul_one, ← Finset.sum_erase_add _ _ (Finset.mem_univ x),
        transferMatrix_apply_eq q β h J rfl]
      have hoff : ∑ y ∈ Finset.univ.erase x, transferMatrix q β h J x y =
          ((q : ℝ) - 1) * Real.exp (h + J * β) := by
        have hc : ∑ y ∈ Finset.univ.erase x, transferMatrix q β h J x y =
            ∑ _y ∈ Finset.univ.erase x, Real.exp (h + J * β) :=
          Finset.sum_congr rfl fun y hy ↦
            transferMatrix_apply_ne q β h J (Finset.ne_of_mem_erase hy).symm
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      rw [hoff, add_comm]
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hper, hopen]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hexp : 0 < ((q : ℝ) - 1) * Real.exp (h + J * β) := mul_pos hq1 (Real.exp_pos _)
  intro heq
  have hcancel := mul_left_cancel₀ hq0 heq
  linarith

end PartialPartition

end Papers.arxiv_2504_17616

