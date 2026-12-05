module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Wynne Sze, David Zsolt Manrique,
   David Muñoz Ramo, Nathan Fitzpatrick, "Shorter width truncated Taylor series for Hamiltonian
   dynamics simulations", arXiv:2511.09461, https://arxiv.org/abs/2511.09461. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.NNReal.Defs
public import Papers.arxiv_2511_09461.BlockEncoding
public import Papers.arxiv_2511_09461.Hamiltonian

import CslibFrontier.Foundations.Analysis.ODE.LinearFlow
import CslibFrontier.Foundations.Quantum.Clifford
import CslibFrontier.Foundations.Quantum.Measurement
import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jordan–Wigner Fermionic Operators and BLISS Symmetry Shifts

This module formalizes the Block-Invariant Symmetry Shift (BLISS) mechanism used to amplify LCU
postselection success probabilities via $\ell_1$-norm reduction (`arXiv:2511.09461`, Eq. (14) and
the accompanying discussion of Table II at `main.tex:316-327`).

## Main definitions

* `jwAnnihilate`, `jwCreate`: Jordan–Wigner fermionic annihilation and creation operators
  $a_j, a_j^\dagger$ on $M$ spin-orbitals (`Fin M → Bool`), proved equal to their Pauli-string
  encodings $\frac{1}{2}(Z_0 \cdots Z_{j-1} X_j \pm i Z_0 \cdots Z_{j-1} Y_j)$.
* `electronNumberOp`: the total electron number operator $\hat{N}_e = \sum_{k=0}^{M-1}
  a_k^\dagger a_k$, diagonal in the occupation basis with eigenvalue equal to the Hamming weight.
* `blissShiftFactor`, `blissHamiltonian`: the BLISS-transformed operator
  $H(\xi_0, \boldsymbol{\xi}) = H - (\xi_0 I + \sum_{i,j} \xi_{ij} a_i^\dagger a_j)
  (\hat{N}_e - N_e I)$ (Eq. (14)).

## Main results

* `jw_anticomm_annihilate`, `jw_anticomm_create`, `jw_anticomm_annihilate_create`: Canonical
  Anticommutation Relations (CAR) for Jordan–Wigner operators.
* `jwAnnihilate_eq_pauli`: explicit Jordan–Wigner Pauli-string identity.
* `blissHamiltonian_isHermitian`: $H(\xi_0, \boldsymbol{\xi})$ is Hermitian whenever $H$ and
  $\boldsymbol{\xi}$ are Hermitian and $\xi_0 \in \mathbb{R}$.
* `blissHamiltonian_mulVec_eq`, `blissHamiltonian_pow_mulVec_eq`,
  `blissHamiltonian_truncatedTaylor_mulVec_eq`, `blissHamiltonian_exp_mulVec_eq`: exact
  equivalence on the $N_e$-electron sector $\hat{N}_e |\psi\rangle = N_e |\psi\rangle$ for $H$,
  all powers $H^k$, truncated Taylor series $U_{\tau, K}$, and exact evolution $\exp(-i\tau H)$.
* `lcu_successProb_ratio_of_equiv`, `bliss_successProb_gt_of_l1Norm_lt`: exact
  $(\|\alpha\|_1 / \|\alpha'\|_1)^{2k}$ scaling and strict amplification of LCU success
  probability when BLISS reduces the $\ell_1$-norm.
* `bliss_concrete_l1Norm_reduction`: concrete 2-orbital Jordan–Wigner hopping+number Hamiltonian on
  the $N_e = 1$ sector where BLISS strictly reduces $\|\alpha\|_1$ from $3$ to $2$ and raises the
  single-block LCU success probability from $2/9$ to $1/2$.
-/

public section

open scoped NNReal Matrix

namespace Papers.arxiv_2511_09461

section JordanWigner

/-- Number of occupied spin-orbitals strictly preceding orbital `j` in occupation bitstring `b`. -/
def jwParityCount {M : ℕ} (b : Fin M → Bool) (j : Fin M) : ℕ :=
  (Finset.univ.filter fun k : Fin M ↦ k.val < j.val ∧ b k = true).card

/-- Jordan–Wigner parity sign $(-1)^{\#\{k < j : b_k = 1\}}$ on occupation bitstring `b`. -/
def jwParitySign {M : ℕ} (b : Fin M → Bool) (j : Fin M) : ℂ :=
  (-1 : ℂ) ^ jwParityCount b j

/-- Hamming weight (electron number) of an occupation bitstring `b : Fin M → Bool`. -/
def occupationCount {M : ℕ} (b : Fin M → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin M ↦ b k = true).card

lemma jwParityCount_update_ge {M : ℕ} (b : Fin M → Bool) {i j : Fin M}
    (hij : j.val ≤ i.val) (v : Bool) :
    jwParityCount (Function.update b i v) j = jwParityCount b j := by
  unfold jwParityCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hk, hb⟩
  · refine ⟨hk, ?_⟩
    have hki : k ≠ i := fun h ↦ by subst h; omega
    rwa [Function.update_of_ne hki] at hb
  · refine ⟨hk, ?_⟩
    have hki : k ≠ i := fun h ↦ by subst h; omega
    rwa [Function.update_of_ne hki]

lemma jwParityCount_update_lt_false {M : ℕ} (b : Fin M → Bool) {i j : Fin M}
    (hij : i.val < j.val) (hbi : b i = true) :
    jwParityCount (Function.update b i false) j + 1 = jwParityCount b j := by
  unfold jwParityCount
  have hmem : i ∈ Finset.univ.filter (fun k : Fin M ↦ k.val < j.val ∧ b k = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hbi⟩
  have hsub :
      Finset.univ.filter (fun k : Fin M ↦ k.val < j.val ∧ Function.update b i false k = true) =
        (Finset.univ.filter fun k : Fin M ↦ k.val < j.val ∧ b k = true).erase i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  rw [hsub, Finset.card_erase_add_one hmem]

lemma jwParityCount_update_lt_true {M : ℕ} (b : Fin M → Bool) {i j : Fin M}
    (hij : i.val < j.val) (hbi : b i = false) :
    jwParityCount (Function.update b i true) j = jwParityCount b j + 1 := by
  have h := jwParityCount_update_lt_false (Function.update b i true) hij (by simp)
  have hback : Function.update (Function.update b i true) i false = b := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [hbi]
    · simp [hk]
  rw [hback] at h
  omega

lemma jwParitySign_star {M : ℕ} (b : Fin M → Bool) (j : Fin M) :
    star (jwParitySign b j) = jwParitySign b j := by
  simp [jwParitySign]

lemma jwParitySign_mul_self {M : ℕ} (b : Fin M → Bool) (j : Fin M) :
    jwParitySign b j * jwParitySign b j = 1 := by
  simp only [jwParitySign, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma jwParitySign_update_ge {M : ℕ} (b : Fin M → Bool) {i j : Fin M}
    (hij : j.val ≤ i.val) (v : Bool) :
    jwParitySign (Function.update b i v) j = jwParitySign b j := by
  simp [jwParitySign, jwParityCount_update_ge b hij v]

lemma jwParitySign_update_lt_false {M : ℕ} (b : Fin M → Bool) {i j : Fin M}
    (hij : i.val < j.val) (hbi : b i = true) :
    jwParitySign (Function.update b i false) j = -jwParitySign b j := by
  unfold jwParitySign
  rw [← jwParityCount_update_lt_false b hij hbi, pow_succ]
  ring

lemma jwParitySign_update_lt_true {M : ℕ} (b : Fin M → Bool) {i j : Fin M}
    (hij : i.val < j.val) (hbi : b i = false) :
    jwParitySign (Function.update b i true) j = -jwParitySign b j := by
  unfold jwParitySign
  rw [jwParityCount_update_lt_true b hij hbi, pow_succ]
  ring

/-- Jordan–Wigner fermionic annihilation operator $a_j$ on $M$ spin-orbitals. -/
def jwAnnihilate (M : ℕ) (j : Fin M) : Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
  Matrix.of fun p q ↦
    if q j = true ∧ p = Function.update q j false then jwParitySign q j else 0

/-- Jordan–Wigner fermionic creation operator $a_j^\dagger = (a_j)^\dagger$ on $M$
spin-orbitals. -/
def jwCreate (M : ℕ) (j : Fin M) : Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
  (jwAnnihilate M j)ᴴ

lemma jwAnnihilate_apply (M : ℕ) (j : Fin M) (p q : Fin M → Bool) :
    jwAnnihilate M j p q =
      if q j = true ∧ p = Function.update q j false then jwParitySign q j else 0 := by
  rfl

lemma jwCreate_conjTranspose (M : ℕ) (j : Fin M) :
    (jwCreate M j)ᴴ = jwAnnihilate M j := by
  simp [jwCreate]

lemma jwAnnihilate_conjTranspose (M : ℕ) (j : Fin M) :
    (jwAnnihilate M j)ᴴ = jwCreate M j := by
  rfl

lemma jwCreate_apply (M : ℕ) (j : Fin M) (p q : Fin M → Bool) :
    jwCreate M j p q =
      if q j = false ∧ p = Function.update q j true then jwParitySign q j else 0 := by
  simp only [jwCreate, Matrix.conjTranspose_apply, jwAnnihilate_apply]
  have hiff : (p j = true ∧ q = Function.update p j false) ↔
      (q j = false ∧ p = Function.update q j true) := by
    constructor
    · rintro ⟨hp, rfl⟩
      refine ⟨by simp, ?_⟩
      ext k
      by_cases hk : k = j
      · subst hk; simp [hp]
      · simp [hk]
    · rintro ⟨hq, rfl⟩
      refine ⟨by simp, ?_⟩
      ext k
      by_cases hk : k = j
      · subst hk; simp [hq]
      · simp [hk]
  by_cases hc : q j = false ∧ p = Function.update q j true
  · have hc' := hiff.mpr hc
    simp only [eq_true hc', eq_true hc, ↓reduceIte, jwParitySign_star]
    rw [hc.2, jwParitySign_update_ge q (le_refl j.val) true]
  · have hc' : ¬(p j = true ∧ q = Function.update p j false) := fun h ↦ hc (hiff.mp h)
    simp only [eq_false hc', eq_false hc, ↓reduceIte, star_zero]

/-- Pauli string $Z_0 \cdots Z_{j-1} X_j I_{j+1} \cdots I_{M-1}$ for orbital `j`. -/
def jwPauliX (M : ℕ) (j : Fin M) : Fin M → PauliOp :=
  fun k ↦ if k.val < j.val then PauliOp.Z else if k = j then PauliOp.X else PauliOp.I

/-- Pauli string $Z_0 \cdots Z_{j-1} Y_j I_{j+1} \cdots I_{M-1}$ for orbital `j`. -/
def jwPauliY (M : ℕ) (j : Fin M) : Fin M → PauliOp :=
  fun k ↦ if k.val < j.val then PauliOp.Z else if k = j then PauliOp.Y else PauliOp.I

private lemma prod_jw_prefix {M : ℕ} (j : Fin M) (p q : Fin M → Bool)
    (hpq : ∀ k : Fin M, k ≠ j → p k = q k) :
    ∏ k ∈ Finset.univ.erase j,
        (if k.val < j.val then PauliOp.Z else PauliOp.I).matrix (p k) (q k) =
      jwParitySign q j := by
  have hterm : ∀ k ∈ Finset.univ.erase j,
      (if k.val < j.val then PauliOp.Z else PauliOp.I).matrix (p k) (q k) =
        if k.val < j.val ∧ q k = true then (-1 : ℂ) else 1 := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    rw [hpq k hkj]
    by_cases hlt : k.val < j.val
    · simp only [hlt, ↓reduceIte, PauliOp.matrix_Z, Cslib.Quantum.pauliZ_apply, true_and]
    · simp [hlt, PauliOp.matrix_I]
  rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one]
  unfold jwParitySign jwParityCount
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  constructor
  · rintro ⟨_, hlt, hqk⟩; exact ⟨hlt, hqk⟩
  · rintro ⟨hlt, hqk⟩; exact ⟨fun h ↦ by subst h; omega, hlt, hqk⟩

/-- Exact Jordan–Wigner Pauli-string encoding of the annihilation operator:
$a_j = \frac{1}{2}(Z_0 \cdots Z_{j-1} X_j + i Z_0 \cdots Z_{j-1} Y_j)$. -/
theorem jwAnnihilate_eq_pauli (M : ℕ) (j : Fin M) :
    jwAnnihilate M j =
      ((1 / 2 : ℂ) • pauliStringMatrix (jwPauliX M j)) +
        ((Complex.I / 2) • pauliStringMatrix (jwPauliY M j)) := by
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliStringMatrix_apply,
    jwAnnihilate_apply]
  by_cases hrest : ∀ k : Fin M, k ≠ j → p k = q k
  · have hsplitX :
        ∏ k : Fin M, (jwPauliX M j k).matrix (p k) (q k) =
          PauliOp.X.matrix (p j) (q j) * jwParitySign q j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj : jwPauliX M j j = PauliOp.X := by simp [jwPauliX]
      rw [hj]
      congr 1
      have hcongr : ∀ k ∈ Finset.univ.erase j,
          (jwPauliX M j k).matrix (p k) (q k) =
            (if k.val < j.val then PauliOp.Z else PauliOp.I).matrix (p k) (q k) := by
        intro k hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        simp [jwPauliX, hkj]
      rw [Finset.prod_congr rfl hcongr, prod_jw_prefix j p q hrest]
    have hsplitY :
        ∏ k : Fin M, (jwPauliY M j k).matrix (p k) (q k) =
          PauliOp.Y.matrix (p j) (q j) * jwParitySign q j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj : jwPauliY M j j = PauliOp.Y := by simp [jwPauliY]
      rw [hj]
      congr 1
      have hcongr : ∀ k ∈ Finset.univ.erase j,
          (jwPauliY M j k).matrix (p k) (q k) =
            (if k.val < j.val then PauliOp.Z else PauliOp.I).matrix (p k) (q k) := by
        intro k hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        simp [jwPauliY, hkj]
      rw [Finset.prod_congr rfl hcongr, prod_jw_prefix j p q hrest]
    rw [hsplitX, hsplitY]
    cases hpj : p j <;> cases hqj : q j
    · simp [PauliOp.matrix_X, PauliOp.matrix_Y, Cslib.Quantum.pauliX_apply,
        Cslib.Quantum.pauliY_apply]
    · have heq : p = Function.update q j false := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [hpj]
        · simp [hk, hrest k hk]
      have hc : true = true ∧ p = Function.update q j false := ⟨rfl, heq⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      simp only [PauliOp.matrix_X, PauliOp.matrix_Y, Cslib.Quantum.pauliX_apply,
        Cslib.Quantum.pauliY_apply, ↓reduceIte, Bool.false_eq_true, Bool.not_true]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (jwParitySign q j / 2) * hI
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, PauliOp.matrix_X, PauliOp.matrix_Y,
        Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply, Bool.true_eq_false, Bool.not_false]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(jwParitySign q j / 2) * hI
    · have hne : p ≠ Function.update q j false := by
        intro hp
        have := congr_fun hp j
        simp [hpj] at this
      simp [hne, PauliOp.matrix_X, PauliOp.matrix_Y, Cslib.Quantum.pauliX_apply,
        Cslib.Quantum.pauliY_apply]
  · push Not at hrest
    rcases hrest with ⟨k₀, hk₀j, hne⟩
    have hnot : ¬(q j = true ∧ p = Function.update q j false) := by
      rintro ⟨_, hp⟩
      have := congr_fun hp k₀
      rw [Function.update_of_ne hk₀j] at this
      exact hne this
    have hX0 : (jwPauliX M j k₀).matrix (p k₀) (q k₀) = 0 := by
      unfold jwPauliX
      by_cases hlt : k₀.val < j.val
      · simp [hlt, PauliOp.matrix_Z, Cslib.Quantum.pauliZ_apply, hne]
      · simp [hlt, hk₀j, PauliOp.matrix_I, hne]
    have hY0 : (jwPauliY M j k₀).matrix (p k₀) (q k₀) = 0 := by
      unfold jwPauliY
      by_cases hlt : k₀.val < j.val
      · simp [hlt, PauliOp.matrix_Z, Cslib.Quantum.pauliZ_apply, hne]
      · simp [hlt, hk₀j, PauliOp.matrix_I, hne]
    have hpX : ∏ k : Fin M, (jwPauliX M j k).matrix (p k) (q k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) hX0
    have hpY : ∏ k : Fin M, (jwPauliY M j k).matrix (p k) (q k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) hY0
    simp [hnot, hpX, hpY]

private lemma jwAnnihilate_mul_jwAnnihilate_apply (M : ℕ) (i j : Fin M) (p q : Fin M → Bool) :
    (jwAnnihilate M i * jwAnnihilate M j) p q =
      if i ≠ j ∧ q i = true ∧ q j = true ∧
          p = Function.update (Function.update q j false) i false then
        jwParitySign (Function.update q j false) i * jwParitySign q j
      else 0 := by
  simp only [Matrix.mul_apply, jwAnnihilate_apply]
  let r₀ : Fin M → Bool := Function.update q j false
  rw [Finset.sum_eq_single r₀]
  · by_cases hqj : q j = true
    · have hr0 : q j = true ∧ r₀ = Function.update q j false := ⟨hqj, rfl⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hr0)]
      by_cases hij : i = j
      · subst hij
        simp [r₀]
      · have hri : r₀ i = q i := Function.update_of_ne hij false q
        by_cases hc : q i = true ∧ p = Function.update (Function.update q j false) i false
        · have hc1 : r₀ i = true ∧ p = Function.update r₀ i false := ⟨hri.trans hc.1, hc.2⟩
          have hc2 : i ≠ j ∧ q i = true ∧ q j = true ∧
              p = Function.update (Function.update q j false) i false :=
            ⟨hij, hc.1, hqj, hc.2⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc1),
            ite_eq_left_of_eq_true _ _ (eq_true hc2)]
        · have hc1 : ¬(r₀ i = true ∧ p = Function.update r₀ i false) := fun h ↦
            hc ⟨hri.symm.trans h.1, h.2⟩
          have hc2 : ¬(i ≠ j ∧ q i = true ∧ q j = true ∧
              p = Function.update (Function.update q j false) i false) :=
            fun h ↦ hc ⟨h.2.1, h.2.2.2⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
            ite_eq_right_of_eq_false _ _ (eq_false hc2), zero_mul]
    · have hr0 : ¬(q j = true ∧ r₀ = Function.update q j false) := fun h ↦ hqj h.1
      have hc2 : ¬(i ≠ j ∧ q i = true ∧ q j = true ∧
          p = Function.update (Function.update q j false) i false) :=
        fun h ↦ hqj h.2.2.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hr0),
        ite_eq_right_of_eq_false _ _ (eq_false hc2), mul_zero]
  · intro r _ hr
    have hnot : ¬(q j = true ∧ r = Function.update q j false) := fun h ↦ hr h.2
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
  · intro h; exact (h (Finset.mem_univ r₀)).elim

/-- Canonical Anticommutation Relation (CAR) for annihilation operators:
$a_i a_j + a_j a_i = 0$. -/
theorem jw_anticomm_annihilate (M : ℕ) (i j : Fin M) :
    jwAnnihilate M i * jwAnnihilate M j + jwAnnihilate M j * jwAnnihilate M i = 0 := by
  ext p q
  simp only [Matrix.add_apply, Matrix.zero_apply, jwAnnihilate_mul_jwAnnihilate_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hcomm :
        Function.update (Function.update q j false) i false =
          Function.update (Function.update q i false) j false :=
      Function.update_comm (Ne.symm hij) false false q
    by_cases hc : q i = true ∧ q j = true ∧
        p = Function.update (Function.update q j false) i false
    · have h1 : i ≠ j ∧ q i = true ∧ q j = true ∧
          p = Function.update (Function.update q j false) i false :=
        ⟨hij, hc.1, hc.2.1, hc.2.2⟩
      have h2 : j ≠ i ∧ q j = true ∧ q i = true ∧
          p = Function.update (Function.update q i false) j false :=
        ⟨Ne.symm hij, hc.2.1, hc.1, hcomm ▸ hc.2.2⟩
      simp only [eq_true h1, eq_true h2, ↓reduceIte]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · rw [jwParitySign_update_ge q (le_of_lt hlt),
          jwParitySign_update_lt_false q hlt hc.1]
        ring
      · rw [jwParitySign_update_lt_false q hgt hc.2.1,
          jwParitySign_update_ge q (le_of_lt hgt)]
        ring
    · have h1 : ¬(i ≠ j ∧ q i = true ∧ q j = true ∧
          p = Function.update (Function.update q j false) i false) :=
        fun h ↦ hc ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      have h2 : ¬(j ≠ i ∧ q j = true ∧ q i = true ∧
          p = Function.update (Function.update q i false) j false) :=
        fun h ↦ hc ⟨h.2.2.1, h.2.1, hcomm.symm ▸ h.2.2.2⟩
      simp only [eq_false h1, eq_false h2, ↓reduceIte, add_zero]

/-- Canonical Anticommutation Relation (CAR) for creation operators:
$a_i^\dagger a_j^\dagger + a_j^\dagger a_i^\dagger = 0$. -/
theorem jw_anticomm_create (M : ℕ) (i j : Fin M) :
    jwCreate M i * jwCreate M j + jwCreate M j * jwCreate M i = 0 := by
  have h := congr_arg Matrix.conjTranspose (jw_anticomm_annihilate M j i)
  simpa [jwCreate, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_zero] using h

/-- Matrix entries of the number projector $a_j^\dagger a_j$: diagonal with entry $1$ when
orbital `j` is occupied ($q_j = \mathrm{true}$) and $0$ otherwise. -/
theorem jwCreate_mul_jwAnnihilate_apply (M : ℕ) (j : Fin M) (p q : Fin M → Bool) :
    (jwCreate M j * jwAnnihilate M j) p q =
      if p = q ∧ q j = true then 1 else 0 := by
  simp only [Matrix.mul_apply, jwCreate_apply, jwAnnihilate_apply]
  let r₀ : Fin M → Bool := Function.update q j false
  rw [Finset.sum_eq_single r₀]
  · by_cases hqj : q j = true
    · have hr0j : r₀ j = false := by simp [r₀]
      have hback : Function.update r₀ j true = q := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [hqj]
        · simp [r₀, hk]
      simp only [hqj, hr0j, hback, true_and, and_true]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, r₀, jwParitySign_update_ge p (le_refl j.val),
          jwParitySign_mul_self]
      · simp [hpq]
    · simp [hqj]
  · intro r _ hr
    have hnot : ¬(q j = true ∧ r = Function.update q j false) := fun h ↦ hr h.2
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
  · intro h; exact (h (Finset.mem_univ r₀)).elim

/-- Matrix entries of $a_j a_j^\dagger$: diagonal with entry $1$ when orbital `j` is unoccupied
($q_j = \mathrm{false}$) and $0$ otherwise. -/
theorem jwAnnihilate_mul_jwCreate_apply (M : ℕ) (j : Fin M) (p q : Fin M → Bool) :
    (jwAnnihilate M j * jwCreate M j) p q =
      if p = q ∧ q j = false then 1 else 0 := by
  simp only [Matrix.mul_apply, jwCreate_apply, jwAnnihilate_apply]
  let r₀ : Fin M → Bool := Function.update q j true
  rw [Finset.sum_eq_single r₀]
  · by_cases hqj : q j = false
    · have hr0j : r₀ j = true := by simp [r₀]
      have hback : Function.update r₀ j false = q := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [hqj]
        · simp [r₀, hk]
      simp only [hqj, hr0j, hback, true_and, and_true]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, r₀, jwParitySign_update_ge p (le_refl j.val),
          jwParitySign_mul_self]
      · simp [hpq]
    · simp [hqj]
  · intro r _ hr
    have hnot : ¬(q j = false ∧ r = Function.update q j true) := fun h ↦ hr h.2
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
  · intro h; exact (h (Finset.mem_univ r₀)).elim

/-- Canonical Anticommutation Relation (CAR) between annihilation and creation operators:
$a_i a_j^\dagger + a_j^\dagger a_i = \delta_{ij} I$. -/
theorem jw_anticomm_annihilate_create (M : ℕ) (i j : Fin M) :
    jwAnnihilate M i * jwCreate M j + jwCreate M j * jwAnnihilate M i =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    ext p q
    simp only [↓reduceIte, Matrix.add_apply, Matrix.one_apply,
      jwAnnihilate_mul_jwCreate_apply, jwCreate_mul_jwAnnihilate_apply]
    by_cases hpq : p = q
    · subst hpq; cases p i <;> simp
    · simp [hpq]
  · ext p q
    simp only [hij, ↓reduceIte, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
      jwAnnihilate_apply, jwCreate_apply]
    let r₁ : Fin M → Bool := Function.update q j true
    let r₂ : Fin M → Bool := Function.update q i false
    have hsum1 :
        ∑ r : Fin M → Bool,
            (if r i = true ∧ p = Function.update r i false then jwParitySign r i else 0) *
              (if q j = false ∧ r = r₁ then jwParitySign q j else 0) =
          if q j = false ∧ q i = true ∧
              p = Function.update (Function.update q j true) i false then
            jwParitySign (Function.update q j true) i * jwParitySign q j
          else 0 := by
      rw [Finset.sum_eq_single r₁]
      · by_cases hqj : q j = false
        · have hr1 : q j = false ∧ r₁ = r₁ := ⟨hqj, rfl⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hr1)]
          have hr1i : r₁ i = q i := Function.update_of_ne hij true q
          by_cases hc : q i = true ∧ p = Function.update (Function.update q j true) i false
          · have hc1 : r₁ i = true ∧ p = Function.update r₁ i false := ⟨hr1i.trans hc.1, hc.2⟩
            have hc2 : q j = false ∧ q i = true ∧
                p = Function.update (Function.update q j true) i false :=
              ⟨hqj, hc.1, hc.2⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc1),
              ite_eq_left_of_eq_true _ _ (eq_true hc2)]
          · have hc1 : ¬(r₁ i = true ∧ p = Function.update r₁ i false) := fun h ↦
              hc ⟨hr1i.symm.trans h.1, h.2⟩
            have hc2 : ¬(q j = false ∧ q i = true ∧
                p = Function.update (Function.update q j true) i false) :=
              fun h ↦ hc ⟨h.2.1, h.2.2⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
              ite_eq_right_of_eq_false _ _ (eq_false hc2), zero_mul]
        · simp [hqj]
      · intro r _ hr
        have hnot : ¬(q j = false ∧ r = r₁) := fun h ↦ hr h.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
      · intro h; exact (h (Finset.mem_univ r₁)).elim
    have hsum2 :
        ∑ r : Fin M → Bool,
            (if r j = false ∧ p = Function.update r j true then jwParitySign r j else 0) *
              (if q i = true ∧ r = r₂ then jwParitySign q i else 0) =
          if q i = true ∧ q j = false ∧
              p = Function.update (Function.update q i false) j true then
            jwParitySign (Function.update q i false) j * jwParitySign q i
          else 0 := by
      rw [Finset.sum_eq_single r₂]
      · by_cases hqi : q i = true
        · have hr2 : q i = true ∧ r₂ = r₂ := ⟨hqi, rfl⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hr2)]
          have hr2j : r₂ j = q j := Function.update_of_ne (Ne.symm hij) false q
          by_cases hc : q j = false ∧ p = Function.update (Function.update q i false) j true
          · have hc1 : r₂ j = false ∧ p = Function.update r₂ j true := ⟨hr2j.trans hc.1, hc.2⟩
            have hc2 : q i = true ∧ q j = false ∧
                p = Function.update (Function.update q i false) j true :=
              ⟨hqi, hc.1, hc.2⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc1),
              ite_eq_left_of_eq_true _ _ (eq_true hc2)]
          · have hc1 : ¬(r₂ j = false ∧ p = Function.update r₂ j true) := fun h ↦
              hc ⟨hr2j.symm.trans h.1, h.2⟩
            have hc2 : ¬(q i = true ∧ q j = false ∧
                p = Function.update (Function.update q i false) j true) :=
              fun h ↦ hc ⟨h.2.1, h.2.2⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
              ite_eq_right_of_eq_false _ _ (eq_false hc2), zero_mul]
        · simp [hqi]
      · intro r _ hr
        have hnot : ¬(q i = true ∧ r = r₂) := fun h ↦ hr h.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
      · intro h; exact (h (Finset.mem_univ r₂)).elim
    rw [hsum1, hsum2]
    have hcomm :
        Function.update (Function.update q j true) i false =
          Function.update (Function.update q i false) j true :=
      Function.update_comm (Ne.symm hij) true false q
    by_cases hc : q j = false ∧ q i = true ∧
        p = Function.update (Function.update q j true) i false
    · have h2 : q i = true ∧ q j = false ∧
          p = Function.update (Function.update q i false) j true :=
        ⟨hc.2.1, hc.1, hcomm ▸ hc.2.2⟩
      simp only [eq_true hc, eq_true h2, ↓reduceIte]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · rw [jwParitySign_update_ge q (le_of_lt hlt),
          jwParitySign_update_lt_false q hlt hc.2.1]
        ring
      · rw [jwParitySign_update_lt_true q hgt hc.1,
          jwParitySign_update_ge q (le_of_lt hgt)]
        ring
    · have h2 : ¬(q i = true ∧ q j = false ∧
          p = Function.update (Function.update q i false) j true) :=
        fun h ↦ hc ⟨h.2.1, h.1, hcomm.symm ▸ h.2.2⟩
      simp only [eq_false hc, eq_false h2, ↓reduceIte, add_zero]

/-- Total electron number operator $\hat{N}_e = \sum_{k=0}^{M-1} a_k^\dagger a_k$
(`main.tex:326`). -/
def electronNumberOp (M : ℕ) : Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
  ∑ k : Fin M, jwCreate M k * jwAnnihilate M k

/-- The total electron number operator is diagonal in the computational basis with diagonal entry
equal to the Hamming weight `occupationCount q`. -/
theorem electronNumberOp_apply (M : ℕ) (p q : Fin M → Bool) :
    electronNumberOp M p q = if p = q then (occupationCount q : ℂ) else 0 := by
  simp only [electronNumberOp, Matrix.sum_apply, jwCreate_mul_jwAnnihilate_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [true_and, ↓reduceIte, Finset.sum_boole, occupationCount]
  · simp [hpq]

/-- The total electron number operator $\hat{N}_e$ is Hermitian. -/
theorem electronNumberOp_isHermitian (M : ℕ) : (electronNumberOp M).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, electronNumberOp_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq, Ne.symm hpq]

/-- Action of $\hat{N}_e$ on a state vector: $(\hat{N}_e \psi)_b = (\mathrm{wt}(b)) \psi_b$. -/
theorem electronNumberOp_mulVec (M : ℕ) (v : (Fin M → Bool) → ℂ) (b : Fin M → Bool) :
    (electronNumberOp M *ᵥ v) b = (occupationCount b : ℂ) * v b := by
  simp only [Matrix.mulVec, dotProduct, electronNumberOp_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma occupationCount_update_false_true {M : ℕ} (q : Fin M → Bool) {i j : Fin M}
    (hqj : q j = true) (hqi : q i = false) :
    occupationCount (Function.update (Function.update q j false) i true) =
      occupationCount q := by
  have hij : i ≠ j := fun h ↦ by subst h; rw [hqj] at hqi; exact Bool.noConfusion hqi
  unfold occupationCount
  have h1 :
      Finset.univ.filter (fun k : Fin M ↦ Function.update q j false k = true) =
        (Finset.univ.filter fun k : Fin M ↦ q k = true).erase j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  have h2 :
      Finset.univ.filter
          (fun k : Fin M ↦ Function.update (Function.update q j false) i true k = true) =
        insert i (Finset.univ.filter fun k : Fin M ↦ Function.update q j false k = true) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  have hnotmem : i ∉ Finset.univ.filter (fun k : Fin M ↦ Function.update q j false k = true) := by
    simp [hij, hqi]
  have hmemj : j ∈ Finset.univ.filter (fun k : Fin M ↦ q k = true) := by simp [hqj]
  rw [h2, Finset.card_insert_of_notMem hnotmem, h1, Finset.card_erase_add_one hmemj]

/-- Every one-body excitation operator $a_i^\dagger a_j$ commutes with the total electron number
operator $\hat{N}_e$. -/
theorem commute_electronNumberOp_create_mul_annihilate (M : ℕ) (i j : Fin M) :
    electronNumberOp M * (jwCreate M i * jwAnnihilate M j) =
      (jwCreate M i * jwAnnihilate M j) * electronNumberOp M := by
  ext p q
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [electronNumberOp_apply, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hnz : (jwCreate M i * jwAnnihilate M j) p q = 0
  · simp [hnz]
  · have hocc : occupationCount p = occupationCount q := by
      simp only [Matrix.mul_apply, jwCreate_apply, jwAnnihilate_apply] at hnz
      let r₀ : Fin M → Bool := Function.update q j false
      rw [Finset.sum_eq_single r₀] at hnz
      · by_cases hqj : q j = true
        · simp only [r₀, hqj, true_and, ↓reduceIte] at hnz
          by_cases hri : Function.update q j false i = false ∧
              p = Function.update (Function.update q j false) i true
          · rcases hri with ⟨hri0, rfl⟩
            by_cases hij : i = j
            · subst hij
              have hback : Function.update (Function.update q i false) i true = q := by
                ext k
                by_cases hk : k = i
                · subst hk; simp [hqj]
                · simp [hk]
              rw [hback]
            · have hqi : q i = false := by
                rwa [Function.update_of_ne hij] at hri0
              exact occupationCount_update_false_true q hqj hqi
          · simp [hri] at hnz
        · simp [hqj] at hnz
      · intro r _ hr
        have hnot : ¬(q j = true ∧ r = Function.update q j false) := fun h ↦ hr h.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
      · intro h; exact (h (Finset.mem_univ r₀)).elim
    rw [hocc, mul_comm]

end JordanWigner

section BLISS

/-- The one-body BLISS multiplier $O(\xi_0, \boldsymbol{\xi}) =
\xi_0 I + \sum_{i,j=0}^{M-1} \xi_{ij} a_i^\dagger a_j$ (`main.tex:322-325`). -/
def blissShiftFactor (M : ℕ) (ξ₀ : ℝ) (ξ : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
  (ξ₀ : ℂ) • (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) +
    ∑ i : Fin M, ∑ j : Fin M, ξ i j • (jwCreate M i * jwAnnihilate M j)

/-- The Block-Invariant Symmetry Shift (BLISS) Hamiltonian (Eq. (14), `main.tex:321-325`):
$$H(\xi_0, \boldsymbol{\xi}) = H - \Bigl(\xi_0 I + \sum_{i,j=0}^{M-1} \xi_{ij}
a_i^\dagger a_j\Bigr) (\hat{N}_e - N_e I).$$ -/
def blissHamiltonian (M : ℕ) (H : Matrix (Fin M → Bool) (Fin M → Bool) ℂ)
    (ξ₀ : ℝ) (ξ : Matrix (Fin M) (Fin M) ℂ) (Ne : ℕ) :
    Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
  H - blissShiftFactor M ξ₀ ξ *
    (electronNumberOp M - (Ne : ℂ) • (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ))

/-- The BLISS one-body shift factor $O(\xi_0, \boldsymbol{\xi})$ is Hermitian whenever
$\boldsymbol{\xi}$ is Hermitian. -/
theorem blissShiftFactor_isHermitian (M : ℕ) (ξ₀ : ℝ) {ξ : Matrix (Fin M) (Fin M) ℂ}
    (hξ : ξ.IsHermitian) :
    (blissShiftFactor M ξ₀ ξ).IsHermitian := by
  unfold blissShiftFactor Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, jwAnnihilate_conjTranspose,
    jwCreate_conjTranspose]
  have hξ_ji : star (ξ j i) = ξ i j := by
    have h := congr_fun (congr_fun hξ i) j
    simpa [Matrix.conjTranspose_apply] using h
  rw [hξ_ji]

/-- The BLISS one-body shift factor commutes with $\hat{N}_e$. -/
theorem commute_electronNumberOp_blissShiftFactor (M : ℕ) (ξ₀ : ℝ)
    (ξ : Matrix (Fin M) (Fin M) ℂ) :
    electronNumberOp M * blissShiftFactor M ξ₀ ξ =
      blissShiftFactor M ξ₀ ξ * electronNumberOp M := by
  unfold blissShiftFactor
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [commute_electronNumberOp_create_mul_annihilate]

/-- The BLISS-transformed Hamiltonian $H(\xi_0, \boldsymbol{\xi})$ is Hermitian whenever $H$ and
$\boldsymbol{\xi}$ are Hermitian (`main.tex:322-326`). -/
theorem blissHamiltonian_isHermitian (M : ℕ) {H : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hH : H.IsHermitian) (ξ₀ : ℝ) {ξ : Matrix (Fin M) (Fin M) ℂ} (hξ : ξ.IsHermitian) (Ne : ℕ) :
    (blissHamiltonian M H ξ₀ ξ Ne).IsHermitian := by
  unfold blissHamiltonian Matrix.IsHermitian
  have hNshift_herm :
      (electronNumberOp M -
        (Ne : ℂ) • (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      electronNumberOp_isHermitian M, Complex.star_def, Complex.conj_natCast]
  have hcomm :
      (electronNumberOp M - (Ne : ℂ) • 1) * blissShiftFactor M ξ₀ ξ =
        blissShiftFactor M ξ₀ ξ * (electronNumberOp M - (Ne : ℂ) • 1) := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      commute_electronNumberOp_blissShiftFactor]
  rw [Matrix.conjTranspose_sub, hH, Matrix.conjTranspose_mul, hNshift_herm,
    blissShiftFactor_isHermitian M ξ₀ hξ, hcomm]

/-- On any state $|\psi\rangle$ in the $N_e$-electron eigenspace ($\hat{N}_e |\psi\rangle =
N_e |\psi\rangle$), $H(\xi_0, \boldsymbol{\xi}) |\psi\rangle = H |\psi\rangle$
(Eq. (14), `main.tex:320-325`). -/
theorem blissHamiltonian_mulVec_eq (M : ℕ) (H : Matrix (Fin M → Bool) (Fin M → Bool) ℂ)
    (ξ₀ : ℝ) (ξ : Matrix (Fin M) (Fin M) ℂ) (Ne : ℕ) (ψ : (Fin M → Bool) → ℂ)
    (hNe : electronNumberOp M *ᵥ ψ = (Ne : ℂ) • ψ) :
    blissHamiltonian M H ξ₀ ξ Ne *ᵥ ψ = H *ᵥ ψ := by
  unfold blissHamiltonian
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hNe, sub_self, Matrix.mulVec_zero, sub_zero]

/-- If $H$ conserves total electron number ($[\hat{N}_e, H] = 0$), then all powers of the
BLISS-transformed Hamiltonian agree with $H^k$ on the $N_e$-electron sector:
$H(\xi_0, \boldsymbol{\xi})^k |\psi\rangle = H^k |\psi\rangle$. -/
theorem blissHamiltonian_pow_mulVec_eq (M : ℕ) (H : Matrix (Fin M → Bool) (Fin M → Bool) ℂ)
    (hcomm : electronNumberOp M * H = H * electronNumberOp M)
    (ξ₀ : ℝ) (ξ : Matrix (Fin M) (Fin M) ℂ) (Ne : ℕ) (ψ : (Fin M → Bool) → ℂ)
    (hNe : electronNumberOp M *ᵥ ψ = (Ne : ℂ) • ψ) (k : ℕ) :
    (blissHamiltonian M H ξ₀ ξ Ne) ^ k *ᵥ ψ = H ^ k *ᵥ ψ := by
  have hpow_sector : ∀ n : ℕ, electronNumberOp M *ᵥ (H ^ n *ᵥ ψ) = (Ne : ℂ) • (H ^ n *ᵥ ψ) := by
    intro n
    induction n with
    | zero => simpa using hNe
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (H ^ m *ᵥ ψ), hcomm,
        ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih,
      blissHamiltonian_mulVec_eq M H ξ₀ ξ Ne (H ^ m *ᵥ ψ) (hpow_sector m),
      Matrix.mulVec_mulVec, ← pow_succ']

/-- On the $N_e$-electron sector of a particle-number-conserving Hamiltonian, the order-$K$
truncated Taylor series $U_{\tau, K}$ of $H$ and $H(\xi_0, \boldsymbol{\xi})$ are identical. -/
theorem blissHamiltonian_truncatedTaylor_mulVec_eq {L L' : ℕ} {M : ℕ}
    (H : LCUHamiltonian (Fin M → Bool) L) (H' : LCUHamiltonian (Fin M → Bool) L')
    (hα : 0 < H.l1Norm) (hα' : 0 < H'.l1Norm)
    (ξ₀ : ℝ) (ξ : Matrix (Fin M) (Fin M) ℂ) (Ne : ℕ)
    (hbliss : H'.hamiltonian = blissHamiltonian M H.hamiltonian ξ₀ ξ Ne)
    (hcomm : electronNumberOp M * H.hamiltonian = H.hamiltonian * electronNumberOp M)
    (ψ : (Fin M → Bool) → ℂ) (hNe : electronNumberOp M *ᵥ ψ = (Ne : ℂ) • ψ)
    (τ : ℝ≥0) (K : ℕ) :
    H'.truncatedTaylor τ K *ᵥ ψ = H.truncatedTaylor τ K *ᵥ ψ := by
  rw [H'.truncatedTaylor_eq_exp_partialSum hα' τ K, H.truncatedTaylor_eq_exp_partialSum hα τ K]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec, hbliss,
    blissHamiltonian_pow_mulVec_eq M H.hamiltonian hcomm ξ₀ ξ Ne ψ hNe k]

/-- On the $N_e$-electron sector of a particle-number-conserving Hamiltonian, the exact time
evolution operators $\exp(-i\tau H(\xi_0, \boldsymbol{\xi}))$ and $\exp(-i\tau H)$ agree
identically. -/
theorem blissHamiltonian_exp_mulVec_eq (M : ℕ) (H : Matrix (Fin M → Bool) (Fin M → Bool) ℂ)
    (hcomm : electronNumberOp M * H = H * electronNumberOp M)
    (ξ₀ : ℝ) (ξ : Matrix (Fin M) (Fin M) ℂ) (Ne : ℕ) (ψ : EuclideanSpace ℂ (Fin M → Bool))
    (hNe : electronNumberOp M *ᵥ ψ.ofLp = (Ne : ℂ) • ψ.ofLp) (τ : ℝ≥0) :
    Matrix.toEuclideanCLM (n := Fin M → Bool) (𝕜 := ℂ)
        (NormedSpace.exp (((-Complex.I) * (τ : ℂ)) • blissHamiltonian M H ξ₀ ξ Ne)) ψ =
      Matrix.toEuclideanCLM (n := Fin M → Bool) (𝕜 := ℂ)
        (NormedSpace.exp (((-Complex.I) * (τ : ℂ)) • H)) ψ := by
  let A : EuclideanSpace ℂ (Fin M → Bool) →L[ℂ] EuclideanSpace ℂ (Fin M → Bool) :=
    Matrix.toEuclideanCLM (n := Fin M → Bool) (𝕜 := ℂ)
      (((-Complex.I) * (τ : ℂ)) • blissHamiltonian M H ξ₀ ξ Ne)
  let B : EuclideanSpace ℂ (Fin M → Bool) →L[ℂ] EuclideanSpace ℂ (Fin M → Bool) :=
    Matrix.toEuclideanCLM (n := Fin M → Bool) (𝕜 := ℂ) (((-Complex.I) * (τ : ℂ)) • H)
  rw [Matrix.toEuclideanCLM_exp, Matrix.toEuclideanCLM_exp]
  change (NormedSpace.exp A) ψ = (NormedSpace.exp B) ψ
  have hpow : ∀ k : ℕ, (A ^ k) ψ = (B ^ k) ψ := by
    intro k
    ext b
    dsimp only [A, B]
    rw [← map_pow, ← map_pow]
    simp only [toEuclideanCLM_ofLp, smul_pow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [blissHamiltonian_pow_mulVec_eq M H hcomm ξ₀ ξ Ne ψ.ofLp hNe k]
  have hsumA :
      HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (A ^ k) ψ) ((NormedSpace.exp A) ψ) := by
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) A
    simp_rw [NormedSpace.expSeries_apply_eq] at h
    have h' := h.map (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin M → Bool)) ψ)
      (by fun_prop)
    simpa [Function.comp_def, ContinuousLinearMap.apply_apply, FunLike.coe_smul,
      Pi.smul_apply] using h'
  have hsumB :
      HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (B ^ k) ψ) ((NormedSpace.exp B) ψ) := by
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) B
    simp_rw [NormedSpace.expSeries_apply_eq] at h
    have h' := h.map (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin M → Bool)) ψ)
      (by fun_prop)
    simpa [Function.comp_def, ContinuousLinearMap.apply_apply, FunLike.coe_smul,
      Pi.smul_apply] using h'
  simp_rw [hpow] at hsumA
  exact hsumA.unique hsumB

/-- Exact $\ell_1$-norm scaling of the $k$-block LCU postselection success probability under any
sector-equivalent Hamiltonian $H'$ (`main.tex:312, 326`):
$\|\widetilde{H}'^k |\psi\rangle\|^2 = (\|\alpha\|_1 / \|\alpha'\|_1)^{2k}
\|\widetilde{H}^k |\psi\rangle\|^2$. -/
theorem lcu_successProb_ratio_of_equiv {ι : Type*} [Fintype ι] [DecidableEq ι] {L L' : ℕ}
    (H : LCUHamiltonian ι L) (H' : LCUHamiltonian ι L')
    (hα : 0 < H.l1Norm) (hα' : 0 < H'.l1Norm)
    (k : ℕ) (ψ : EuclideanSpace ℂ ι)
    (heq : H'.hamiltonian ^ k *ᵥ ψ.ofLp = H.hamiltonian ^ k *ᵥ ψ.ofLp) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H'.rescaledHamiltonian ^ k) ψ‖ ^ 2 =
      (H.l1Norm / H'.l1Norm) ^ (2 * k) *
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ‖ ^ 2 := by
  have hvec :
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H'.rescaledHamiltonian ^ k) ψ =
        ((H.l1Norm / H'.l1Norm : ℝ) ^ k : ℂ) •
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ := by
    ext b
    rw [H'.rescaledHamiltonian_pow k, H.rescaledHamiltonian_pow k, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    simp only [toEuclideanCLM_ofLp, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, heq]
    have hαC : (H.l1Norm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα)
    have hαC' : (H'.l1Norm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα')
    push_cast
    rw [div_pow]
    field_simp [hαC, hαC']
  rw [hvec, norm_smul, mul_pow, Complex.norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (le_of_lt hα) (le_of_lt hα')), ← pow_mul, mul_comm k 2]

/-- Strict success-probability amplification under $\ell_1$-norm reduction (`main.tex:312, 326`):
if a BLISS-shifted LCU representation $H'$ acts identically to $H$ on $|\psi\rangle$ with
$H |\psi\rangle \ne 0$ and strictly smaller $\ell_1$-norm $0 < \|\alpha'\|_1 < \|\alpha\|_1$, then
the single-block LCU success probability strictly increases:
$\|\widetilde{H}' |\psi\rangle\|^2 > \|\widetilde{H} |\psi\rangle\|^2$. -/
theorem bliss_successProb_gt_of_l1Norm_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {L L' : ℕ}
    (H : LCUHamiltonian ι L) (H' : LCUHamiltonian ι L')
    (hα' : 0 < H'.l1Norm) (hlt : H'.l1Norm < H.l1Norm)
    (ψ : EuclideanSpace ℂ ι)
    (heq : H'.hamiltonian *ᵥ ψ.ofLp = H.hamiltonian *ᵥ ψ.ofLp)
    (hHψ : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.hamiltonian ψ ≠ 0) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2 <
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H'.rescaledHamiltonian ψ‖ ^ 2 := by
  have hα : 0 < H.l1Norm := lt_trans hα' hlt
  have hratio := lcu_successProb_ratio_of_equiv H H' hα hα' 1 ψ (by simpa using heq)
  simp only [pow_one, mul_one] at hratio
  rw [hratio]
  have hp_pos :
      0 < ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2 := by
    have hnz : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ ≠ 0 := by
      intro h0
      apply hHψ
      ext b
      have hb := congr_arg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp b) h0
      rw [H.rescaledHamiltonian_eq_smul] at hb
      simp only [toEuclideanCLM_ofLp, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply] at hb
      have hsc : (-Complex.I) / (H.l1Norm : ℂ) ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr (ne_of_gt hα))
      exact (mul_eq_zero.mp hb).resolve_left hsc
    exact sq_pos_of_pos (norm_pos_iff.mpr hnz)
  have hgt1 : 1 < (H.l1Norm / H'.l1Norm) ^ 2 := by
    have h1 : 1 < H.l1Norm / H'.l1Norm := (one_lt_div hα').mpr hlt
    nlinarith
  nlinarith

private lemma sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ r : Fin 2 → Bool, f r =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun g ↦ (g 0, g 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun g ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [e, Fintype.sum_bool]
  ac_rfl

private lemma jwParityCount_fin2_0 (a b : Bool) : jwParityCount ![a, b] 0 = 0 := by
  cases a <;> cases b <;> decide

private lemma jwParityCount_fin2_1 (a b : Bool) :
    jwParityCount ![a, b] 1 = if a then 1 else 0 := by
  cases a <;> cases b <;> decide

private lemma occupationCount_fin2 (a b : Bool) :
    occupationCount ![a, b] = (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

private lemma update_fin2_0 (a b c : Bool) : Function.update ![a, b] 0 c = ![c, b] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin2_1 (a b c : Bool) : Function.update ![a, b] 1 c = ![a, c] := by
  ext i; fin_cases i <;> rfl

private lemma vec2_eq_iff (a b c d : Bool) :
    (![a, b] : Fin 2 → Bool) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h; exact ⟨congr_fun h 0, congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Concrete 2-orbital ($M = 2$) Jordan–Wigner hopping+number Hamiltonian witness for BLISS
amplification (`main.tex:321-327`): on the $N_e = 1$ electron sector with
$H = (a_0^\dagger a_1 + a_1^\dagger a_0) + \hat{N}_e$ ($\|\alpha\|_1 = 3$), applying BLISS with
$\xi_0 = 1, \boldsymbol{\xi} = 0$ yields an energetically equivalent Pauli-LCU Hamiltonian
$H(1, 0) = \frac{1}{2} X_0 X_1 + \frac{1}{2} Y_0 Y_1 + I$ with strictly reduced
$\|\alpha'\|_1 = 2 < 3$, raising the single-block LCU success probability on $|10\rangle$ from
$2/9$ to $1/2$. -/
theorem bliss_concrete_l1Norm_reduction :
    ∃ (H : LCUHamiltonian (Fin 2 → Bool) 5) (H' : LCUHamiltonian (Fin 2 → Bool) 3)
      (ψ : EuclideanSpace ℂ (Fin 2 → Bool)),
      H.hamiltonian =
        (jwCreate 2 0 * jwAnnihilate 2 1 + jwCreate 2 1 * jwAnnihilate 2 0) +
          electronNumberOp 2 ∧
      H'.hamiltonian = blissHamiltonian 2 H.hamiltonian 1 0 1 ∧
      electronNumberOp 2 * H.hamiltonian = H.hamiltonian * electronNumberOp 2 ∧
      ‖ψ‖ = 1 ∧
      electronNumberOp 2 *ᵥ ψ.ofLp = (1 : ℂ) • ψ.ofLp ∧
      H.l1Norm = 3 ∧ H'.l1Norm = 2 ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2 = 2 / 9 ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 :=
        ℂ) H'.rescaledHamiltonian ψ‖ ^ 2 = 1 / 2 := by
  let coeffH : Fin 5 → ℝ≥0 :=
    ![(1 / 2 : ℝ≥0), (1 / 2 : ℝ≥0), 1, (1 / 2 : ℝ≥0), (1 / 2 : ℝ≥0)]
  let phaseH : Fin 5 → ℝ := ![0, 0, 0, Real.pi, Real.pi]
  let opsH : Fin 5 → Fin 2 → PauliOp :=
    ![![PauliOp.X, PauliOp.X], ![PauliOp.Y, PauliOp.Y], ![PauliOp.I, PauliOp.I],
      ![PauliOp.Z, PauliOp.I], ![PauliOp.I, PauliOp.Z]]
  let coeffH' : Fin 3 → ℝ≥0 := ![(1 / 2 : ℝ≥0), (1 / 2 : ℝ≥0), 1]
  let phaseH' : Fin 3 → ℝ := ![0, 0, 0]
  let opsH' : Fin 3 → Fin 2 → PauliOp :=
    ![![PauliOp.X, PauliOp.X], ![PauliOp.Y, PauliOp.Y], ![PauliOp.I, PauliOp.I]]
  let H : LCUHamiltonian (Fin 2 → Bool) 5 := pauliLCU 2 5 coeffH phaseH opsH
  let H' : LCUHamiltonian (Fin 2 → Bool) 3 := pauliLCU 2 3 coeffH' phaseH' opsH'
  let b10 : Fin 2 → Bool := ![true, false]
  let ψ : EuclideanSpace ℂ (Fin 2 → Bool) := Cslib.Quantum.ket b10
  have hnorm1 : H.l1Norm = 3 := by
    rw [H.l1Norm_eq_sum]
    simp only [H, pauliLCU_coeff, Fin.sum_univ_five, coeffH, Matrix.cons_val]
    norm_num
  have hnorm2 : H'.l1Norm = 2 := by
    rw [H'.l1Norm_eq_sum]
    simp only [H', pauliLCU_coeff, Fin.sum_univ_three, coeffH', Matrix.cons_val]
    norm_num
  have hhop :
      jwCreate 2 0 * jwAnnihilate 2 1 + jwCreate 2 1 * jwAnnihilate 2 0 =
        ((1 / 2 : ℂ) • pauliStringMatrix ![PauliOp.X, PauliOp.X]) +
          ((1 / 2 : ℂ) • pauliStringMatrix ![PauliOp.Y, PauliOp.Y]) := by
    ext p q
    have hp : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    have hq : q = ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hp, hq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, sum_fin2_bool,
      jwCreate_apply, jwAnnihilate_apply, jwParitySign, jwParityCount_fin2_0, jwParityCount_fin2_1,
      update_fin2_0, update_fin2_1, pauliStringMatrix_apply, Fin.prod_univ_two,
      PauliOp.matrix_X, PauliOp.matrix_Y, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, vec2_eq_iff]
    cases p 0 <;> cases p 1 <;> cases q 0 <;> cases q 1 <;>
      norm_num [Complex.I_mul_I, Bool.not_true, Bool.not_false]
  have hnum :
      electronNumberOp 2 =
        pauliStringMatrix ![PauliOp.I, PauliOp.I] +
          ((-1 / 2 : ℂ) • pauliStringMatrix ![PauliOp.Z, PauliOp.I]) +
          ((-1 / 2 : ℂ) • pauliStringMatrix ![PauliOp.I, PauliOp.Z]) := by
    ext p q
    have hp : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    have hq : q = ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hp, hq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, electronNumberOp_apply,
      occupationCount_fin2, pauliStringMatrix_apply, Fin.prod_univ_two, PauliOp.matrix_I,
      PauliOp.matrix_Z, Cslib.Quantum.pauliZ_apply, Matrix.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, vec2_eq_iff]
    cases p 0 <;> cases p 1 <;> cases q 0 <;> cases q 1 <;> norm_num
  have hI2 : pauliStringMatrix ![PauliOp.I, PauliOp.I] =
      (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
    ext p q
    have hp : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    have hq : q = ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hp, hq]
    simp only [pauliStringMatrix_apply, Fin.prod_univ_two, PauliOp.matrix_I, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, vec2_eq_iff]
    cases p 0 <;> cases p 1 <;> cases q 0 <;> cases q 1 <;> simp
  have hH_eq :
      H.hamiltonian =
        (jwCreate 2 0 * jwAnnihilate 2 1 + jwCreate 2 1 * jwAnnihilate 2 0) +
          electronNumberOp 2 := by
    rw [H.hamiltonian_eq_sum, hhop, hnum]
    simp only [H, pauliLCU_coeff, pauliLCU_term, phasedPauliUnitary_coe, Fin.sum_univ_five,
      coeffH, phaseH, opsH, Matrix.cons_val, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      smul_smul]
    have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    simp only [hpi]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hH'_eq : H'.hamiltonian = blissHamiltonian 2 H.hamiltonian 1 0 1 := by
    rw [H'.hamiltonian_eq_sum, hH_eq]
    simp only [H', pauliLCU_coeff, pauliLCU_term, phasedPauliUnitary_coe, Fin.sum_univ_three,
      coeffH', phaseH', opsH', Matrix.cons_val, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.ofReal_one, Nat.cast_one, one_smul, one_mul, hI2, blissHamiltonian,
      blissShiftFactor, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, hhop]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hcomm : electronNumberOp 2 * H.hamiltonian = H.hamiltonian * electronNumberOp 2 := by
    rw [hH_eq, mul_add, add_mul, mul_add, add_mul,
      commute_electronNumberOp_create_mul_annihilate,
      commute_electronNumberOp_create_mul_annihilate]
  have hNe : electronNumberOp 2 *ᵥ ψ.ofLp = (1 : ℂ) • ψ.ofLp := by
    ext b
    rw [electronNumberOp_mulVec]
    simp only [ψ, Cslib.Quantum.ket_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hb : b = b10
    · subst hb
      have hoc : occupationCount b10 = 1 := by decide
      simp [hoc]
    · simp [hb]
  have hH_psi :
      Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) H.hamiltonian ψ =
        Cslib.Quantum.ket (![false, true] : Fin 2 → Bool) +
          Cslib.Quantum.ket b10 := by
    ext b
    rw [toEuclideanCLM_ofLp, hH_eq, hhop, WithLp.ofLp_add, Pi.add_apply]
    have hb : b = ![b 0, b 1] := by ext i; fin_cases i <;> rfl
    rw [hb]
    simp only [Matrix.mulVec, dotProduct, sum_fin2_bool, ψ, b10, Cslib.Quantum.ket_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, electronNumberOp_apply,
      occupationCount_fin2, pauliStringMatrix_apply, Fin.prod_univ_two, PauliOp.matrix_X,
      PauliOp.matrix_Y, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, vec2_eq_iff]
    cases b 0 <;> cases b 1 <;>
      norm_num [Complex.I_mul_I, Bool.not_true, Bool.not_false]
  have hnorm_Hpsi :
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) H.hamiltonian ψ‖ ^ 2 = 2 := by
    rw [hH_psi, EuclideanSpace.norm_sq_eq, sum_fin2_bool]
    simp only [WithLp.ofLp_add, Pi.add_apply, Cslib.Quantum.ket_apply, b10, vec2_eq_iff]
    norm_num
  have hp1 :
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2 = 2 / 9 := by
    rw [H.rescaledHamiltonian_eq_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, norm_smul,
      mul_pow, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, hnorm1,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), hnorm_Hpsi]
    norm_num
  have hp2 :
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 :=
        ℂ) H'.rescaledHamiltonian ψ‖ ^ 2 = 1 / 2 := by
    have heq : H'.hamiltonian *ᵥ ψ.ofLp = H.hamiltonian *ᵥ ψ.ofLp := by
      rw [hH'_eq]
      exact blissHamiltonian_mulVec_eq 2 H.hamiltonian 1 0 1 ψ.ofLp (by simpa using hNe)
    have hratio := lcu_successProb_ratio_of_equiv H H' (by linarith) (by linarith) 1 ψ
      (by simpa using heq)
    simp only [pow_one, mul_one, hnorm1, hnorm2, hp1] at hratio
    linarith
  exact ⟨H, H', ψ, hH_eq, hH'_eq, hcomm, Cslib.Quantum.norm_ket b10, hNe, hnorm1, hnorm2, hp1, hp2⟩

end BLISS

end Papers.arxiv_2511_09461
