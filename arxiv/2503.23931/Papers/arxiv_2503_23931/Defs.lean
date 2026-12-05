module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Sweke, Seongwook Shin, Elies
   Gil-Fuster, "Kernel-based dequantization of variational QML without Random Fourier Features",
   arXiv:2503.23931, https://arxiv.org/abs/2503.23931. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Kernel-Based Dequantization of Variational QML

This module defines the mathematical objects of Sweke, Shin, and Gil-Fuster,
*Kernel-based dequantization of variational QML without Random Fourier Features*
(`arXiv:2503.23931`):

* Symmetric Cartesian frequency grids (`SymmetricFreqGrid`, Section 2.7, Eqs. 16–20) and
  mirror-pair splittings (`FreqSplitting`, Section 2.1).
* Hamiltonian data-encoding strategies (`DataEncodingStrategy`) and parameterized quantum
  circuit (PQC) regression models (`PQCArchitecture`, `pqcUnitary`, `pqcModel`, Sections 2.1
  and 2.7, Eqs. 1, 15).
* The real trigonometric feature map `phiOmega`, general PQC-inspired kernels `pqcKernel`,
  reweighted PQC-inspired kernels `reweightedKernel`, and alternative real/complex feature
  maps `phiOne` and `phiTwo` (Sections 2.2–2.3, Eqs. 6–13).
* Open-boundary Matrix Product States (`MPS`), left-to-right transfer-matrix inner-product
  contraction (`MPS.innerContract`), and Matrix Product Operators (`MPO`) for Entangled
  Tensor Kernels (`etkEval`, Sections 3, 4, and 6).
-/

public section

namespace Papers.arxiv_2503_23931

open scoped ComplexConjugate Matrix

/-! ### Symmetric index helpers -/

/-- The central index `M` in `Fin (2 * M + 1)`, corresponding to frequency index `0` in
`{-M, ..., 0, ..., M}`. -/
def symCenter (M : ℕ) : Fin (2 * M + 1) :=
  ⟨M, by omega⟩

/-- The value of `symCenter M` is `M`. -/
@[simp]
theorem symCenter_val (M : ℕ) : (symCenter M).val = M := by
  rfl

/-- Reversing `symCenter M` fixes `symCenter M`. -/
@[simp]
theorem rev_symCenter (M : ℕ) : (symCenter M).rev = symCenter M := by
  ext
  simp [Fin.rev, symCenter]
  omega

/-- An index in `Fin (2 * M + 1)` is fixed by `Fin.rev` iff it equals `symCenter M`. -/
theorem rev_eq_self_iff {M : ℕ} (k : Fin (2 * M + 1)) : k.rev = k ↔ k = symCenter M := by
  constructor
  · intro h
    ext
    have hv := congrArg Fin.val h
    simp only [Fin.val_rev] at hv
    rw [symCenter_val]
    omega
  · rintro rfl
    exact rev_symCenter M

/-- The zero multi-index `(0, ..., 0)` on the grid `∏ j, {-M_j, ..., M_j}`. -/
def zeroIdx {d : ℕ} (M : Fin d → ℕ) : (j : Fin d) → Fin (2 * M j + 1) :=
  fun j ↦ symCenter (M j)

/-- Coordinate evaluation of `zeroIdx`. -/
@[simp]
theorem zeroIdx_apply {d : ℕ} (M : Fin d → ℕ) (j : Fin d) : zeroIdx M j = symCenter (M j) := by
  rfl

/-- The coordinatewise index-flip operator `π(k_1, ..., k_d) = (-k_1, ..., -k_d)`
(Section 3, line 431). -/
def flipIdx {d : ℕ} {M : Fin d → ℕ}
    (k : (j : Fin d) → Fin (2 * M j + 1)) : (j : Fin d) → Fin (2 * M j + 1) :=
  fun j ↦ (k j).rev

/-- Coordinate evaluation of `flipIdx`. -/
@[simp]
theorem flipIdx_apply {d : ℕ} {M : Fin d → ℕ}
    (k : (j : Fin d) → Fin (2 * M j + 1)) (j : Fin d) : flipIdx k j = (k j).rev := by
  rfl

/-- `flipIdx` is an involution. -/
@[simp]
theorem flipIdx_flipIdx {d : ℕ} {M : Fin d → ℕ}
    (k : (j : Fin d) → Fin (2 * M j + 1)) : flipIdx (flipIdx k) = k := by
  funext j
  exact Fin.rev_rev (k j)

/-- `flipIdx` fixes the zero multi-index. -/
@[simp]
theorem flipIdx_zeroIdx {d : ℕ} (M : Fin d → ℕ) : flipIdx (zeroIdx M) = zeroIdx M := by
  funext j
  exact rev_symCenter (M j)

/-- A multi-index is fixed by `flipIdx` iff it is `zeroIdx M`. -/
theorem flipIdx_eq_self_iff {d : ℕ} {M : Fin d → ℕ}
    (k : (j : Fin d) → Fin (2 * M j + 1)) : flipIdx k = k ↔ k = zeroIdx M := by
  constructor
  · intro h
    funext j
    exact (rev_eq_self_iff (k j)).mp (congrFun h j)
  · rintro rfl
    exact flipIdx_zeroIdx M

/-- `flipIdx` as an equivalence on multi-indices. -/
def flipIdxEquiv {d : ℕ} (M : Fin d → ℕ) :
    ((j : Fin d) → Fin (2 * M j + 1)) ≃ ((j : Fin d) → Fin (2 * M j + 1)) where
  toFun := flipIdx
  invFun := flipIdx
  left_inv := flipIdx_flipIdx
  right_inv := flipIdx_flipIdx

/-- Application of `flipIdxEquiv`. -/
@[simp]
theorem flipIdxEquiv_apply {d : ℕ} (M : Fin d → ℕ) (k : (j : Fin d) → Fin (2 * M j + 1)) :
    flipIdxEquiv M k = flipIdx k := by
  rfl

/-! ### Symmetric Cartesian frequency grids and mirror-pair splittings -/

/-- A symmetric Cartesian product frequency set
`Ω̃_D = Ω̃^(1)_D × ... × Ω̃^(d)_D ⊆ ℝ^d` with odd-cardinality symmetric coordinate labeling
`Ω̃^(j)_D = {-ω^(j)_{M_j}, ..., -ω^(j)_1, 0, ω^(j)_1, ..., ω^(j)_{M_j}}`
(Section 2.7, Eqs. 16–20). -/
@[ext]
structure SymmetricFreqGrid (d : ℕ) where
  /-- Half-size `M_j` of the `j`-th coordinate frequency set, so `|Ω̃^(j)_D| = 2 M_j + 1`. -/
  halfCount : Fin d → ℕ
  /-- Symmetric labeling `ω^(j)_{k_j}` of the `j`-th coordinate frequency set. -/
  coordFreq : (j : Fin d) → Fin (2 * halfCount j + 1) → ℝ
  /-- The central index maps to `0`. -/
  coordFreq_center : ∀ j, coordFreq j (symCenter (halfCount j)) = 0
  /-- Mirror symmetry `ω^(j)_{-k} = -ω^(j)_k`. -/
  coordFreq_rev : ∀ j k, coordFreq j k.rev = -coordFreq j k
  /-- Distinct indices label distinct coordinate frequencies. -/
  coordFreq_injective : ∀ j, Function.Injective (coordFreq j)

namespace SymmetricFreqGrid

variable {d : ℕ} (G : SymmetricFreqGrid d)

/-- The local dimension `M̃_j = 2 M_j + 1` at coordinate `j`. -/
abbrev localDim (j : Fin d) : ℕ :=
  2 * G.halfCount j + 1

/-- Explicit formula for `G.localDim j`. -/
theorem localDim_eq (j : Fin d) : G.localDim j = 2 * G.halfCount j + 1 :=
  rfl

/-- The type of multi-indices `(k_1, ..., k_d) ∈ ∏_j {-M_j, ..., M_j}`. -/
abbrev MultiIdx : Type :=
  (j : Fin d) → Fin (G.localDim j)

/-- The zero multi-index `(0, ..., 0)` of `G`. -/
def zero : G.MultiIdx :=
  zeroIdx G.halfCount

/-- Coordinate evaluation of `G.zero`. -/
@[simp]
theorem zero_apply (j : Fin d) : G.zero j = symCenter (G.halfCount j) := by
  rfl

/-- The multi-index frequency vector `ω_{k_1, ..., k_d} = (ω^(1)_{k_1}, ..., ω^(d)_{k_d}) ∈ ℝ^d`
(Section 2.7, Eq. 20). -/
noncomputable def freqVec (k : G.MultiIdx) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ G.coordFreq j (k j))

/-- Coordinate evaluation of `G.freqVec`. -/
@[simp]
theorem freqVec_apply (k : G.MultiIdx) (j : Fin d) : G.freqVec k j = G.coordFreq j (k j) := by
  rfl

/-- The zero multi-index maps to the zero frequency vector. -/
@[simp]
theorem freqVec_zero : G.freqVec G.zero = 0 := by
  ext j
  exact G.coordFreq_center j

/-- Flipping a multi-index negates its frequency vector. -/
@[simp]
theorem freqVec_flipIdx (k : G.MultiIdx) : G.freqVec (flipIdx k) = -G.freqVec k := by
  ext j
  exact G.coordFreq_rev j (k j)

/-- The multi-index labeling `k ↦ ω_k` is injective. -/
theorem freqVec_injective : Function.Injective G.freqVec := by
  intro k₁ k₂ h
  funext j
  exact G.coordFreq_injective j (congrFun (congrArg WithLp.ofLp h) j)

/-- The finite frequency set `Ω̃_D ⊆ ℝ^d` represented by `G`. -/
noncomputable def fullSet : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image G.freqVec

/-- Every multi-index frequency belongs to `G.fullSet`. -/
theorem freqVec_mem_fullSet (k : G.MultiIdx) : G.freqVec k ∈ G.fullSet :=
  Finset.mem_image_of_mem G.freqVec (Finset.mem_univ k)

/-- Membership characterization for `G.fullSet`. -/
theorem mem_fullSet_iff (ω : EuclideanSpace ℝ (Fin d)) :
    ω ∈ G.fullSet ↔ ∃ k : G.MultiIdx, G.freqVec k = ω := by
  simp [fullSet]

/-- Summing over `G.fullSet` equals summing over all multi-indices `G.MultiIdx`. -/
theorem sum_fullSet {α : Type*} [AddCommMonoid α] (f : EuclideanSpace ℝ (Fin d) → α) :
    ∑ ω ∈ G.fullSet, f ω = ∑ k : G.MultiIdx, f (G.freqVec k) := by
  classical
  rw [fullSet, Finset.sum_image (fun a _ b _ h ↦ G.freqVec_injective h)]

/-- The maximum local frequency count `M̃_max = max_j M̃_j` (Section 4, line 531). -/
def maxLocalDim : ℕ :=
  Finset.univ.sup G.localDim

/-- Every local dimension is at most `G.maxLocalDim`. -/
theorem localDim_le_maxLocalDim (j : Fin d) : G.localDim j ≤ G.maxLocalDim :=
  Finset.le_sup (f := G.localDim) (Finset.mem_univ j)

/-- Upper bound criterion for `G.maxLocalDim`. -/
theorem maxLocalDim_le {n : ℕ} (h : ∀ j : Fin d, G.localDim j ≤ n) : G.maxLocalDim ≤ n :=
  Finset.sup_le fun j _ ↦ h j

/-- Each local dimension `2 M_j + 1` is at least `1`. -/
theorem one_le_localDim (j : Fin d) : 1 ≤ G.localDim j := by
  dsimp [localDim]
  omega

/-- For `0 < d`, `G.maxLocalDim ≥ 1`. -/
theorem one_le_maxLocalDim (hd : 0 < d) : 1 ≤ G.maxLocalDim :=
  (G.one_le_localDim ⟨0, hd⟩).trans (G.localDim_le_maxLocalDim ⟨0, hd⟩)

/-- The minimum local frequency count `M̃_min = min_j M̃_j` for `d > 0`
(Section 2.7, Eq. 17). -/
def minLocalDim (hd : 0 < d) : ℕ :=
  (Finset.univ.image G.localDim).min'
    ⟨G.localDim ⟨0, hd⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- `G.minLocalDim hd` is at most every local dimension. -/
theorem minLocalDim_le_localDim (hd : 0 < d) (j : Fin d) :
    G.minLocalDim hd ≤ G.localDim j :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- The cardinality of `G.fullSet` equals `∏ j, M̃_j`. -/
theorem card_fullSet : G.fullSet.card = ∏ j : Fin d, G.localDim j := by
  classical
  rw [fullSet, Finset.card_image_of_injective _ G.freqVec_injective, Finset.card_univ,
    Fintype.card_pi]
  simp only [Fintype.card_fin]

/-- Exponential cardinality lower bound `|Ω̃_D| ≥ M̃_min^d` (Section 2.7, Eq. 17). -/
theorem card_fullSet_ge_pow (hd : 0 < d) : (G.minLocalDim hd) ^ d ≤ G.fullSet.card := by
  rw [G.card_fullSet]
  calc
    (G.minLocalDim hd) ^ d = ∏ _j : Fin d, G.minLocalDim hd := by
      simp [Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ j : Fin d, G.localDim j :=
      Finset.prod_le_prod fun j _ ↦ G.minLocalDim_le_localDim hd j

end SymmetricFreqGrid

/-- A mirror-pair splitting `Ω = {ω_0, ω_1, ..., ω_M}` of a symmetric frequency set
`Ω̃ = Ω ∪ (-Ω)` with `ω_0 = 0` and `Ω ∩ (-Ω) = {0}` (Section 2.1, line 296). -/
@[ext]
structure FreqSplitting (d M : ℕ) where
  /-- Enumeration `ω_0, ω_1, ..., ω_M` of `Ω`. -/
  freq : Fin (M + 1) → EuclideanSpace ℝ (Fin d)
  /-- `ω_0 = 0`. -/
  freq_zero : freq 0 = 0
  /-- Distinct indices label distinct frequencies. -/
  freq_injective : Function.Injective freq
  /-- Non-zero frequencies come in disjoint mirror pairs: `ω_i = -ω_j` implies `i = j = 0`. -/
  disjoint_neg : ∀ i j : Fin (M + 1), freq i = -freq j → i = 0 ∧ j = 0

namespace FreqSplitting

variable {d M : ℕ} (S : FreqSplitting d M)

/-- The half-frequency set `Ω = {ω_0, ..., ω_M}`. -/
noncomputable def halfSet : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image S.freq

/-- The full symmetric frequency set `Ω̃ = Ω ∪ (-Ω)`. -/
noncomputable def fullSet : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact S.halfSet ∪ S.halfSet.image Neg.neg

/-- `S` is a mirror-pair splitting of the Cartesian frequency grid `G`. -/
def SplitsGrid (G : SymmetricFreqGrid d) : Prop :=
  S.fullSet = G.fullSet

/-- Characterization of `FreqSplitting.SplitsGrid`. -/
theorem splitsGrid_iff (G : SymmetricFreqGrid d) : S.SplitsGrid G ↔ S.fullSet = G.fullSet := by
  rfl

/-- Membership characterization for `S.halfSet`. -/
theorem mem_halfSet_iff (ω : EuclideanSpace ℝ (Fin d)) :
    ω ∈ S.halfSet ↔ ∃ i : Fin (M + 1), S.freq i = ω := by
  simp [halfSet]

/-- Membership characterization for `S.fullSet`. -/
theorem mem_fullSet_iff (ω : EuclideanSpace ℝ (Fin d)) :
    ω ∈ S.fullSet ↔ (∃ i : Fin (M + 1), S.freq i = ω) ∨ (∃ i : Fin (M + 1), -S.freq i = ω) := by
  classical
  simp only [fullSet, halfSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨ω', ⟨i, rfl⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, rfl⟩
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨S.freq i, ⟨i, rfl⟩, rfl⟩

/-- Every non-zero index maps to a non-zero frequency. -/
theorem freq_succ_ne_zero (i : Fin M) : S.freq i.succ ≠ 0 := by
  intro h
  have h0 : S.freq i.succ = -S.freq 0 := by simp [h, S.freq_zero]
  exact Fin.succ_ne_zero i (S.disjoint_neg i.succ 0 h0).1

/-- No non-zero frequency in `Ω` equals the negation of another frequency in `Ω`. -/
theorem freq_succ_ne_neg (i : Fin M) (j : Fin (M + 1)) : S.freq i.succ ≠ -S.freq j := by
  intro h
  exact Fin.succ_ne_zero i (S.disjoint_neg i.succ j h).1

/-- `0 ∈ S.halfSet`. -/
theorem zero_mem_halfSet : (0 : EuclideanSpace ℝ (Fin d)) ∈ S.halfSet := by
  rw [← S.freq_zero]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)

/-- The intersection `Ω ∩ (-Ω)` is `{0}` (Section 2.1, line 296). -/
theorem halfSet_inter_neg : by
    classical
    exact S.halfSet ∩ S.halfSet.image Neg.neg = {0} := by
  classical
  ext ω
  simp only [Finset.mem_inter, Finset.mem_image, halfSet, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, rfl⟩, ⟨ω', ⟨j, rfl⟩, hω⟩⟩
    have hij := S.disjoint_neg i j hω.symm
    rw [hij.1, S.freq_zero]
  · rintro rfl
    refine ⟨⟨0, S.freq_zero⟩, 0, ⟨0, S.freq_zero⟩, neg_zero⟩

/-- Cardinality of `Ω` is `M + 1`. -/
theorem card_halfSet : S.halfSet.card = M + 1 := by
  rw [halfSet, Finset.card_image_of_injective _ S.freq_injective, Finset.card_univ,
    Fintype.card_fin]

/-- Cardinality of `Ω̃ = Ω ∪ (-Ω)` is `2 M + 1`. -/
theorem card_fullSet : S.fullSet.card = 2 * M + 1 := by
  classical
  have hneg : (S.halfSet.image Neg.neg).card = S.halfSet.card :=
    Finset.card_image_of_injective _ neg_injective
  have hunion := Finset.card_union_add_card_inter S.halfSet (S.halfSet.image Neg.neg)
  have hinter := S.halfSet_inter_neg
  have hcard : (S.halfSet ∩ S.halfSet.image Neg.neg).card = 1 := by
    rw [hinter, Finset.card_singleton]
  change (S.halfSet ∪ S.halfSet.image Neg.neg).card = 2 * M + 1
  rw [hneg, S.card_halfSet, hcard] at hunion
  omega

end FreqSplitting

/-! ### Hamiltonian data-encoding strategies and PQC models -/

/-- A Hamiltonian data-encoding strategy `D = (D^(1), ..., D^(d))` on a `q`-dimensional
quantum Hilbert space, where `D^(j) = {H^(j)_k | k ∈ [L_j]}` consists of `L_j` Hermitian
generator matrices encoding coordinate `x_j` (Section 2.7, Eqs. 15–16). -/
@[ext]
structure DataEncodingStrategy (d q : ℕ) where
  /-- Number `L_j` of data-encoding gates encoding coordinate `x_j`. -/
  numGates : Fin d → ℕ
  /-- Hermitian generator matrix `H^(j)_k` for coordinate `j` and gate `k`. -/
  hamiltonian : (j : Fin d) → Fin (numGates j) → Matrix (Fin q) (Fin q) ℂ
  /-- Every encoding generator is Hermitian. -/
  hamiltonian_isHermitian : ∀ j k, (hamiltonian j k).IsHermitian

/-- The Hamiltonian time-evolution gate `V(t) = exp(-i t H)` (Section 2.7, Eq. 15). -/
noncomputable def encodingGate {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ) (t : ℝ) :
    Matrix (Fin q) (Fin q) ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- Exponential formula for `encodingGate`. -/
theorem encodingGate_eq_exp {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ) (t : ℝ) :
    encodingGate H t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by
  rfl

/-- A parameterized quantum circuit (PQC) architecture using a Hamiltonian data-encoding
strategy `D` interleaved with data-independent variational unitaries `W_0(θ), ..., W_L(θ)`
and a Hermitian observable `O` (Sections 2.1 and 2.7). -/
structure PQCArchitecture (d q : ℕ) (Θ : Type*) where
  /-- Underlying Hamiltonian data-encoding strategy `D`. -/
  strategy : DataEncodingStrategy d q
  /-- Total number `L = ∑_j L_j` of data-encoding gates in the circuit. -/
  depth : ℕ
  /-- Ordering of the `L` data-encoding gates `(j, k)` in the circuit. -/
  gateOrder : Fin depth ≃ Σ j : Fin d, Fin (strategy.numGates j)
  /-- Data-independent variational unitaries `W_0(θ), ..., W_L(θ) ∈ U(q)`. -/
  varUnitary : Θ → Fin (depth + 1) → Matrix.unitaryGroup (Fin q) ℂ
  /-- Measurement observable `O`. -/
  observable : Matrix (Fin q) (Fin q) ℂ
  /-- The observable `O` is Hermitian. -/
  observable_isHermitian : observable.IsHermitian

/-- Prefix product of circuit layers up to depth `m ≤ C.depth`:
`U_0 = W_0(θ)` and `U_{m+1} = W_{m+1}(θ) · V_{m}(x) · U_m`. -/
noncomputable def pqcPrefixUnitary {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) :
    (m : ℕ) → m ≤ C.depth → Matrix (Fin q) (Fin q) ℂ
  | 0, _ => (C.varUnitary θ 0 : Matrix (Fin q) (Fin q) ℂ)
  | m + 1, hm =>
      let idx := C.gateOrder ⟨m, hm⟩
      let H := C.strategy.hamiltonian idx.1 idx.2
      (C.varUnitary θ ⟨m + 1, Nat.lt_succ_of_le hm⟩ : Matrix (Fin q) (Fin q) ℂ) *
        encodingGate H (x idx.1) *
        pqcPrefixUnitary C θ x m (Nat.le_of_succ_le hm)

/-- Base case of `pqcPrefixUnitary`. -/
theorem pqcPrefixUnitary_zero {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) :
    pqcPrefixUnitary C θ x 0 (Nat.zero_le _) = (C.varUnitary θ 0 : Matrix (Fin q) (Fin q) ℂ) := by
  rfl

/-- Recursive step of `pqcPrefixUnitary`. -/
theorem pqcPrefixUnitary_succ {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) (hm : m + 1 ≤ C.depth) :
    pqcPrefixUnitary C θ x (m + 1) hm =
      (C.varUnitary θ ⟨m + 1, Nat.lt_succ_of_le hm⟩ : Matrix (Fin q) (Fin q) ℂ) *
        encodingGate (C.strategy.hamiltonian (C.gateOrder ⟨m, hm⟩).1 (C.gateOrder ⟨m, hm⟩).2)
          (x (C.gateOrder ⟨m, hm⟩).1) *
        pqcPrefixUnitary C θ x m (Nat.le_of_succ_le hm) := by
  rfl

/-- The full unitary `U(x, θ)` realized by the PQC architecture `C` (Section 2.1). -/
noncomputable def pqcUnitary {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin q) (Fin q) ℂ :=
  pqcPrefixUnitary C θ x C.depth le_rfl

/-- Equation lemma for `pqcUnitary`. -/
theorem pqcUnitary_eq_prefix {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) :
    pqcUnitary C θ x = pqcPrefixUnitary C θ x C.depth le_rfl := by
  rfl

/-- The complex expectation value `⟨0 | U(x, θ)† O U(x, θ) | 0⟩` (Section 2.1, Eq. 1). -/
noncomputable def pqcExpectationComplex {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (hq : 0 < q) (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((pqcUnitary C θ x)ᴴ * C.observable * pqcUnitary C θ x) ⟨0, hq⟩ ⟨0, hq⟩

/-- Matrix-entry formula for `pqcExpectationComplex`. -/
theorem pqcExpectationComplex_eq {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (hq : 0 < q) (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) :
    pqcExpectationComplex C hq θ x =
      ((pqcUnitary C θ x)ᴴ * C.observable * pqcUnitary C θ x) ⟨0, hq⟩ ⟨0, hq⟩ := by
  rfl

/-- The real-valued PQC model `f_θ(x) = Re ⟨0 | U(x, θ)† O U(x, θ) | 0⟩` (Section 2.1, Eq. 1).
Since `O` is Hermitian, the imaginary part vanishes (`pqcExpectationComplex_eq_ofReal`). -/
noncomputable def pqcModel {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (hq : 0 < q) (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (pqcExpectationComplex C hq θ x).re

/-- Evaluation of `pqcModel` as the real part of `pqcExpectationComplex`. -/
theorem pqcModel_eq_re {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (hq : 0 < q) (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) :
    pqcModel C hq θ x = (pqcExpectationComplex C hq θ x).re := by
  rfl

/-! ### Linear feature map and PQC-inspired kernels -/

/-- Helper encoding a vector `(v_0, u_1, w_1, ..., u_M, w_M)` into `ℝ^(2 M + 1)`. -/
noncomputable def packTrigVec {M : ℕ} (v₀ : ℝ) (u w : Fin M → ℝ) :
    EuclideanSpace ℝ (Fin (2 * M + 1)) :=
  WithLp.toLp 2 fun idx : Fin (2 * M + 1) ↦
    if _ : idx.val = 0 then v₀
    else if idx.val % 2 = 1 then u ⟨(idx.val - 1) / 2, by omega⟩
    else w ⟨(idx.val - 1) / 2, by omega⟩

/-- The `0`-th coordinate of `packTrigVec`. -/
@[simp]
theorem packTrigVec_zero {M : ℕ} (v₀ : ℝ) (u w : Fin M → ℝ) :
    packTrigVec v₀ u w 0 = v₀ := by
  simp [packTrigVec]

/-- The odd (`2 i + 1`) coordinate of `packTrigVec`. -/
@[simp]
theorem packTrigVec_odd {M : ℕ} (v₀ : ℝ) (u w : Fin M → ℝ) (i : Fin M) :
    packTrigVec v₀ u w ⟨2 * i.val + 1, by omega⟩ = u i := by
  have h2 : (2 * i.val + 1) % 2 = 1 := by omega
  simp [packTrigVec, h2]

/-- The even (`2 i + 2`) coordinate of `packTrigVec`. -/
@[simp]
theorem packTrigVec_even {M : ℕ} (v₀ : ℝ) (u w : Fin M → ℝ) (i : Fin M) :
    packTrigVec v₀ u w ⟨2 * i.val + 2, by omega⟩ = w i := by
  have h1 : (2 * i.val + 2) ≠ 0 := by omega
  have h2 : (2 * i.val + 2) % 2 ≠ 1 := by omega
  have h3 : (2 * i.val + 2 - 1) / 2 = i.val := by omega
  simp only [packTrigVec, WithLp.ofLp_toLp, h1, ↓reduceDIte, h2, ↓reduceIte]
  exact congrArg w (Fin.ext h3)

/-- Splitting a sum over `Fin (2 * M + 1)` into index `0`, odd indices `2 i + 1`,
and even indices `2 i + 2`. -/
theorem sum_fin_two_mul_add_one {α : Type*} [AddCommMonoid α] {M : ℕ}
    (f : Fin (2 * M + 1) → α) :
    ∑ idx : Fin (2 * M + 1), f idx =
      f 0 + ∑ i : Fin M, (f ⟨2 * i.val + 1, by omega⟩ + f ⟨2 * i.val + 2, by omega⟩) := by
  induction M with
  | zero =>
      simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hsplit :
          ∑ i : Fin (2 * (m + 1)), f i.castSucc =
            (∑ x : Fin (2 * m + 1), f ⟨x.val, by omega⟩) + f ⟨2 * m + 1, by omega⟩ := by
        let e : Fin ((2 * m + 1) + 1) ≃ Fin (2 * (m + 1)) := finCongr (by omega)
        rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
        rfl
      rw [hsplit, ih (fun idx : Fin (2 * m + 1) ↦ f ⟨idx.val, by omega⟩), Fin.sum_univ_castSucc]
      have heven : Fin.last (2 * (m + 1)) =
          (⟨2 * m + 2, by omega⟩ : Fin (2 * (m + 1) + 1)) := by
        ext
        simp
        omega
      have h0 : (⟨(0 : Fin (2 * m + 1)).val, by omega⟩ : Fin (2 * (m + 1) + 1)) = 0 := rfl
      simp only [Fin.val_castSucc, Fin.val_last, heven, h0, add_assoc]

/-- The real trigonometric feature map
`φ_Ω(x) = (1, cos⟨ω_1, x⟩, sin⟨ω_1, x⟩, ..., cos⟨ω_M, x⟩, sin⟨ω_M, x⟩) ∈ ℝ^(2M+1)`
(Section 2.2, Eq. 7). -/
noncomputable def phiOmega {d M : ℕ} (S : FreqSplitting d M)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (2 * M + 1)) :=
  packTrigVec 1
    (fun i ↦ Real.cos (inner ℝ (S.freq i.succ) x))
    (fun i ↦ Real.sin (inner ℝ (S.freq i.succ) x))

/-- The `0`-th entry of `phiOmega` is `1`. -/
@[simp]
theorem phiOmega_zero {d M : ℕ} (S : FreqSplitting d M) (x : EuclideanSpace ℝ (Fin d)) :
    phiOmega S x 0 = 1 :=
  packTrigVec_zero _ _ _

/-- The `(2i+1)`-st entry of `phiOmega` is `cos⟨ω_{i+1}, x⟩`. -/
@[simp]
theorem phiOmega_odd {d M : ℕ} (S : FreqSplitting d M) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin M) :
    phiOmega S x ⟨2 * i.val + 1, by omega⟩ = Real.cos (inner ℝ (S.freq i.succ) x) :=
  packTrigVec_odd _ _ _ i

/-- The `(2i+2)`-nd entry of `phiOmega` is `sin⟨ω_{i+1}, x⟩`. -/
@[simp]
theorem phiOmega_even {d M : ℕ} (S : FreqSplitting d M) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin M) :
    phiOmega S x ⟨2 * i.val + 2, by omega⟩ = Real.sin (inner ℝ (S.freq i.succ) x) :=
  packTrigVec_even _ _ _ i

/-- A kernel defined from a feature map `φ : ℝ^d → ℝ^{d'}` and matrix `A ∈ ℝ^{d' × d'}` via
`K_{(φ, A)}(x, x') = ⟨φ(x), A φ(x')⟩` (Section 2.3, Eq. 8). -/
noncomputable def featureKernel {d d' : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d'))
    (A : Matrix (Fin d') (Fin d') ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct (φ x) (A.mulVec (φ x'))

/-- Dot-product formula for `featureKernel`. -/
theorem featureKernel_eq_dotProduct {d d' : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d'))
    (A : Matrix (Fin d') (Fin d') ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    featureKernel φ A x x' = dotProduct (φ x) (A.mulVec (φ x')) := by
  rfl

/-- Equation lemma expressing `featureKernel` as an explicit double sum. -/
theorem featureKernel_eq_sum {d d' : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d'))
    (A : Matrix (Fin d') (Fin d') ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    featureKernel φ A x x' = ∑ i : Fin d', ∑ j : Fin d', φ x i * (A i j * φ x' j) := by
  simp only [featureKernel, dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- A PQC-inspired kernel `K_{(Ω, A)} = K_{(φ_Ω, A)}` (Section 2.3). -/
noncomputable def pqcKernel {d M : ℕ} (S : FreqSplitting d M)
    (A : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  featureKernel (phiOmega S) A x x'

/-- Reduction of `pqcKernel` to `featureKernel`. -/
theorem pqcKernel_eq_featureKernel {d M : ℕ} (S : FreqSplitting d M)
    (A : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    pqcKernel S A x x' = featureKernel (phiOmega S) A x x' := by
  rfl

/-- Predicate that a weighting vector `w ∈ ℝ^{M+1}` has all components strictly non-zero
(Section 2.3, line 325; Section 3, line 415). -/
def IsWeighting {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + 1))) : Prop :=
  ∀ i : Fin (M + 1), w i ≠ 0

/-- Characterization of `IsWeighting`. -/
theorem isWeighting_iff {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + 1))) :
    IsWeighting w ↔ ∀ i : Fin (M + 1), w i ≠ 0 := by
  rfl

/-- The diagonal reweighting matrix
`A_w = diag((1 / ‖w‖_2) (w_0, w_1, w_1, ..., w_M, w_M))` (Section 2.3, Eq. 9). -/
noncomputable def weightDiag {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + 1))) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ :=
  Matrix.diagonal fun idx : Fin (2 * M + 1) ↦
    ‖w‖⁻¹ * packTrigVec (w 0) (fun i ↦ w i.succ) (fun i ↦ w i.succ) idx

/-- The positive definite diagonal matrix `Ã_w = A_w^2` (Section 2.3, line 329). -/
noncomputable def weightMatrix {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + 1))) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ :=
  weightDiag w * weightDiag w

/-- Explicit diagonal entries of `weightDiag`. -/
theorem weightDiag_zero {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + 1))) :
    weightDiag w 0 0 = ‖w‖⁻¹ * w 0 := by
  simp [weightDiag]

/-- Explicit odd diagonal entries of `weightDiag`. -/
theorem weightDiag_odd {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + 1))) (i : Fin M) :
    weightDiag w ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val + 1, by omega⟩ = ‖w‖⁻¹ * w i.succ := by
  simp [weightDiag]

/-- Explicit even diagonal entries of `weightDiag`. -/
theorem weightDiag_even {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + 1))) (i : Fin M) :
    weightDiag w ⟨2 * i.val + 2, by omega⟩ ⟨2 * i.val + 2, by omega⟩ = ‖w‖⁻¹ * w i.succ := by
  simp [weightDiag]

/-- `weightMatrix w` is the diagonal matrix with squared entries of `weightDiag w`. -/
theorem weightMatrix_eq_diagonal {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + 1))) :
    weightMatrix w =
      Matrix.diagonal fun idx : Fin (2 * M + 1) ↦
        (‖w‖⁻¹ * packTrigVec (w 0) (fun i ↦ w i.succ) (fun i ↦ w i.succ) idx) ^ 2 := by
  rw [weightMatrix, weightDiag, Matrix.diagonal_mul_diagonal]
  congr 1
  funext idx
  ring

/-- The reweighted PQC-inspired kernel `K_{(Ω, w)} = K_{(Ω, Ã_w)}` (Section 2.3, Eq. 10). -/
noncomputable def reweightedKernel {d M : ℕ} (S : FreqSplitting d M)
    (w : EuclideanSpace ℝ (Fin (M + 1)))
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pqcKernel S (weightMatrix w) x x'

/-- Reduction of `reweightedKernel` to `pqcKernel`. -/
theorem reweightedKernel_eq_pqcKernel {d M : ℕ} (S : FreqSplitting d M)
    (w : EuclideanSpace ℝ (Fin (M + 1)))
    (x x' : EuclideanSpace ℝ (Fin d)) :
    reweightedKernel S w x x' = pqcKernel S (weightMatrix w) x x' := by
  rfl

/-- The canonical weighting `w = (1, ..., 1)` (Section 2.3, line 333). -/
noncomputable def canonicalWeight (M : ℕ) : EuclideanSpace ℝ (Fin (M + 1)) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Coordinate evaluation of `canonicalWeight`. -/
@[simp]
theorem canonicalWeight_apply (M : ℕ) (i : Fin (M + 1)) : canonicalWeight M i = 1 := by
  rfl

/-- The first alternative feature map `φ^(1)_{(Ω, w)}(x) ∈ ℝ^(2M+1)` (Section 2.3, Eq. 11). -/
noncomputable def phiOne {d M : ℕ} (S : FreqSplitting d M)
    (w : EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (2 * M + 1)) :=
  WithLp.toLp 2 ((weightDiag w).mulVec (phiOmega S x))

/-- Coordinate formula for `phiOne`. -/
theorem phiOne_apply {d M : ℕ} (S : FreqSplitting d M)
    (w : EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (idx : Fin (2 * M + 1)) :
    phiOne S w x idx =
      ‖w‖⁻¹ * packTrigVec (w 0) (fun i ↦ w i.succ) (fun i ↦ w i.succ) idx * phiOmega S x idx := by
  simp [phiOne, weightDiag, Matrix.mulVec_diagonal]

/-- The `0`-th coordinate of `phiOne`. -/
@[simp]
theorem phiOne_zero {d M : ℕ} (S : FreqSplitting d M) (w : EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    phiOne S w x 0 = ‖w‖⁻¹ * w 0 := by
  simp [phiOne, weightDiag, Matrix.mulVec_diagonal]

/-- The `(2i+1)`-st coordinate of `phiOne`. -/
@[simp]
theorem phiOne_odd {d M : ℕ} (S : FreqSplitting d M) (w : EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    phiOne S w x ⟨2 * i.val + 1, by omega⟩ =
      ‖w‖⁻¹ * w i.succ * Real.cos (inner ℝ (S.freq i.succ) x) := by
  simp [phiOne, weightDiag, Matrix.mulVec_diagonal]

/-- The `(2i+2)`-nd coordinate of `phiOne`. -/
@[simp]
theorem phiOne_even {d M : ℕ} (S : FreqSplitting d M) (w : EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    phiOne S w x ⟨2 * i.val + 2, by omega⟩ =
      ‖w‖⁻¹ * w i.succ * Real.sin (inner ℝ (S.freq i.succ) x) := by
  simp [phiOne, weightDiag, Matrix.mulVec_diagonal]

/-- The second (complex exponential) alternative feature map
`φ^(2)_{(Ω, w)}(x) ∈ ℂ^(2M+1)` ordered as
`(w_M e^{-i⟨ω_M, x⟩}, ..., w_1 e^{-i⟨ω_1, x⟩}, √2 w_0, w_1 e^{i⟨ω_1, x⟩}, ..., w_M e^{i⟨ω_M, x⟩})`
normalized by `1 / (√2 ‖w‖_2)` (Section 2.3, Eq. 12). -/
noncomputable def phiTwo {d M : ℕ} (S : FreqSplitting d M)
    (w : EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin (2 * M + 1)) :=
  WithLp.toLp 2 fun idx : Fin (2 * M + 1) ↦
    ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) *
      if hlt : idx.val < M then
        let i : Fin M := ⟨M - 1 - idx.val, by omega⟩
        (w i.succ : ℂ) * Complex.exp (-Complex.I * (inner ℝ (S.freq i.succ) x : ℂ))
      else if _ : idx.val = M then
        (Real.sqrt 2 : ℂ) * (w 0 : ℂ)
      else
        let i : Fin M := ⟨idx.val - M - 1, by omega⟩
        (w i.succ : ℂ) * Complex.exp (Complex.I * (inner ℝ (S.freq i.succ) x : ℂ))

/-- Center entry of `phiTwo`. -/
@[simp]
theorem phiTwo_center {d M : ℕ} (S : FreqSplitting d M) (w : EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    phiTwo S w x (symCenter M) = ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) * ((Real.sqrt 2 : ℂ) * (w 0 : ℂ)) := by
  simp [phiTwo, symCenter]

/-- Negative-frequency entry of `phiTwo` at index `M - 1 - i`. -/
theorem phiTwo_neg {d M : ℕ} (S : FreqSplitting d M) (w : EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    phiTwo S w x ⟨M - 1 - i.val, by omega⟩ =
      ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) *
        ((w i.succ : ℂ) * Complex.exp (-Complex.I * (inner ℝ (S.freq i.succ) x : ℂ))) := by
  have hlt : M - 1 - i.val < M := by omega
  have hsub : (⟨M - 1 - (M - 1 - i.val), by omega⟩ : Fin M) = i := by
    ext
    simp
    omega
  simp only [phiTwo, WithLp.ofLp_toLp, hlt, ↓reduceDIte, hsub]

/-- Positive-frequency entry of `phiTwo` at index `M + 1 + i`. -/
theorem phiTwo_pos {d M : ℕ} (S : FreqSplitting d M) (w : EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    phiTwo S w x ⟨M + 1 + i.val, by omega⟩ =
      ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) *
        ((w i.succ : ℂ) * Complex.exp (Complex.I * (inner ℝ (S.freq i.succ) x : ℂ))) := by
  have hlt : ¬ (M + 1 + i.val < M) := by omega
  have heq : M + 1 + i.val ≠ M := by omega
  have hsub : (⟨M + 1 + i.val - M - 1, by omega⟩ : Fin M) = i := by
    ext
    simp
    omega
  simp only [phiTwo, WithLp.ofLp_toLp, hlt, ↓reduceDIte, heq, hsub]

/-! ### Open-boundary Matrix Product States (MPS) and Matrix Product Operators (MPO) -/

/-- An open-boundary Matrix Product State (MPS) over a scalar type `𝕜` on `d` sites with
physical dimensions `physDim : Fin d → ℕ` and virtual bond dimensions
`bondDim : Fin (d + 1) → ℕ` satisfying `bondDim 0 = 1` and `bondDim (Fin.last d) = 1`
(Sections 3 and 4). -/
structure MPS (𝕜 : Type*) {d : ℕ} (physDim : Fin d → ℕ) where
  /-- Virtual bond dimensions along the chain, with `bondDim 0 = bondDim d = 1`. -/
  bondDim : Fin (d + 1) → ℕ
  /-- Left boundary bond dimension is `1`. -/
  bondDim_zero : bondDim 0 = 1
  /-- Right boundary bond dimension is `1`. -/
  bondDim_last : bondDim (Fin.last d) = 1
  /-- Site tensor `A^(j)[k_j] ∈ 𝕜^{D_j × D_{j+1}}`. -/
  site : (j : Fin d) → Fin (physDim j) →
    Matrix (Fin (bondDim ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (Fin (bondDim ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) 𝕜

namespace MPS

variable {𝕜 : Type*} {d : ℕ} {physDim : Fin d → ℕ}

/-- The maximum bond dimension `D = max_j D_j` of an MPS. -/
def maxBondDim (A : MPS 𝕜 physDim) : ℕ :=
  Finset.univ.sup A.bondDim

/-- Every bond dimension of `A` is at most `A.maxBondDim`. -/
theorem bondDim_le_maxBondDim (A : MPS 𝕜 physDim) (j : Fin (d + 1)) :
    A.bondDim j ≤ A.maxBondDim :=
  Finset.le_sup (f := A.bondDim) (Finset.mem_univ j)

/-- Upper bound criterion for `MPS.maxBondDim`. -/
theorem maxBondDim_le (A : MPS 𝕜 physDim) {n : ℕ} (h : ∀ j : Fin (d + 1), A.bondDim j ≤ n) :
    A.maxBondDim ≤ n :=
  Finset.sup_le fun j _ ↦ h j

/-- Two MPSs with identical bond-dimension profiles have the same `maxBondDim`. -/
theorem maxBondDim_congr {𝕜' : Type*} (A : MPS 𝕜 physDim) (B : MPS 𝕜' physDim)
    (h : ∀ j : Fin (d + 1), A.bondDim j = B.bondDim j) :
    A.maxBondDim = B.maxBondDim := by
  unfold maxBondDim
  exact Finset.sup_congr rfl fun j _ ↦ h j

/-- Since `bondDim 0 = 1`, `A.maxBondDim ≥ 1`. -/
theorem one_le_maxBondDim (A : MPS 𝕜 physDim) : 1 ≤ A.maxBondDim := by
  calc
    1 = A.bondDim 0 := A.bondDim_zero.symm
    _ ≤ A.maxBondDim := A.bondDim_le_maxBondDim 0

/-- Left-to-right matrix-vector product across the first `m ≤ d` sites of an MPS. -/
def prefixVec [Semiring 𝕜] (A : MPS 𝕜 physDim) (k : (j : Fin d) → Fin (physDim j)) :
    (m : ℕ) → (hm : m ≤ d) → Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩) → 𝕜
  | 0, _ => fun _ ↦ 1
  | m + 1, hm =>
      Matrix.vecMul (A.prefixVec k m (Nat.le_of_succ_le hm))
        (A.site ⟨m, hm⟩ (k ⟨m, hm⟩))

/-- Base case of `MPS.prefixVec`. -/
@[simp]
theorem prefixVec_zero [Semiring 𝕜] (A : MPS 𝕜 physDim) (k : (j : Fin d) → Fin (physDim j))
    (hm : 0 ≤ d) (α : Fin (A.bondDim ⟨0, Nat.lt_succ_of_le hm⟩)) :
    A.prefixVec k 0 hm α = 1 := by
  rfl

/-- Step equation of `MPS.prefixVec`. -/
theorem prefixVec_succ [Semiring 𝕜] (A : MPS 𝕜 physDim) (k : (j : Fin d) → Fin (physDim j))
    (m : ℕ) (hm : m + 1 ≤ d) :
    A.prefixVec k (m + 1) hm =
      Matrix.vecMul (A.prefixVec k m (Nat.le_of_succ_le hm))
        (A.site ⟨m, hm⟩ (k ⟨m, hm⟩)) := by
  rfl

/-- `MPS.prefixVec` at prefix length `m` depends only on the first `m` coordinates of `k`. -/
theorem prefixVec_congr [Semiring 𝕜] (A : MPS 𝕜 physDim)
    {k₁ k₂ : (j : Fin d) → Fin (physDim j)} :
    ∀ (m : ℕ) (hm : m ≤ d),
      (∀ (j : Fin d), j.val < m → k₁ j = k₂ j) →
      A.prefixVec k₁ m hm = A.prefixVec k₂ m hm
  | 0, _, _ => rfl
  | m + 1, hm, h => by
      simp only [prefixVec_succ]
      rw [prefixVec_congr A m (Nat.le_of_succ_le hm) (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
        h ⟨m, hm⟩ (Nat.lt_succ_self m)]

/-- The scalar tensor entry `T_{k_1, ..., k_d} = (A^(0)[k_0] ⋯ A^(d-1)[k_{d-1}])_{0, 0}`
represented by an MPS (Section 3, Eq. 22). -/
def eval [Semiring 𝕜] (A : MPS 𝕜 physDim) (k : (j : Fin d) → Fin (physDim j)) : 𝕜 :=
  A.prefixVec k d le_rfl ⟨0, by
    change 0 < A.bondDim (Fin.last d)
    rw [A.bondDim_last]
    omega⟩

/-- Characterization of `MPS.eval` via `MPS.prefixVec` at the last bond. -/
theorem eval_eq_prefixVec [Semiring 𝕜] (A : MPS 𝕜 physDim) (k : (j : Fin d) → Fin (physDim j))
    (α : Fin (A.bondDim ⟨d, Nat.lt_succ_self d⟩)) :
    A.eval k = A.prefixVec k d le_rfl α := by
  have h1 : A.bondDim ⟨d, Nat.lt_succ_self d⟩ = 1 := A.bondDim_last
  have hα0 : α.val = 0 := by
    have hlt := α.isLt
    omega
  exact congrArg (A.prefixVec k d le_rfl) (Fin.ext hα0.symm)

/-- Left-to-right transfer-matrix environment `E_m ∈ 𝕜^{b_m × b'_m}` for the standard
edge-bond-bond inner-product contraction of two MPSs (Section 4, line 534):
`E_0 = (1)` and `E_{m+1} = ∑_{k_m} (A^(m)[k_m])† E_m B^(m)[k_m]`. -/
def innerEnv [CommSemiring 𝕜] [StarRing 𝕜] (A B : MPS 𝕜 physDim) :
    (m : ℕ) → (hm : m ≤ d) →
      Matrix (Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩))
        (Fin (B.bondDim ⟨m, Nat.lt_succ_of_le hm⟩)) 𝕜
  | 0, _ => fun _ _ ↦ 1
  | m + 1, hm =>
      ∑ k : Fin (physDim ⟨m, hm⟩),
        (A.site ⟨m, hm⟩ k)ᴴ * (innerEnv A B m (Nat.le_of_succ_le hm) * B.site ⟨m, hm⟩ k)

/-- Base case of `MPS.innerEnv`. -/
@[simp]
theorem innerEnv_zero [CommSemiring 𝕜] [StarRing 𝕜] (A B : MPS 𝕜 physDim)
    (hm : 0 ≤ d)
    (α : Fin (A.bondDim ⟨0, Nat.lt_succ_of_le hm⟩))
    (β : Fin (B.bondDim ⟨0, Nat.lt_succ_of_le hm⟩)) :
    innerEnv A B 0 hm α β = 1 := by
  rfl

/-- Step equation of `MPS.innerEnv`. -/
theorem innerEnv_succ [CommSemiring 𝕜] [StarRing 𝕜] (A B : MPS 𝕜 physDim)
    (m : ℕ) (hm : m + 1 ≤ d) :
    innerEnv A B (m + 1) hm =
      ∑ k : Fin (physDim ⟨m, hm⟩),
        (A.site ⟨m, hm⟩ k)ᴴ * (innerEnv A B m (Nat.le_of_succ_le hm) * B.site ⟨m, hm⟩ k) := by
  rfl

/-- Exact edge-bond-bond inner-product contraction `⟨A | B⟩` of two MPSs. -/
def innerContract [CommSemiring 𝕜] [StarRing 𝕜] (A B : MPS 𝕜 physDim) : 𝕜 :=
  innerEnv A B d le_rfl
    ⟨0, by change 0 < A.bondDim (Fin.last d); rw [A.bondDim_last]; omega⟩
    ⟨0, by change 0 < B.bondDim (Fin.last d); rw [B.bondDim_last]; omega⟩

/-- Equation lemma for `MPS.innerContract`. -/
theorem innerContract_eq_innerEnv [CommSemiring 𝕜] [StarRing 𝕜] (A B : MPS 𝕜 physDim)
    (α : Fin (A.bondDim ⟨d, Nat.lt_succ_self d⟩))
    (β : Fin (B.bondDim ⟨d, Nat.lt_succ_self d⟩)) :
    innerContract A B = innerEnv A B d le_rfl α β := by
  have hA : A.bondDim ⟨d, Nat.lt_succ_self d⟩ = 1 := A.bondDim_last
  have hB : B.bondDim ⟨d, Nat.lt_succ_self d⟩ = 1 := B.bondDim_last
  have hα0 : α.val = 0 := by
    have hlt := α.isLt
    omega
  have hβ0 : β.val = 0 := by
    have hlt := β.isLt
    omega
  have hα : (⟨0, by change 0 < A.bondDim (Fin.last d); rw [A.bondDim_last]; omega⟩ :
      Fin (A.bondDim ⟨d, Nat.lt_succ_self d⟩)) = α := Fin.ext hα0.symm
  have hβ : (⟨0, by change 0 < B.bondDim (Fin.last d); rw [B.bondDim_last]; omega⟩ :
      Fin (B.bondDim ⟨d, Nat.lt_succ_self d⟩)) = β := Fin.ext hβ0.symm
  simp only [innerContract, hα, hβ]

end MPS

/-- An open-boundary Matrix Product Operator (MPO) over `𝕜` on `d` sites with local physical
dimensions `physDim : Fin d → ℕ` (Section 6). -/
structure MPO (𝕜 : Type*) {d : ℕ} (physDim : Fin d → ℕ) where
  /-- Virtual bond dimensions along the MPO chain, with `bondDim 0 = bondDim d = 1`. -/
  bondDim : Fin (d + 1) → ℕ
  /-- Left boundary bond dimension is `1`. -/
  bondDim_zero : bondDim 0 = 1
  /-- Right boundary bond dimension is `1`. -/
  bondDim_last : bondDim (Fin.last d) = 1
  /-- Site operator tensor `W^(j)[k_j, l_j] ∈ 𝕜^{r_j × r_{j+1}}`. -/
  site : (j : Fin d) → Fin (physDim j) → Fin (physDim j) →
    Matrix (Fin (bondDim ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (Fin (bondDim ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) 𝕜

namespace MPO

variable {𝕜 : Type*} {d : ℕ} {physDim : Fin d → ℕ}

/-- The maximum bond dimension of an MPO. -/
def maxBondDim (W : MPO 𝕜 physDim) : ℕ :=
  Finset.univ.sup W.bondDim

/-- Every bond dimension of `W` is at most `W.maxBondDim`. -/
theorem bondDim_le_maxBondDim (W : MPO 𝕜 physDim) (j : Fin (d + 1)) :
    W.bondDim j ≤ W.maxBondDim :=
  Finset.le_sup (f := W.bondDim) (Finset.mem_univ j)

/-- Upper bound criterion for `MPO.maxBondDim`. -/
theorem maxBondDim_le (W : MPO 𝕜 physDim) {n : ℕ} (h : ∀ j : Fin (d + 1), W.bondDim j ≤ n) :
    W.maxBondDim ≤ n :=
  Finset.sup_le fun j _ ↦ h j

/-- Left-to-right prefix contraction of an MPO for multi-indices `k, l`. -/
def prefixVec [Semiring 𝕜] (W : MPO 𝕜 physDim)
    (k l : (j : Fin d) → Fin (physDim j)) :
    (m : ℕ) → (hm : m ≤ d) → Fin (W.bondDim ⟨m, Nat.lt_succ_of_le hm⟩) → 𝕜
  | 0, _ => fun _ ↦ 1
  | m + 1, hm =>
      Matrix.vecMul (W.prefixVec k l m (Nat.le_of_succ_le hm))
        (W.site ⟨m, hm⟩ (k ⟨m, hm⟩) (l ⟨m, hm⟩))

/-- Base case of `MPO.prefixVec`. -/
@[simp]
theorem prefixVec_zero [Semiring 𝕜] (W : MPO 𝕜 physDim)
    (k l : (j : Fin d) → Fin (physDim j)) (hm : 0 ≤ d)
    (α : Fin (W.bondDim ⟨0, Nat.lt_succ_of_le hm⟩)) :
    W.prefixVec k l 0 hm α = 1 := by
  rfl

/-- Step equation of `MPO.prefixVec`. -/
theorem prefixVec_succ [Semiring 𝕜] (W : MPO 𝕜 physDim)
    (k l : (j : Fin d) → Fin (physDim j)) (m : ℕ) (hm : m + 1 ≤ d) :
    W.prefixVec k l (m + 1) hm =
      Matrix.vecMul (W.prefixVec k l m (Nat.le_of_succ_le hm))
        (W.site ⟨m, hm⟩ (k ⟨m, hm⟩) (l ⟨m, hm⟩)) := by
  rfl

/-- Matrix element `M_{k, l}` represented by an MPO. -/
def eval [Semiring 𝕜] (W : MPO 𝕜 physDim)
    (k l : (j : Fin d) → Fin (physDim j)) : 𝕜 :=
  W.prefixVec k l d le_rfl ⟨0, by
    change 0 < W.bondDim (Fin.last d)
    rw [W.bondDim_last]
    omega⟩

/-- Characterization of `MPO.eval` via `MPO.prefixVec` at the last bond. -/
theorem eval_eq_prefixVec [Semiring 𝕜] (W : MPO 𝕜 physDim)
    (k l : (j : Fin d) → Fin (physDim j))
    (α : Fin (W.bondDim ⟨d, Nat.lt_succ_self d⟩)) :
    W.eval k l = W.prefixVec k l d le_rfl α := by
  have h1 : W.bondDim ⟨d, Nat.lt_succ_self d⟩ = 1 := W.bondDim_last
  have hα0 : α.val = 0 := by
    have hlt := α.isLt
    omega
  exact congrArg (W.prefixVec k l d le_rfl) (Fin.ext hα0.symm)

/-- An MPO has a diagonal core tensor if every site tensor vanishes off the physical diagonal
`k_j = l_j` (Section 6, line 562). -/
def IsDiagonal [Zero 𝕜] (W : MPO 𝕜 physDim) : Prop :=
  ∀ (j : Fin d) (k l : Fin (physDim j)), k ≠ l → W.site j k l = 0

/-- Characterization of `MPO.IsDiagonal`. -/
theorem isDiagonal_iff [Zero 𝕜] (W : MPO 𝕜 physDim) :
    W.IsDiagonal ↔ ∀ (j : Fin d) (k l : Fin (physDim j)), k ≠ l → W.site j k l = 0 := by
  rfl

/-- A diagonal MPO has vanishing off-diagonal matrix elements `M_{k, l} = 0` for `k ≠ l`. -/
theorem eval_eq_zero_of_ne [Semiring 𝕜] {W : MPO 𝕜 physDim} (hW : W.IsDiagonal)
    {k l : (j : Fin d) → Fin (physDim j)} (hkl : k ≠ l) :
    W.eval k l = 0 := by
  have hex : ∃ j : Fin d, k j ≠ l j := by
    by_contra h
    push Not at h
    exact hkl (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  have hpref : ∀ (m : ℕ) (hm : m ≤ d), j₀.val < m → W.prefixVec k l m hm = 0 := by
    intro m
    induction m with
    | zero => intro _ hlt; omega
    | succ m ih =>
        intro hm hlt
        rw [prefixVec_succ]
        by_cases hjm : j₀.val < m
        · rw [ih (Nat.le_of_succ_le hm) hjm, Matrix.zero_vecMul]
        · have heq : (⟨m, hm⟩ : Fin d) = j₀ := by
            ext
            dsimp
            omega
          have hne : k ⟨m, hm⟩ ≠ l ⟨m, hm⟩ := heq ▸ hj₀
          rw [hW ⟨m, hm⟩ _ _ hne, Matrix.vecMul_zero]
  rw [eval, hpref d le_rfl j₀.isLt]
  rfl

end MPO

/-- An Entangled Tensor Kernel (ETK) defined by local feature maps `ψ^(j) : ℝ^d → ℂ^{p_j}`
and an MPO core tensor `W`:
`K_ETK(x, x') = ∑_{k, l} (∏_j conj (ψ^(j)(x)_{k_j})) M_{k, l} (∏_j ψ^(j)(x')_{l_j})`
(Section 6, Shin et al. 2025). -/
noncomputable def etkEval {d : ℕ} {physDim : Fin d → ℕ}
    (localMap : (j : Fin d) → EuclideanSpace ℝ (Fin d) → Fin (physDim j) → ℂ)
    (W : MPO ℂ physDim)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k : (j : Fin d) → Fin (physDim j),
    ∑ l : (j : Fin d) → Fin (physDim j),
      (∏ j : Fin d, conj (localMap j x (k j))) * W.eval k l *
        (∏ j : Fin d, localMap j x' (l j))

/-- Simplification of `etkEval` for a diagonal MPO core tensor. -/
theorem etkEval_of_isDiagonal {d : ℕ} {physDim : Fin d → ℕ}
    (localMap : (j : Fin d) → EuclideanSpace ℝ (Fin d) → Fin (physDim j) → ℂ)
    {W : MPO ℂ physDim} (hW : W.IsDiagonal)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    etkEval localMap W x x' =
      ∑ k : (j : Fin d) → Fin (physDim j),
        (∏ j : Fin d, conj (localMap j x (k j))) * W.eval k k *
          (∏ j : Fin d, localMap j x' (k j)) := by
  classical
  unfold etkEval
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · intro l _ hlk
    rw [W.eval_eq_zero_of_ne hW hlk.symm, mul_zero, zero_mul]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

end Papers.arxiv_2503_23931

end
