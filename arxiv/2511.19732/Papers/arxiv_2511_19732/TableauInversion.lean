module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sowmitra Das, "Measurement-Assisted
   Clifford Synthesis", arXiv:2511.19732, https://arxiv.org/abs/2511.19732. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19732.PauliClifford
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stabilizer Tableau Representation and Inversion

Formalizes Appendix A ("Stabilizer Tableau Inversion", `main.tex:443-481`, Equations (1)–(4)) of
Sowmitra Das, *"Measurement-Assisted Clifford Synthesis"* (`arXiv:2511.19732`).

## Main definitions

* `Papers.arxiv_2511_19732.bipartiteVec`: the binary bipartite representation
  `(z_1 ... z_n | x_1 ... x_n) ∈ (ZMod 2)^{ι ⊕ ι}` of an `ι`-qubit Pauli string (`main.tex:448`).
* `Papers.arxiv_2511_19732.StabilizerTableau`: the `2n × (2n + 1)` stabilizer tableau consisting
  of sign bits and the `2n × 2n` binary block matrix `fromBlocks zZ xZ zX xX` (Eq. (1)).
* `Papers.arxiv_2511_19732.tableauOfClifford`: the canonical stabilizer tableau of a Clifford
  unitary `C`.
* `Papers.arxiv_2511_19732.symplecticInvBlocks`: the block-transposed inverse
  `fromBlocks xXᵀ xZᵀ zXᵀ zZᵀ` (Eq. (2)).

## Main results

* `Papers.arxiv_2511_19732.tableauOfClifford_binaryMatrix_mem_symplecticGroup`: the binary
  tableau matrix of every Clifford unitary belongs to `Matrix.symplecticGroup ι (ZMod 2)` (Eq. (1)).
* `Papers.arxiv_2511_19732.inv_eq_symplecticInvBlocks`: explicit block-transposition inverse of
  any binary symplectic matrix (Eq. (2)).
* `Papers.arxiv_2511_19732.tableauOfClifford_inv_binaryMatrix`: the binary part of the inverse
  tableau `Cᴴ` equals `symplecticInvBlocks` applied to the forward tableau of `C`.
* `Papers.arxiv_2511_19732.tableauOfClifford_inv_zSign_recovery`,
  `Papers.arxiv_2511_19732.tableauOfClifford_inv_xSign_recovery`: exact sign recovery identities
  `s̃_{iz} I = Z_i · (C Q_{iz} Cᴴ)` and `s̃_{ix} I = X_i · (C Q_{ix} Cᴴ)` (Eqs. (3)–(4)).
* `Papers.arxiv_2511_19732.conj_hermPauliString_eq_prod_tableau`: computing `C Q Cᴴ` directly
  from the forward stabilizer tableau of `C`.
-/

public section

namespace Papers.arxiv_2511_19732

open Matrix Finset Cslib.Quantum Cslib.BitString

private theorem unitary_conjTranspose_mul {α : Type*} [Fintype α] [DecidableEq α]
    (C : unitaryGroup α ℂ) : (C : Matrix α α ℂ)ᴴ * (C : Matrix α α ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp C.2

private theorem unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (C : unitaryGroup α ℂ) : (C : Matrix α α ℂ) * (C : Matrix α α ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp C.2

/-! ### Conversion between `Bool` and `ZMod 2` -/

/-- Map `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (a : ZMod 2) : Bool := decide (a = 1)

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl
@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl
@[simp] theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by decide
@[simp] theorem zmod2ToBool_one : zmod2ToBool 1 = true := by decide

@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

@[simp] theorem boolToZMod2_zmod2ToBool (a : ZMod 2) : boolToZMod2 (zmod2ToBool a) = a := by
  revert a; decide

theorem boolToZMod2_add (a b : Bool) :
    boolToZMod2 (a + b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem boolToZMod2_mul (a b : Bool) :
    boolToZMod2 (a * b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem boolToZMod2_injective : Function.Injective boolToZMod2 :=
  Function.LeftInverse.injective zmod2ToBool_boolToZMod2

theorem zmod2ToBool_injective : Function.Injective zmod2ToBool :=
  Function.LeftInverse.injective boolToZMod2_zmod2ToBool

private theorem boolToZMod2_sum {α : Type*} (s : Finset α) (f : α → Bool) :
    boolToZMod2 (∑ a ∈ s, f a) = ∑ a ∈ s, boolToZMod2 (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [show (0 : Bool) = false from rfl]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, boolToZMod2_add, ih]

theorem boolToZMod2_dotProduct {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    boolToZMod2 (u ⬝ᵥ v) = (fun i => boolToZMod2 (u i)) ⬝ᵥ (fun i => boolToZMod2 (v i)) := by
  simp only [dotProduct, boolToZMod2_sum, boolToZMod2_mul]

private theorem matrix_J_zmod2 {ι : Type*} [DecidableEq ι] :
    Matrix.J ι (ZMod 2) = Matrix.fromBlocks 0 1 1 0 := by
  rw [Matrix.J]
  have hneg : (-1 : Matrix ι ι (ZMod 2)) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hneg]

/-! ### Bipartite Pauli vectors, Pauli weight, and stabilizer tableaus -/

section Bipartite

variable {ι : Type*}

/-- Bipartite binary vector `(z_1 ... z_n | x_1 ... x_n) ∈ (ZMod 2)^{ι ⊕ ι}` of a Pauli string
with `Z`-bits `z` and `X`-bits `x` (`main.tex:448-449`). -/
def bipartiteVec (z x : ι → Bool) : ι ⊕ ι → ZMod 2 :=
  Sum.elim (fun j => boolToZMod2 (z j)) (fun j => boolToZMod2 (x j))

@[simp] theorem bipartiteVec_inl (z x : ι → Bool) (j : ι) :
    bipartiteVec z x (Sum.inl j) = boolToZMod2 (z j) := by rfl

@[simp] theorem bipartiteVec_inr (z x : ι → Bool) (j : ι) :
    bipartiteVec z x (Sum.inr j) = boolToZMod2 (x j) := by rfl

theorem bipartiteVec_add (z₁ x₁ z₂ x₂ : ι → Bool) :
    bipartiteVec (z₁ + z₂) (x₁ + x₂) = bipartiteVec z₁ x₁ + bipartiteVec z₂ x₂ := by
  ext a
  cases a <;> simp [boolToZMod2_add]

end Bipartite

section PauliWeight

variable {ι : Type*} [Fintype ι]

/-- Support (non-identity coordinates) of a Pauli string `P(x, z)`. -/
def pauliSupport (x z : ι → Bool) : Finset ι :=
  Finset.univ.filter fun j => x j || z j

/-- Pauli weight: number of non-identity single-qubit factors in `P(x, z)`. -/
def pauliWeight (x z : ι → Bool) : ℕ :=
  (pauliSupport x z).card

theorem mem_pauliSupport_iff (x z : ι → Bool) (j : ι) :
    j ∈ pauliSupport x z ↔ x j = true ∨ z j = true := by
  simp [pauliSupport]

theorem pauliWeight_eq_card_filter (x z : ι → Bool) :
    pauliWeight x z = (Finset.univ.filter fun j => x j || z j).card := by rfl

end PauliWeight

section Tableau

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `2|ι| × (2|ι| + 1)` stabilizer tableau of a Clifford operator (`main.tex:453-462`),
storing sign bits `(zSign, xSign)` and the four `|ι| × |ι|` binary blocks `zZ, xZ, zX, xX`. -/
@[ext]
structure StabilizerTableau (ι : Type*) where
  /-- Sign bits `s_{iz}` (`false` for `+1`, `true` for `-1`) of `C Z_i Cᴴ`. -/
  zSign : ι → Bool
  /-- Sign bits `s_{ix}` (`false` for `+1`, `true` for `-1`) of `C X_i Cᴴ`. -/
  xSign : ι → Bool
  /-- `Z`-part of the `C Z_i Cᴴ` rows (`\mathbf{z}_Z` in Eq. (1)). -/
  zZ : Matrix ι ι (ZMod 2)
  /-- `X`-part of the `C Z_i Cᴴ` rows (`\mathbf{x}_Z` in Eq. (1)). -/
  xZ : Matrix ι ι (ZMod 2)
  /-- `Z`-part of the `C X_i Cᴴ` rows (`\mathbf{z}_X` in Eq. (1)). -/
  zX : Matrix ι ι (ZMod 2)
  /-- `X`-part of the `C X_i Cᴴ` rows (`\mathbf{x}_X` in Eq. (1)). -/
  xX : Matrix ι ι (ZMod 2)

namespace StabilizerTableau

/-- The `2|ι| × 2|ι|` binary block matrix `[[zZ, xZ], [zX, xX]]` of a stabilizer tableau
(Eq. (1), `main.tex:456-462`). -/
def binaryMatrix (T : StabilizerTableau ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2) :=
  Matrix.fromBlocks T.zZ T.xZ T.zX T.xX

/-- The `X`-bit vector of row `i` in the `Z`-block (`C Z_i Cᴴ`). -/
def zRowX (T : StabilizerTableau ι) (i : ι) : ι → Bool :=
  fun j => zmod2ToBool (T.xZ i j)

/-- The `Z`-bit vector of row `i` in the `Z`-block (`C Z_i Cᴴ`). -/
def zRowZ (T : StabilizerTableau ι) (i : ι) : ι → Bool :=
  fun j => zmod2ToBool (T.zZ i j)

/-- The `X`-bit vector of row `i` in the `X`-block (`C X_i Cᴴ`). -/
def xRowX (T : StabilizerTableau ι) (i : ι) : ι → Bool :=
  fun j => zmod2ToBool (T.xX i j)

/-- The `Z`-bit vector of row `i` in the `X`-block (`C X_i Cᴴ`). -/
def xRowZ (T : StabilizerTableau ι) (i : ι) : ι → Bool :=
  fun j => zmod2ToBool (T.zX i j)

/-- The unsigned Hermitian Pauli string `Q_{iz}` of row `i` in the `Z`-block. -/
noncomputable def zRowPauli (T : StabilizerTableau ι) (i : ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  hermPauliString (T.zRowX i) (T.zRowZ i)

/-- The unsigned Hermitian Pauli string `Q_{ix}` of row `i` in the `X`-block. -/
noncomputable def xRowPauli (T : StabilizerTableau ι) (i : ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  hermPauliString (T.xRowX i) (T.xRowZ i)

/-- The signed Pauli operator `s_{iz} Q_{iz}` of row `i` in the `Z`-block. -/
noncomputable def zRowOp (T : StabilizerTableau ι) (i : ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  (signVal (T.zSign i) : ℂ) • T.zRowPauli i

/-- The signed Pauli operator `s_{ix} Q_{ix}` of row `i` in the `X`-block. -/
noncomputable def xRowOp (T : StabilizerTableau ι) (i : ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  (signVal (T.xSign i) : ℂ) • T.xRowPauli i

/-- The weight of a stabilizer tableau: the total number of non-identity single-qubit Pauli
entries across all `2|ι|` rows (`main.tex:42`, `main.tex:56`). -/
def weight (T : StabilizerTableau ι) : ℕ :=
  ∑ i : ι, (pauliWeight (T.zRowX i) (T.zRowZ i) + pauliWeight (T.xRowX i) (T.xRowZ i))

omit [DecidableEq ι] in
theorem weight_eq_sum (T : StabilizerTableau ι) :
    T.weight =
      ∑ i : ι, (pauliWeight (T.zRowX i) (T.zRowZ i) + pauliWeight (T.xRowX i) (T.xRowZ i)) := by
  rfl

theorem zRowOp_eq_smul (T : StabilizerTableau ι) (i : ι) :
    T.zRowOp i = (signVal (T.zSign i) : ℂ) • hermPauliString (T.zRowX i) (T.zRowZ i) := by rfl

theorem xRowOp_eq_smul (T : StabilizerTableau ι) (i : ι) :
    T.xRowOp i = (signVal (T.xSign i) : ℂ) • hermPauliString (T.xRowX i) (T.xRowZ i) := by rfl

end StabilizerTableau

/-- Canonical signed Pauli data `(s, x', z')` of `C P(x, z) Cᴴ` for a Clifford unitary `C`. -/
noncomputable def cliffordConjData {C : unitaryGroup (ι → Bool) ℂ} (hC : IsClifford C)
    (x z : ι → Bool) : Bool × (ι → Bool) × (ι → Bool) :=
  Classical.choose (hC.conj_hermPauliString x z)

theorem cliffordConjData_spec {C : unitaryGroup (ι → Bool) ℂ} (hC : IsClifford C)
    (x z : ι → Bool) :
    (C : Matrix _ _ ℂ) * hermPauliString x z * (C : Matrix _ _ ℂ)ᴴ =
      (signVal (cliffordConjData hC x z).1 : ℂ) •
        hermPauliString (cliffordConjData hC x z).2.1 (cliffordConjData hC x z).2.2 :=
  (Classical.choose_spec (hC.conj_hermPauliString x z)).1

theorem cliffordConjData_unique {C : unitaryGroup (ι → Bool) ℂ} (hC : IsClifford C)
    {x z : ι → Bool} {p : Bool × (ι → Bool) × (ι → Bool)}
    (hp : (C : Matrix _ _ ℂ) * hermPauliString x z * (C : Matrix _ _ ℂ)ᴴ =
      (signVal p.1 : ℂ) • hermPauliString p.2.1 p.2.2) :
    p = cliffordConjData hC x z :=
  (Classical.choose_spec (hC.conj_hermPauliString x z)).2 p hp

/-- The canonical stabilizer tableau of an `|ι|`-qubit Clifford unitary `C`
(`main.tex:130-131`, `main.tex:453-462`). -/
noncomputable def tableauOfClifford (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C) :
    StabilizerTableau ι where
  zSign i := (cliffordConjData hC 0 (Pi.single i true)).1
  xSign i := (cliffordConjData hC (Pi.single i true) 0).1
  zZ i j := boolToZMod2 ((cliffordConjData hC 0 (Pi.single i true)).2.2 j)
  xZ i j := boolToZMod2 ((cliffordConjData hC 0 (Pi.single i true)).2.1 j)
  zX i j := boolToZMod2 ((cliffordConjData hC (Pi.single i true) 0).2.2 j)
  xX i j := boolToZMod2 ((cliffordConjData hC (Pi.single i true) 0).2.1 j)

theorem tableauOfClifford_zRowX (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C) (i : ι) :
    (tableauOfClifford C hC).zRowX i = (cliffordConjData hC 0 (Pi.single i true)).2.1 := by
  funext j
  simp [StabilizerTableau.zRowX, tableauOfClifford]

theorem tableauOfClifford_zRowZ (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C) (i : ι) :
    (tableauOfClifford C hC).zRowZ i = (cliffordConjData hC 0 (Pi.single i true)).2.2 := by
  funext j
  simp [StabilizerTableau.zRowZ, tableauOfClifford]

theorem tableauOfClifford_xRowX (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C) (i : ι) :
    (tableauOfClifford C hC).xRowX i = (cliffordConjData hC (Pi.single i true) 0).2.1 := by
  funext j
  simp [StabilizerTableau.xRowX, tableauOfClifford]

theorem tableauOfClifford_xRowZ (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C) (i : ι) :
    (tableauOfClifford C hC).xRowZ i = (cliffordConjData hC (Pi.single i true) 0).2.2 := by
  funext j
  simp [StabilizerTableau.xRowZ, tableauOfClifford]

theorem tableauOfClifford_zRowOp (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C) (i : ι) :
    (tableauOfClifford C hC).zRowOp i =
      (C : Matrix _ _ ℂ) * siteZ i * (C : Matrix _ _ ℂ)ᴴ := by
  rw [StabilizerTableau.zRowOp_eq_smul, tableauOfClifford_zRowX, tableauOfClifford_zRowZ,
    siteZ_eq_hermPauliString]
  exact (cliffordConjData_spec hC 0 (Pi.single i true)).symm

theorem tableauOfClifford_xRowOp (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C) (i : ι) :
    (tableauOfClifford C hC).xRowOp i =
      (C : Matrix _ _ ℂ) * siteX i * (C : Matrix _ _ ℂ)ᴴ := by
  rw [StabilizerTableau.xRowOp_eq_smul, tableauOfClifford_xRowX, tableauOfClifford_xRowZ,
    siteX_eq_hermPauliString]
  exact (cliffordConjData_spec hC (Pi.single i true) 0).symm

theorem tableauOfClifford_xRowOp_ite_commute (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C)
    (x : ι → Bool) (s : Finset ι) :
    (s : Set ι).Pairwise fun i j =>
      Commute (if x i then (tableauOfClifford C hC).xRowOp i else 1)
        (if x j then (tableauOfClifford C hC).xRowOp j else 1) := by
  intro i _ j _ _
  have hcomm : (tableauOfClifford C hC).xRowOp i * (tableauOfClifford C hC).xRowOp j =
      (tableauOfClifford C hC).xRowOp j * (tableauOfClifford C hC).xRowOp i := by
    rw [tableauOfClifford_xRowOp, tableauOfClifford_xRowOp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ
        (C : Matrix (ι → Bool) (ι → Bool) ℂ),
      unitary_conjTranspose_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ
        (C : Matrix (ι → Bool) (ι → Bool) ℂ),
      unitary_conjTranspose_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (siteX i), siteX_mul_siteX_comm i j, Matrix.mul_assoc]
  by_cases hxi : x i <;> by_cases hxj : x j <;> simp [hxi, hxj, Commute, SemiconjBy, hcomm]

theorem tableauOfClifford_zRowOp_ite_commute (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C)
    (z : ι → Bool) (s : Finset ι) :
    (s : Set ι).Pairwise fun i j =>
      Commute (if z i then (tableauOfClifford C hC).zRowOp i else 1)
        (if z j then (tableauOfClifford C hC).zRowOp j else 1) := by
  intro i _ j _ _
  have hcomm : (tableauOfClifford C hC).zRowOp i * (tableauOfClifford C hC).zRowOp j =
      (tableauOfClifford C hC).zRowOp j * (tableauOfClifford C hC).zRowOp i := by
    rw [tableauOfClifford_zRowOp, tableauOfClifford_zRowOp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ
        (C : Matrix (ι → Bool) (ι → Bool) ℂ),
      unitary_conjTranspose_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ
        (C : Matrix (ι → Bool) (ι → Bool) ℂ),
      unitary_conjTranspose_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (siteZ i), siteZ_mul_siteZ_comm i j, Matrix.mul_assoc]
  by_cases hzi : z i <;> by_cases hzj : z j <;> simp [hzi, hzj, Commute, SemiconjBy, hcomm]

/-- Computing `C P(x, z) Cᴴ` directly from the forward stabilizer tableau of `C`
(`main.tex:480`). -/
theorem conj_hermPauliString_eq_prod_tableau (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C)
    (x z : ι → Bool) :
    (C : Matrix _ _ ℂ) * hermPauliString x z * (C : Matrix _ _ ℂ)ᴴ =
      Complex.I ^ yCount x z •
        ((Finset.univ.noncommProd (fun i => if x i then (tableauOfClifford C hC).xRowOp i else 1)
            (tableauOfClifford_xRowOp_ite_commute C hC x Finset.univ)) *
          (Finset.univ.noncommProd (fun i => if z i then (tableauOfClifford C hC).zRowOp i else 1)
            (tableauOfClifford_zRowOp_ite_commute C hC z Finset.univ))) := by
  have hconj_prod : ∀ (s : Finset ι) (f g : ι → Matrix (ι → Bool) (ι → Bool) ℂ)
      (cf : (s : Set ι).Pairwise fun i j => Commute (f i) (f j))
      (cg : (s : Set ι).Pairwise fun i j => Commute (g i) (g j)),
      (∀ i ∈ s, (C : Matrix _ _ ℂ) * f i * (C : Matrix _ _ ℂ)ᴴ = g i) →
      (C : Matrix _ _ ℂ) * (s.noncommProd f cf) * (C : Matrix _ _ ℂ)ᴴ =
        s.noncommProd g cg := by
    intro s f g cf cg hfg
    induction s using Finset.induction with
    | empty =>
      rw [Finset.noncommProd_empty, Finset.noncommProd_empty, Matrix.mul_one,
        unitary_mul_conjTranspose]
    | insert a t hat ih =>
      rw [Finset.noncommProd_insert_of_notMem t a _ _ hat,
        Finset.noncommProd_insert_of_notMem t a _ _ hat]
      have hrec := ih (cf.mono fun _ => Finset.mem_insert_of_mem)
        (cg.mono fun _ => Finset.mem_insert_of_mem)
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      rw [← hrec, ← hfg a (Finset.mem_insert_self a t)]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ
          (C : Matrix (ι → Bool) (ι → Bool) ℂ),
        unitary_conjTranspose_mul, Matrix.one_mul]
  have hx :
      (C : Matrix _ _ ℂ) * pauliXPow x * (C : Matrix _ _ ℂ)ᴴ =
        Finset.univ.noncommProd (fun i => if x i then (tableauOfClifford C hC).xRowOp i else 1)
          (tableauOfClifford_xRowOp_ite_commute C hC x Finset.univ) := by
    rw [pauliXPow_eq_prod_siteX]
    refine hconj_prod Finset.univ _ _ _ _ fun i _ => ?_
    by_cases hxi : x i
    · simp [hxi, tableauOfClifford_xRowOp]
    · simp [hxi, unitary_mul_conjTranspose]
  have hz :
      (C : Matrix _ _ ℂ) * pauliZPow z * (C : Matrix _ _ ℂ)ᴴ =
        Finset.univ.noncommProd (fun i => if z i then (tableauOfClifford C hC).zRowOp i else 1)
          (tableauOfClifford_zRowOp_ite_commute C hC z Finset.univ) := by
    rw [pauliZPow_eq_prod_siteZ]
    refine hconj_prod Finset.univ _ _ _ _ fun i _ => ?_
    by_cases hzi : z i
    · simp [hzi, tableauOfClifford_zRowOp]
    · simp [hzi, unitary_mul_conjTranspose]
  calc
    (C : Matrix _ _ ℂ) * hermPauliString x z * (C : Matrix _ _ ℂ)ᴴ
        = Complex.I ^ yCount x z •
            ((C : Matrix _ _ ℂ) * (pauliXPow x * pauliZPow z) * (C : Matrix _ _ ℂ)ᴴ) := by
          rw [hermPauliString_eq_smul_pauliString, pauliString, Matrix.mul_smul, Matrix.smul_mul]
    _ = Complex.I ^ yCount x z •
          (((C : Matrix _ _ ℂ) * pauliXPow x * (C : Matrix _ _ ℂ)ᴴ) *
            ((C : Matrix _ _ ℂ) * pauliZPow z * (C : Matrix _ _ ℂ)ᴴ)) := by
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ
              (C : Matrix (ι → Bool) (ι → Bool) ℂ),
            unitary_conjTranspose_mul, Matrix.one_mul]
    _ = _ := by rw [hx, hz]

/-! ### Symplecticity and explicit block inversion of stabilizer tableaus -/

private theorem cliffordConjData_symplectic_add {C : unitaryGroup (ι → Bool) ℂ} (hC : IsClifford C)
    (x₁ z₁ x₂ z₂ : ι → Bool) :
    (cliffordConjData hC (x₁ + x₂) (z₁ + z₂)).2.1 =
        (cliffordConjData hC x₁ z₁).2.1 + (cliffordConjData hC x₂ z₂).2.1 ∧
      (cliffordConjData hC (x₁ + x₂) (z₁ + z₂)).2.2 =
        (cliffordConjData hC x₁ z₁).2.2 + (cliffordConjData hC x₂ z₂).2.2 := by
  set d₁ := cliffordConjData hC x₁ z₁
  set d₂ := cliffordConjData hC x₂ z₂
  set d₁₂ := cliffordConjData hC (x₁ + x₂) (z₁ + z₂)
  have h1 := cliffordConjData_spec hC x₁ z₁
  have h2 := cliffordConjData_spec hC x₂ z₂
  have h12 := cliffordConjData_spec hC (x₁ + x₂) (z₁ + z₂)
  have hprod :
      Complex.I ^ (pauliMulPhase x₁ z₁ x₂ z₂).val •
          ((signVal d₁₂.1 : ℂ) • hermPauliString d₁₂.2.1 d₁₂.2.2) =
        ((signVal d₁.1 : ℂ) * (signVal d₂.1 : ℂ) *
            Complex.I ^ (pauliMulPhase d₁.2.1 d₁.2.2 d₂.2.1 d₂.2.2).val) •
          hermPauliString (d₁.2.1 + d₂.2.1) (d₁.2.2 + d₂.2.2) := by
    calc
      Complex.I ^ (pauliMulPhase x₁ z₁ x₂ z₂).val •
            ((signVal d₁₂.1 : ℂ) • hermPauliString d₁₂.2.1 d₁₂.2.2)
          = (C : Matrix _ _ ℂ) *
              (Complex.I ^ (pauliMulPhase x₁ z₁ x₂ z₂).val •
                hermPauliString (x₁ + x₂) (z₁ + z₂)) * (C : Matrix _ _ ℂ)ᴴ := by
            rw [← h12, Matrix.mul_smul, Matrix.smul_mul]
      _ = (C : Matrix _ _ ℂ) * (hermPauliString x₁ z₁ * hermPauliString x₂ z₂) *
            (C : Matrix _ _ ℂ)ᴴ := by rw [← hermPauliString_mul]
      _ = ((C : Matrix _ _ ℂ) * hermPauliString x₁ z₁ * (C : Matrix _ _ ℂ)ᴴ) *
            ((C : Matrix _ _ ℂ) * hermPauliString x₂ z₂ * (C : Matrix _ _ ℂ)ᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ
                (C : Matrix (ι → Bool) (ι → Bool) ℂ),
              unitary_conjTranspose_mul, Matrix.one_mul]
      _ = ((signVal d₁.1 : ℂ) • hermPauliString d₁.2.1 d₁.2.2) *
            ((signVal d₂.1 : ℂ) • hermPauliString d₂.2.1 d₂.2.2) := by rw [h1, h2]
      _ = _ := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliString_mul, smul_smul]
  have htr := congrArg (fun M => (hermPauliString d₁₂.2.1 d₁₂.2.2 * M).trace) hprod
  simp only [Matrix.mul_smul, trace_smul, trace_hermPauliString_mul_hermPauliString,
    smul_eq_mul] at htr
  have hlhs_ne :
      Complex.I ^ (pauliMulPhase x₁ z₁ x₂ z₂).val *
          ((signVal d₁₂.1 : ℂ) * (2 ^ Fintype.card ι : ℂ)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
      (mul_ne_zero ?_ (pow_ne_zero _ (by norm_num)))
    cases d₁₂.1 <;> norm_num [signVal]
  by_contra hne
  simp only [hne, and_self, ↓reduceIte, mul_zero] at htr
  exact hlhs_ne htr

/-- **Linear row-vector action** of the binary tableau matrix `M_C`: for every Pauli string
`P(x, z)`, the bipartite vector of `C P(x, z) Cᴴ` equals `bipartiteVec z x ᵥ* M_C`. -/
theorem bipartiteVec_cliffordConj_eq_vecMul (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C)
    (x z : ι → Bool) :
    bipartiteVec (cliffordConjData hC x z).2.2 (cliffordConjData hC x z).2.1 =
      bipartiteVec z x ᵥ* (tableauOfClifford C hC).binaryMatrix := by
  have h0b : (0 : Bool) = false := rfl
  have hzero : (cliffordConjData hC 0 0).2.1 = 0 ∧ (cliffordConjData hC 0 0).2.2 = 0 := by
    have h0 := cliffordConjData_unique hC (x := 0) (z := 0) (p := (false, 0, 0)) (by
      rw [hermPauliString_zero_zero, Matrix.mul_one, unitary_mul_conjTranspose, signVal_false,
        Complex.ofReal_one, one_smul])
    simp [← h0]
  have hadd : ∀ x₁ z₁ x₂ z₂ : ι → Bool,
      bipartiteVec (cliffordConjData hC (x₁ + x₂) (z₁ + z₂)).2.2
          (cliffordConjData hC (x₁ + x₂) (z₁ + z₂)).2.1 =
        bipartiteVec (cliffordConjData hC x₁ z₁).2.2 (cliffordConjData hC x₁ z₁).2.1 +
          bipartiteVec (cliffordConjData hC x₂ z₂).2.2 (cliffordConjData hC x₂ z₂).2.1 := by
    intro x₁ z₁ x₂ z₂
    obtain ⟨hx, hz⟩ := cliffordConjData_symplectic_add hC x₁ z₁ x₂ z₂
    rw [hx, hz, bipartiteVec_add]
  have hgenZ : ∀ i : ι,
      bipartiteVec (cliffordConjData hC 0 (Pi.single i true)).2.2
          (cliffordConjData hC 0 (Pi.single i true)).2.1 =
        bipartiteVec (Pi.single i true) 0 ᵥ* (tableauOfClifford C hC).binaryMatrix := by
    intro i
    ext a
    rw [vecMul, dotProduct, Fintype.sum_sum_type]
    have h1 : (∑ j : ι, bipartiteVec (Pi.single i true) 0 (Sum.inl j) *
        (tableauOfClifford C hC).binaryMatrix (Sum.inl j) a) =
        (tableauOfClifford C hC).binaryMatrix (Sum.inl i) a := by
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj, h0b]
      · simp
    have h2 : (∑ j : ι, bipartiteVec (Pi.single i true) 0 (Sum.inr j) *
        (tableauOfClifford C hC).binaryMatrix (Sum.inr j) a) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [h0b]
    rw [h1, h2, add_zero]
    cases a <;> rfl
  have hgenX : ∀ i : ι,
      bipartiteVec (cliffordConjData hC (Pi.single i true) 0).2.2
          (cliffordConjData hC (Pi.single i true) 0).2.1 =
        bipartiteVec 0 (Pi.single i true) ᵥ* (tableauOfClifford C hC).binaryMatrix := by
    intro i
    ext a
    rw [vecMul, dotProduct, Fintype.sum_sum_type]
    have h1 : (∑ j : ι, bipartiteVec 0 (Pi.single i true) (Sum.inl j) *
        (tableauOfClifford C hC).binaryMatrix (Sum.inl j) a) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [h0b]
    have h2 : (∑ j : ι, bipartiteVec 0 (Pi.single i true) (Sum.inr j) *
        (tableauOfClifford C hC).binaryMatrix (Sum.inr j) a) =
        (tableauOfClifford C hC).binaryMatrix (Sum.inr i) a := by
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj, h0b]
      · simp
    rw [h1, h2, zero_add]
    cases a <;> rfl
  have hZpart : ∀ s : Finset ι,
      bipartiteVec (cliffordConjData hC 0 (fun j => if j ∈ s then z j else false)).2.2
          (cliffordConjData hC 0 (fun j => if j ∈ s then z j else false)).2.1 =
        bipartiteVec (fun j => if j ∈ s then z j else false) 0 ᵥ*
          (tableauOfClifford C hC).binaryMatrix := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte]
      change bipartiteVec (cliffordConjData hC 0 0).2.2 (cliffordConjData hC 0 0).2.1 =
        bipartiteVec 0 0 ᵥ* _
      rw [hzero.1, hzero.2]
      ext a
      have hbv0 : bipartiteVec (0 : ι → Bool) 0 = 0 := by
        ext c; cases c <;> simp [bipartiteVec, h0b]
      rw [hbv0, zero_vecMul]
    | insert a t hat ih =>
      have hvec : (fun j => if j ∈ insert a t then z j else false) =
          (if z a then Pi.single a true else 0) + (fun j => if j ∈ t then z j else false) := by
        funext j
        by_cases hj : j = a
        · subst hj; cases hza : z j <;> simp [hat, Pi.single_eq_same, hza]; rfl
        · cases hza : z a <;> simp [hj]
      rw [hvec, ← zero_add (0 : ι → Bool), hadd, bipartiteVec_add, add_vecMul, ih]
      congr 1
      cases hza : z a
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hzero.1, hzero.2]
        have hbv0 : bipartiteVec (0 : ι → Bool) 0 = 0 := by
          ext c; cases c <;> simp [bipartiteVec, h0b]
        rw [hbv0, zero_vecMul]
      · simp only [↓reduceIte]
        exact hgenZ a
  have hXpart : ∀ s : Finset ι,
      bipartiteVec (cliffordConjData hC (fun j => if j ∈ s then x j else false) 0).2.2
          (cliffordConjData hC (fun j => if j ∈ s then x j else false) 0).2.1 =
        bipartiteVec 0 (fun j => if j ∈ s then x j else false) ᵥ*
          (tableauOfClifford C hC).binaryMatrix := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte]
      change bipartiteVec (cliffordConjData hC 0 0).2.2 (cliffordConjData hC 0 0).2.1 =
        bipartiteVec 0 0 ᵥ* _
      rw [hzero.1, hzero.2]
      have hbv0 : bipartiteVec (0 : ι → Bool) 0 = 0 := by
        ext c; cases c <;> simp [bipartiteVec, h0b]
      rw [hbv0, zero_vecMul]
    | insert a t hat ih =>
      have hvec : (fun j => if j ∈ insert a t then x j else false) =
          (if x a then Pi.single a true else 0) + (fun j => if j ∈ t then x j else false) := by
        funext j
        by_cases hj : j = a
        · subst hj; cases hxa : x j <;> simp [hat, Pi.single_eq_same, hxa]; rfl
        · cases hxa : x a <;> simp [hj]
      rw [hvec, ← zero_add (0 : ι → Bool), hadd, bipartiteVec_add, add_vecMul, ih]
      congr 1
      cases hxa : x a
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hzero.1, hzero.2]
        have hbv0 : bipartiteVec (0 : ι → Bool) 0 = 0 := by
          ext c; cases c <;> simp [bipartiteVec, h0b]
        rw [hbv0, zero_vecMul]
      · simp only [↓reduceIte]
        exact hgenX a
  have hsplit : (x, z) = (x + 0, 0 + z) := by simp
  have hx0 : x = x + 0 := (add_zero x).symm
  have hz0 : z = 0 + z := (zero_add z).symm
  conv_lhs => rw [hx0, hz0]
  rw [hadd]
  have hXall := hXpart Finset.univ
  have hZall := hZpart Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at hXall hZall
  rw [hXall, hZall, ← add_vecMul, ← bipartiteVec_add, zero_add, add_zero]

/-- **Symplectic commutation preservation** by Clifford conjugation: the symplectic inner product
of two Pauli strings is preserved under conjugation by any Clifford unitary `C`. -/
theorem cliffordConj_symplectic_inner {C : unitaryGroup (ι → Bool) ℂ} (hC : IsClifford C)
    (x₁ z₁ x₂ z₂ : ι → Bool) :
    (cliffordConjData hC x₁ z₁).2.1 ⬝ᵥ (cliffordConjData hC x₂ z₂).2.2 +
        (cliffordConjData hC x₁ z₁).2.2 ⬝ᵥ (cliffordConjData hC x₂ z₂).2.1 =
      x₁ ⬝ᵥ z₂ + z₁ ⬝ᵥ x₂ := by
  set d₁ := cliffordConjData hC x₁ z₁
  set d₂ := cliffordConjData hC x₂ z₂
  have h1 := cliffordConjData_spec hC x₁ z₁
  have h2 := cliffordConjData_spec hC x₂ z₂
  have hcomm_lhs :
      ((C : Matrix _ _ ℂ) * hermPauliString x₁ z₁ * (C : Matrix _ _ ℂ)ᴴ) *
          ((C : Matrix _ _ ℂ) * hermPauliString x₂ z₂ * (C : Matrix _ _ ℂ)ᴴ) =
        (signVal (x₁ ⬝ᵥ z₂ + z₁ ⬝ᵥ x₂) : ℂ) •
          (((C : Matrix _ _ ℂ) * hermPauliString x₂ z₂ * (C : Matrix _ _ ℂ)ᴴ) *
            ((C : Matrix _ _ ℂ) * hermPauliString x₁ z₁ * (C : Matrix _ _ ℂ)ᴴ)) := by
    have hmul : ∀ A B : Matrix (ι → Bool) (ι → Bool) ℂ,
        ((C : Matrix _ _ ℂ) * A * (C : Matrix _ _ ℂ)ᴴ) *
            ((C : Matrix _ _ ℂ) * B * (C : Matrix _ _ ℂ)ᴴ) =
          (C : Matrix _ _ ℂ) * (A * B) * (C : Matrix _ _ ℂ)ᴴ := fun A B => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ
          (C : Matrix (ι → Bool) (ι → Bool) ℂ),
        unitary_conjTranspose_mul, Matrix.one_mul]
    rw [hmul, hmul, hermPauliString_mul_comm x₁ z₁ x₂ z₂, Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, h2] at hcomm_lhs
  have hcomm_rhs :
      ((signVal d₁.1 : ℂ) • hermPauliString d₁.2.1 d₁.2.2) *
          ((signVal d₂.1 : ℂ) • hermPauliString d₂.2.1 d₂.2.2) =
        (signVal (d₁.2.1 ⬝ᵥ d₂.2.2 + d₁.2.2 ⬝ᵥ d₂.2.1) : ℂ) •
          (((signVal d₂.1 : ℂ) • hermPauliString d₂.2.1 d₂.2.2) *
            ((signVal d₁.1 : ℂ) • hermPauliString d₁.2.1 d₁.2.2)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      hermPauliString_mul_comm d₁.2.1 d₁.2.2 d₂.2.1 d₂.2.2, smul_smul, smul_smul, smul_smul,
      smul_smul]
    congr 1; ring
  have hEq := hcomm_rhs.symm.trans hcomm_lhs
  set M := ((signVal d₂.1 : ℂ) • hermPauliString d₂.2.1 d₂.2.2) *
    ((signVal d₁.1 : ℂ) • hermPauliString d₁.2.1 d₁.2.2)
  have hM_unit : Mᴴ * M = 1 := by
    have hM1 : ((signVal d₁.1 : ℂ) • hermPauliString d₁.2.1 d₁.2.2)ᴴ *
        ((signVal d₁.1 : ℂ) • hermPauliString d₁.2.1 d₁.2.2) = 1 := by
      rw [conjTranspose_smul, (isHermitian_hermPauliString _ _).eq, Matrix.smul_mul,
        Matrix.mul_smul, hermPauliString_mul_self, smul_smul]
      have hsq : star (signVal d₁.1 : ℂ) * (signVal d₁.1 : ℂ) = 1 := by
        cases d₁.1 <;> simp [signVal]
      rw [hsq, one_smul]
    have hM2 : ((signVal d₂.1 : ℂ) • hermPauliString d₂.2.1 d₂.2.2)ᴴ *
        ((signVal d₂.1 : ℂ) • hermPauliString d₂.2.1 d₂.2.2) = 1 := by
      rw [conjTranspose_smul, (isHermitian_hermPauliString _ _).eq, Matrix.smul_mul,
        Matrix.mul_smul, hermPauliString_mul_self, smul_smul]
      have hsq : star (signVal d₂.1 : ℂ) * (signVal d₂.1 : ℂ) = 1 := by
        cases d₂.1 <;> simp [signVal]
      rw [hsq, one_smul]
    simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((signVal d₂.1 : ℂ) • hermPauliString d₂.2.1 d₂.2.2)ᴴ, hM2,
      Matrix.one_mul, hM1]
  have hscal := congrArg (fun X => (Mᴴ * X) 0 0) hEq
  simp only [Matrix.mul_smul, hM_unit, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at hscal
  cases hL : d₁.2.1 ⬝ᵥ d₂.2.2 + d₁.2.2 ⬝ᵥ d₂.2.1 <;>
    cases hR : x₁ ⬝ᵥ z₂ + z₁ ⬝ᵥ x₂ <;>
    simp [hL, hR, signVal] at hscal ⊢ <;> norm_num at hscal

/-- **Symplecticity of the Clifford stabilizer tableau** (Eq. (1), `main.tex:455-462`):
the binary `2|ι| × 2|ι|` block matrix `fromBlocks zZ xZ zX xX` lies in
`Matrix.symplecticGroup ι (ZMod 2)`. -/
theorem tableauOfClifford_binaryMatrix_mem_symplecticGroup
    (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C) :
    (tableauOfClifford C hC).binaryMatrix ∈ Matrix.symplecticGroup ι (ZMod 2) := by
  rw [SymplecticGroup.mem_iff, matrix_J_zmod2]
  set T := tableauOfClifford C hC
  have hmul :
      T.binaryMatrix * Matrix.fromBlocks 0 1 1 0 * T.binaryMatrixᵀ =
        Matrix.fromBlocks
          (T.xZ * T.zZᵀ + T.zZ * T.xZᵀ) (T.xZ * T.zXᵀ + T.zZ * T.xXᵀ)
          (T.xX * T.zZᵀ + T.zX * T.xZᵀ) (T.xX * T.zXᵀ + T.zX * T.xXᵀ) := by
    simp only [StabilizerTableau.binaryMatrix, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one,
      zero_add, add_zero]
  rw [hmul]
  have h0b : (0 : Bool) = false := rfl
  have hentry : ∀ (x₁ z₁ x₂ z₂ : ι → Bool),
      (fun j => boolToZMod2 ((cliffordConjData hC x₁ z₁).2.1 j)) ⬝ᵥ
          (fun j => boolToZMod2 ((cliffordConjData hC x₂ z₂).2.2 j)) +
        (fun j => boolToZMod2 ((cliffordConjData hC x₁ z₁).2.2 j)) ⬝ᵥ
          (fun j => boolToZMod2 ((cliffordConjData hC x₂ z₂).2.1 j)) =
        boolToZMod2 (x₁ ⬝ᵥ z₂ + z₁ ⬝ᵥ x₂) := by
    intro x₁ z₁ x₂ z₂
    rw [← boolToZMod2_dotProduct, ← boolToZMod2_dotProduct, ← boolToZMod2_add,
      cliffordConj_symplectic_inner hC]
  have h11 : T.xZ * T.zZᵀ + T.zZ * T.xZᵀ = 0 := by
    ext i j
    have h := hentry 0 (Pi.single i true) 0 (Pi.single j true)
    rw [zero_dotProduct, dotProduct_zero, add_zero, h0b, boolToZMod2_false] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    simpa [T, tableauOfClifford, dotProduct] using h
  have h22 : T.xX * T.zXᵀ + T.zX * T.xXᵀ = 0 := by
    ext i j
    have h := hentry (Pi.single i true) 0 (Pi.single j true) 0
    rw [dotProduct_zero, zero_dotProduct, add_zero, h0b, boolToZMod2_false] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    simpa [T, tableauOfClifford, dotProduct] using h
  have h12 : T.xZ * T.zXᵀ + T.zZ * T.xXᵀ = 1 := by
    ext i j
    have h := hentry 0 (Pi.single i true) (Pi.single j true) 0
    have hdot : (0 : ι → Bool) ⬝ᵥ (0 : ι → Bool) +
        (Pi.single i true : ι → Bool) ⬝ᵥ (Pi.single j true : ι → Bool) = decide (i = j) := by
      rw [zero_dotProduct, zero_add, dotProduct,
        Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_same]; rfl
      · simp [Pi.single_eq_same, hij]; rfl
    rw [hdot] at h
    have hval : boolToZMod2 (decide (i = j)) = (1 : Matrix ι ι (ZMod 2)) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hval] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simpa [T, tableauOfClifford, dotProduct] using h
  have h21 : T.xX * T.zZᵀ + T.zX * T.xZᵀ = 1 := by
    ext i j
    have h := hentry (Pi.single i true) 0 0 (Pi.single j true)
    have hdot : (Pi.single i true : ι → Bool) ⬝ᵥ (Pi.single j true : ι → Bool) +
        (0 : ι → Bool) ⬝ᵥ (0 : ι → Bool) = decide (i = j) := by
      rw [zero_dotProduct, add_zero, dotProduct,
        Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_same]; rfl
      · simp [Pi.single_eq_same, hij]; rfl
    rw [hdot] at h
    have hval : boolToZMod2 (decide (i = j)) = (1 : Matrix ι ι (ZMod 2)) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hval] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simpa [T, tableauOfClifford, dotProduct] using h
  rw [h11, h12, h21, h22]

/-- Explicit block-transposition formula for the inverse of a binary symplectic matrix
(Eq. (2), `main.tex:464-471`):
`[[zZ, xZ], [zX, xX]]⁻¹ = [[xXᵀ, xZᵀ], [zXᵀ, zZᵀ]]`. -/
def symplecticInvBlocks (zZ xZ zX xX : Matrix ι ι (ZMod 2)) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2) :=
  Matrix.fromBlocks xXᵀ xZᵀ zXᵀ zZᵀ

/-- **Binary symplectic matrix inversion formula** (Eq. (2), `main.tex:463-471`):
for every binary symplectic block matrix `M = fromBlocks zZ xZ zX xX ∈ Sp_{2|ι|}(𝔽₂)`,
its inverse is `symplecticInvBlocks zZ xZ zX xX = fromBlocks xXᵀ xZᵀ zXᵀ zZᵀ`. -/
theorem inv_eq_symplecticInvBlocks (zZ xZ zX xX : Matrix ι ι (ZMod 2))
    (hM : Matrix.fromBlocks zZ xZ zX xX ∈ Matrix.symplecticGroup ι (ZMod 2)) :
    (Matrix.fromBlocks zZ xZ zX xX)⁻¹ = symplecticInvBlocks zZ xZ zX xX := by
  have hinv := SymplecticGroup.inv_eq_symplectic_inv (Matrix.fromBlocks zZ xZ zX xX) hM
  rw [hinv, matrix_J_zmod2]
  have hneg : (-Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) (1 : Matrix ι ι (ZMod 2))
      (1 : Matrix ι ι (ZMod 2)) 0) =
      Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0 := by
    ext a b
    have h2 : ∀ c : ZMod 2, -c = c := by decide
    exact h2 _
  rw [hneg, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [symplecticInvBlocks]

theorem mul_symplecticInvBlocks (zZ xZ zX xX : Matrix ι ι (ZMod 2))
    (hM : Matrix.fromBlocks zZ xZ zX xX ∈ Matrix.symplecticGroup ι (ZMod 2)) :
    Matrix.fromBlocks zZ xZ zX xX * symplecticInvBlocks zZ xZ zX xX = 1 := by
  rw [← inv_eq_symplecticInvBlocks zZ xZ zX xX hM]
  exact Matrix.mul_nonsing_inv _ (SymplecticGroup.symplectic_det hM)

theorem symplecticInvBlocks_mul (zZ xZ zX xX : Matrix ι ι (ZMod 2))
    (hM : Matrix.fromBlocks zZ xZ zX xX ∈ Matrix.symplecticGroup ι (ZMod 2)) :
    symplecticInvBlocks zZ xZ zX xX * Matrix.fromBlocks zZ xZ zX xX = 1 := by
  rw [← inv_eq_symplecticInvBlocks zZ xZ zX xX hM]
  exact Matrix.nonsing_inv_mul _ (SymplecticGroup.symplectic_det hM)

/-- **Inverse Clifford tableau binary matrix** (`main.tex:472`): the binary part of the
stabilizer tableau of `C⁻¹` (`Cᴴ`) equals `symplecticInvBlocks` of the tableau of `C`. -/
theorem tableauOfClifford_inv_binaryMatrix
    (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C) :
    (tableauOfClifford C⁻¹ (isClifford_inv hC)).binaryMatrix =
      symplecticInvBlocks (tableauOfClifford C hC).zZ (tableauOfClifford C hC).xZ
        (tableauOfClifford C hC).zX (tableauOfClifford C hC).xX := by
  set M := (tableauOfClifford C hC).binaryMatrix
  set M_inv := (tableauOfClifford C⁻¹ (isClifford_inv hC)).binaryMatrix
  have hM : M ∈ Matrix.symplecticGroup ι (ZMod 2) :=
    tableauOfClifford_binaryMatrix_mem_symplecticGroup C hC
  have hprod : M_inv * M = 1 := by
    have hvec : ∀ z x : ι → Bool, bipartiteVec z x ᵥ* (M_inv * M) = bipartiteVec z x := by
      intro z x
      rw [← Matrix.vecMul_vecMul, ← bipartiteVec_cliffordConj_eq_vecMul C⁻¹ (isClifford_inv hC),
        ← bipartiteVec_cliffordConj_eq_vecMul C hC]
      set d₁ := cliffordConjData (isClifford_inv hC) x z
      have hd₁ := cliffordConjData_spec (isClifford_inv hC) x z
      have hback :
          (C : Matrix _ _ ℂ) * hermPauliString d₁.2.1 d₁.2.2 * (C : Matrix _ _ ℂ)ᴴ =
            (signVal d₁.1 : ℂ) • hermPauliString x z := by
        have hcoe : ((C⁻¹ : unitaryGroup (ι → Bool) ℂ) : Matrix (ι → Bool) (ι → Bool) ℂ) =
            (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ := rfl
        rw [hcoe, conjTranspose_conjTranspose] at hd₁
        have hmul_s :
            (signVal d₁.1 : ℂ) • ((C : Matrix _ _ ℂ) * hermPauliString d₁.2.1 d₁.2.2 *
                (C : Matrix _ _ ℂ)ᴴ) =
              hermPauliString x z := by
          calc
            (signVal d₁.1 : ℂ) •
                ((C : Matrix _ _ ℂ) * hermPauliString d₁.2.1 d₁.2.2 * (C : Matrix _ _ ℂ)ᴴ)
                = (C : Matrix _ _ ℂ) *
                    ((signVal d₁.1 : ℂ) • hermPauliString d₁.2.1 d₁.2.2) *
                    (C : Matrix _ _ ℂ)ᴴ := by rw [Matrix.mul_smul, Matrix.smul_mul]
            _ = (C : Matrix _ _ ℂ) *
                  ((C : Matrix _ _ ℂ)ᴴ * hermPauliString x z * (C : Matrix _ _ ℂ)) *
                  (C : Matrix _ _ ℂ)ᴴ := by rw [← hd₁]
            _ = ((C : Matrix _ _ ℂ) * (C : Matrix _ _ ℂ)ᴴ) * hermPauliString x z *
                  ((C : Matrix _ _ ℂ) * (C : Matrix _ _ ℂ)ᴴ) := by simp [Matrix.mul_assoc]
            _ = hermPauliString x z := by
                  rw [unitary_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
        have hsq : (signVal d₁.1 : ℂ) * (signVal d₁.1 : ℂ) = 1 := by
          exact_mod_cast signVal_mul_self d₁.1
        calc
          (C : Matrix _ _ ℂ) * hermPauliString d₁.2.1 d₁.2.2 * (C : Matrix _ _ ℂ)ᴴ
              = ((signVal d₁.1 : ℂ) * (signVal d₁.1 : ℂ)) •
                  ((C : Matrix _ _ ℂ) * hermPauliString d₁.2.1 d₁.2.2 *
                    (C : Matrix _ _ ℂ)ᴴ) := by rw [hsq, one_smul]
          _ = (signVal d₁.1 : ℂ) • hermPauliString x z := by rw [← smul_smul, hmul_s]
      have huniq := cliffordConjData_unique hC (p := (d₁.1, x, z)) hback
      rw [← huniq]
    ext a b
    let z₀ : ι → Bool := match a with | Sum.inl i => Pi.single i true | Sum.inr _ => 0
    let x₀ : ι → Bool := match a with | Sum.inl _ => 0 | Sum.inr i => Pi.single i true
    have hveca : (Pi.single a (1 : ZMod 2) : ι ⊕ ι → ZMod 2) = bipartiteVec z₀ x₀ := by
      have h0b : (0 : Bool) = false := rfl
      funext c
      cases a with
      | inl i =>
        cases c with
        | inl j =>
          by_cases hij : j = i <;> simp [z₀, hij, h0b]
        | inr j => simp [x₀, h0b]
      | inr i =>
        cases c with
        | inl j => simp [z₀, h0b]
        | inr j =>
          by_cases hij : j = i <;> simp [x₀, hij, h0b]
    have hv := congrFun (hvec z₀ x₀) b
    rw [← hveca] at hv
    have hlhs : ((Pi.single a (1 : ZMod 2) : ι ⊕ ι → ZMod 2) ᵥ* (M_inv * M)) b =
        (M_inv * M) a b := by
      simp [vecMul, dotProduct, Pi.single_apply]
    have hrhs : (Pi.single a (1 : ZMod 2) : ι ⊕ ι → ZMod 2) b =
        (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2)) a b := by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab, eq_comm]
    rw [← hlhs, ← hrhs, hv]
  calc
    M_inv = M_inv * (M * M⁻¹) := by
      rw [Matrix.mul_nonsing_inv M (SymplecticGroup.symplectic_det hM), Matrix.mul_one]
    _ = (M_inv * M) * M⁻¹ := by rw [Matrix.mul_assoc]
    _ = M⁻¹ := by rw [hprod, Matrix.one_mul]
    _ = _ := inv_eq_symplecticInvBlocks _ _ _ _ hM

/-- Block-by-block inverse tableau identities (Eq. (2)): `zZ(C⁻¹) = xX(C)ᵀ`, `xZ(C⁻¹) = xZ(C)ᵀ`,
`zX(C⁻¹) = zX(C)ᵀ`, `xX(C⁻¹) = zZ(C)ᵀ`. -/
theorem tableauOfClifford_inv_blocks (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C) :
    (tableauOfClifford C⁻¹ (isClifford_inv hC)).zZ = (tableauOfClifford C hC).xXᵀ ∧
      (tableauOfClifford C⁻¹ (isClifford_inv hC)).xZ = (tableauOfClifford C hC).xZᵀ ∧
      (tableauOfClifford C⁻¹ (isClifford_inv hC)).zX = (tableauOfClifford C hC).zXᵀ ∧
      (tableauOfClifford C⁻¹ (isClifford_inv hC)).xX = (tableauOfClifford C hC).zZᵀ := by
  have h := tableauOfClifford_inv_binaryMatrix C hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; exact congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  · ext i j; exact congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
  · ext i j; exact congrFun (congrFun h (Sum.inr i)) (Sum.inl j)
  · ext i j; exact congrFun (congrFun h (Sum.inr i)) (Sum.inr j)

/-- **Inverse tableau `Z`-row sign recovery** (Eqs. (3)–(4), `main.tex:473-479`):
if `Cᴴ Z_i C = s̃_{iz} Q_{iz}`, then `s̃_{iz} I = Z_i · (C Q_{iz} Cᴴ)`. -/
theorem tableauOfClifford_inv_zSign_recovery (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C)
    (i : ι) :
    (signVal ((tableauOfClifford C⁻¹ (isClifford_inv hC)).zSign i) : ℂ) •
        (1 : Matrix (ι → Bool) (ι → Bool) ℂ) =
      siteZ i * ((C : Matrix _ _ ℂ) *
        (tableauOfClifford C⁻¹ (isClifford_inv hC)).zRowPauli i * (C : Matrix _ _ ℂ)ᴴ) := by
  set T_inv := tableauOfClifford C⁻¹ (isClifford_inv hC)
  have hrow := tableauOfClifford_zRowOp C⁻¹ (isClifford_inv hC) i
  have hcoe : ((C⁻¹ : unitaryGroup (ι → Bool) ℂ) : Matrix (ι → Bool) (ι → Bool) ℂ) =
      (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ := rfl
  rw [hcoe, conjTranspose_conjTranspose] at hrow
  have hconj :
      (signVal (T_inv.zSign i) : ℂ) •
          ((C : Matrix _ _ ℂ) * T_inv.zRowPauli i * (C : Matrix _ _ ℂ)ᴴ) = siteZ i := by
    calc
      (signVal (T_inv.zSign i) : ℂ) •
          ((C : Matrix _ _ ℂ) * T_inv.zRowPauli i * (C : Matrix _ _ ℂ)ᴴ)
          = (C : Matrix _ _ ℂ) * T_inv.zRowOp i * (C : Matrix _ _ ℂ)ᴴ := by
            simp only [StabilizerTableau.zRowOp, Matrix.mul_smul, Matrix.smul_mul]
      _ = (C : Matrix _ _ ℂ) * ((C : Matrix _ _ ℂ)ᴴ * siteZ i * (C : Matrix _ _ ℂ)) *
            (C : Matrix _ _ ℂ)ᴴ := by rw [hrow]
      _ = ((C : Matrix _ _ ℂ) * (C : Matrix _ _ ℂ)ᴴ) * siteZ i *
            ((C : Matrix _ _ ℂ) * (C : Matrix _ _ ℂ)ᴴ) := by simp [Matrix.mul_assoc]
      _ = siteZ i := by rw [unitary_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
  have hsq : (signVal (T_inv.zSign i) : ℂ) * (signVal (T_inv.zSign i) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (T_inv.zSign i)
  calc
    (signVal (T_inv.zSign i) : ℂ) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)
        = (signVal (T_inv.zSign i) : ℂ) • (siteZ i * siteZ i) := by rw [siteZ_mul_self]
    _ = siteZ i * ((signVal (T_inv.zSign i) : ℂ) • siteZ i) := by rw [Matrix.mul_smul]
    _ = siteZ i * (((signVal (T_inv.zSign i) : ℂ) * (signVal (T_inv.zSign i) : ℂ)) •
          ((C : Matrix _ _ ℂ) * T_inv.zRowPauli i * (C : Matrix _ _ ℂ)ᴴ)) := by
          rw [← hconj, smul_smul]
    _ = siteZ i * ((C : Matrix _ _ ℂ) * T_inv.zRowPauli i * (C : Matrix _ _ ℂ)ᴴ) := by
          rw [hsq, one_smul]

/-- **Inverse tableau `X`-row sign recovery** (analogous to Eqs. (3)–(4), `main.tex:473-479`):
if `Cᴴ X_i C = s̃_{ix} Q_{ix}`, then `s̃_{ix} I = X_i · (C Q_{ix} Cᴴ)`. -/
theorem tableauOfClifford_inv_xSign_recovery (C : unitaryGroup (ι → Bool) ℂ) (hC : IsClifford C)
    (i : ι) :
    (signVal ((tableauOfClifford C⁻¹ (isClifford_inv hC)).xSign i) : ℂ) •
        (1 : Matrix (ι → Bool) (ι → Bool) ℂ) =
      siteX i * ((C : Matrix _ _ ℂ) *
        (tableauOfClifford C⁻¹ (isClifford_inv hC)).xRowPauli i * (C : Matrix _ _ ℂ)ᴴ) := by
  set T_inv := tableauOfClifford C⁻¹ (isClifford_inv hC)
  have hrow := tableauOfClifford_xRowOp C⁻¹ (isClifford_inv hC) i
  have hcoe : ((C⁻¹ : unitaryGroup (ι → Bool) ℂ) : Matrix (ι → Bool) (ι → Bool) ℂ) =
      (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ := rfl
  rw [hcoe, conjTranspose_conjTranspose] at hrow
  have hconj :
      (signVal (T_inv.xSign i) : ℂ) •
          ((C : Matrix _ _ ℂ) * T_inv.xRowPauli i * (C : Matrix _ _ ℂ)ᴴ) = siteX i := by
    calc
      (signVal (T_inv.xSign i) : ℂ) •
          ((C : Matrix _ _ ℂ) * T_inv.xRowPauli i * (C : Matrix _ _ ℂ)ᴴ)
          = (C : Matrix _ _ ℂ) * T_inv.xRowOp i * (C : Matrix _ _ ℂ)ᴴ := by
            simp only [StabilizerTableau.xRowOp, Matrix.mul_smul, Matrix.smul_mul]
      _ = (C : Matrix _ _ ℂ) * ((C : Matrix _ _ ℂ)ᴴ * siteX i * (C : Matrix _ _ ℂ)) *
            (C : Matrix _ _ ℂ)ᴴ := by rw [hrow]
      _ = ((C : Matrix _ _ ℂ) * (C : Matrix _ _ ℂ)ᴴ) * siteX i *
            ((C : Matrix _ _ ℂ) * (C : Matrix _ _ ℂ)ᴴ) := by simp [Matrix.mul_assoc]
      _ = siteX i := by rw [unitary_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
  have hsq : (signVal (T_inv.xSign i) : ℂ) * (signVal (T_inv.xSign i) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (T_inv.xSign i)
  calc
    (signVal (T_inv.xSign i) : ℂ) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)
        = (signVal (T_inv.xSign i) : ℂ) • (siteX i * siteX i) := by rw [siteX_mul_self]
    _ = siteX i * ((signVal (T_inv.xSign i) : ℂ) • siteX i) := by rw [Matrix.mul_smul]
    _ = siteX i * (((signVal (T_inv.xSign i) : ℂ) * (signVal (T_inv.xSign i) : ℂ)) •
          ((C : Matrix _ _ ℂ) * T_inv.xRowPauli i * (C : Matrix _ _ ℂ)ᴴ)) := by
          rw [← hconj, smul_smul]
    _ = siteX i * ((C : Matrix _ _ ℂ) * T_inv.xRowPauli i * (C : Matrix _ _ ℂ)ᴴ) := by
          rw [hsq, one_smul]

end Tableau

end Papers.arxiv_2511_19732
