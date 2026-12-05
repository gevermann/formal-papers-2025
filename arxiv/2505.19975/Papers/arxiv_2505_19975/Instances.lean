
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana del Barco, Gustavo Infanti,
   Exequiel Rivas, Paul Schwahn, "Formalizing a classification theorem for low-dimensional
   solvable Lie algebras in Lean", arXiv:2505.19975, https://arxiv.org/abs/2505.19975. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_2505_19975.GeneralResults
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Solvable Lie Algebra Instances (`arXiv:2505.19975v1`, Section 3)

This module formalizes the model Lie algebra structures appearing in Theorem 1.1 and Table 1
(Section 3) of del Barco, Infanti, Rivas, and Schwahn (`arXiv:2505.19975v1`):

* `LieAlgebra.mkAbelian K V`: type synonym equipping any `K`-module `V` with the trivial (zero)
  Lie bracket (`IsLieAbelian (mkAbelian K V)`).
* `Dim1.Abelian K`: the 1-dimensional abelian Lie algebra `K`.
* `Dim2.Abelian K`: the 2-dimensional abelian Lie algebra `mkAbelian K (Fin 2 → K)`.
* `Dim2.Affine K`: the 2-dimensional non-abelian affine Lie algebra `𝔥 = 𝔞𝔣𝔣(K)` on `Fin 2 → K`
  with bracket `⁅l, r⁆ = ![0, l 0 * r 1 - r 0 * l 1]` (`⁅b₀, b₁⁆ = b₁`).
* `Dim3.Abelian K`: the 3-dimensional abelian Lie algebra `mkAbelian K (Fin 3 → K)`.
* `Dim3.Heisenberg K`: the 3-dimensional Heisenberg Lie algebra `𝔥𝔢𝔦𝔰₃(K)` on `Fin 3 → K`
  with bracket `⁅l, r⁆ = ![l 1 * r 2 - l 2 * r 1, 0, 0]` (`⁅b₁, b₂⁆ = b₀`).
* `Dim3.AffinePlusAbelian K`: the 3-dimensional Lie algebra `𝔞𝔣𝔣(K) ⊕ K` on `Fin 3 → K`
  with bracket `⁅l, r⁆ = ![0, l 1 * r 2 - l 2 * r 1, 0]` (`⁅b₁, b₂⁆ = b₁`).
* `Dim3.Hyperbolic K`: the 3-dimensional hyperbolic Lie algebra `𝔥𝔶𝔭₃(K)` on `Fin 3 → K`
  with bracket `⁅l, r⁆ = ![0, l 0 * r 1 - l 1 * r 0, l 0 * r 2 - l 2 * r 0]`
  (`⁅b₀, b₁⁆ = b₁`, `⁅b₀, b₂⁆ = b₂`).
* `Dim3.Family K α β`: the 2-parameter family `F_{α,β}` of 3-dimensional Lie algebras on
  `Fin 3 → K` with bracket
  `⁅l, r⁆ = ![0, (l 0 * r 2 - l 2 * r 0) * α, (l 0 * r 2 - l 2 * r 0) * β + l 0 * r 1 - l 1 * r 0]`
  (`⁅b₀, b₁⁆ = b₂`, `⁅b₀, b₂⁆ = α • b₁ + β • b₂`), along with the one-parameter subfamilies
  `L_α := Family K α 0` and `M_α := Family K α 1`.
-/

@[expose] public section

namespace Papers.arxiv_2505_19975

/-! ### Abelian Lie Algebra Type Synonym `mkAbelian` -/

namespace LieAlgebra

/-- **Abelian Lie algebra type synonym** (`arXiv:2505.19975v1`, Section 3). For any `K`-module `V`,
`mkAbelian K V` is a type synonym for `V` equipped with the identically zero Lie bracket. -/
def mkAbelian (_K : Type*) (V : Type*) : Type _ := V

variable (K : Type*) [CommRing K] (V : Type*) [AddCommGroup V] [Module K V]

instance instAddCommGroupMkAbelian : AddCommGroup (mkAbelian K V) :=
  inferInstanceAs (AddCommGroup V)

instance instModuleMkAbelian : Module K (mkAbelian K V) :=
  inferInstanceAs (Module K V)

instance instBracketMkAbelian : Bracket (mkAbelian K V) (mkAbelian K V) where
  bracket _ _ := (0 : V)

omit [CommRing K] [Module K V] in
@[simp]
theorem mkAbelian_bracket (x y : mkAbelian K V) : ⁅x, y⁆ = 0 := rfl

instance instLieRingMkAbelian : LieRing (mkAbelian K V) where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := by simp
  leibniz_lie _ _ _ := by simp

instance instLieAlgebraMkAbelian : LieAlgebra K (mkAbelian K V) where
  lie_smul _ _ _ := by simp

instance instIsLieAbelianMkAbelian : IsLieAbelian (mkAbelian K V) where
  trivial _ _ := rfl

instance instModuleFiniteMkAbelian [Module.Finite K V] : Module.Finite K (mkAbelian K V) :=
  inferInstanceAs (Module.Finite K V)

instance instModuleFreeMkAbelian [Module.Free K V] : Module.Free K (mkAbelian K V) :=
  inferInstanceAs (Module.Free K V)

/-- Canonical `K`-linear equivalence between `V` and `mkAbelian K V`. -/
def toMkAbelian : V ≃ₗ[K] mkAbelian K V := LinearEquiv.refl K V

@[simp]
theorem finrank_mkAbelian : Module.finrank K (mkAbelian K V) = Module.finrank K V := rfl

/-- Any `K`-linear isomorphism between an abelian Lie algebra `L` and a `K`-module `V` induces a
Lie algebra isomorphism `L ≃ₗ⁅K⁆ mkAbelian K V`. -/
def equivMkAbelianOfLinearEquiv {L : Type*} [LieRing L] [LieAlgebra K L] [IsLieAbelian L]
    (e : L ≃ₗ[K] V) : L ≃ₗ⁅K⁆ mkAbelian K V :=
  { e with
    map_lie' := fun {x y} ↦ by
      change e ⁅x, y⁆ = 0
      rw [trivial_lie_zero, map_zero] }

end LieAlgebra

/-! ### Dimension 1 and 2 Model Lie Algebras -/

namespace Dim1

/-- The 1-dimensional abelian Lie algebra over `K` (`arXiv:2505.19975v1`, Section 3, Table 1). -/
abbrev Abelian (K : Type*) := K

end Dim1

namespace Dim2

variable (K : Type*) [CommRing K]

/-- The 2-dimensional abelian Lie algebra `K²` (`arXiv:2505.19975v1`, Section 3, Table 1). -/
abbrev Abelian : Type _ := LieAlgebra.mkAbelian K (Fin 2 → K)

/-- **The 2-dimensional affine Lie algebra `𝔞𝔣𝔣(K)`** (`arXiv:2505.19975v1`, Section 3, Table 1),
modeled on `Fin 2 → K` with bracket `⁅l, r⁆ = ![0, l 0 * r 1 - r 0 * l 1]`. -/
def Affine : Type _ := Fin 2 → K

instance instAddCommGroupAffine : AddCommGroup (Affine K) :=
  inferInstanceAs (AddCommGroup (Fin 2 → K))

instance instModuleAffine : Module K (Affine K) :=
  inferInstanceAs (Module K (Fin 2 → K))

instance instModuleFiniteAffine : Module.Finite K (Affine K) :=
  inferInstanceAs (Module.Finite K (Fin 2 → K))

instance instModuleFreeAffine : Module.Free K (Affine K) :=
  inferInstanceAs (Module.Free K (Fin 2 → K))

namespace Affine

variable {K}

omit [CommRing K] in
@[ext]
theorem ext {l r : Affine K} (h : ∀ i : Fin 2, l i = r i) : l = r := funext h

@[simp] theorem zero_apply (i : Fin 2) : (0 : Affine K) i = 0 := rfl
@[simp] theorem add_apply (l r : Affine K) (i : Fin 2) : (l + r) i = l i + r i := rfl
@[simp] theorem sub_apply (l r : Affine K) (i : Fin 2) : (l - r) i = l i - r i := rfl
@[simp] theorem neg_apply (l : Affine K) (i : Fin 2) : (-l) i = -l i := rfl
@[simp] theorem smul_apply (c : K) (l : Affine K) (i : Fin 2) : (c • l) i = c * l i := rfl

instance instBracket : Bracket (Affine K) (Affine K) where
  bracket l r := ![0, l 0 * r 1 - r 0 * l 1]

theorem bracket_def (l r : Affine K) :
    ⁅l, r⁆ = (![0, l 0 * r 1 - r 0 * l 1] : Fin 2 → K) := rfl

@[simp] theorem bracket_zero (l r : Affine K) : ⁅l, r⁆ 0 = 0 := rfl
@[simp] theorem bracket_one (l r : Affine K) : ⁅l, r⁆ 1 = l 0 * r 1 - r 0 * l 1 := rfl

instance instLieRing : LieRing (Affine K) where
  add_lie l₁ l₂ r := by
    ext i; fin_cases i
    · simp
    · simp; ring
  lie_add l r₁ r₂ := by
    ext i; fin_cases i
    · simp
    · simp; ring
  lie_self l := by
    ext i; fin_cases i
    · simp
    · simp
  leibniz_lie x y z := by
    ext i; fin_cases i
    · simp
    · simp; ring

instance instLieAlgebra : LieAlgebra K (Affine K) where
  lie_smul c l r := by
    ext i; fin_cases i
    · simp
    · simp; ring

variable (K) in
/-- The standard basis `b₀ = ![1, 0]`, `b₁ = ![0, 1]` of `Dim2.Affine K`. -/
noncomputable def basis : Module.Basis (Fin 2) K (Affine K) :=
  Pi.basisFun K (Fin 2)

@[simp]
theorem basis_repr (x : Affine K) (i : Fin 2) : (basis K).repr x i = x i := rfl

@[simp]
theorem basis_apply (i j : Fin 2) : (basis K i : Affine K) j = if j = i then 1 else 0 := by
  change (Pi.basisFun K (Fin 2) i : Fin 2 → K) j = if j = i then 1 else 0
  rw [Pi.basisFun_apply, Pi.single_apply]

@[simp]
theorem lie_basis_zero_one : ⁅basis K 0, basis K 1⁆ = basis K 1 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem lie_basis_one_zero : ⁅basis K 1, basis K 0⁆ = -basis K 1 := by
  rw [← lie_skew, lie_basis_zero_one]

@[simp]
theorem finrank_eq [StrongRankCondition K] : Module.finrank K (Affine K) = 2 := by
  change Module.finrank K (Fin 2 → K) = 2
  simp

/-- Linear equivalence `L ≃ₗ[K] Dim2.Affine K` induced by a basis `B` of `L`. -/
noncomputable def linearEquivOfBasis {L : Type*} [AddCommGroup L] [Module K L]
    (B : Module.Basis (Fin 2) K L) : L ≃ₗ[K] Affine K :=
  B.equivFun

@[simp]
theorem linearEquivOfBasis_apply {L : Type*} [AddCommGroup L] [Module K L]
    (B : Module.Basis (Fin 2) K L) (x : L) (i : Fin 2) :
    linearEquivOfBasis B x i = B.repr x i := rfl

/-- Constructing a Lie isomorphism `L ≃ₗ⁅K⁆ Dim2.Affine K` from a basis `B` of `L` satisfying
`⁅B 0, B 1⁆ = B 1` (`arXiv:2505.19975v1`, Section 4.1). -/
noncomputable def equivOfBasis {L : Type*} [LieRing L] [LieAlgebra K L]
    (B : Module.Basis (Fin 2) K L) (hB : ⁅B 0, B 1⁆ = B 1) :
    L ≃ₗ⁅K⁆ Affine K :=
  { linearEquivOfBasis B with
    map_lie' := fun {x y} ↦ by
      have hx : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 := by
        conv_lhs => rw [← B.sum_repr x, Fin.sum_univ_two]
      have hy : y = B.repr y 0 • B 0 + B.repr y 1 • B 1 := by
        conv_lhs => rw [← B.sum_repr y, Fin.sum_univ_two]
      have h10 : ⁅B 1, B 0⁆ = -B 1 := by rw [← lie_skew, hB]
      ext i
      change linearEquivOfBasis B ⁅x, y⁆ i =
        ⁅linearEquivOfBasis B x, linearEquivOfBasis B y⁆ i
      conv_lhs => rw [hx, hy]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hB, h10,
        smul_zero, add_zero, zero_add, map_add, map_smul, map_neg]
      fin_cases i
      · simp
      · simp; ring }

end Affine

end Dim2

/-! ### Dimension 3 Model Lie Algebras -/

namespace Dim3

variable (K : Type*) [CommRing K]

/-- The 3-dimensional abelian Lie algebra `K³` (`arXiv:2505.19975v1`, Section 3, Table 1). -/
abbrev Abelian : Type _ := LieAlgebra.mkAbelian K (Fin 3 → K)

/-! #### Heisenberg Lie algebra `𝔥𝔢𝔦𝔰₃(K)` -/

/-- **The 3-dimensional Heisenberg Lie algebra `𝔥𝔢𝔦𝔰₃(K)`** (`arXiv:2505.19975v1`, Section 3,
Table 1), modeled on `Fin 3 → K` with non-zero basis bracket `⁅b₁, b₂⁆ = b₀`. -/
def Heisenberg : Type _ := Fin 3 → K

instance instAddCommGroupHeisenberg : AddCommGroup (Heisenberg K) :=
  inferInstanceAs (AddCommGroup (Fin 3 → K))

instance instModuleHeisenberg : Module K (Heisenberg K) :=
  inferInstanceAs (Module K (Fin 3 → K))

instance instModuleFiniteHeisenberg : Module.Finite K (Heisenberg K) :=
  inferInstanceAs (Module.Finite K (Fin 3 → K))

instance instModuleFreeHeisenberg : Module.Free K (Heisenberg K) :=
  inferInstanceAs (Module.Free K (Fin 3 → K))

namespace Heisenberg

variable {K}

omit [CommRing K] in
@[ext]
theorem ext {l r : Heisenberg K} (h : ∀ i : Fin 3, l i = r i) : l = r := funext h

@[simp] theorem zero_apply (i : Fin 3) : (0 : Heisenberg K) i = 0 := rfl
@[simp] theorem add_apply (l r : Heisenberg K) (i : Fin 3) : (l + r) i = l i + r i := rfl
@[simp] theorem sub_apply (l r : Heisenberg K) (i : Fin 3) : (l - r) i = l i - r i := rfl
@[simp] theorem neg_apply (l : Heisenberg K) (i : Fin 3) : (-l) i = -l i := rfl
@[simp] theorem smul_apply (c : K) (l : Heisenberg K) (i : Fin 3) : (c • l) i = c * l i := rfl

instance instBracket : Bracket (Heisenberg K) (Heisenberg K) where
  bracket l r := ![l 1 * r 2 - l 2 * r 1, 0, 0]

@[simp] theorem bracket_zero (l r : Heisenberg K) : ⁅l, r⁆ 0 = l 1 * r 2 - l 2 * r 1 := rfl
@[simp] theorem bracket_one (l r : Heisenberg K) : ⁅l, r⁆ 1 = 0 := rfl
@[simp] theorem bracket_two (l r : Heisenberg K) : ⁅l, r⁆ 2 = 0 := rfl

instance instLieRing : LieRing (Heisenberg K) where
  add_lie l₁ l₂ r := by
    ext i; fin_cases i
    · simp; ring
    · simp
    · simp
  lie_add l r₁ r₂ := by
    ext i; fin_cases i
    · simp; ring
    · simp
    · simp
  lie_self l := by
    ext i; fin_cases i
    · simp; ring
    · simp
    · simp
  leibniz_lie x y z := by ext i; fin_cases i <;> simp

instance instLieAlgebra : LieAlgebra K (Heisenberg K) where
  lie_smul c l r := by
    ext i; fin_cases i
    · simp; ring
    · simp
    · simp

variable (K) in
/-- The standard basis `b₀, b₁, b₂` of `Dim3.Heisenberg K`. -/
noncomputable def basis : Module.Basis (Fin 3) K (Heisenberg K) :=
  Pi.basisFun K (Fin 3)

@[simp]
theorem basis_repr (x : Heisenberg K) (i : Fin 3) : (basis K).repr x i = x i := rfl

@[simp]
theorem basis_apply (i j : Fin 3) : (basis K i : Heisenberg K) j = if j = i then 1 else 0 := by
  change (Pi.basisFun K (Fin 3) i : Fin 3 → K) j = if j = i then 1 else 0
  rw [Pi.basisFun_apply, Pi.single_apply]

@[simp]
theorem lie_basis_one_two : ⁅basis K 1, basis K 2⁆ = basis K 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem lie_basis_zero_one : ⁅basis K 0, basis K 1⁆ = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem lie_basis_zero_two : ⁅basis K 0, basis K 2⁆ = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem finrank_eq [StrongRankCondition K] : Module.finrank K (Heisenberg K) = 3 := by
  change Module.finrank K (Fin 3 → K) = 3
  simp

/-- Linear equivalence `L ≃ₗ[K] Dim3.Heisenberg K` induced by a basis `B` of `L`. -/
noncomputable def linearEquivOfBasis {L : Type*} [AddCommGroup L] [Module K L]
    (B : Module.Basis (Fin 3) K L) : L ≃ₗ[K] Heisenberg K :=
  B.equivFun

@[simp]
theorem linearEquivOfBasis_apply {L : Type*} [AddCommGroup L] [Module K L]
    (B : Module.Basis (Fin 3) K L) (x : L) (i : Fin 3) :
    linearEquivOfBasis B x i = B.repr x i := rfl

/-- Constructing a Lie isomorphism `L ≃ₗ⁅K⁆ Dim3.Heisenberg K` from a basis `B` of `L` satisfying
`⁅B 1, B 2⁆ = B 0`, `⁅B 0, B 1⁆ = 0`, `⁅B 0, B 2⁆ = 0` (`arXiv:2505.19975v1`, Section 4.1). -/
noncomputable def equivOfBasis {L : Type*} [LieRing L] [LieAlgebra K L]
    (B : Module.Basis (Fin 3) K L)
    (h12 : ⁅B 1, B 2⁆ = B 0) (h01 : ⁅B 0, B 1⁆ = 0) (h02 : ⁅B 0, B 2⁆ = 0) :
    L ≃ₗ⁅K⁆ Heisenberg K :=
  { linearEquivOfBasis B with
    map_lie' := fun {x y} ↦ by
      have hx : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 + B.repr x 2 • B 2 := by
        conv_lhs => rw [← B.sum_repr x, Fin.sum_univ_three]
      have hy : y = B.repr y 0 • B 0 + B.repr y 1 • B 1 + B.repr y 2 • B 2 := by
        conv_lhs => rw [← B.sum_repr y, Fin.sum_univ_three]
      have h10 : ⁅B 1, B 0⁆ = 0 := by rw [← lie_skew, h01, neg_zero]
      have h20 : ⁅B 2, B 0⁆ = 0 := by rw [← lie_skew, h02, neg_zero]
      have h21 : ⁅B 2, B 1⁆ = -B 0 := by rw [← lie_skew, h12]
      ext i
      change linearEquivOfBasis B ⁅x, y⁆ i =
        ⁅linearEquivOfBasis B x, linearEquivOfBasis B y⁆ i
      conv_lhs => rw [hx, hy]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h01, h02, h10, h20, h12, h21,
        smul_zero, add_zero, zero_add, map_add, map_smul, map_neg]
      fin_cases i
      · simp; ring
      · simp
      · simp }

variable (K) in
/-- **Canonical Lie algebra isomorphism between `Dim3.Heisenberg K` and `TauCeti.heisenberg K`**
(`arXiv:2505.19975v1`, Section 3, Table 1), matching `(b₀, b₁, b₂)` to `(Z, X, Y)`. -/
noncomputable def equivTauCeti : Heisenberg K ≃ₗ⁅K⁆ TauCeti.heisenberg K :=
  let σ : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let B : Module.Basis (Fin 3) K (TauCeti.heisenberg K) :=
    (TauCeti.heisenbergBasis K).reindex σ
  (equivOfBasis B
    (by
      have h0 : B 0 = TauCeti.heisenbergZ K := by
        simp [B, σ, TauCeti.heisenbergBasis_two]
      have h1 : B 1 = TauCeti.heisenbergX K := by
        simp [B, σ, TauCeti.heisenbergBasis_zero]
      have h2 : B 2 = TauCeti.heisenbergY K := by
        simp [B, σ, TauCeti.heisenbergBasis_one]
      rw [h0, h1, h2, TauCeti.lie_heisenbergX_heisenbergY])
    (by
      have h0 : B 0 = TauCeti.heisenbergZ K := by
        simp [B, σ, TauCeti.heisenbergBasis_two]
      rw [h0, TauCeti.heisenbergZ_lie])
    (by
      have h0 : B 0 = TauCeti.heisenbergZ K := by
        simp [B, σ, TauCeti.heisenbergBasis_two]
      rw [h0, TauCeti.heisenbergZ_lie])).symm

end Heisenberg

/-! #### `𝔞𝔣𝔣(K) ⊕ K` (`AffinePlusAbelian`) -/

/-- **The 3-dimensional Lie algebra `𝔞𝔣𝔣(K) ⊕ K`** (`arXiv:2505.19975v1`, Section 3, Table 1),
modeled on `Fin 3 → K` with non-zero basis bracket `⁅b₁, b₂⁆ = b₁`. -/
def AffinePlusAbelian : Type _ := Fin 3 → K

instance instAddCommGroupAffinePlusAbelian : AddCommGroup (AffinePlusAbelian K) :=
  inferInstanceAs (AddCommGroup (Fin 3 → K))

instance instModuleAffinePlusAbelian : Module K (AffinePlusAbelian K) :=
  inferInstanceAs (Module K (Fin 3 → K))

instance instModuleFiniteAffinePlusAbelian : Module.Finite K (AffinePlusAbelian K) :=
  inferInstanceAs (Module.Finite K (Fin 3 → K))

instance instModuleFreeAffinePlusAbelian : Module.Free K (AffinePlusAbelian K) :=
  inferInstanceAs (Module.Free K (Fin 3 → K))

namespace AffinePlusAbelian

variable {K}

omit [CommRing K] in
@[ext]
theorem ext {l r : AffinePlusAbelian K} (h : ∀ i : Fin 3, l i = r i) : l = r := funext h

@[simp] theorem zero_apply (i : Fin 3) : (0 : AffinePlusAbelian K) i = 0 := rfl
@[simp] theorem add_apply (l r : AffinePlusAbelian K) (i : Fin 3) : (l + r) i = l i + r i := rfl
@[simp] theorem sub_apply (l r : AffinePlusAbelian K) (i : Fin 3) : (l - r) i = l i - r i := rfl
@[simp] theorem neg_apply (l : AffinePlusAbelian K) (i : Fin 3) : (-l) i = -l i := rfl
@[simp] theorem smul_apply (c : K) (l : AffinePlusAbelian K) (i : Fin 3) :
    (c • l) i = c * l i := rfl

instance instBracket : Bracket (AffinePlusAbelian K) (AffinePlusAbelian K) where
  bracket l r := ![0, l 1 * r 2 - l 2 * r 1, 0]

@[simp] theorem bracket_zero (l r : AffinePlusAbelian K) : ⁅l, r⁆ 0 = 0 := rfl
@[simp] theorem bracket_one (l r : AffinePlusAbelian K) : ⁅l, r⁆ 1 = l 1 * r 2 - l 2 * r 1 := rfl
@[simp] theorem bracket_two (l r : AffinePlusAbelian K) : ⁅l, r⁆ 2 = 0 := rfl

instance instLieRing : LieRing (AffinePlusAbelian K) where
  add_lie l₁ l₂ r := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp
  lie_add l r₁ r₂ := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp
  lie_self l := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp
  leibniz_lie x y z := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp

instance instLieAlgebra : LieAlgebra K (AffinePlusAbelian K) where
  lie_smul c l r := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp

variable (K) in
/-- The standard basis `b₀, b₁, b₂` of `Dim3.AffinePlusAbelian K`. -/
noncomputable def basis : Module.Basis (Fin 3) K (AffinePlusAbelian K) :=
  Pi.basisFun K (Fin 3)

@[simp]
theorem basis_repr (x : AffinePlusAbelian K) (i : Fin 3) : (basis K).repr x i = x i := rfl

@[simp]
theorem basis_apply (i j : Fin 3) :
    (basis K i : AffinePlusAbelian K) j = if j = i then 1 else 0 := by
  change (Pi.basisFun K (Fin 3) i : Fin 3 → K) j = if j = i then 1 else 0
  rw [Pi.basisFun_apply, Pi.single_apply]

@[simp]
theorem lie_basis_one_two : ⁅basis K 1, basis K 2⁆ = basis K 1 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem lie_basis_zero_one : ⁅basis K 0, basis K 1⁆ = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem lie_basis_zero_two : ⁅basis K 0, basis K 2⁆ = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem finrank_eq [StrongRankCondition K] : Module.finrank K (AffinePlusAbelian K) = 3 := by
  change Module.finrank K (Fin 3 → K) = 3
  simp

/-- Linear equivalence `L ≃ₗ[K] Dim3.AffinePlusAbelian K` induced by a basis `B` of `L`. -/
noncomputable def linearEquivOfBasis {L : Type*} [AddCommGroup L] [Module K L]
    (B : Module.Basis (Fin 3) K L) : L ≃ₗ[K] AffinePlusAbelian K :=
  B.equivFun

@[simp]
theorem linearEquivOfBasis_apply {L : Type*} [AddCommGroup L] [Module K L]
    (B : Module.Basis (Fin 3) K L) (x : L) (i : Fin 3) :
    linearEquivOfBasis B x i = B.repr x i := rfl

/-- Constructing a Lie isomorphism `L ≃ₗ⁅K⁆ Dim3.AffinePlusAbelian K` from a basis `B` of `L`
satisfying `⁅B 0, B 1⁆ = 0`, `⁅B 0, B 2⁆ = 0`, `⁅B 1, B 2⁆ = B 1`
(`arXiv:2505.19975v1`, Section 4.1). -/
noncomputable def equivOfBasis {L : Type*} [LieRing L] [LieAlgebra K L]
    (B : Module.Basis (Fin 3) K L)
    (h01 : ⁅B 0, B 1⁆ = 0) (h02 : ⁅B 0, B 2⁆ = 0) (h12 : ⁅B 1, B 2⁆ = B 1) :
    L ≃ₗ⁅K⁆ AffinePlusAbelian K :=
  { linearEquivOfBasis B with
    map_lie' := fun {x y} ↦ by
      have hx : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 + B.repr x 2 • B 2 := by
        conv_lhs => rw [← B.sum_repr x, Fin.sum_univ_three]
      have hy : y = B.repr y 0 • B 0 + B.repr y 1 • B 1 + B.repr y 2 • B 2 := by
        conv_lhs => rw [← B.sum_repr y, Fin.sum_univ_three]
      have h10 : ⁅B 1, B 0⁆ = 0 := by rw [← lie_skew, h01, neg_zero]
      have h20 : ⁅B 2, B 0⁆ = 0 := by rw [← lie_skew, h02, neg_zero]
      have h21 : ⁅B 2, B 1⁆ = -B 1 := by rw [← lie_skew, h12]
      ext i
      change linearEquivOfBasis B ⁅x, y⁆ i =
        ⁅linearEquivOfBasis B x, linearEquivOfBasis B y⁆ i
      conv_lhs => rw [hx, hy]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h01, h02, h10, h20, h12, h21,
        smul_zero, add_zero, zero_add, map_add, map_smul, map_neg]
      fin_cases i
      · simp
      · simp; ring
      · simp }

end AffinePlusAbelian

/-! #### Hyperbolic Lie algebra `𝔥𝔶𝔭₃(K)` -/

/-- **The 3-dimensional hyperbolic Lie algebra `𝔥𝔶𝔭₃(K)`** (`arXiv:2505.19975v1`, Section 3,
Table 1), modeled on `Fin 3 → K` with non-zero basis brackets `⁅b₀, b₁⁆ = b₁` and
`⁅b₀, b₂⁆ = b₂`. -/
def Hyperbolic : Type _ := Fin 3 → K

instance instAddCommGroupHyperbolic : AddCommGroup (Hyperbolic K) :=
  inferInstanceAs (AddCommGroup (Fin 3 → K))

instance instModuleHyperbolic : Module K (Hyperbolic K) :=
  inferInstanceAs (Module K (Fin 3 → K))

instance instModuleFiniteHyperbolic : Module.Finite K (Hyperbolic K) :=
  inferInstanceAs (Module.Finite K (Fin 3 → K))

instance instModuleFreeHyperbolic : Module.Free K (Hyperbolic K) :=
  inferInstanceAs (Module.Free K (Fin 3 → K))

namespace Hyperbolic

variable {K}

omit [CommRing K] in
@[ext]
theorem ext {l r : Hyperbolic K} (h : ∀ i : Fin 3, l i = r i) : l = r := funext h

@[simp] theorem zero_apply (i : Fin 3) : (0 : Hyperbolic K) i = 0 := rfl
@[simp] theorem add_apply (l r : Hyperbolic K) (i : Fin 3) : (l + r) i = l i + r i := rfl
@[simp] theorem sub_apply (l r : Hyperbolic K) (i : Fin 3) : (l - r) i = l i - r i := rfl
@[simp] theorem neg_apply (l : Hyperbolic K) (i : Fin 3) : (-l) i = -l i := rfl
@[simp] theorem smul_apply (c : K) (l : Hyperbolic K) (i : Fin 3) : (c • l) i = c * l i := rfl

instance instBracket : Bracket (Hyperbolic K) (Hyperbolic K) where
  bracket l r := ![0, l 0 * r 1 - l 1 * r 0, l 0 * r 2 - l 2 * r 0]

@[simp] theorem bracket_zero (l r : Hyperbolic K) : ⁅l, r⁆ 0 = 0 := rfl
@[simp] theorem bracket_one (l r : Hyperbolic K) : ⁅l, r⁆ 1 = l 0 * r 1 - l 1 * r 0 := rfl
@[simp] theorem bracket_two (l r : Hyperbolic K) : ⁅l, r⁆ 2 = l 0 * r 2 - l 2 * r 0 := rfl

instance instLieRing : LieRing (Hyperbolic K) where
  add_lie l₁ l₂ r := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp; ring
  lie_add l r₁ r₂ := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp; ring
  lie_self l := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp; ring
  leibniz_lie x y z := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp; ring

instance instLieAlgebra : LieAlgebra K (Hyperbolic K) where
  lie_smul c l r := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp; ring

variable (K) in
/-- The standard basis `b₀, b₁, b₂` of `Dim3.Hyperbolic K`. -/
noncomputable def basis : Module.Basis (Fin 3) K (Hyperbolic K) :=
  Pi.basisFun K (Fin 3)

@[simp]
theorem basis_repr (x : Hyperbolic K) (i : Fin 3) : (basis K).repr x i = x i := rfl

@[simp]
theorem basis_apply (i j : Fin 3) :
    (basis K i : Hyperbolic K) j = if j = i then 1 else 0 := by
  change (Pi.basisFun K (Fin 3) i : Fin 3 → K) j = if j = i then 1 else 0
  rw [Pi.basisFun_apply, Pi.single_apply]

@[simp]
theorem lie_basis_zero_one : ⁅basis K 0, basis K 1⁆ = basis K 1 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem lie_basis_zero_two : ⁅basis K 0, basis K 2⁆ = basis K 2 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem lie_basis_one_two : ⁅basis K 1, basis K 2⁆ = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem finrank_eq [StrongRankCondition K] : Module.finrank K (Hyperbolic K) = 3 := by
  change Module.finrank K (Fin 3 → K) = 3
  simp

/-- Linear equivalence `L ≃ₗ[K] Dim3.Hyperbolic K` induced by a basis `B` of `L`. -/
noncomputable def linearEquivOfBasis {L : Type*} [AddCommGroup L] [Module K L]
    (B : Module.Basis (Fin 3) K L) : L ≃ₗ[K] Hyperbolic K :=
  B.equivFun

@[simp]
theorem linearEquivOfBasis_apply {L : Type*} [AddCommGroup L] [Module K L]
    (B : Module.Basis (Fin 3) K L) (x : L) (i : Fin 3) :
    linearEquivOfBasis B x i = B.repr x i := rfl

/-- Constructing a Lie isomorphism `L ≃ₗ⁅K⁆ Dim3.Hyperbolic K` from a basis `B` of `L` satisfying
`⁅B 0, B 1⁆ = B 1`, `⁅B 0, B 2⁆ = B 2`, `⁅B 1, B 2⁆ = 0` (`arXiv:2505.19975v1`, Section 4.1). -/
noncomputable def equivOfBasis {L : Type*} [LieRing L] [LieAlgebra K L]
    (B : Module.Basis (Fin 3) K L)
    (h01 : ⁅B 0, B 1⁆ = B 1) (h02 : ⁅B 0, B 2⁆ = B 2) (h12 : ⁅B 1, B 2⁆ = 0) :
    L ≃ₗ⁅K⁆ Hyperbolic K :=
  { linearEquivOfBasis B with
    map_lie' := fun {x y} ↦ by
      have hx : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 + B.repr x 2 • B 2 := by
        conv_lhs => rw [← B.sum_repr x, Fin.sum_univ_three]
      have hy : y = B.repr y 0 • B 0 + B.repr y 1 • B 1 + B.repr y 2 • B 2 := by
        conv_lhs => rw [← B.sum_repr y, Fin.sum_univ_three]
      have h10 : ⁅B 1, B 0⁆ = -B 1 := by rw [← lie_skew, h01]
      have h20 : ⁅B 2, B 0⁆ = -B 2 := by rw [← lie_skew, h02]
      have h21 : ⁅B 2, B 1⁆ = 0 := by rw [← lie_skew, h12, neg_zero]
      ext i
      change linearEquivOfBasis B ⁅x, y⁆ i =
        ⁅linearEquivOfBasis B x, linearEquivOfBasis B y⁆ i
      conv_lhs => rw [hx, hy]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h01, h02, h10, h20, h12, h21,
        smul_zero, add_zero, zero_add, map_add, map_smul, map_neg]
      fin_cases i
      · simp
      · simp; ring
      · simp; ring }

end Hyperbolic

/-! #### Two-parameter family `F_{α,β}` (`Dim3.Family K α β`) -/

/-- **The two-parameter family `F_{α,β}` of 3-dimensional Lie algebras** (`arXiv:2505.19975v1`,
Section 3, Table 1), modeled on `Fin 3 → K` with non-zero basis brackets `⁅b₀, b₁⁆ = b₂` and
`⁅b₀, b₂⁆ = α • b₁ + β • b₂`. -/
def Family (K : Type*) (_α _β : K) : Type _ := Fin 3 → K

instance instAddCommGroupFamily (α β : K) : AddCommGroup (Family K α β) :=
  inferInstanceAs (AddCommGroup (Fin 3 → K))

instance instModuleFamily (α β : K) : Module K (Family K α β) :=
  inferInstanceAs (Module K (Fin 3 → K))

instance instModuleFiniteFamily (α β : K) : Module.Finite K (Family K α β) :=
  inferInstanceAs (Module.Finite K (Fin 3 → K))

instance instModuleFreeFamily (α β : K) : Module.Free K (Family K α β) :=
  inferInstanceAs (Module.Free K (Fin 3 → K))

/-- The one-parameter subfamily `L_α := F_{α,0}` (`arXiv:2505.19975v1`, Section 3, Table 1). -/
abbrev L (α : K) : Type _ := Family K α 0

/-- The one-parameter subfamily `M_α := F_{α,1}` (`arXiv:2505.19975v1`, Section 3, Table 1). -/
abbrev M (α : K) : Type _ := Family K α 1

namespace Family

variable {K} {α β : K}

omit [CommRing K] in
@[ext]
theorem ext {l r : Family K α β} (h : ∀ i : Fin 3, l i = r i) : l = r := funext h

@[simp] theorem zero_apply (i : Fin 3) : (0 : Family K α β) i = 0 := rfl
@[simp] theorem add_apply (l r : Family K α β) (i : Fin 3) : (l + r) i = l i + r i := rfl
@[simp] theorem sub_apply (l r : Family K α β) (i : Fin 3) : (l - r) i = l i - r i := rfl
@[simp] theorem neg_apply (l : Family K α β) (i : Fin 3) : (-l) i = -l i := rfl
@[simp] theorem smul_apply (c : K) (l : Family K α β) (i : Fin 3) : (c • l) i = c * l i := rfl

instance instBracket (α β : K) : Bracket (Family K α β) (Family K α β) where
  bracket l r :=
    ![0, (l 0 * r 2 - l 2 * r 0) * α, (l 0 * r 2 - l 2 * r 0) * β + l 0 * r 1 - l 1 * r 0]

@[simp]
theorem bracket_zero (l r : Family K α β) : ⁅l, r⁆ 0 = 0 := rfl

@[simp]
theorem bracket_one (l r : Family K α β) : ⁅l, r⁆ 1 = (l 0 * r 2 - l 2 * r 0) * α := rfl

@[simp]
theorem bracket_two (l r : Family K α β) :
    ⁅l, r⁆ 2 = (l 0 * r 2 - l 2 * r 0) * β + l 0 * r 1 - l 1 * r 0 := rfl

instance instLieRing (α β : K) : LieRing (Family K α β) where
  add_lie l₁ l₂ r := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp; ring
  lie_add l r₁ r₂ := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp; ring
  lie_self l := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp; ring
  leibniz_lie x y z := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp; ring

instance instLieAlgebra (α β : K) : LieAlgebra K (Family K α β) where
  lie_smul c l r := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · simp; ring

variable (K) in
/-- The standard basis `b₀, b₁, b₂` of `Dim3.Family K α β`. -/
noncomputable def basis (α β : K) :
    Module.Basis (Fin 3) K (Family K α β) :=
  Pi.basisFun K (Fin 3)

@[simp]
theorem basis_repr (x : Family K α β) (i : Fin 3) : (basis K α β).repr x i = x i := rfl

@[simp]
theorem basis_apply (i j : Fin 3) :
    (basis K α β i : Family K α β) j = if j = i then 1 else 0 := by
  change (Pi.basisFun K (Fin 3) i : Fin 3 → K) j = if j = i then 1 else 0
  rw [Pi.basisFun_apply, Pi.single_apply]

@[simp]
theorem lie_basis_zero_one : ⁅basis K α β 0, basis K α β 1⁆ = basis K α β 2 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem lie_basis_zero_two :
    ⁅basis K α β 0, basis K α β 2⁆ = α • basis K α β 1 + β • basis K α β 2 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem lie_basis_one_two : ⁅basis K α β 1, basis K α β 2⁆ = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem finrank_eq [StrongRankCondition K] (α β : K) : Module.finrank K (Family K α β) = 3 := by
  change Module.finrank K (Fin 3 → K) = 3
  simp

/-- Linear equivalence `L ≃ₗ[K] Dim3.Family K α β` induced by a basis `B` of `L`. -/
noncomputable def linearEquivOfBasis (α β : K) {L : Type*} [AddCommGroup L] [Module K L]
    (B : Module.Basis (Fin 3) K L) : L ≃ₗ[K] Family K α β :=
  B.equivFun

@[simp]
theorem linearEquivOfBasis_apply (α β : K) {L : Type*} [AddCommGroup L] [Module K L]
    (B : Module.Basis (Fin 3) K L) (x : L) (i : Fin 3) :
    linearEquivOfBasis α β B x i = B.repr x i := rfl

/-- Constructing a Lie isomorphism `L ≃ₗ⁅K⁆ Dim3.Family K α β` from a basis `B` of `L` satisfying
`⁅B 0, B 1⁆ = B 2`, `⁅B 1, B 2⁆ = 0`, `⁅B 0, B 2⁆ = α • B 1 + β • B 2`
(`arXiv:2505.19975v1`, Section 4.1). -/
noncomputable def equivOfBasis {L : Type*} [LieRing L] [LieAlgebra K L] (α β : K)
    (B : Module.Basis (Fin 3) K L)
    (h01 : ⁅B 0, B 1⁆ = B 2) (h12 : ⁅B 1, B 2⁆ = 0) (h02 : ⁅B 0, B 2⁆ = α • B 1 + β • B 2) :
    L ≃ₗ⁅K⁆ Family K α β :=
  { linearEquivOfBasis α β B with
    map_lie' := fun {x y} ↦ by
      have hx : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 + B.repr x 2 • B 2 := by
        conv_lhs => rw [← B.sum_repr x, Fin.sum_univ_three]
      have hy : y = B.repr y 0 • B 0 + B.repr y 1 • B 1 + B.repr y 2 • B 2 := by
        conv_lhs => rw [← B.sum_repr y, Fin.sum_univ_three]
      have h10 : ⁅B 1, B 0⁆ = -B 2 := by rw [← lie_skew, h01]
      have h20 : ⁅B 2, B 0⁆ = -(α • B 1 + β • B 2) := by rw [← lie_skew, h02]
      have h21 : ⁅B 2, B 1⁆ = 0 := by rw [← lie_skew, h12, neg_zero]
      ext i
      change linearEquivOfBasis α β B ⁅x, y⁆ i =
        ⁅linearEquivOfBasis α β B x, linearEquivOfBasis α β B y⁆ i
      conv_lhs => rw [hx, hy]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h01, h02, h10, h20, h12, h21,
        smul_zero, add_zero, zero_add, map_add, map_smul, map_neg]
      fin_cases i
      · simp
      · simp; ring
      · simp; ring }

end Family

end Dim3

end Papers.arxiv_2505_19975
