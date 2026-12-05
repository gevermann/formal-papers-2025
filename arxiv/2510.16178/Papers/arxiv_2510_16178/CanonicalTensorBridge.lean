module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Silva Canella, Norai Romeu Rocco,
   "The Non-Abelian Tensor Square of Finite Metacyclic Groups", arXiv:2510.16178,
   https://arxiv.org/abs/2510.16178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ExteriorPower.NonabelianTensorSquare
public import Papers.arxiv_2510_16178.SplitCorollaries

import Mathlib.Tactic.Group

/-!
# Bridge to Canonical `PaperLib` Non-Abelian Tensor Square

This module bridges `Papers.arxiv_2510_16178.NonabelianTensorSquare G` (defined under the
paper's right-conjugation convention $x^y = y^{-1} x y$) with the canonical `PaperLib` carrier
`_root_.NonabelianTensorSquare G`
(`PaperLib.GroupTheory.ExteriorPower.NonabelianTensorSquare`), and recalls the paper's main
tensor-square theorems directly on `_root_.NonabelianTensorSquare`.

## Main declarations

- `Papers.arxiv_2510_16178.tensorMulEquivCanonical`: canonical group isomorphism
  `NonabelianTensorSquare G ≃* _root_.NonabelianTensorSquare G`.
- `Papers.arxiv_2510_16178.commutatorHom_tensorMulEquivCanonical` and
  `Papers.arxiv_2510_16178.toExteriorSquare_tensorMulEquivCanonical`: compatibility with
  the commutator homomorphism and exterior-square quotient.
- `Papers.arxiv_2510_16178.isMulCommutative_canonicalTensorSquare_of_isCyclic_commutator` and
  `Papers.arxiv_2510_16178.MetacyclicGroup.isMulCommutative_canonicalTensorSquare`:
  Corollary 3.1 on `_root_.NonabelianTensorSquare`.
- `metacyclicTensorMulEquivCanonicalTensorSquare`: Corollary 4.6 on `_root_.NonabelianTensorSquare`.
- `Papers.arxiv_2510_16178.splitMetacyclicCanonicalTensorSquareMulEquivProd` and
  `Papers.arxiv_2510_16178.splitMetacyclicGroupCanonicalTensorSquareMulEquivProd`:
  Corollary 4.9(ii) on `_root_.NonabelianTensorSquare` for both `MetacyclicGroup` and
  `SplitMetacyclicGroup`.
- `Papers.arxiv_2510_16178.nonvacuity_canonicalTensorSquare_S3`: concrete check
  $|S_3 \otimes S_3| = 6$ on `_root_.NonabelianTensorSquare`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2510_16178

section CanonicalTensorBridge

variable {G : Type*} [Group G]

private lemma isCrossedBilinear_tmul_inv :
    _root_.IsCrossedBilinear (fun g h : G ↦ NonabelianTensorSquare.tmul g⁻¹ h⁻¹) := by
  rw [_root_.isCrossedBilinear_iff]
  refine ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_⟩
  · rw [mul_inv_rev, NonabelianTensorSquare.tmul_mul_left]
    simp [rconj_def, mul_assoc]
  · rw [mul_inv_rev, NonabelianTensorSquare.tmul_mul_right]
    simp [rconj_def, mul_assoc]

private lemma isRightBiderivation_tprod_inv :
    IsRightBiderivation (fun g h : G ↦ _root_.NonabelianTensorSquare.tprod g⁻¹ h⁻¹) := by
  refine ⟨fun a a₁ b ↦ ?_, fun a b b₁ ↦ ?_⟩
  · dsimp only
    rw [mul_inv_rev, _root_.NonabelianTensorSquare.tprod_mul_left]
    simp [rconj_def, mul_assoc]
  · dsimp only
    rw [mul_inv_rev, _root_.NonabelianTensorSquare.tprod_mul_right]
    simp [rconj_def, mul_assoc]

/-- Canonical group isomorphism identifying `NonabelianTensorSquare G` (with right-commutator
convention `tmul g h ↦ ⁅g⁻¹, h⁻¹⁆`) and `_root_.NonabelianTensorSquare G`. -/
def tensorMulEquivCanonical :
    NonabelianTensorSquare G ≃* _root_.NonabelianTensorSquare G where
  toFun := NonabelianTensorSquare.lift
    (fun g h ↦ _root_.NonabelianTensorSquare.tprod g⁻¹ h⁻¹)
    isRightBiderivation_tprod_inv
  invFun := _root_.NonabelianTensorSquare.lift
    (fun g h ↦ NonabelianTensorSquare.tmul g⁻¹ h⁻¹)
    isCrossedBilinear_tmul_inv
  map_mul' := map_mul _
  left_inv x := DFunLike.congr_fun
    (by ext g h; simp : ((_root_.NonabelianTensorSquare.lift
      (fun g h : G ↦ NonabelianTensorSquare.tmul g⁻¹ h⁻¹) isCrossedBilinear_tmul_inv).comp
      (NonabelianTensorSquare.lift
        (fun g h : G ↦ _root_.NonabelianTensorSquare.tprod g⁻¹ h⁻¹)
        isRightBiderivation_tprod_inv)) = MonoidHom.id (NonabelianTensorSquare G)) x
  right_inv y := DFunLike.congr_fun
    (by ext g h; simp : ((NonabelianTensorSquare.lift
      (fun g h : G ↦ _root_.NonabelianTensorSquare.tprod g⁻¹ h⁻¹)
      isRightBiderivation_tprod_inv).comp
      (_root_.NonabelianTensorSquare.lift
        (fun g h : G ↦ NonabelianTensorSquare.tmul g⁻¹ h⁻¹)
        isCrossedBilinear_tmul_inv)) = MonoidHom.id (_root_.NonabelianTensorSquare G)) y

@[simp]
theorem tensorMulEquivCanonical_tmul (g h : G) :
    tensorMulEquivCanonical (NonabelianTensorSquare.tmul g h) =
      _root_.NonabelianTensorSquare.tprod g⁻¹ h⁻¹ :=
  NonabelianTensorSquare.lift_tmul _ isRightBiderivation_tprod_inv g h

@[simp]
theorem tensorMulEquivCanonical_symm_tprod (g h : G) :
    tensorMulEquivCanonical.symm (_root_.NonabelianTensorSquare.tprod g h) =
      NonabelianTensorSquare.tmul g⁻¹ h⁻¹ :=
  _root_.NonabelianTensorSquare.lift_tprod _ isCrossedBilinear_tmul_inv g h

/-- Compatibility of `tensorMulEquivCanonical` with the commutator homomorphisms onto `G`. -/
@[simp]
theorem commutatorHom_tensorMulEquivCanonical (x : NonabelianTensorSquare G) :
    _root_.NonabelianTensorSquare.commutatorHom (tensorMulEquivCanonical x) =
      NonabelianTensorSquare.commHom x := by
  suffices hhom : _root_.NonabelianTensorSquare.commutatorHom.comp
      tensorMulEquivCanonical.toMonoidHom = NonabelianTensorSquare.commHom from
    DFunLike.congr_fun hhom x
  ext g h
  simp [rcomm_eq_commutatorElement]

/-- Compatibility of `tensorMulEquivCanonical` with `exteriorMulEquivCanonical` and
the quotient maps to $G \wedge G$. -/
@[simp]
theorem toExteriorSquare_tensorMulEquivCanonical (x : NonabelianTensorSquare G) :
    _root_.NonabelianTensorSquare.toExteriorSquare (tensorMulEquivCanonical x) =
      exteriorMulEquivCanonical (NonabelianExteriorSquare.mk x) := by
  suffices hhom : _root_.NonabelianTensorSquare.toExteriorSquare.comp
      tensorMulEquivCanonical.toMonoidHom =
      exteriorMulEquivCanonical.toMonoidHom.comp NonabelianExteriorSquare.mk from
    DFunLike.congr_fun hhom x
  ext g h
  simp

/-- Whenever the derived subgroup $G'$ is cyclic, `_root_.NonabelianTensorSquare G` is
commutative. -/
theorem isMulCommutative_canonicalTensorSquare_of_isCyclic_commutator
    [IsCyclic (_root_.commutator G)] :
    IsMulCommutative (_root_.NonabelianTensorSquare G) := by
  have hcomm := isMulCommutative_nonabelianTensorSquare_of_isCyclic_commutator (G := G)
  refine ⟨⟨fun s t ↦ ?_⟩⟩
  simpa using congr_arg tensorMulEquivCanonical
    (hcomm.is_comm.comm (tensorMulEquivCanonical.symm s) (tensorMulEquivCanonical.symm t))

/-- Whenever $n > 0$, the canonical non-abelian tensor square
`_root_.NonabelianTensorSquare (MetacyclicGroup m n r s)` is commutative (`cor:g'cyclic`). -/
theorem MetacyclicGroup.isMulCommutative_canonicalTensorSquare {m n r s : ℕ} (hn : 0 < n) :
    IsMulCommutative (_root_.NonabelianTensorSquare (MetacyclicGroup m n r s)) := by
  have : IsCyclic (_root_.commutator (MetacyclicGroup m n r s)) :=
    MetacyclicGroup.isCyclic_commutator hn
  exact isMulCommutative_canonicalTensorSquare_of_isCyclic_commutator

/-- **Corollary 4.6** on the canonical `PaperLib` tensor square: for odd
$m$, `_root_.NonabelianTensorSquare (MetacyclicGroup m n r s)` is isomorphic to
`MetacyclicTensorGroup m n r s`. -/
noncomputable def metacyclicTensorMulEquivCanonicalTensorSquare {m n r s : ℕ} (hodd : Odd m)
    (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MetacyclicTensorGroup m n r s ≃*
      _root_.NonabelianTensorSquare (MetacyclicGroup m n r s) :=
  (metacyclicTensorMulEquivTensorSquare hodd hn hrn hsr).trans tensorMulEquivCanonical

/-- **Corollary 4.9(ii)** on the canonical `PaperLib` tensor square: for a finite split
metacyclic group $G = g(a, b; m, n, m - 1, 0)$ with $m$ odd, $0 < n$, and
$(m - 1)^n \equiv 1 \pmod m$, `_root_.NonabelianTensorSquare G` is isomorphic to
`Multiplicative (ZMod m) × Multiplicative (ZMod n)`. -/
noncomputable def splitMetacyclicCanonicalTensorSquareMulEquivProd {m n : ℕ} (hodd : Odd m)
    (hn : 0 < n) (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    _root_.NonabelianTensorSquare (MetacyclicGroup m n (m - 1) 0) ≃*
      Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
  tensorMulEquivCanonical.symm.trans (splitMetacyclicTensorSquareMulEquivProd hodd hn hrn)

/-- **Corollary 4.9(ii)** directly on `SplitMetacyclicGroup m n u hu` for $r = m - 1$ ($m$ odd,
$0 < n$, $(m - 1)^n \equiv 1 \pmod m$). -/
noncomputable def splitMetacyclicGroupCanonicalTensorSquareMulEquivProd {m n : ℕ}
    (hodd : Odd m) (hn : 0 < n) (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    _root_.NonabelianTensorSquare
      (SplitMetacyclicGroup m n (splitMetacyclicUnit hn hrn)
        (splitMetacyclicUnit_pow hn hrn)) ≃*
      Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
  (_root_.NonabelianTensorSquare.mapEquiv
    (metacyclicZeroMulEquivSplitMetacyclic hn hrn).symm).trans
    (splitMetacyclicCanonicalTensorSquareMulEquivProd hodd hn hrn)

/-- Non-vacuity check on `_root_.NonabelianTensorSquare (MetacyclicGroup 3 2 2 0)` ($S_3$):
its cardinality is $6$. -/
theorem nonvacuity_canonicalTensorSquare_S3 :
    Nat.card (_root_.NonabelianTensorSquare (MetacyclicGroup 3 2 2 0)) = 6 := by
  rw [Nat.card_congr tensorMulEquivCanonical.symm.toEquiv]
  exact nonvacuity_S3_split.2.2.1

end CanonicalTensorBridge

end Papers.arxiv_2510_16178
