module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "Secured
   Encryption scheme based on the Ree groups", arXiv:2504.17919,
   https://arxiv.org/abs/2504.17919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Covers, Tame Logarithmic Signatures, and Telescoping Chains

This module formalizes finite-group covers (`v_{(t)} = [V_{1(t)}, ..., V_{h(t)}]`), tame additive
logarithmic signatures (`w_{(t)} = [W_{1(t)}, ..., W_{h(t)}]`), and the blinding-chain conjugation
telescoping identity used in `paper.md` (arXiv:2504.17919, lines
55–71, 126–143).

## Main definitions

- `Papers.arxiv_2504_17919.CoverIndex`: the index space `∀ i : Fin h, Fin (μ i)` of a cover of
  type `(μ₁, ..., μ_h)`.
- `Papers.arxiv_2504_17919.GroupCover`: a cover of length `h` and type `μ` over a group `G`,
  with ordered non-abelian evaluation `GroupCover.evalProd` and blinding conjugation
  `GroupCover.conjugate`.
- `Papers.arxiv_2504_17919.TameLogSignature`: a tame logarithmic signature for an additive
  commutative monoid `F` equipped with an explicit two-sided inverse `inv : F → CoverIndex μ`.
- `Papers.arxiv_2504_17919.galoisFieldTameLogSignature`: a concrete multi-block tame logarithmic
  signature of length `2 * n + 1` and block type `(3, ..., 3)` on `GaloisField 3 (2 * n + 1)`.

## Main results

- `card_coverIndex`: `|CoverIndex μ| = ∏ i, μ i`.
- `TameLogSignature.card_coverIndex_eq_card`: for a finite `F`, `|CoverIndex μ| = |F|`.
- `listProd_conjugated` and `GroupCover.evalProd_conjugate`: the telescoping identity
  `∏ᵢ ρ_{i-1}⁻¹ * f_i * ρ_i = ρ₀⁻¹ * (∏ᵢ f_i) * ρ_h` in any (possibly non-abelian) group `G`.
-/

public section

namespace Papers.arxiv_2504_17919

/-- The index space of a cover of length `h` and type `(μ₁, ..., μ_h)`. -/
abbrev CoverIndex {h : ℕ} (μ : Fin h → ℕ) : Type := ∀ i : Fin h, Fin (μ i)

/-- The cardinality of `CoverIndex μ` is the product of block sizes `∏ i, μ i`. -/
theorem card_coverIndex {h : ℕ} (μ : Fin h → ℕ) :
    Fintype.card (CoverIndex μ) = ∏ i : Fin h, μ i := by
  simp [CoverIndex]

/-- A cover of length `h` and block type `μ` with entries in `G`. -/
@[ext]
structure GroupCover (G : Type*) (h : ℕ) (μ : Fin h → ℕ) where
  /-- Entry `j` of block `i`. -/
  blocks : ∀ i : Fin h, Fin (μ i) → G

namespace GroupCover

/-- Ordered product evaluation `v'(a) = v_{1, a_1} * ... * v_{h, a_h}` in a (possibly
non-abelian) monoid `G`. -/
def evalProd {G : Type*} [Monoid G] {h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover G h μ) (a : CoverIndex μ) : G :=
  ((List.finRange h).map (fun i ↦ v.blocks i (a i))).prod

/-- Apply a map `f : G → H` entrywise to a cover. -/
def map {G H : Type*} {h : ℕ} {μ : Fin h → ℕ}
    (f : G → H) (v : GroupCover G h μ) : GroupCover H h μ :=
  ⟨fun i j ↦ f (v.blocks i j)⟩

/-- Entrywise multiplication of two covers of the same type. -/
def mulEntrywise {G : Type*} [Mul G] {h : ℕ} {μ : Fin h → ℕ}
    (v w : GroupCover G h μ) : GroupCover G h μ :=
  ⟨fun i j ↦ v.blocks i j * w.blocks i j⟩

/-- Conjugate block `i` of a cover on the left by `(ρ i)⁻¹` and on the right by `ρ (i + 1)`
(`paper.md:70, 139–141`). -/
def conjugate {G : Type*} [Group G] {h : ℕ} {μ : Fin h → ℕ}
    (ρ : Fin (h + 1) → G) (v : GroupCover G h μ) : GroupCover G h μ :=
  ⟨fun i j ↦ (ρ i.castSucc)⁻¹ * v.blocks i j * ρ i.succ⟩

@[simp] theorem map_blocks {G H : Type*} {h : ℕ} {μ : Fin h → ℕ}
    (f : G → H) (v : GroupCover G h μ) (i : Fin h) (j : Fin (μ i)) :
    (v.map f).blocks i j = f (v.blocks i j) := by rfl

@[simp] theorem mulEntrywise_blocks {G : Type*} [Mul G] {h : ℕ} {μ : Fin h → ℕ}
    (v w : GroupCover G h μ) (i : Fin h) (j : Fin (μ i)) :
    (v.mulEntrywise w).blocks i j = v.blocks i j * w.blocks i j := by rfl

@[simp] theorem conjugate_blocks {G : Type*} [Group G] {h : ℕ} {μ : Fin h → ℕ}
    (ρ : Fin (h + 1) → G) (v : GroupCover G h μ) (i : Fin h) (j : Fin (μ i)) :
    (v.conjugate ρ).blocks i j = (ρ i.castSucc)⁻¹ * v.blocks i j * ρ i.succ := by rfl

/-- Semantic characterization of `evalProd` as the ordered list product over `List.finRange h`. -/
theorem evalProd_eq_listProd {G : Type*} [Monoid G] {h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover G h μ) (a : CoverIndex μ) :
    v.evalProd a = ((List.finRange h).map (fun i ↦ v.blocks i (a i))).prod := by rfl

/-- Evaluation of a 1-block cover equals its unique selected block entry. -/
theorem evalProd_one {G : Type*} [Monoid G] {μ : Fin 1 → ℕ}
    (v : GroupCover G 1 μ) (a : CoverIndex μ) :
    v.evalProd a = v.blocks 0 (a 0) := by
  simp [evalProd, List.finRange]

/-- Evaluation of a 3-block cover equals the ordered product of its three selected entries. -/
theorem evalProd_three {G : Type*} [Monoid G] {μ : Fin 3 → ℕ}
    (v : GroupCover G 3 μ) (a : CoverIndex μ) :
    v.evalProd a = v.blocks 0 (a 0) * v.blocks 1 (a 1) * v.blocks 2 (a 2) := by
  have hfr : List.finRange 3 = [0, 1, 2] := by decide
  rw [evalProd, hfr]
  simp [mul_assoc]

end GroupCover

/-- Telescoping product identity for a blinding chain `ρ : Fin (h + 1) → G` in any group `G`:
`∏_{i=0}^{h-1} (ρ_i⁻¹ * f_i * ρ_{i+1}) = ρ₀⁻¹ * (∏_{i=0}^{h-1} f_i) * ρ_h`. -/
theorem listProd_conjugated {G : Type*} [Group G] :
    ∀ {h : ℕ} (ρ : Fin (h + 1) → G) (f : Fin h → G),
      ((List.finRange h).map (fun i ↦ (ρ i.castSucc)⁻¹ * f i * ρ i.succ)).prod =
        (ρ 0)⁻¹ * ((List.finRange h).map f).prod * ρ (Fin.last h)
  | 0, ρ, _ => by
    simp [Fin.last]
  | h + 1, ρ, f => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
      List.map_cons, List.prod_cons, List.map_map]
    have hcomp : ((fun i : Fin (h + 1) ↦ (ρ i.castSucc)⁻¹ * f i * ρ i.succ) ∘ Fin.succ) =
        (fun i : Fin h ↦ (ρ i.succ.castSucc)⁻¹ * f i.succ * ρ i.succ.succ) := rfl
    have hcast : ∀ i : Fin h, ρ i.succ.castSucc = ρ i.castSucc.succ := fun i ↦ by
      rw [Fin.castSucc_succ]
    have ih := listProd_conjugated (fun i : Fin (h + 1) ↦ ρ i.succ) (fun i : Fin h ↦ f i.succ)
    have hstep :
        ((List.finRange h).map
            ((fun i : Fin (h + 1) ↦ (ρ i.castSucc)⁻¹ * f i * ρ i.succ) ∘ Fin.succ)).prod =
          (ρ (Fin.succ 0))⁻¹ * ((List.finRange h).map (f ∘ Fin.succ)).prod *
            ρ (Fin.last (h + 1)) := by
      rw [hcomp]
      simpa only [hcast, Fin.succ_last, Function.comp_def] using ih
    rw [hstep]
    have h0 : (0 : Fin (h + 1)).castSucc = 0 := rfl
    have h1 : (0 : Fin (h + 1)).succ = Fin.succ 0 := rfl
    rw [h0, h1]
    group

/-- Telescoping evaluation of a conjugated cover:
`(v.conjugate ρ).evalProd a = (ρ 0)⁻¹ * v.evalProd a * ρ (Fin.last h)`. -/
theorem GroupCover.evalProd_conjugate {G : Type*} [Group G] {h : ℕ} {μ : Fin h → ℕ}
    (ρ : Fin (h + 1) → G) (v : GroupCover G h μ) (a : CoverIndex μ) :
    (v.conjugate ρ).evalProd a = (ρ 0)⁻¹ * v.evalProd a * ρ (Fin.last h) := by
  exact listProd_conjugated ρ (fun i ↦ v.blocks i (a i))

/-- A tame logarithmic signature of length `h` and type `μ` for an additive commutative monoid `F`,
equipped with an explicit inverse `inv : F → CoverIndex μ` (`paper.md:55–59, 126, 204`). -/
@[ext]
structure TameLogSignature (F : Type*) [AddCommMonoid F] (h : ℕ) (μ : Fin h → ℕ) where
  /-- Entry `j` of block `i`. -/
  blocks : ∀ i : Fin h, Fin (μ i) → F
  /-- Explicit inversion map recovering the index tuple from a sum in `F`. -/
  inv : F → CoverIndex μ
  /-- Left inverse property: `inv (∑ i, blocks i (a i)) = a`. -/
  left_inv : Function.LeftInverse inv (fun a ↦ ∑ i : Fin h, blocks i (a i))
  /-- Right inverse property: `∑ i, blocks i (inv x i) = x`. -/
  right_inv : Function.RightInverse inv (fun a ↦ ∑ i : Fin h, blocks i (a i))

namespace TameLogSignature

variable {F : Type*} [AddCommMonoid F] {h : ℕ} {μ : Fin h → ℕ}

/-- Sum evaluation `w(a) = ∑_{i=1}^h w_{i, a_i}` of a tame logarithmic signature. -/
def evalSum (w : TameLogSignature F h μ) (a : CoverIndex μ) : F :=
  ∑ i : Fin h, w.blocks i (a i)

/-- Express `evalSum` as a `Finset.sum` over `Fin h`. -/
theorem evalSum_eq_sum (w : TameLogSignature F h μ) (a : CoverIndex μ) :
    w.evalSum a = ∑ i : Fin h, w.blocks i (a i) := by rfl

/-- Applying `w.inv` recovers the index tuple `a` from `w.evalSum a`. -/
@[simp] theorem inv_evalSum (w : TameLogSignature F h μ) (a : CoverIndex μ) :
    w.inv (w.evalSum a) = a :=
  w.left_inv a

/-- Applying `w.evalSum` to `w.inv x` recovers `x`. -/
@[simp] theorem evalSum_inv (w : TameLogSignature F h μ) (x : F) :
    w.evalSum (w.inv x) = x :=
  w.right_inv x

/-- The equivalence `CoverIndex μ ≃ F` induced by a tame logarithmic signature. -/
def toEquiv (w : TameLogSignature F h μ) : CoverIndex μ ≃ F where
  toFun := w.evalSum
  invFun := w.inv
  left_inv := w.left_inv
  right_inv := w.right_inv

/-- The sum map of a tame logarithmic signature is bijective. -/
theorem bijective_evalSum (w : TameLogSignature F h μ) :
    Function.Bijective w.evalSum :=
  w.toEquiv.bijective

/-- For any finite `F`, the index space of a tame logarithmic signature has cardinality `|F|`. -/
theorem card_coverIndex_eq_card [Fintype F] (w : TameLogSignature F h μ) :
    Fintype.card (CoverIndex μ) = Fintype.card F :=
  Fintype.card_congr w.toEquiv

/-- The block-size product of a tame logarithmic signature for finite `F` equals `|F|`. -/
theorem prod_blockSizes_eq_card [Fintype F] (w : TameLogSignature F h μ) :
    ∏ i : Fin h, μ i = Fintype.card F := by
  rw [← card_coverIndex, w.card_coverIndex_eq_card]

/-- Equivalence between `Finset.sum` evaluation and ordered `List.sum` over `List.finRange h`. -/
theorem evalSum_eq_listSum (w : TameLogSignature F h μ) (a : CoverIndex μ) :
    w.evalSum a = ((List.finRange h).map (fun i ↦ w.blocks i (a i))).sum := by
  rw [evalSum, ← Fin.sum_univ_def]

end TameLogSignature

/-- Helper identity converting an ordered `List.sum` over `List.finRange h` to a `Finset.sum`. -/
theorem listSum_finRange_eq_sum {M : Type*} [AddCommMonoid M] {h : ℕ} (f : Fin h → M) :
    ((List.finRange h).map f).sum = ∑ i : Fin h, f i :=
  (Fin.sum_univ_def f).symm

section FiniteFieldConstruction

local instance instFactPrimeThreeLogSig : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- A concrete non-degenerate multi-block tame logarithmic signature of length `2 * n + 1` and
block sizes `(3, ..., 3)` for the additive group of `F_q = GaloisField 3 (2 * n + 1)`, built from
a `ZMod 3`-basis of `GaloisField 3 (2 * n + 1)`. -/
noncomputable def galoisFieldTameLogSignature (n : ℕ) :
    TameLogSignature (GaloisField 3 (2 * n + 1)) (2 * n + 1) (fun _ ↦ 3) :=
  let b : Module.Basis (Fin (2 * n + 1)) (ZMod 3) (GaloisField 3 (2 * n + 1)) :=
    Module.finBasisOfFinrankEq (ZMod 3) (GaloisField 3 (2 * n + 1))
      (GaloisField.finrank 3 (Nat.succ_ne_zero (2 * n)))
  { blocks := fun i j ↦ (j.val : ZMod 3) • b i
    inv := fun x i ↦ ⟨(b.repr x i).val, ZMod.val_lt (b.repr x i)⟩
    left_inv := fun a ↦ by
      funext i
      apply Fin.ext
      have hrepr : b.repr (∑ k : Fin (2 * n + 1), ((a k).val : ZMod 3) • b k) i =
          ((a i).val : ZMod 3) := by
        rw [map_sum]
        simp [Finsupp.single_apply, Module.Basis.repr_self]
      dsimp only
      rw [hrepr, ZMod.val_natCast_of_lt (a i).isLt]
    right_inv := fun x ↦ by
      dsimp only
      have h : ∑ i : Fin (2 * n + 1), (((b.repr x i).val : ZMod 3)) • b i =
          ∑ i : Fin (2 * n + 1), (b.repr x i) • b i := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [ZMod.natCast_zmod_val]
      rw [h, b.sum_repr x] }

/-- Entry `0` of every block in `galoisFieldTameLogSignature n` is `0`. -/
theorem galoisFieldTameLogSignature_blocks_zero (n : ℕ) (i : Fin (2 * n + 1)) :
    (galoisFieldTameLogSignature n).blocks i 0 = 0 := by
  change (((0 : Fin 3).val : ZMod 3)) • _ = 0
  simp

end FiniteFieldConstruction

end Papers.arxiv_2504_17919
