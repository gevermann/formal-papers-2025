module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_22386/README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2507_22386.QuotientBases
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.StandardTableau.Order
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-! # Murphy Cellular Bases and Ideal Characterizations in `k[S_n]`

Formalizes the Murphy cellular bases `(∇^{Row}_{V,U})` and `(∇^{-Col}_{V,U})` of `k[S_n]` over
any `[CommRing k]`, their `T_{sign}` duality, and the characterizations of `I_k` and `J_k` from
Darij Grinberg, *Rook sums in the symmetric group algebra* (`arXiv:2507.22386`, Remark
`rmk.IJ=murphy` and Section 2.9.3), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_22386

open scoped BigOperators Matrix MonoidAlgebra
open TauCeti TauCeti.YoungTableau

section Bitableaux

/-- An `n`-bitableau `(μ, U, V)` of partition shape `μ ⊢ n`. -/
abbrev Bitableau (n : ℕ) : Type :=
  Σ μ : n.Partition,
    TauCeti.YoungTableau (YoungDiagram.ofPartition μ) ×
      TauCeti.YoungTableau (YoungDiagram.ofPartition μ)

/-- A standard `n`-bitableau `(μ, U, V)` of partition shape `μ ⊢ n`. -/
abbrev StdBitableau (n : ℕ) : Type :=
  Σ μ : n.Partition,
    TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ) ×
      TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)

/-- Forget standardness, sending a standard `n`-bitableau to its underlying `n`-bitableau. -/
@[expose] def StdBitableau.toBitableau {n : ℕ} (p : StdBitableau n) : Bitableau n :=
  ⟨p.1, p.2.1.toTableau, p.2.2.toTableau⟩

@[simp] theorem StdBitableau.toBitableau_fst {n : ℕ} (p : StdBitableau n) :
    p.toBitableau.1 = p.1 := rfl
@[simp] theorem StdBitableau.toBitableau_snd_fst {n : ℕ} (p : StdBitableau n) :
    p.toBitableau.2.1 = p.2.1.toTableau := rfl
@[simp] theorem StdBitableau.toBitableau_snd_snd {n : ℕ} (p : StdBitableau n) :
    p.toBitableau.2.2 = p.2.2.toTableau := rfl

/-- The forgetful map `StdBitableau.toBitableau` is injective. -/
theorem StdBitableau.toBitableau_injective {n : ℕ} :
    Function.Injective (StdBitableau.toBitableau (n := n)) := by
  rintro ⟨μ₁, U₁, V₁⟩ ⟨μ₂, U₂, V₂⟩ h
  have hμ : μ₁ = μ₂ := congrArg Sigma.fst h; subst hμ
  have hp := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
  congr 1; exact Prod.ext
    (StandardYoungTableau.ext fun c ↦ congrFun (congrArg DFunLike.coe hp.1) c)
    (StandardYoungTableau.ext fun c ↦ congrFun (congrArg DFunLike.coe hp.2) c)

/-- The number of standard `n`-bitableaux equals `n!`. -/
theorem card_stdBitableau (n : ℕ) : Fintype.card (StdBitableau n) = n.factorial := by
  rw [Fintype.card_sigma]; simp_rw [Fintype.card_prod, ← TauCeti.standardCount_def, ← sq]
  exact TauCeti.sum_sq_standardCount n

private def castYT {D₁ D₂ : YoungDiagram} (h : D₁ = D₂) (T : YoungTableau D₁) :
    YoungTableau D₂ where
  toFun c := Fin.cast (congrArg YoungDiagram.card h) (T ⟨c.1, h ▸ c.2⟩)
  invFun k := let c := T.symm (Fin.cast (congrArg YoungDiagram.card h).symm k); ⟨c.1, h ▸ c.2⟩
  left_inv c := by subst h; simp
  right_inv k := by subst h; simp

private def castSYT {D₁ D₂ : YoungDiagram} (h : D₁ = D₂) (T : StandardYoungTableau D₁) :
    StandardYoungTableau D₂ where
  toTableau := castYT h T.toTableau
  row_strict' hlt hcell := by subst h; exact T.row_strict hlt hcell
  col_strict' hlt hcell := by subst h; exact T.col_strict hlt hcell

/-- Transpose an `n`-bitableau `(μ, U, V)` to `(μ.conjugate, U^t, V^t)`. -/
def Bitableau.conjugate {n : ℕ} (p : Bitableau n) : Bitableau n :=
  ⟨p.1.conjugate,
    castYT (YoungDiagram.ofPartition_conjugate p.1).symm p.2.1.transpose,
    castYT (YoungDiagram.ofPartition_conjugate p.1).symm p.2.2.transpose⟩

@[simp] theorem Bitableau.conjugate_fst {n : ℕ} (p : Bitableau n) :
    p.conjugate.1 = p.1.conjugate := by rfl

/-- Conjugation of `n`-bitableaux is an involution. -/
@[simp] theorem Bitableau.conjugate_conjugate {n : ℕ} (p : Bitableau n) :
    p.conjugate.conjugate = p := by
  have ext : ∀ {p q : Bitableau n} (hμ : p.1 = q.1),
      (∀ c : (YoungDiagram.ofPartition p.1).cells, (p.2.1 c : ℕ) = (q.2.1 ⟨c.1, hμ ▸ c.2⟩ : ℕ)) →
      (∀ c : (YoungDiagram.ofPartition p.1).cells, (p.2.2 c : ℕ) = (q.2.2 ⟨c.1, hμ ▸ c.2⟩ : ℕ)) →
      p = q := by
    rintro ⟨μ₁, U₁, V₁⟩ ⟨μ₂, U₂, V₂⟩ hμ hU hV; dsimp only at hμ hU hV; subst hμ; congr 1
    exact Prod.ext (Equiv.ext fun c ↦ Fin.ext (hU c)) (Equiv.ext fun c ↦ Fin.ext (hV c))
  have tw : ∀ {D₁ D₂ D₃ : YoungDiagram} (h₁ : D₁.transpose = D₂) (h₂ : D₂.transpose = D₃)
      (T : YoungTableau D₁) (c : D₃.cells), (castYT h₂ (castYT h₁ T.transpose).transpose c : ℕ) =
        (T ⟨c.1, by simpa [← h₁, ← h₂] using c.2⟩ : ℕ) := by
    intro D₁ D₂ D₃ h₁ h₂ T c; subst h₂; subst h₁
    simp only [castYT, Equiv.coe_fn_mk, transpose_apply, Fin.val_cast,
      YoungDiagram.transposeCellsEquiv_apply]; congr 1
  exact ext (YoungDiagram.ofPartition_injective (by
      simp only [Bitableau.conjugate_fst, YoungDiagram.ofPartition_conjugate,
        YoungDiagram.transpose_transpose]))
    (tw (YoungDiagram.ofPartition_conjugate p.1).symm
      (YoungDiagram.ofPartition_conjugate p.1.conjugate).symm p.2.1)
    (tw (YoungDiagram.ofPartition_conjugate p.1).symm
      (YoungDiagram.ofPartition_conjugate p.1.conjugate).symm p.2.2)

/-- Transpose a standard `n`-bitableau `(μ, U, V)` to `(μ.conjugate, U^t, V^t)`. -/
def StdBitableau.conjugate {n : ℕ} (p : StdBitableau n) : StdBitableau n :=
  ⟨p.1.conjugate,
    castSYT (YoungDiagram.ofPartition_conjugate p.1).symm p.2.1.transpose,
    castSYT (YoungDiagram.ofPartition_conjugate p.1).symm p.2.2.transpose⟩

@[simp] theorem StdBitableau.conjugate_fst {n : ℕ} (p : StdBitableau n) :
    p.conjugate.1 = p.1.conjugate := by rfl

/-- `StdBitableau.toBitableau` commutes with conjugation. -/
@[simp] theorem StdBitableau.toBitableau_conjugate {n : ℕ} (p : StdBitableau n) :
    p.conjugate.toBitableau = Bitableau.conjugate p.toBitableau := by
  rcases p with ⟨μ, U, V⟩
  simp only [StdBitableau.conjugate, StdBitableau.toBitableau, Bitableau.conjugate,
    castSYT, StandardYoungTableau.transpose_toTableau]

/-- Conjugation of standard `n`-bitableaux is an involution. -/
@[simp] theorem StdBitableau.conjugate_conjugate {n : ℕ} (p : StdBitableau n) :
    p.conjugate.conjugate = p := StdBitableau.toBitableau_injective (by simp)

/-- The conjugate column length `(ofPartition μ.conjugate).colLen 0` equals `rowLen 0`. -/
theorem colLen_zero_ofPartition_conjugate {n : ℕ} (μ : n.Partition) :
    (YoungDiagram.ofPartition μ.conjugate).colLen 0 = (YoungDiagram.ofPartition μ).rowLen 0 := by
  rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]

/-- The conjugate first row length `(ofPartition μ.conjugate).rowLen 0` equals `colLen 0`. -/
theorem rowLen_zero_ofPartition_conjugate {n : ℕ} (μ : n.Partition) :
    (YoungDiagram.ofPartition μ.conjugate).rowLen 0 = (YoungDiagram.ofPartition μ).colLen 0 := by
  rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]

end Bitableaux

section MurphyElements

private def idxEquiv {n : ℕ} (μ : n.Partition) : Fin n ≃ Fin (YoungDiagram.ofPartition μ).card :=
  finCongr (YoungDiagram.card_ofPartition μ).symm

/-- The row Murphy element `∇^{Row}_{V,U} = ∑_{w ∈ S_n : w U ~_{row} V} w`. -/
noncomputable def murphyRow (k : Type*) [CommRing k] {n : ℕ} (p : Bitableau n) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
      TauCeti.YoungTableau.rowIndex (TauCeti.YoungTableau.relabel
          ((finCongr (YoungDiagram.card_ofPartition p.1).symm).permCongr w) p.2.1) =
        TauCeti.YoungTableau.rowIndex p.2.2),
    MonoidAlgebra.single w (1 : k)

theorem murphyRow_def (k : Type*) [CommRing k] {n : ℕ} (p : Bitableau n) :
    murphyRow k p = ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
        TauCeti.YoungTableau.rowIndex (TauCeti.YoungTableau.relabel
            ((finCongr (YoungDiagram.card_ofPartition p.1).symm).permCongr w) p.2.1) =
          TauCeti.YoungTableau.rowIndex p.2.2),
      MonoidAlgebra.single w (1 : k) := by rfl

@[simp] theorem coeff_murphyRow (k : Type*) [CommRing k] {n : ℕ} (p : Bitableau n)
    (w : Equiv.Perm (Fin n)) :
    (murphyRow k p).coeff w = if TauCeti.YoungTableau.rowIndex (TauCeti.YoungTableau.relabel
        ((finCongr (YoungDiagram.card_ofPartition p.1).symm).permCongr w) p.2.1) =
      TauCeti.YoungTableau.rowIndex p.2.2 then 1 else 0 := by
  rw [murphyRow_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter,
    Finset.sum_eq_single_of_mem w (Finset.mem_univ w)] <;> simp_all [MonoidAlgebra.coeff_single]

/-- The signed-column Murphy element `∇^{-Col}_{V,U} = ∑_{w ∈ S_n : w U ~_{col} V} (-1)^w w`. -/
noncomputable def murphyCol (k : Type*) [CommRing k] {n : ℕ} (p : Bitableau n) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
      TauCeti.YoungTableau.colIndex (TauCeti.YoungTableau.relabel
          ((finCongr (YoungDiagram.card_ofPartition p.1).symm).permCongr w) p.2.1) =
        TauCeti.YoungTableau.colIndex p.2.2),
    MonoidAlgebra.single w ((Equiv.Perm.sign w : ℤ) : k)

theorem murphyCol_def (k : Type*) [CommRing k] {n : ℕ} (p : Bitableau n) :
    murphyCol k p = ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
        TauCeti.YoungTableau.colIndex (TauCeti.YoungTableau.relabel
            ((finCongr (YoungDiagram.card_ofPartition p.1).symm).permCongr w) p.2.1) =
          TauCeti.YoungTableau.colIndex p.2.2),
      MonoidAlgebra.single w ((Equiv.Perm.sign w : ℤ) : k) := by rfl

@[simp] theorem coeff_murphyCol (k : Type*) [CommRing k] {n : ℕ} (p : Bitableau n)
    (w : Equiv.Perm (Fin n)) :
    (murphyCol k p).coeff w = if TauCeti.YoungTableau.colIndex (TauCeti.YoungTableau.relabel
        ((finCongr (YoungDiagram.card_ofPartition p.1).symm).permCongr w) p.2.1) =
      TauCeti.YoungTableau.colIndex p.2.2 then ((Equiv.Perm.sign w : ℤ) : k) else 0 := by
  rw [murphyCol_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter,
    Finset.sum_eq_single_of_mem w (Finset.mem_univ w)] <;> simp_all [MonoidAlgebra.coeff_single]

private def uRow {n : ℕ} (p : Bitableau n) (x : Fin n) : ℕ := rowIndex p.2.1 (idxEquiv p.1 x)
private def vRow {n : ℕ} (p : Bitableau n) (x : Fin n) : ℕ := rowIndex p.2.2 (idxEquiv p.1 x)
private def uCol {n : ℕ} (p : Bitableau n) (x : Fin n) : ℕ := colIndex p.2.1 (idxEquiv p.1 x)
private def vCol {n : ℕ} (p : Bitableau n) (x : Fin n) : ℕ := colIndex p.2.2 (idxEquiv p.1 x)

private lemma rowEquiv_iff_forall {n : ℕ} (p : Bitableau n) (w : Equiv.Perm (Fin n)) :
    (rowIndex (relabel ((finCongr (YoungDiagram.card_ofPartition p.1).symm).permCongr w) p.2.1) =
      rowIndex p.2.2) ↔ ∀ x : Fin n, uRow p x = vRow p (w x) := by
  change (rowIndex (relabel ((idxEquiv p.1).permCongr w) p.2.1) = rowIndex p.2.2) ↔ _
  rw [funext_iff]; refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (idxEquiv p.1 (w x)); rw [rowIndex_relabel] at hx
    simpa [uRow, vRow, Equiv.permCongr_def, Equiv.Perm.inv_def] using hx
  · rw [rowIndex_relabel]
    simpa [uRow, vRow, Equiv.permCongr_def, Equiv.Perm.inv_def] using
      h (w⁻¹ ((idxEquiv p.1).symm y))

private lemma colEquiv_iff_forall {n : ℕ} (p : Bitableau n) (w : Equiv.Perm (Fin n)) :
    (colIndex (relabel ((finCongr (YoungDiagram.card_ofPartition p.1).symm).permCongr w) p.2.1) =
      colIndex p.2.2) ↔ ∀ x : Fin n, uCol p x = vCol p (w x) := by
  change (colIndex (relabel ((idxEquiv p.1).permCongr w) p.2.1) = colIndex p.2.2) ↔ _
  rw [funext_iff]; refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (idxEquiv p.1 (w x)); rw [colIndex_relabel] at hx
    simpa [uCol, vCol, Equiv.permCongr_def, Equiv.Perm.inv_def] using hx
  · rw [colIndex_relabel]
    simpa [uCol, vCol, Equiv.permCongr_def, Equiv.Perm.inv_def] using
      h (w⁻¹ ((idxEquiv p.1).symm y))

/-- Applying `T_{sign}` to `∇^{-Col}_{V,U}` yields `∇^{Row}_{V^t,U^t}`. -/
theorem signTwist_murphyCol (k : Type*) [CommRing k] {n : ℕ} (p : Bitableau n) :
    TauCeti.signTwist k (Fin n) (murphyCol k p) = murphyRow k (Bitableau.conjugate p) := by
  ext w; rw [TauCeti.coeff_signTwist, coeff_murphyCol, coeff_murphyRow]
  have hs : ∀ {D₁ D₂ : YoungDiagram} (h : D₁ = D₂) (S : YoungTableau D₁) j,
      rowIndex (castYT h S) j = rowIndex S (Fin.cast (congrArg YoungDiagram.card h).symm j) :=
    fun h _ _ ↦ by subst h; rfl
  have hr : ∀ (T : YoungTableau (YoungDiagram.ofPartition p.1)) (x : Fin n),
      rowIndex (castYT (YoungDiagram.ofPartition_conjugate p.1).symm T.transpose)
        (idxEquiv p.1.conjugate x) = colIndex T (idxEquiv p.1 x) := fun T x ↦ by
    rw [hs, rowIndex_transpose]; congr 1
  have hu : uRow p.conjugate = uCol p := funext fun x ↦ hr p.2.1 x
  have hv : vRow p.conjugate = vCol p := funext fun x ↦ hr p.2.2 x
  simp only [colEquiv_iff_forall, rowEquiv_iff_forall, hu, hv]; split_ifs
  · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · simp

/-- Applying `T_{sign}` to `∇^{Row}_{V,U}` yields `∇^{-Col}_{V^t,U^t}`. -/
theorem signTwist_murphyRow (k : Type*) [CommRing k] {n : ℕ} (p : Bitableau n) :
    TauCeti.signTwist k (Fin n) (murphyRow k p) = murphyCol k (Bitableau.conjugate p) := by
  have h := congrArg (TauCeti.signTwist k (Fin n)) (signTwist_murphyCol k p.conjugate)
  rw [TauCeti.signTwist_signTwist, Bitableau.conjugate_conjugate] at h; exact h.symm

end MurphyElements

section GramMatrixAndBases

/-- The `(StdBitableau n) × (StdBitableau n)` Gram matrix `G_{p,q} = ⟨∇^{Row}_p, ∇^{-Col}_q⟩`. -/
noncomputable def murphyGram (k : Type*) [CommRing k] (n : ℕ) :
    Matrix (StdBitableau n) (StdBitableau n) k :=
  fun p q ↦ dotForm k n (murphyRow k p.toBitableau) (murphyCol k q.toBitableau)

@[simp] theorem murphyGram_apply (k : Type*) [CommRing k] {n : ℕ} (p q : StdBitableau n) :
    murphyGram k n p q =
      dotForm k n (murphyRow k p.toBitableau) (murphyCol k q.toBitableau) := by rfl

private lemma murphyGram_eq_sum (k : Type*) [CommRing k] {n : ℕ} (p q : StdBitableau n) :
    murphyGram k n p q = ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
        (∀ x : Fin n, uRow p.toBitableau x = vRow p.toBitableau (w x)) ∧
          (∀ x : Fin n, uCol q.toBitableau x = vCol q.toBitableau (w x))),
      ((Equiv.Perm.sign w : ℤ) : k) := by
  rw [murphyGram_apply, dotForm_apply, Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [coeff_murphyRow, coeff_murphyCol]; simp only [rowEquiv_iff_forall, colEquiv_iff_forall]
  by_cases h₁ : ∀ x : Fin n, uRow p.toBitableau x = vRow p.toBitableau (w x) <;>
    by_cases h₂ : ∀ x : Fin n, uCol q.toBitableau x = vCol q.toBitableau (w x) <;> simp [h₁, h₂]

private lemma murphyGram_int_eq_zero_of_overlap {n : ℕ} {p q : StdBitableau n} {a b : Fin n}
    (hab : a ≠ b) (left : Bool)
    (hrow : (if left then vRow p.toBitableau else uRow p.toBitableau) a =
      (if left then vRow p.toBitableau else uRow p.toBitableau) b)
    (hcol : (if left then vCol q.toBitableau else uCol q.toBitableau) a =
      (if left then vCol q.toBitableau else uCol q.toBitableau) b) : murphyGram ℤ n p q = 0 := by
  have hswap : ∀ {f : Fin n → ℕ}, f a = f b → ∀ x, f (Equiv.swap a b x) = f x := fun h x ↦ by
    by_cases ha : x = a; · simp [ha, h]
    · by_cases hb : x = b <;> simp [ha, hb, h, Equiv.swap_apply_of_ne_of_ne]
  rw [murphyGram_eq_sum]; cases left
  · simp only [Bool.false_eq_true, ↓reduceIte] at hrow hcol
    refine Finset.sum_involution (fun w _ ↦ w * Equiv.swap a b)
      (fun w _ ↦ by rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]; simp)
      (fun w _ _ hm ↦ hab (by
        have h := Equiv.Perm.ext_iff.mp (mul_left_cancel (hm.trans (mul_one w).symm)) a
        simpa using h.symm))
      (fun w hw ↦ by
        rcases (Finset.mem_filter.mp hw).2 with ⟨hwR, hwC⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun x ↦ by rw [Equiv.Perm.mul_apply, ← hwR (Equiv.swap a b x), hswap hrow],
          fun x ↦ by rw [Equiv.Perm.mul_apply, ← hwC (Equiv.swap a b x), hswap hcol]⟩)
      (fun w _ ↦ by simp [mul_assoc])
  · simp only [↓reduceIte] at hrow hcol
    refine Finset.sum_involution (fun w _ ↦ Equiv.swap a b * w)
      (fun w _ ↦ by rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]; simp)
      (fun w _ _ hm ↦ hab (by
        have h := Equiv.Perm.ext_iff.mp (mul_right_cancel (hm.trans (one_mul w).symm)) a
        simpa using h.symm))
      (fun w hw ↦ by
        rcases (Finset.mem_filter.mp hw).2 with ⟨hwR, hwC⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun x ↦ by rw [Equiv.Perm.mul_apply, hswap hrow, hwR],
          fun x ↦ by rw [Equiv.Perm.mul_apply, hswap hcol, hwC]⟩)
      (fun w _ ↦ by simp [← mul_assoc])

private lemma eq_of_forall_sum_take_rowLens_eq {n : ℕ} {μ ν : n.Partition}
    (h : ∀ m : Fin (n + 1),
      ((YoungDiagram.ofPartition μ).rowLens.take m.1).sum =
        ((YoungDiagram.ofPartition ν).rowLens.take m.1).sum) : μ = ν := by
  have hcol : ∀ μ' : n.Partition, (YoungDiagram.ofPartition μ').colLen 0 ≤ n := fun μ' ↦ by
    rw [YoungDiagram.colLen_zero_ofPartition]
    calc μ'.parts.card = (μ'.parts.map fun _ ↦ 1).sum := by simp
      _ ≤ (μ'.parts.map id).sum :=
        Multiset.sum_map_le_sum_map _ _ fun x hx ↦ Nat.succ_le_of_lt (μ'.parts_pos hx)
      _ = n := by simp [μ'.parts_sum]
  refine YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  by_cases hi : i < n
  · have hsum : ∀ (D : YoungDiagram) (r : ℕ),
        (D.rowLens.take r).sum = ∑ j ∈ Finset.range r, D.rowLen j := fun D r ↦ by
      rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
        YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
    have h₁ := h ⟨i, by omega⟩; have h₂ := h ⟨i + 1, by omega⟩; dsimp only at h₁ h₂
    rw [hsum, hsum] at h₁; rw [hsum, hsum, Finset.sum_range_succ, Finset.sum_range_succ, h₁] at h₂
    exact add_left_cancel h₂
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le ((hcol μ).trans (not_lt.mp hi)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le ((hcol ν).trans (not_lt.mp hi))]

private lemma isUnit_murphyGram_diag (k : Type*) [CommRing k] {n : ℕ} (p : StdBitableau n) :
    IsUnit (murphyGram k n p p) := by
  rw [murphyGram_eq_sum k]; rcases p with ⟨μ, U, V⟩
  let e := idxEquiv μ
  let w₀ : Equiv.Perm (Fin n) := e.symm.permCongr (relabelPerm U.toTableau V.toTableau)
  have huniq : Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
      (∀ x : Fin n, uRow (StdBitableau.toBitableau ⟨μ, U, V⟩) x =
          vRow (StdBitableau.toBitableau ⟨μ, U, V⟩) (w x)) ∧
        (∀ x : Fin n, uCol (StdBitableau.toBitableau ⟨μ, U, V⟩) x =
          vCol (StdBitableau.toBitableau ⟨μ, U, V⟩) (w x))) = {w₀} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ← rowEquiv_iff_forall, ← colEquiv_iff_forall]
    change (rowIndex (relabel (e.permCongr w) U.toTableau) = rowIndex V.toTableau ∧
        colIndex (relabel (e.permCongr w) U.toTableau) = colIndex V.toTableau) ↔ w = w₀
    constructor
    · rintro ⟨hR, hC⟩
      have heq : relabel (e.permCongr w) U.toTableau = V.toTableau := by
        apply Equiv.symm_bijective.injective; ext j
        · exact (rowIndex_def _ j).symm.trans ((congrFun hR j).trans (rowIndex_def _ j))
        · exact (colIndex_def _ j).symm.trans ((congrFun hC j).trans (colIndex_def _ j))
      have hperm : e.permCongr w = relabelPerm U.toTableau V.toTableau := Equiv.ext fun y ↦ by
        have hc := congrArg (fun T : YoungTableau (YoungDiagram.ofPartition μ) ↦
          T (U.toTableau.symm y)) (heq.trans (relabel_relabelPerm U.toTableau V.toTableau).symm)
        rwa [relabel_apply, relabel_apply, Equiv.apply_symm_apply] at hc
      calc w = e.symm.permCongr (e.permCongr w) := by ext x; simp [Equiv.permCongr_def]
        _ = w₀ := congrArg e.symm.permCongr hperm
    · rintro rfl
      have hw₀ : e.permCongr w₀ = relabelPerm U.toTableau V.toTableau := by
        ext y; simp [w₀, Equiv.permCongr_def]
      rw [hw₀, relabel_relabelPerm]; exact ⟨rfl, rfl⟩
  rw [huniq, Finset.sum_singleton]; exact (Equiv.Perm.sign w₀).isUnit.map (Int.castRingHom k)

private def score {n : ℕ} (p : StdBitableau n) :
    Lex (Fin (n + 1) → ℕ) ×ₗ (Lex (Fin n → OrderDual ℕ) ×ₗ Lex (Fin n → OrderDual ℕ)) :=
  toLex (toLex (fun m : Fin (n + 1) ↦ ((YoungDiagram.ofPartition p.1).rowLens.take m.1).sum),
    toLex (toLex (fun x : Fin n ↦ OrderDual.toDual (uRow p.toBitableau x)),
      toLex (fun x : Fin n ↦ OrderDual.toDual (vRow p.toBitableau x))))

private lemma score_injective {n : ℕ} : Function.Injective (score (n := n)) := by
  rintro ⟨μ₁, U₁, V₁⟩ ⟨μ₂, U₂, V₂⟩ h
  have hpair := Prod.mk.inj (ofLex_inj.mp h)
  have hμ : μ₁ = μ₂ := eq_of_forall_sum_take_rowLens_eq (congrFun (ofLex_inj.mp hpair.1))
  subst hμ; have hsub := Prod.mk.inj (ofLex_inj.mp hpair.2)
  have hU : U₁ = U₂ := StandardYoungTableau.rowIndex_injective _ (funext fun y ↦ by
    have hy := OrderDual.toDual.injective (congrFun (ofLex_inj.mp hsub.1) ((idxEquiv μ₁).symm y))
    change rowIndex U₁.toTableau (idxEquiv μ₁ ((idxEquiv μ₁).symm y)) =
      rowIndex U₂.toTableau (idxEquiv μ₁ ((idxEquiv μ₁).symm y)) at hy
    rwa [(idxEquiv μ₁).apply_symm_apply] at hy)
  have hV : V₁ = V₂ := StandardYoungTableau.rowIndex_injective _ (funext fun y ↦ by
    have hy := OrderDual.toDual.injective (congrFun (ofLex_inj.mp hsub.2) ((idxEquiv μ₁).symm y))
    change rowIndex V₁.toTableau (idxEquiv μ₁ ((idxEquiv μ₁).symm y)) =
      rowIndex V₂.toTableau (idxEquiv μ₁ ((idxEquiv μ₁).symm y)) at hy
    rwa [(idxEquiv μ₁).apply_symm_apply] at hy)
  subst hU; subst hV; rfl

private lemma dual_lex_le_of_no_overlap {n : ℕ} {μ : n.Partition}
    (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition μ))
    (hno : ∀ a b : Fin n, a ≠ b →
      ¬ (rowIndex T₁.toTableau (idxEquiv μ a) = rowIndex T₁.toTableau (idxEquiv μ b) ∧
          colIndex T₂.toTableau (idxEquiv μ a) = colIndex T₂.toTableau (idxEquiv μ b))) :
    toLex (fun x : Fin n ↦ OrderDual.toDual (rowIndex T₁.toTableau (idxEquiv μ x))) ≤
      toLex (fun x : Fin n ↦ OrderDual.toDual (rowIndex T₂.toTableau (idxEquiv μ x))) := by
  by_contra hlt; rcases not_le.mp hlt with ⟨x₀, hmin, hxlt⟩
  let a := idxEquiv μ x₀
  let x := T₂ ⟨(rowIndex T₁.toTableau a, colIndex T₂.toTableau a),
    (YoungDiagram.ofPartition μ).up_left_mem hxlt.le le_rfl (rowIndex_colIndex_mem T₂.toTableau a)⟩
  have hxrow : rowIndex T₂.toTableau x = rowIndex T₁.toTableau a := rowIndex_apply T₂.toTableau _
  have hxcol : colIndex T₂.toTableau x = colIndex T₂.toTableau a := colIndex_apply T₂.toTableau _
  have hxa : x < a := StandardYoungTableau.lt_of_rowIndex_lt T₂ hxcol (by rw [hxrow]; exact hxlt)
  have heq : rowIndex T₁.toTableau x = rowIndex T₂.toTableau x := by
    have h := OrderDual.toDual.injective (hmin ((idxEquiv μ).symm x) hxa)
    dsimp only at h; rw [(idxEquiv μ).apply_symm_apply] at h; exact h.symm
  exact hno ((idxEquiv μ).symm x) x₀ (fun h ↦ hxa.ne (by simpa using congrArg (idxEquiv μ) h))
    ⟨by simpa using heq.trans hxrow, by simpa using hxcol⟩

private lemma score_le_of_murphyGram_ne_zero {k : Type*} [CommRing k] {n : ℕ}
    {p q : StdBitableau n} (hne : murphyGram k n p q ≠ 0) : score p ≤ score q := by
  have hneZ : murphyGram ℤ n p q ≠ 0 := fun h0 ↦ hne (by
    have hc : murphyGram k n p q = ((murphyGram ℤ n p q : ℤ) : k) := by
      rw [murphyGram_eq_sum k, murphyGram_eq_sum ℤ, Int.cast_sum]; rfl
    rw [hc, h0, Int.cast_zero])
  rw [score, score, Prod.Lex.toLex_le_toLex']; refine ⟨?_, fun h1 ↦ ?_⟩
  · by_contra hlt; rcases not_le.mp hlt with ⟨m, _, hm⟩
    let e := idxEquiv q.1; let f := fun k ↦ uRow p.toBitableau (e.symm k)
    have hinj : Function.Injective fun k ↦ (f k, colIndex q.2.1.toTableau k) := fun k₁ k₂ hk ↦ by
      by_contra hkne
      exact hneZ (murphyGram_int_eq_zero_of_overlap (e.symm.injective.ne hkne) false
        (Prod.mk.inj hk).1 (by
          have h2 := (Prod.mk.inj hk).2
          change colIndex q.2.1.toTableau (idxEquiv q.1 (e.symm k₁)) =
            colIndex q.2.1.toTableau (idxEquiv q.1 (e.symm k₂))
          rwa [e.apply_symm_apply, e.apply_symm_apply]))
    have hle := card_filter_lt_le_card_filter_rowIndex_lt q.2.1.toTableau hinj m.1
    rw [card_filter_rowIndex_lt] at hle
    have hcard : (Finset.univ.filter fun k ↦ f k < m.1).card =
        ((YoungDiagram.ofPartition p.1).rowLens.take m.1).sum := by
      rw [← card_filter_rowIndex_lt p.2.1.toTableau m.1]
      exact Finset.card_nbij' (fun k ↦ idxEquiv p.1 (e.symm k)) (fun j ↦ e ((idxEquiv p.1).symm j))
        (fun _ hk ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2⟩))
        (fun _ hj ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
          change rowIndex p.2.1.toTableau (idxEquiv p.1 (e.symm (e ((idxEquiv p.1).symm _)))) < m.1
          rwa [e.symm_apply_apply, (idxEquiv p.1).apply_symm_apply]⟩))
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    rw [hcard] at hle; exact absurd hle (not_le_of_gt hm)
  · have hμ : p.1 = q.1 := eq_of_forall_sum_take_rowLens_eq (congrFun (ofLex_inj.mp h1))
    rcases p with ⟨μ, U₁, V₁⟩; rcases q with ⟨ν, U₂, V₂⟩; dsimp only at hμ; subst hμ
    rw [Prod.Lex.toLex_le_toLex']
    exact ⟨dual_lex_le_of_no_overlap U₁ U₂ fun a b hab ⟨hr, hc⟩ ↦
        hneZ (murphyGram_int_eq_zero_of_overlap hab false hr hc),
      fun _ ↦ dual_lex_le_of_no_overlap V₁ V₂ fun a b hab ⟨hr, hc⟩ ↦
        hneZ (murphyGram_int_eq_zero_of_overlap hab true hr hc)⟩

private lemma det_eq_prod_of_inj_lt {I α R : Type*} [Fintype I] [DecidableEq I] [LinearOrder α]
    [CommRing R] (M : Matrix I I R) (f : I → α) (hf : Function.Injective f)
    (htri : ∀ i j, f j < f i → M i j = 0) : M.det = ∏ i : I, M i i := by
  classical
  let s : Finset α := Finset.univ.image f
  let e : I ≃ s :=
    Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h),
        fun ⟨_, ha⟩ ↦ by rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  have hfe : ∀ a : s, f (e.symm a) = a.1 := fun a ↦ congrArg Subtype.val (e.apply_symm_apply a)
  have hu : (Matrix.reindex e e M).IsUpperTriangular := fun a b hab ↦
    htri (e.symm a) (e.symm b) (by rw [hfe, hfe]; exact hab)
  rw [← Matrix.det_reindex_self e M, Matrix.det_of_isUpperTriangular hu]
  exact Equiv.prod_comp e.symm (fun i ↦ M i i)

/-- For every predicate `P` on `StdBitableau n`, the principal submatrix of `murphyGram k n`
indexed by `{p // P p}` is invertible over `k`. -/
theorem isUnit_murphyGram_submatrix (k : Type*) [CommRing k] {n : ℕ}
    (P : StdBitableau n → Prop) [Fintype {p // P p}] [DecidableEq {p // P p}] :
    IsUnit ((murphyGram k n).submatrix (Subtype.val : {p // P p} → StdBitableau n)
      (Subtype.val : {p // P p} → StdBitableau n)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_eq_prod_of_inj_lt _ (fun i : {p // P p} ↦ score i.1)
    (score_injective.comp Subtype.val_injective) fun i j hij ↦ by
      by_contra hne; exact not_le_of_gt hij (score_le_of_murphyGram_ne_zero hne)]
  exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i _ ↦
    isUnit_murphyGram_diag k i.1

private noncomputable def basisOfCoeffIsUnit {k : Type*} [CommRing k] {n : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ Equiv.Perm (Fin n))
    (v : I → MonoidAlgebra k (Equiv.Perm (Fin n)))
    (hM : IsUnit (Matrix.of fun i j : I ↦ (v i).coeff (e j))) :
    Module.Basis I k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  Module.Basis.mk
    (by
      obtain ⟨u, hu⟩ := hM; rw [Fintype.linearIndependent_iff]; intro c hc i
      have hvec : c ᵥ* (u : Matrix I I k) = 0 := by
        ext j; rw [hu, Matrix.vecMul, dotProduct, Pi.zero_apply]
        simpa [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, smul_eq_mul] using
          congrArg (fun x : MonoidAlgebra k (Equiv.Perm (Fin n)) ↦ x.coeff (e j)) hc
      simpa [Matrix.vecMul_vecMul] using congrFun (congrArg (· ᵥ* (↑u⁻¹ : Matrix I I k)) hvec) i)
    (by
      obtain ⟨u, hu⟩ := hM
      suffices ∀ x, x ∈ Submodule.span k (Set.range v) from fun x _ ↦ this x
      intro x; induction x using MonoidAlgebra.induction_on with
      | of w =>
        have hsingle : MonoidAlgebra.of k (Equiv.Perm (Fin n)) w =
            ∑ i : I, (↑u⁻¹ : Matrix I I k) (e.symm w) i • v i := by
          ext w'; let j := e.symm w'
          rw [← e.apply_symm_apply w', MonoidAlgebra.of_apply, MonoidAlgebra.coeff_sum,
            Finsupp.finsetSum_apply]
          have hsum : (∑ i : I, ((↑u⁻¹ : Matrix I I k) (e.symm w) i • v i).coeff (e j)) =
              ((↑u⁻¹ : Matrix I I k) * (u : Matrix I I k)) (e.symm w) j := by
            rw [hu, Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
          rw [hsum, Units.inv_mul, Matrix.one_apply, MonoidAlgebra.coeff_single,
            Finsupp.single_apply]
          simp [j, e.symm.apply_eq_iff_eq]
        rw [hsingle]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
      | smul r _ hx => exact Submodule.smul_mem _ r hx)

private noncomputable def stdBitableauEquivPerm (n : ℕ) : StdBitableau n ≃ Equiv.Perm (Fin n) :=
  Fintype.equivOfCardEq (by rw [card_stdBitableau, Fintype.card_perm, Fintype.card_fin])

private lemma isUnit_murphyRow_col_coeff (k : Type*) [CommRing k] (n : ℕ)
    [DecidableEq (StdBitableau n)] :
    IsUnit (Matrix.of fun p q : StdBitableau n ↦
        (murphyRow k p.toBitableau).coeff (stdBitableauEquivPerm n q)) ∧
      IsUnit (Matrix.of fun p q : StdBitableau n ↦
        (murphyCol k p.toBitableau).coeff (stdBitableauEquivPerm n q)) := by
  let e := stdBitableauEquivPerm n
  let M : Matrix (StdBitableau n) (StdBitableau n) k :=
    Matrix.of fun p q ↦ (murphyRow k p.toBitableau).coeff (e q)
  let N : Matrix (StdBitableau n) (StdBitableau n) k :=
    Matrix.of fun p q ↦ (murphyCol k q.toBitableau).coeff (e p)
  have hMN : M * N = murphyGram k n := by
    ext p q; rw [Matrix.mul_apply, murphyGram_apply, dotForm_apply, ← Equiv.sum_comp e]; rfl
  have hG : IsUnit (murphyGram k n).det := by
    rw [det_eq_prod_of_inj_lt _ score score_injective fun i j hij ↦ by
      by_contra hne; exact not_le_of_gt hij (score_le_of_murphyGram_ne_zero hne)]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun p _ ↦
      isUnit_murphyGram_diag k p
  rw [← hMN, Matrix.det_mul] at hG; rcases hG with ⟨u, hu⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  refine ⟨isUnit_iff_exists_inv.mpr ⟨N.det * ↑u⁻¹, by rw [← mul_assoc, ← hu, Units.mul_inv]⟩, ?_⟩
  have hNT : Nᵀ = Matrix.of fun p q ↦ (murphyCol k p.toBitableau).coeff (e q) := by ext p q; rfl
  rw [← hNT, Matrix.det_transpose]
  exact isUnit_iff_exists_inv.mpr
    ⟨M.det * ↑u⁻¹, by rw [← mul_assoc, mul_comm N.det, ← hu, Units.mul_inv]⟩

/-- The row Murphy cellular basis `(∇^{Row}_{V,U})_{(μ,U,V) ∈ SBT(n)}` of `k[S_n]`. -/
noncomputable def murphyRowBasis (k : Type*) [CommRing k] (n : ℕ) :
    Module.Basis (StdBitableau n) k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  let _ := Classical.decEq (StdBitableau n)
  basisOfCoeffIsUnit (stdBitableauEquivPerm n)
    (fun p ↦ murphyRow k p.toBitableau) (isUnit_murphyRow_col_coeff k n).1

@[simp] theorem murphyRowBasis_apply (k : Type*) [CommRing k] (n : ℕ) (p : StdBitableau n) :
    murphyRowBasis k n p = murphyRow k p.toBitableau := by simp [murphyRowBasis, basisOfCoeffIsUnit]

/-- The family `(∇^{Row}_{V,U})_{(μ,U,V) ∈ SBT(n)}` is linearly independent over `k`. -/
theorem linearIndependent_murphyRow (k : Type*) [CommRing k] (n : ℕ) :
    LinearIndependent k (fun p : StdBitableau n ↦ murphyRow k p.toBitableau) := by
  have heq : (fun p : StdBitableau n ↦ murphyRow k p.toBitableau) = ⇑(murphyRowBasis k n) :=
    funext fun p ↦ (murphyRowBasis_apply k n p).symm
  rw [heq]; exact (murphyRowBasis k n).linearIndependent

/-- The signed-column Murphy cellular basis `(∇^{-Col}_{V,U})_{(μ,U,V) ∈ SBT(n)}` of `k[S_n]`. -/
noncomputable def murphyColBasis (k : Type*) [CommRing k] (n : ℕ) :
    Module.Basis (StdBitableau n) k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  let _ := Classical.decEq (StdBitableau n)
  basisOfCoeffIsUnit (stdBitableauEquivPerm n)
    (fun p ↦ murphyCol k p.toBitableau) (isUnit_murphyRow_col_coeff k n).2

@[simp] theorem murphyColBasis_apply (k : Type*) [CommRing k] (n : ℕ) (p : StdBitableau n) :
    murphyColBasis k n p = murphyCol k p.toBitableau := by simp [murphyColBasis, basisOfCoeffIsUnit]

/-- The family `(∇^{-Col}_{V,U})_{(μ,U,V) ∈ SBT(n)}` is linearly independent over `k`. -/
theorem linearIndependent_murphyCol (k : Type*) [CommRing k] (n : ℕ) :
    LinearIndependent k (fun p : StdBitableau n ↦ murphyCol k p.toBitableau) := by
  have heq : (fun p : StdBitableau n ↦ murphyCol k p.toBitableau) = ⇑(murphyColBasis k n) :=
    funext fun p ↦ (murphyColBasis_apply k n p).symm
  rw [heq]; exact (murphyColBasis k n).linearIndependent

end GramMatrixAndBases

section MurphySpansAndIdeals

/-- The `k`-span of `∇^{Row}_{V,U}` for standard `n`-bitableaux with `ℓ(μ) ≤ k₀`. -/
noncomputable def murphyStdRowSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  Submodule.span k { x | ∃ p : StdBitableau n,
    (YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀ ∧ x = murphyRow k p.toBitableau }

theorem murphyStdRowSpan_def (k : Type*) [CommRing k] (n k₀ : ℕ) :
    murphyStdRowSpan k n k₀ = Submodule.span k { x | ∃ p : StdBitableau n,
      (YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀ ∧ x = murphyRow k p.toBitableau } := by rfl

/-- The `k`-span of `∇^{-Col}_{V,U}` for standard `n`-bitableaux with `ℓ(μ) > k₀`. -/
noncomputable def murphyStdColSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  Submodule.span k { x | ∃ p : StdBitableau n,
    k₀ < (YoungDiagram.ofPartition p.1).colLen 0 ∧ x = murphyCol k p.toBitableau }

theorem murphyStdColSpan_def (k : Type*) [CommRing k] (n k₀ : ℕ) :
    murphyStdColSpan k n k₀ = Submodule.span k { x | ∃ p : StdBitableau n,
      k₀ < (YoungDiagram.ofPartition p.1).colLen 0 ∧ x = murphyCol k p.toBitableau } := by rfl

/-- The `k`-span of `∇^{Row}_{V,U}` for all `n`-bitableaux with `ℓ(μ) ≤ k₀`. -/
noncomputable def murphyAllRowSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  Submodule.span k
    { x | ∃ p : Bitableau n, (YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀ ∧ x = murphyRow k p }

theorem murphyAllRowSpan_def (k : Type*) [CommRing k] (n k₀ : ℕ) :
    murphyAllRowSpan k n k₀ = Submodule.span k { x | ∃ p : Bitableau n,
      (YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀ ∧ x = murphyRow k p } := by rfl

/-- The `k`-span of `∇^{-Col}_{V,U}` for all `n`-bitableaux with `ℓ(μ) > k₀`. -/
noncomputable def murphyAllColSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  Submodule.span k
    { x | ∃ p : Bitableau n, k₀ < (YoungDiagram.ofPartition p.1).colLen 0 ∧ x = murphyCol k p }

theorem murphyAllColSpan_def (k : Type*) [CommRing k] (n k₀ : ℕ) :
    murphyAllColSpan k n k₀ = Submodule.span k { x | ∃ p : Bitableau n,
      k₀ < (YoungDiagram.ofPartition p.1).colLen 0 ∧ x = murphyCol k p } := by rfl

private noncomputable def tableauOfAntitoneSetDecomp {n m : ℕ} (A : SetDecomp n m)
    {D : YoungDiagram} (hD : ∀ i : Fin m, D.rowLen i.1 = (A.blocks i).card)
    (hDge : ∀ r : ℕ, m ≤ r → D.rowLen r = 0) (hcard : D.card = n) : YoungTableau D := by
  have hfst : ∀ c : D.cells, c.1.1 < m := fun c ↦ by
    by_contra hge
    exact Nat.not_lt_zero _ ((hDge c.1.1 (not_lt.mp hge)) ▸ D.mem_iff_lt_rowLen.mp c.2)
  let toFun : D.cells → Fin D.card := fun c ↦ finCongr hcard.symm
    ((A.blocks ⟨c.1.1, hfst c⟩).orderEmbOfFin rfl
      ⟨c.1.2, by rw [← hD ⟨c.1.1, hfst c⟩]; exact D.mem_iff_lt_rowLen.mp c.2⟩)
  have hinj : Function.Injective toFun := by
    rintro ⟨⟨r₁, j₁⟩, hc₁⟩ ⟨⟨r₂, j₂⟩, hc₂⟩ heq
    let i₁ : Fin m := ⟨r₁, hfst ⟨(r₁, j₁), hc₁⟩⟩; let i₂ : Fin m := ⟨r₂, hfst ⟨(r₂, j₂), hc₂⟩⟩
    have hx := (finCongr hcard.symm).injective heq
    have hm₁ := Finset.orderEmbOfFin_mem (A.blocks i₁) rfl
      ⟨j₁, by rw [← hD i₁]; exact D.mem_iff_lt_rowLen.mp hc₁⟩
    have hm₂ := Finset.orderEmbOfFin_mem (A.blocks i₂) rfl
      ⟨j₂, by rw [← hD i₂]; exact D.mem_iff_lt_rowLen.mp hc₂⟩
    rw [← hx] at hm₂
    have hi : i₁ = i₂ := by
      by_contra hne; exact Finset.disjoint_left.mp (A.pairwise_disjoint hne) hm₁ hm₂
    have hr : r₁ = r₂ := congrArg Fin.val hi; subst hr
    exact Subtype.ext (Prod.ext rfl (congrArg Fin.val
      ((Finset.orderEmbOfFin (A.blocks i₁) rfl).injective hx)))
  exact Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by rw [Fintype.card_coe]; simp⟩)

/-- The ideal `I_{k₀}` equals `MurpF^{Row}_{all, len ≤ k₀}`. -/
theorem idealI_eq_murphyAllRowSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealI k n k₀ = murphyAllRowSpan k n k₀ := by
  have hrowIdx : ∀ {n m : ℕ} (A : SetDecomp n m) {D : YoungDiagram}
      (hD : ∀ i : Fin m, D.rowLen i.1 = (A.blocks i).card)
      (hDge : ∀ r : ℕ, m ≤ r → D.rowLen r = 0) (hcard : D.card = n) (x : Fin n),
      rowIndex (tableauOfAntitoneSetDecomp A hD hDge hcard) (finCongr hcard.symm x) =
        (A.blockOf x).1 := fun {n m} A {D} hD hDge hcard x ↦ by
    let T := tableauOfAntitoneSetDecomp A hD hDge hcard; let c := T.symm (finCongr hcard.symm x)
    have hfst : c.1.1 < m := by
      by_contra hge
      exact Nat.not_lt_zero _ ((hDge c.1.1 (not_lt.mp hge)) ▸ D.mem_iff_lt_rowLen.mp c.2)
    have hxval : (A.blocks ⟨c.1.1, hfst⟩).orderEmbOfFin rfl
        ⟨c.1.2, by rw [← hD ⟨c.1.1, hfst⟩]; exact D.mem_iff_lt_rowLen.mp c.2⟩ = x :=
      (finCongr hcard.symm).injective (T.apply_symm_apply _)
    rw [A.blockOf_eq_iff.mpr (hxval ▸ Finset.orderEmbOfFin_mem (A.blocks ⟨c.1.1, hfst⟩) rfl _),
      rowIndex_def]
  refine le_antisymm ?_ ?_
  · rw [idealI_eq_span_setDecomp_le, Submodule.span_le]; rintro _ ⟨m, hm, A, B, rfl⟩
    by_cases hcard : ∃ i : Fin m, (A.blocks i).card ≠ (B.blocks i).card
    · rw [SetLike.mem_coe, rowNabla_eq_zero_of_exists_card_ne hcard]
      exact (murphyAllRowSpan k n k₀).zero_mem
    · push Not at hcard
      let σ : Equiv.Perm (Fin m) := Tuple.sortDesc fun i : Fin m ↦ (A.blocks i).card
      let A' := A.relabelBlocks σ; let B' := B.relabelBlocks σ
      have hf : Antitone (fun i : Fin m ↦ (A'.blocks i).card) :=
        Tuple.antitone_sortDesc fun i : Fin m ↦ (A.blocks i).card
      let D := YoungDiagram.ofRowLensFin (fun i : Fin m ↦ (A'.blocks i).card) hf
      have hDcard : D.card = n := by
        rw [YoungDiagram.card_ofRowLensFin]
        have huniv := congrArg Finset.card A'.biUnion_eq_univ
        rwa [Finset.card_biUnion (fun _ _ _ _ hij ↦ A'.pairwise_disjoint hij),
          Finset.card_univ, Fintype.card_fin] at huniv
      let μ : n.Partition := D.toPartition hDcard
      have hof : YoungDiagram.ofPartition μ = D := YoungDiagram.ofPartition_toPartition hDcard
      have hDA : ∀ i : Fin m, (YoungDiagram.ofPartition μ).rowLen i.1 = (A'.blocks i).card :=
        fun i ↦ hof ▸ YoungDiagram.rowLen_ofRowLensFin _ hf i
      have hDB : ∀ i : Fin m, (YoungDiagram.ofPartition μ).rowLen i.1 = (B'.blocks i).card :=
        fun i ↦ (hDA i).trans (hcard (σ i))
      have hDge : ∀ r : ℕ, m ≤ r → (YoungDiagram.ofPartition μ).rowLen r = 0 :=
        fun _ hr ↦ hof ▸ YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hf hr
      let p : Bitableau n := ⟨μ,
        tableauOfAntitoneSetDecomp A' hDA hDge (YoungDiagram.card_ofPartition μ),
        tableauOfAntitoneSetDecomp B' hDB hDge (YoungDiagram.card_ofPartition μ)⟩
      have heq : rowNabla k B A = murphyRow k p := by
        rw [← rowNabla_relabelBlocks B A σ]; ext w; rw [coeff_rowNabla, coeff_murphyRow]
        have hiff : w • A' = B' ↔ ∀ x : Fin n, uRow p x = vRow p (w x) := by
          simp_rw [uRow, vRow, p, idxEquiv,
            hrowIdx A' hDA hDge (YoungDiagram.card_ofPartition μ),
            hrowIdx B' hDB hDge (YoungDiagram.card_ofPartition μ),
            ← Fin.ext_iff, SetDecomp.smul_eq_iff_blocks]
          refine ⟨fun h x ↦ (B'.blockOf_eq_iff.mpr (h (A'.blockOf x) ▸
            Finset.mem_image_of_mem w (A'.mem_blocks_blockOf x))).symm, fun h i ↦ ?_⟩
          ext y; simp only [Finset.mem_image]
          refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (A'.blockOf_eq_iff.mpr hx ▸ h x ▸
              B'.mem_blocks_blockOf (w x)),
            fun hy ↦ ⟨w⁻¹ y, ?_, by simp [Equiv.Perm.inv_def]⟩⟩
          have hi : B'.blockOf (w (w⁻¹ y)) = i := by
            rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; exact B'.blockOf_eq_iff.mpr hy
          exact hi ▸ (h (w⁻¹ y)).symm ▸ A'.mem_blocks_blockOf (w⁻¹ y)
        simp only [rowEquiv_iff_forall]
        change (if w • A' = B' then 1 else 0) =
          if ∀ x : Fin n, uRow p x = vRow p (w x) then (1 : k) else 0
        rw [if_congr hiff rfl rfl]
      rw [SetLike.mem_coe, heq]
      exact Submodule.subset_span
        ⟨p, hof ▸ (YoungDiagram.colLen_zero_ofRowLensFin_le _ hf).trans hm, rfl⟩
  · rw [murphyAllRowSpan_def, Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩
    let rowDecomp : ∀ (T : YoungTableau (YoungDiagram.ofPartition p.1)),
        SetDecomp n ((YoungDiagram.ofPartition p.1).colLen 0) := fun T ↦
      { blocks := fun i ↦ Finset.univ.filter fun x : Fin n ↦ rowIndex T (idxEquiv p.1 x) = i.1
        pairwise_disjoint := fun _ _ hij ↦ Finset.disjoint_left.mpr fun _ hxi hxj ↦
          hij (Fin.ext ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2))
        biUnion_eq_univ := by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            iff_true]
          exact ⟨⟨rowIndex T (idxEquiv p.1 x), rowIndex_lt_colLen_zero T (idxEquiv p.1 x)⟩, rfl⟩ }
    have hm : murphyRow k p = rowNabla k (rowDecomp p.2.2) (rowDecomp p.2.1) := by
      ext w; rw [coeff_murphyRow, coeff_rowNabla]; simp only [rowEquiv_iff_forall]
      have heq : (∀ x : Fin n, uRow p x = vRow p (w x)) ↔
          w • rowDecomp p.2.1 = rowDecomp p.2.2 := by
        rw [SetDecomp.smul_eq_iff_blocks]; refine ⟨fun h i ↦ Finset.ext fun y ↦ ?_, fun h x ↦ ?_⟩
        · simp only [rowDecomp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (h x).symm.trans hx,
            fun hy ↦ ⟨w⁻¹ y, (h (w⁻¹ y)).trans (by simpa [vRow] using hy), by simp⟩⟩
        · let i : Fin ((YoungDiagram.ofPartition p.1).colLen 0) :=
            ⟨uRow p x, rowIndex_lt_colLen_zero p.2.1 (idxEquiv p.1 x)⟩
          have hwx : w x ∈ (rowDecomp p.2.2).blocks i :=
            h i ▸ Finset.mem_image_of_mem w (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
          exact (Finset.mem_filter.mp hwx).2.symm
      simp only [heq]
    rw [SetLike.mem_coe, hm]
    exact rowNabla_mem_idealI_of_le hp (rowDecomp p.2.1) (rowDecomp p.2.2)

private lemma murphyAllColSpan_le_idealJ (k : Type*) [CommRing k] (n k₀ : ℕ) :
    murphyAllColSpan k n k₀ ≤ idealJ k n k₀ := by
  rw [murphyAllColSpan_def, Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩
  let C₀ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ uCol p x = 0
  have hC₀card : C₀.card = (YoungDiagram.ofPartition p.1).colLen 0 := by
    rw [← card_filter_colIndex_eq p.2.1 0]
    exact Finset.card_nbij' (idxEquiv p.1) (idxEquiv p.1).symm
      (fun _ hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2⟩))
      (fun _ hy ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        change colIndex p.2.1 (idxEquiv p.1 ((idxEquiv p.1).symm _)) = 0
        rwa [(idxEquiv p.1).apply_symm_apply]⟩))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let R : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun r : Equiv.Perm (Fin n) ↦
    (∀ x : Fin n, uCol p x = vCol p (r x)) ∧ StrictMonoOn r C₀
  have hcol_congr : ∀ {u v : Equiv.Perm (Fin n)}, (∀ x ∉ C₀, u x = v x) →
      ((∀ x : Fin n, uCol p x = vCol p (u x)) ↔ (∀ x : Fin n, uCol p x = vCol p (v x))) := by
    have hdir : ∀ {u v : Equiv.Perm (Fin n)}, (∀ x ∉ C₀, u x = v x) →
        (∀ x : Fin n, uCol p x = vCol p (u x)) → ∀ x : Fin n, uCol p x = vCol p (v x) := by
      intro u v huv hu x; by_cases hx : x ∈ C₀
      · have hvx : u⁻¹ (v x) ∈ C₀ := by
          by_contra hnot; have heq := huv (u⁻¹ (v x)) hnot
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at heq; exact hnot (v.injective heq ▸ hx)
        have hu' := hu (u⁻¹ (v x))
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, ← Equiv.Perm.inv_def] at hu'
        rw [(Finset.mem_filter.mp hx).2, ← hu', (Finset.mem_filter.mp hvx).2]
      · rw [← huv x hx]; exact hu x
    intro u v huv; exact ⟨hdir huv, hdir fun x hx ↦ (huv x hx).symm⟩
  have hfac : murphyCol k p =
      (∑ r ∈ R, ((Equiv.Perm.sign r : ℤ) : k) • MonoidAlgebra.single r (1 : k)) *
        TauCeti.antisymmetrizerOn k C₀ := by
    ext w; rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_murphyCol]
    simp only [colEquiv_iff_forall]
    have hterm : ∀ r : Equiv.Perm (Fin n),
        ((((Equiv.Perm.sign r : ℤ) : k) • MonoidAlgebra.single r (1 : k)) *
            TauCeti.antisymmetrizerOn k C₀).coeff w =
          if ∀ x ∉ C₀, w x = r x then ((Equiv.Perm.sign w : ℤ) : k) else 0 := fun r ↦ by
      rw [smul_mul_assoc, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        MonoidAlgebra.coeff_single_mul_apply, one_mul, TauCeti.antisymmetrizerOn_coeff]
      have hiff : (∀ x ∉ C₀, (r⁻¹ * w) x = x) ↔ (∀ x ∉ C₀, w x = r x) :=
        forall₂_congr fun x _ ↦ by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      simp only [hiff]; split_ifs
      · rw [← Int.cast_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
      · simp
    simp_rw [hterm]; split_ifs with hw
    · let α : C₀ ≃o C₀.image w := (C₀.orderIsoOfFin rfl).symm.trans
        ((C₀.image w).orderIsoOfFin (Finset.card_image_of_injective C₀ w.injective))
      let rFun : Fin n → Fin n := fun x ↦ if hx : x ∈ C₀ then (α ⟨x, hx⟩).1 else w x
      have hinj : Function.Injective rFun := fun x y hxy ↦ by
        by_cases hx : x ∈ C₀ <;> by_cases hy : y ∈ C₀ <;>
          simp only [rFun, hx, hy, ↓reduceDIte] at hxy
        · exact congrArg Subtype.val (α.injective (Subtype.ext hxy))
        · rcases Finset.mem_image.mp (α ⟨x, hx⟩).2 with ⟨z, hz, hzw⟩
          exact absurd (w.injective (hxy.symm.trans hzw.symm) ▸ hz) hy
        · rcases Finset.mem_image.mp (α ⟨y, hy⟩).2 with ⟨z, hz, hzw⟩
          exact absurd (w.injective (hxy.trans hzw.symm) ▸ hz) hx
        · exact w.injective hxy
      let r₀ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective rFun ((Fintype.bijective_iff_injective_and_card rFun).mpr ⟨hinj, rfl⟩)
      have hr₀out : ∀ x ∉ C₀, r₀ x = w x := fun x hx ↦ by change rFun x = w x; simp [rFun, hx]
      have hr₀mono : StrictMonoOn r₀ C₀ := fun x hx y hy hlt ↦ by
        change (if hx' : x ∈ C₀ then (α ⟨x, hx'⟩).1 else w x) <
          (if hy' : y ∈ C₀ then (α ⟨y, hy'⟩).1 else w y)
        split_ifs with hx' hy'
        · exact α.strictMono hlt
        · exact absurd hy hy'
        · exact absurd hx hx'
        · exact absurd hx hx'
      symm; rw [Finset.sum_eq_single_of_mem r₀
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_congr hr₀out).mpr hw, hr₀mono⟩)]
      · exact ite_eq_left_iff.mpr fun hn ↦ absurd (fun x hx ↦ (hr₀out x hx).symm) hn
      · intro r hr hne; refine ite_eq_right_iff.mpr fun hwr ↦ absurd ?_ hne
        have hle₁ := le_lex_of_eq_outside (Finset.mem_filter.mp hr).2.2
          fun x hx ↦ (hr₀out x hx).trans (hwr x hx)
        have hle₂ := le_lex_of_eq_outside hr₀mono
          fun x hx ↦ (hwr x hx).symm.trans (hr₀out x hx).symm
        rcases permLexLE_iff.mp hle₁ with heq | hlt
        · exact heq
        · rcases permLexLE_iff.mp hle₂ with heq | hlt'
          · exact heq.symm
          · exact absurd hlt (permLexLT_asymm hlt')
    · symm; refine Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun hwr ↦ ?_
      exact absurd ((hcol_congr hwr).mpr (Finset.mem_filter.mp hr).2.1) hw
  rw [SetLike.mem_coe, hfac]
  exact mul_mem_idealJ_left _ (antisymmetrizerOn_mem_idealJ_of_lt (hC₀card.symm ▸ hp))

private lemma ortho_span_le_of_dotForm_zero (k : Type*) [CommRing k] {n : ℕ}
    (P : StdBitableau n → Prop) (rowSide : Bool)
    (hzero : ∀ p q : StdBitableau n, ¬ P p → P q → murphyGram k n (if rowSide then p else q)
      (if rowSide then q else p) = 0) :
    ortho k (Submodule.span k { x | ∃ q : StdBitableau n, P q ∧
      x = if rowSide then murphyCol k q.toBitableau else murphyRow k q.toBitableau } :
        Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) ≤
      Submodule.span k { x | ∃ p : StdBitableau n, ¬ P p ∧
        x = if rowSide then murphyRow k p.toBitableau else murphyCol k p.toBitableau } := by
  classical
  intro x hx
  let b := if rowSide then murphyRowBasis k n else murphyColBasis k n
  obtain ⟨u, hu⟩ := isUnit_murphyGram_submatrix k P
  let M : Matrix {p // P p} {p // P p} k :=
    if rowSide then (u : Matrix _ _ k) else (u : Matrix _ _ k)ᵀ
  have hM : IsUnit M := by
    cases rowSide
    · simp only [Bool.false_eq_true, ↓reduceIte, M, Matrix.isUnit_iff_isUnit_det,
        Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp u.isUnit
    · exact u.isUnit
  obtain ⟨v, hv⟩ := hM
  let c : {p // P p} → k := fun p ↦ b.repr x p.1
  have hcG : c ᵥ* (v : Matrix {p // P p} {p // P p} k) = 0 := by
    ext q; rw [hv, Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hxq : dotForm k n x (if rowSide then murphyCol k q.1.toBitableau
        else murphyRow k q.1.toBitableau) = 0 := hx _ (Submodule.subset_span ⟨q.1, q.2, rfl⟩)
    have hsum : ∑ p : StdBitableau n,
        dotForm k n (b.repr x p • b p) (if rowSide then murphyCol k q.1.toBitableau
          else murphyRow k q.1.toBitableau) = ∑ p : {p // P p}, c p * M p q := by
      rw [← Fintype.sum_subtype_add_sum_subtype P]
      have h1 : (∑ p : {p // P p}, dotForm k n (b.repr x p.1 • b p.1)
          (if rowSide then murphyCol k q.1.toBitableau else murphyRow k q.1.toBitableau)) =
          ∑ p : {p // P p}, c p * M p q := Finset.sum_congr rfl fun p _ ↦ by
        rw [LinearMap.BilinForm.smul_left]; cases rowSide
        · simp only [Bool.false_eq_true, ↓reduceIte, b, M, murphyColBasis_apply]
          rw [dotForm_symm, ← murphyGram_apply]; change c p * _ = c p * (u : Matrix _ _ k) q p
          rw [hu]; rfl
        · simp only [↓reduceIte, b, M, murphyRowBasis_apply]
          rw [← murphyGram_apply]; change c p * _ = c p * (u : Matrix _ _ k) p q
          rw [hu]; rfl
      have h2 : (∑ p : {p // ¬ P p}, dotForm k n (b.repr x p.1 • b p.1)
          (if rowSide then murphyCol k q.1.toBitableau else murphyRow k q.1.toBitableau)) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          rw [LinearMap.BilinForm.smul_left]; cases rowSide
          · simp only [Bool.false_eq_true, ↓reduceIte, b, murphyColBasis_apply]
            rw [dotForm_symm, ← murphyGram_apply]
            have hz := hzero p.1 q.1 p.2 q.2; simp only [Bool.false_eq_true, ↓reduceIte] at hz
            rw [hz, mul_zero]
          · simp only [↓reduceIte, b, murphyRowBasis_apply]
            rw [← murphyGram_apply]
            have hz := hzero p.1 q.1 p.2 q.2; simp only [↓reduceIte] at hz
            rw [hz, mul_zero]
      rw [h1, h2, add_zero]
    rw [← b.sum_repr x, map_sum, LinearMap.sum_apply] at hxq; rwa [← hsum]
  have hc0 : ∀ p : {p // P p}, b.repr x p.1 = 0 := fun p ↦ by
    simpa [c, Matrix.vecMul_vecMul] using
      congrFun (congrArg (· ᵥ* (↑v⁻¹ : Matrix {p // P p} {p // P p} k)) hcG) p
  rw [← b.sum_repr x]; refine Submodule.sum_mem _ fun p _ ↦ ?_
  by_cases hp : P p
  · simp [hc0 ⟨p, hp⟩]
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, ?_⟩)
    cases rowSide <;> simp [b]

private lemma murphyGram_eq_zero_of_colLen_le_of_lt (k : Type*) [CommRing k] {n k₀ : ℕ}
    {p q : StdBitableau n} (hp : (YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀)
    (hq : k₀ < (YoungDiagram.ofPartition q.1).colLen 0) : murphyGram k n p q = 0 := by
  have hpI : murphyRow k p.toBitableau ∈ idealI k n k₀ :=
    (idealI_eq_murphyAllRowSpan k n k₀).symm ▸ Submodule.subset_span ⟨p.toBitableau, hp, rfl⟩
  have hqJ : murphyCol k q.toBitableau ∈ idealJ k n k₀ :=
    murphyAllColSpan_le_idealJ k n k₀ (Submodule.subset_span ⟨q.toBitableau, hq, rfl⟩)
  rw [idealI_eq_ortho_idealJ] at hpI; exact hpI (murphyCol k q.toBitableau) hqJ

/-- The ideal `I_{k₀}` equals `MurpF^{Row}_{std, len ≤ k₀}`. -/
theorem idealI_eq_murphyStdRowSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealI k n k₀ = murphyStdRowSpan k n k₀ := by
  have hsubR : murphyStdRowSpan k n k₀ ≤ murphyAllRowSpan k n k₀ :=
    Submodule.span_mono fun _ ⟨p, hp, hx⟩ ↦ ⟨p.toBitableau, hp, hx⟩
  have hsubC : murphyStdColSpan k n k₀ ≤ idealJ k n k₀ := by
    refine (Submodule.span_mono ?_).trans (murphyAllColSpan_le_idealJ k n k₀)
    rintro _ ⟨p, hp, hx⟩; exact ⟨p.toBitableau, hp, hx⟩
  refine le_antisymm ?_ (hsubR.trans (idealI_eq_murphyAllRowSpan k n k₀).symm.le)
  have hle := ortho_span_le_of_dotForm_zero k
    (fun p : StdBitableau n ↦ k₀ < (YoungDiagram.ofPartition p.1).colLen 0) true
    fun p q hp hq ↦ murphyGram_eq_zero_of_colLen_le_of_lt k (not_lt.mp hp) hq
  simp only [↓reduceIte, not_lt, ← murphyStdRowSpan_def, ← murphyStdColSpan_def] at hle
  exact (idealI_eq_ortho_idealJ k n k₀).le.trans ((ortho_anti hsubC).trans hle)

/-- The standard and all-bitableau row Murphy spans of length at most `k₀` coincide. -/
theorem murphyStdRowSpan_eq_murphyAllRowSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    murphyStdRowSpan k n k₀ = murphyAllRowSpan k n k₀ := by
  rw [← idealI_eq_murphyStdRowSpan, idealI_eq_murphyAllRowSpan]

/-- The standard row Murphy span equals `(MurpF^{-Col}_{std, len > k₀})^⊥`. -/
theorem murphyStdRowSpan_eq_ortho_murphyStdColSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    murphyStdRowSpan k n k₀ =
      ortho k (murphyStdColSpan k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  have hsubC : murphyStdColSpan k n k₀ ≤ idealJ k n k₀ := by
    refine (Submodule.span_mono ?_).trans (murphyAllColSpan_le_idealJ k n k₀)
    rintro _ ⟨p, hp, hx⟩; exact ⟨p.toBitableau, hp, hx⟩
  refine le_antisymm ?_ ?_
  · rw [← idealI_eq_murphyStdRowSpan, idealI_eq_ortho_idealJ]; exact ortho_anti hsubC
  · have hle := ortho_span_le_of_dotForm_zero k
      (fun p : StdBitableau n ↦ k₀ < (YoungDiagram.ofPartition p.1).colLen 0) true
      fun p q hp hq ↦ murphyGram_eq_zero_of_colLen_le_of_lt k (not_lt.mp hp) hq
    simp only [↓reduceIte, not_lt, ← murphyStdRowSpan_def, ← murphyStdColSpan_def] at hle
    exact hle

/-- The ideal `J_{k₀}` equals `MurpF^{-Col}_{std, len > k₀}`. -/
theorem idealJ_eq_murphyStdColSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealJ k n k₀ = murphyStdColSpan k n k₀ := by
  have hsubC : murphyStdColSpan k n k₀ ≤ idealJ k n k₀ := by
    refine (Submodule.span_mono ?_).trans (murphyAllColSpan_le_idealJ k n k₀)
    rintro _ ⟨p, hp, hx⟩; exact ⟨p.toBitableau, hp, hx⟩
  refine le_antisymm ?_ hsubC
  have hle := ortho_span_le_of_dotForm_zero k
    (fun p : StdBitableau n ↦ (YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀) false
    fun p q hp hq ↦ murphyGram_eq_zero_of_colLen_le_of_lt k hq (not_le.mp hp)
  simp only [Bool.false_eq_true, ↓reduceIte, not_le, ← murphyStdRowSpan_def,
    ← murphyStdColSpan_def] at hle
  rwa [idealJ_eq_ortho_idealI, idealI_eq_murphyStdRowSpan]

/-- The ideal `J_{k₀}` equals `MurpF^{-Col}_{all, len > k₀}`. -/
theorem idealJ_eq_murphyAllColSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealJ k n k₀ = murphyAllColSpan k n k₀ := by
  have hsubC : murphyStdColSpan k n k₀ ≤ murphyAllColSpan k n k₀ :=
    Submodule.span_mono fun _ ⟨p, hp, hx⟩ ↦ ⟨p.toBitableau, hp, hx⟩
  exact le_antisymm ((idealJ_eq_murphyStdColSpan k n k₀).le.trans hsubC)
    (murphyAllColSpan_le_idealJ k n k₀)

/-- The standard and all-bitableau signed-column Murphy spans of length `> k₀` coincide. -/
theorem murphyStdColSpan_eq_murphyAllColSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    murphyStdColSpan k n k₀ = murphyAllColSpan k n k₀ := by
  rw [← idealJ_eq_murphyStdColSpan, idealJ_eq_murphyAllColSpan]

/-- The standard signed-column Murphy span equals `(MurpF^{Row}_{std, len ≤ k₀})^⊥`. -/
theorem murphyStdColSpan_eq_ortho_murphyStdRowSpan (k : Type*) [CommRing k] (n k₀ : ℕ) :
    murphyStdColSpan k n k₀ =
      ortho k (murphyStdRowSpan k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  rw [← idealJ_eq_murphyStdColSpan, ← idealI_eq_murphyStdRowSpan, idealJ_eq_ortho_idealI]

end MurphySpansAndIdeals

section SubfamilyBasesAndSignTwist

private noncomputable def basisSubmoduleOfSpanEq {k M I : Type*} [CommRing k] [AddCommGroup M]
    [Module k M] [Fintype I] (b : Module.Basis I k M) (P : I → Prop) (S : Submodule k M)
    (hS : S = Submodule.span k { x | ∃ i : I, P i ∧ x = b i }) :
    Module.Basis { i : I // P i } k S := by
  classical
  refine Module.Basis.mk
    (v := fun i ↦ ⟨b i.1, hS ▸ Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have hc' : ∑ j : { i : I // P i }, c j • b j.1 = 0 := by simpa using congrArg Subtype.val hc
    have h0 := congrFun (congrArg DFunLike.coe (congrArg b.repr hc')) i.1
    simp only [map_sum, map_smul, Module.Basis.repr_self, map_zero, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h0
    · simpa using h0
    · intro j _ hji
      rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq) hji,
        mul_zero]
  · rintro ⟨x, hx⟩ _
    suffices ∀ y ∈ Submodule.span k { x | ∃ i : I, P i ∧ x = b i }, ∀ hy : y ∈ S,
        (⟨y, hy⟩ : S) ∈ Submodule.span k (Set.range fun i : { i : I // P i } ↦
          (⟨b i.1, hS ▸ Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ : S)) from this x (hS ▸ hx) hx
    intro y hy; induction hy using Submodule.span_induction with
    | mem _ hm => rcases hm with ⟨i, hi, rfl⟩; exact fun _ ↦ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    | zero => exact fun _ ↦ Submodule.zero_mem _
    | add _ _ hy₁ hy₂ ih₁ ih₂ =>
      exact fun _ ↦ Submodule.add_mem _ (ih₁ (hS ▸ hy₁)) (ih₂ (hS ▸ hy₂))
    | smul r _ hy₀ ih => exact fun _ ↦ Submodule.smul_mem _ r (ih (hS ▸ hy₀))

private noncomputable def basisQuotientOfSpanEq {k M I : Type*} [CommRing k] [AddCommGroup M]
    [Module k M] [Fintype I] (b : Module.Basis I k M) (P : I → Prop) (S : Submodule k M)
    (hS : S = Submodule.span k { x | ∃ i : I, P i ∧ x = b i }) :
    Module.Basis { i : I // ¬ P i } k (M ⧸ S) := by
  classical
  refine Module.Basis.mk (v := fun j ↦ S.mkQ (b j.1)) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro c hc j₀
    have hmem : (∑ j : { i : I // ¬ P i }, c j • b j.1) ∈ S := by
      rw [← Submodule.ker_mkQ S, LinearMap.mem_ker, map_sum]; simpa [map_smul] using hc
    have hrepr0 : ∀ x ∈ S, b.repr x j₀.1 = 0 := fun x hx ↦ by
      rw [hS] at hx; induction hx using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨i, hi, rfl⟩; rw [Module.Basis.repr_self, Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hi) j₀.2
      | zero => simp
      | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
      | smul r _ _ h => simp [h]
    have h0 := hrepr0 _ hmem
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀)] at h0
    · simpa using h0
    · intro j _ hjj₀
      rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq) hjj₀,
        mul_zero]
  · intro q _; obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective S q
    change S.mkQ m ∈ _; rw [← b.sum_repr m, map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : P i
    · have h0 : S.mkQ (b i) = 0 := LinearMap.mem_ker.mp ((Submodule.ker_mkQ S).symm ▸
        hS ▸ Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [map_smul, h0, smul_zero]; exact Submodule.zero_mem _
    · rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

/-- Any submodule of `k[S_n]` equal to the span of a `P`-subfamily of `murphyRowBasis` is free
with basis `(∇^{Row}_{V,U})_{P(μ,U,V)}`. -/
noncomputable def murphyRowSubmoduleBasis (k : Type*) [CommRing k] {n : ℕ}
    (P : StdBitableau n → Prop) (S : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hS : S = Submodule.span k
      { x | ∃ p : StdBitableau n, P p ∧ x = murphyRow k p.toBitableau }) :
    Module.Basis { p : StdBitableau n // P p } k S :=
  basisSubmoduleOfSpanEq (murphyRowBasis k n) P S (by simpa only [murphyRowBasis_apply] using hS)

@[simp] theorem murphyRowSubmoduleBasis_coe (k : Type*) [CommRing k] {n : ℕ}
    (P : StdBitableau n → Prop) (S : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hS : S = Submodule.span k
      { x | ∃ p : StdBitableau n, P p ∧ x = murphyRow k p.toBitableau })
    (p : { p : StdBitableau n // P p }) :
    (murphyRowSubmoduleBasis k P S hS p : MonoidAlgebra k (Equiv.Perm (Fin n))) =
      murphyRow k p.1.toBitableau := by simp [murphyRowSubmoduleBasis, basisSubmoduleOfSpanEq]

/-- For any submodule `S` of `k[S_n]` equal to the span of a `P`-subfamily of `murphyRowBasis`,
`k[S_n] ⧸ S` is free with basis `(\overline{∇^{Row}_{V,U}})_{¬ P(μ,U,V)}`. -/
noncomputable def murphyRowQuotientBasis (k : Type*) [CommRing k] {n : ℕ}
    (P : StdBitableau n → Prop) (S : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hS : S = Submodule.span k
      { x | ∃ p : StdBitableau n, P p ∧ x = murphyRow k p.toBitableau }) :
    Module.Basis { p : StdBitableau n // ¬ P p } k (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ S) :=
  basisQuotientOfSpanEq (murphyRowBasis k n) P S (by simpa only [murphyRowBasis_apply] using hS)

@[simp] theorem murphyRowQuotientBasis_apply (k : Type*) [CommRing k] {n : ℕ}
    (P : StdBitableau n → Prop) (S : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hS : S = Submodule.span k
      { x | ∃ p : StdBitableau n, P p ∧ x = murphyRow k p.toBitableau })
    (p : { p : StdBitableau n // ¬ P p }) :
    murphyRowQuotientBasis k P S hS p = S.mkQ (murphyRow k p.1.toBitableau) := by
  simp [murphyRowQuotientBasis, basisQuotientOfSpanEq]

/-- Row Murphy basis of `I_{k₀}` indexed by standard `n`-bitableaux with `ℓ(μ) ≤ k₀`. -/
noncomputable def idealIMurphyBasis (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { p : StdBitableau n // (YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀ } k
      (idealI k n k₀) :=
  murphyRowSubmoduleBasis k _ (idealI k n k₀) (idealI_eq_murphyStdRowSpan k n k₀)

/-- Row Murphy basis of `k[S_n] ⧸ I_{k₀}` indexed by standard `n`-bitableaux with `ℓ(μ) > k₀`. -/
noncomputable def quotientIdealIMurphyBasis (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { p : StdBitableau n // ¬ (YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀ } k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ idealI k n k₀) :=
  murphyRowQuotientBasis k _ (idealI k n k₀) (idealI_eq_murphyStdRowSpan k n k₀)

/-- Signed-column Murphy basis of `J_{k₀}` indexed by standard `n`-bitableaux with `ℓ(μ) > k₀`. -/
noncomputable def idealJMurphyBasis (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { p : StdBitableau n // k₀ < (YoungDiagram.ofPartition p.1).colLen 0 } k
      (idealJ k n k₀) :=
  basisSubmoduleOfSpanEq (murphyColBasis k n) _ (idealJ k n k₀)
    ((idealJ_eq_murphyStdColSpan k n k₀).trans
      (by simp only [murphyStdColSpan_def, murphyColBasis_apply]))

/-- Signed-column Murphy basis of `k[S_n] ⧸ J_{k₀}` indexed by standard `n`-bitableaux with
`ℓ(μ) ≤ k₀`. -/
noncomputable def quotientIdealJMurphyBasis (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { p : StdBitableau n // ¬ k₀ < (YoungDiagram.ofPartition p.1).colLen 0 } k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ idealJ k n k₀) :=
  basisQuotientOfSpanEq (murphyColBasis k n) _ (idealJ k n k₀)
    ((idealJ_eq_murphyStdColSpan k n k₀).trans
      (by simp only [murphyStdColSpan_def, murphyColBasis_apply]))

/-- Applying `T_{sign}` to `J_l` yields the span of `∇^{Row}_{V,U}` for standard `n`-bitableaux
with `μ_1 > l`. -/
theorem map_signTwist_idealJ (k : Type*) [CommRing k] (n l : ℕ) :
    Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealJ k n l) =
      Submodule.span k { x | ∃ p : StdBitableau n,
        l < (YoungDiagram.ofPartition p.1).rowLen 0 ∧ x = murphyRow k p.toBitableau } := by
  rw [idealJ_eq_murphyStdColSpan, murphyStdColSpan_def, Submodule.map_span]
  refine congrArg (Submodule.span k) (Set.ext fun x ↦ ?_)
  simp only [Set.mem_image, Set.mem_ofPred, AlgEquiv.toLinearMap_apply]; constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; refine ⟨p.conjugate, ?_, ?_⟩
    · rwa [StdBitableau.conjugate_fst, rowLen_zero_ofPartition_conjugate]
    · rw [signTwist_murphyCol, StdBitableau.toBitableau_conjugate]
  · rintro ⟨q, hq, rfl⟩; refine ⟨murphyCol k q.conjugate.toBitableau, ⟨q.conjugate, ?_, rfl⟩, ?_⟩
    · rwa [StdBitableau.conjugate_fst, colLen_zero_ofPartition_conjugate]
    · rw [signTwist_murphyCol, ← StdBitableau.toBitableau_conjugate,
        StdBitableau.conjugate_conjugate]

/-- The sum `I_{k₀} + T_{sign}(J_l)` equals the span of `∇^{Row}_{V,U}` for standard
`n`-bitableaux satisfying `ℓ(μ) ≤ k₀` or `μ_1 > l`. -/
theorem idealI_sup_map_signTwist_idealJ (k : Type*) [CommRing k] (n k₀ l : ℕ) :
    idealI k n k₀ ⊔ Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealJ k n l) =
      Submodule.span k { x | ∃ p : StdBitableau n,
        ((YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀ ∨
          l < (YoungDiagram.ofPartition p.1).rowLen 0) ∧ x = murphyRow k p.toBitableau } := by
  rw [idealI_eq_murphyStdRowSpan, murphyStdRowSpan_def, map_signTwist_idealJ,
    ← Submodule.span_union]
  refine congrArg (Submodule.span k) (Set.ext fun x ↦ ?_)
  simp only [Set.mem_union, Set.mem_ofPred]
  exact ⟨fun h ↦ h.elim (fun ⟨p, hp, hx⟩ ↦ ⟨p, Or.inl hp, hx⟩)
      (fun ⟨p, hp, hx⟩ ↦ ⟨p, Or.inr hp, hx⟩),
    fun ⟨p, hp, hx⟩ ↦ hp.elim (fun h ↦ Or.inl ⟨p, h, hx⟩) (fun h ↦ Or.inr ⟨p, h, hx⟩)⟩

end SubfamilyBasesAndSignTwist

end Papers.arxiv_2507_22386
