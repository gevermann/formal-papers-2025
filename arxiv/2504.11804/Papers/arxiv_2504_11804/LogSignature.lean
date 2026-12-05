module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "Advanced
   MST3 Encryption scheme based on generalized Suzuki 2-groups", arXiv:2504.11804,
   https://arxiv.org/abs/2504.11804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Covers, Tame Logarithmic Signatures, Mixed-Radix Encoding, and Telescoping Products

This module formalizes covers, logarithmic signatures, tame (factorizable) logarithmic signatures,
little-endian mixed-radix indexing, and chained conjugation-telescoping identities for MST3-style
group-based cryptosystems, following Magliveras (1986), Lempken–Magliveras–van Trung–Wei (2009),
and Gennady Khalimov and Yevgen Kotukh, *Advanced MST3 Encryption scheme based on generalized
Suzuki 2-groups* (`arXiv:2504.11804`).

## Main definitions

* `Papers.arxiv_2504_11804.mixedRadixEncode`, `Papers.arxiv_2504_11804.mixedRadixDecode`,
  `Papers.arxiv_2504_11804.mixedRadixEquiv`: computable little-endian mixed-radix bijection
  `(∀ i : Fin s, Fin (r i)) ≃ Fin (∏ i : Fin s, r i)` matching Step 5 of the computational
  validation.
* `Papers.arxiv_2504_11804.Cover` and `Papers.arxiv_2504_11804.TameLogSignature`:
  multiplicative covers and factorizable logarithmic signatures over an arbitrary monoid `G`.
* `Papers.arxiv_2504_11804.AddCover` and `Papers.arxiv_2504_11804.TameAddLogSignature`:
  additive covers and factorizable logarithmic signatures over an additive commutative monoid `M`
  (used for $(F_q, +)$ in both the basic and proposed MST3 schemes).

## Main results

* `Papers.arxiv_2504_11804.mixedRadixEncode_three`: explicit mixed-radix identity
  `j₀ + r₀ * j₁ + r₀ * r₁ * j₂` for 3-block signatures.
* `Papers.arxiv_2504_11804.list_prod_conj_telescope`: single-block conjugation telescoping
  `∏ᵢ (tᵢ⁻¹ * cᵢ * tᵢ₊₁) = t₀⁻¹ * (∏ᵢ cᵢ) * tₛ`.
* `Papers.arxiv_2504_11804.chained_conj_telescope`: multi-block chained telescoping identity
  under `t_{s(w), w} = t_{0, w+1}`, yielding exact cancellation of internal blinding factors in
  MST3 decryption.
-/

public section

namespace Papers.arxiv_2504_11804

section MixedRadix

/-- Little-endian mixed-radix encoding of a multi-index `j : ∀ i : Fin s, Fin (r i)` into
`Fin (∏ i : Fin s, r i)`, mapping `(j₀, j₁, ...)` to `j₀ + r₀ * (j₁ + r₁ * (...))`. -/
@[expose]
public def mixedRadixEncode : {s : ℕ} → (r : Fin s → ℕ) → (∀ i : Fin s, Fin (r i)) →
    Fin (∏ i : Fin s, r i)
  | 0, _, _ => ⟨0, by simp⟩
  | s + 1, r, j =>
    let tail := mixedRadixEncode (fun i : Fin s => r i.succ) (fun i : Fin s => j i.succ)
    ⟨(j 0).1 + r 0 * tail.1, by
      rw [Fin.prod_univ_succ]
      have hj0 : (j 0).1 < r 0 := (j 0).2
      have htail : tail.1 + 1 ≤ ∏ i : Fin s, r i.succ := tail.2
      calc
        (j 0).1 + r 0 * tail.1 < r 0 + r 0 * tail.1 := Nat.add_lt_add_right hj0 _
        _ = r 0 * (tail.1 + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ r 0 * ∏ i : Fin s, r i.succ := Nat.mul_le_mul_left (r 0) htail⟩

/-- Little-endian mixed-radix decoding of `x : Fin (∏ i : Fin s, r i)` into a multi-index
`∀ i : Fin s, Fin (r i)`. -/
@[expose]
public def mixedRadixDecode : {s : ℕ} → (r : Fin s → ℕ) → Fin (∏ i : Fin s, r i) →
    ∀ i : Fin s, Fin (r i)
  | 0, _, _, i => i.elim0
  | s + 1, r, x, i =>
    have hprod : x.1 < r 0 * ∏ k : Fin s, r k.succ := by
      simpa [Fin.prod_univ_succ] using x.2
    have hr0 : 0 < r 0 := by
      by_contra h
      have h0 : r 0 = 0 := by omega
      rw [h0, Nat.zero_mul] at hprod
      exact Nat.not_lt_zero _ hprod
    Fin.cases
      ⟨x.1 % r 0, Nat.mod_lt _ hr0⟩
      (fun k => mixedRadixDecode (fun u : Fin s => r u.succ)
        ⟨x.1 / r 0, Nat.div_lt_of_lt_mul hprod⟩ k)
      i

/-- `mixedRadixDecode` is a left inverse of `mixedRadixEncode`. -/
public theorem mixedRadixDecode_encode :
    ∀ {s : ℕ} (r : Fin s → ℕ) (j : ∀ i : Fin s, Fin (r i)),
      mixedRadixDecode r (mixedRadixEncode r j) = j
  | 0, _, j => funext fun i => i.elim0
  | s + 1, r, j => by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [mixedRadixDecode, mixedRadixEncode]
      ext
      dsimp
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (j 0).2]
    · intro k
      have hr0 : 0 < r 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) (j 0).2
      have hdiv :
          (mixedRadixEncode r j).1 / r 0 =
            (mixedRadixEncode (fun u : Fin s => r u.succ) (fun u : Fin s => j u.succ)).1 := by
        change ((j 0).1 + r 0 * (mixedRadixEncode (fun u : Fin s => r u.succ)
            (fun u : Fin s => j u.succ)).1) / r 0 = _
        rw [Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt (j 0).2, Nat.zero_add]
      have hfin : (⟨(mixedRadixEncode r j).1 / r 0,
          by
            apply Nat.div_lt_of_lt_mul
            simpa [Fin.prod_univ_succ] using (mixedRadixEncode r j).2⟩ :
          Fin (∏ u : Fin s, r u.succ)) =
          mixedRadixEncode (fun u : Fin s => r u.succ) (fun u : Fin s => j u.succ) := by
        ext
        exact hdiv
      change mixedRadixDecode (fun u : Fin s => r u.succ)
        ⟨(mixedRadixEncode r j).1 / r 0, _⟩ k = j k.succ
      rw [hfin]
      exact congrFun (mixedRadixDecode_encode (fun u : Fin s => r u.succ)
        (fun u : Fin s => j u.succ)) k

/-- `mixedRadixEncode` is a left inverse of `mixedRadixDecode`. -/
public theorem mixedRadixEncode_decode :
    ∀ {s : ℕ} (r : Fin s → ℕ) (x : Fin (∏ i : Fin s, r i)),
      mixedRadixEncode r (mixedRadixDecode r x) = x
  | 0, r, x => by
    ext
    have hx : x.1 < 1 := by simpa using x.2
    have h0 : (mixedRadixEncode r (mixedRadixDecode r x)).1 = 0 := rfl
    omega
  | s + 1, r, x => by
    ext
    have hprod : x.1 < r 0 * ∏ k : Fin s, r k.succ := by
      simpa [Fin.prod_univ_succ] using x.2
    let q : Fin (∏ k : Fin s, r k.succ) :=
      ⟨x.1 / r 0, Nat.div_lt_of_lt_mul hprod⟩
    have ih := congrArg Fin.val (mixedRadixEncode_decode (fun u : Fin s => r u.succ) q)
    change x.1 % r 0 + r 0 * (mixedRadixEncode (fun u : Fin s => r u.succ)
      (mixedRadixDecode (fun u : Fin s => r u.succ) q)).1 = x.1
    rw [ih]
    exact Nat.mod_add_div x.1 (r 0)

/-- The canonical little-endian mixed-radix equivalence
`(∀ i : Fin s, Fin (r i)) ≃ Fin (∏ i : Fin s, r i)`. -/
@[expose]
public def mixedRadixEquiv {s : ℕ} (r : Fin s → ℕ) :
    (∀ i : Fin s, Fin (r i)) ≃ Fin (∏ i : Fin s, r i) where
  toFun := mixedRadixEncode r
  invFun := mixedRadixDecode r
  left_inv := mixedRadixDecode_encode r
  right_inv := mixedRadixEncode_decode r

/-- Explicit formula for 3-block little-endian mixed-radix encoding:
`(j₀, j₁, j₂) ↦ j₀ + r₀ * j₁ + r₀ * r₁ * j₂`, matching Step 5 of `arXiv:2504.11804`. -/
public theorem mixedRadixEncode_three (r : Fin 3 → ℕ) (j : ∀ i : Fin 3, Fin (r i)) :
    (mixedRadixEncode r j).1 =
      (j 0).1 + r 0 * (j 1).1 + r 0 * r 1 * (j 2).1 := by
  simp only [mixedRadixEncode]
  change (j 0).1 + r 0 * ((j 1).1 + r 1 * ((j 2).1 + r 2 * 0)) = _
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]

end MixedRadix

section CoversAndLogSignatures

/-- A multiplicative cover `α = [A₁, ..., Aₛ]` of type `(r₁, ..., rₛ)` in a monoid `G`
(`arXiv:2504.11804`, *BASIC APPROACH*). -/
@[ext]
public structure Cover (G : Type*) [Monoid G] where
  /-- Number of blocks `s`. -/
  len : ℕ
  /-- Block lengths `(r₁, ..., rₛ)` (the type of the cover). -/
  blockSize : Fin len → ℕ
  /-- Entries `a_{i, j} ∈ G` for block `i : Fin len` and index `j : Fin (blockSize i)`. -/
  entry : (i : Fin len) → Fin (blockSize i) → G

namespace Cover

variable {G : Type*} [Monoid G]

/-- Multi-index type `∏ᵢ Fin (rᵢ)` for a cover `α`. -/
public abbrev Index (α : Cover G) : Type := ∀ i : Fin α.len, Fin (α.blockSize i)

/-- Total domain size `∏ᵢ rᵢ` of a cover `α`. -/
public abbrev totalSize (α : Cover G) : ℕ := ∏ i : Fin α.len, α.blockSize i

/-- Ordered product evaluation `α'(j₁, ..., jₛ) = a_{1, j₁} · a_{2, j₂} · ⋯ · a_{s, jₛ}`. -/
@[expose]
public def eval (α : Cover G) (idx : α.Index) : G :=
  (List.ofFn fun i : Fin α.len => α.entry i (idx i)).prod

/-- Evaluation of a cover on a scalar index `R : Fin (∏ᵢ rᵢ)` via little-endian mixed-radix
decoding. -/
@[expose]
public def evalNat (α : Cover G) (R : Fin α.totalSize) : G :=
  α.eval (mixedRadixDecode α.blockSize R)

/-- A cover is a *logarithmic signature* of `G` if its ordered product evaluation is bijective. -/
@[expose]
public def IsLogSignature (α : Cover G) : Prop :=
  Function.Bijective α.eval

/-- `evalNat` is bijective iff `eval` is bijective. -/
public theorem isLogSignature_iff_bijective_evalNat (α : Cover G) :
    α.IsLogSignature ↔ Function.Bijective α.evalNat := by
  unfold IsLogSignature evalNat
  constructor
  · intro h
    exact h.comp (mixedRadixEquiv α.blockSize).symm.bijective
  · intro h
    have hcomp := h.comp (mixedRadixEquiv α.blockSize).bijective
    have heq : (fun idx => α.eval (mixedRadixDecode α.blockSize (mixedRadixEncode α.blockSize idx)))
        = α.eval := funext fun idx => congrArg α.eval (mixedRadixDecode_encode α.blockSize idx)
    exact heq ▸ hcomp

/-- Cardinality of the index space of a cover equals `α.totalSize`. -/
public theorem card_index (α : Cover G) : Fintype.card α.Index = α.totalSize := by
  simp [Index, totalSize, Fintype.card_pi]

end Cover

/-- A tame (explicitly factorizable) multiplicative logarithmic signature of a monoid `G`. -/
@[ext]
public structure TameLogSignature (G : Type*) [Monoid G] extends Cover G where
  /-- Explicit factorization algorithm `g ↦ (j₁, ..., jₛ)`. -/
  factor : G → (∀ i : Fin len, Fin (blockSize i))
  /-- Factorization produces a valid representation of `g`. -/
  eval_factor : ∀ g : G, toCover.eval (factor g) = g
  /-- Factorization recovers the unique multi-index of any product. -/
  factor_eval : ∀ idx : toCover.Index, factor (toCover.eval idx) = idx

namespace TameLogSignature

variable {G : Type*} [Monoid G]

/-- Every tame logarithmic signature is a logarithmic signature (bijective evaluation). -/
public theorem isLogSignature (β : TameLogSignature G) : β.toCover.IsLogSignature :=
  Function.bijective_iff_has_inverse.mpr ⟨β.factor, β.factor_eval, β.eval_factor⟩

/-- Scalar mixed-radix factorization `G → Fin (∏ᵢ rᵢ)`. -/
@[expose]
public def factorNat (β : TameLogSignature G) (g : G) : Fin β.toCover.totalSize :=
  mixedRadixEncode β.blockSize (β.factor g)

/-- `evalNat` and `factorNat` are mutually inverse. -/
public theorem evalNat_factorNat (β : TameLogSignature G) (g : G) :
    β.toCover.evalNat (β.factorNat g) = g := by
  unfold Cover.evalNat factorNat
  rw [mixedRadixDecode_encode, β.eval_factor]

/-- `factorNat` recovers the scalar index `R` from `evalNat R`. -/
public theorem factorNat_evalNat (β : TameLogSignature G) (R : Fin β.toCover.totalSize) :
    β.factorNat (β.toCover.evalNat R) = R := by
  unfold Cover.evalNat factorNat
  rw [β.factor_eval, mixedRadixEncode_decode]

end TameLogSignature

/-- An additive cover `β = [B₁, ..., Bₛ]` of type `(r₁, ..., rₛ)` in an additive monoid `M`
(modeling the coordinate-wise additive signatures over `(F_q, +)` in `arXiv:2504.11804`). -/
@[ext]
public structure AddCover (M : Type*) [AddCommMonoid M] where
  /-- Number of blocks `s`. -/
  len : ℕ
  /-- Block lengths `(r₁, ..., rₛ)`. -/
  blockSize : Fin len → ℕ
  /-- Entries `b_{i, j} ∈ M`. -/
  entry : (i : Fin len) → Fin (blockSize i) → M

namespace AddCover

variable {M : Type*} [AddCommMonoid M]

/-- Multi-index type `∏ᵢ Fin (rᵢ)` for an additive cover `β`. -/
public abbrev Index (β : AddCover M) : Type := ∀ i : Fin β.len, Fin (β.blockSize i)

/-- Total domain size `∏ᵢ rᵢ` of an additive cover `β`. -/
public abbrev totalSize (β : AddCover M) : ℕ := ∏ i : Fin β.len, β.blockSize i

/-- Sum evaluation `β(j₁, ..., jₛ) = ∑ᵢ b_{i, jᵢ}`. -/
@[expose]
public def eval (β : AddCover M) (idx : β.Index) : M :=
  (List.ofFn fun i : Fin β.len => β.entry i (idx i)).sum

/-- Equivalence between `List.ofFn` sum and `Finset.univ` sum for `AddCover.eval`. -/
public theorem eval_eq_sum (β : AddCover M) (idx : β.Index) :
    β.eval idx = ∑ i : Fin β.len, β.entry i (idx i) := by
  unfold eval
  rw [Fin.sum_ofFn]

/-- Scalar mixed-radix evaluation `Fin (∏ᵢ rᵢ) → M`. -/
@[expose]
public def evalNat (β : AddCover M) (R : Fin β.totalSize) : M :=
  β.eval (mixedRadixDecode β.blockSize R)

/-- An additive cover is a logarithmic signature of `(M, +)` iff its sum map is bijective. -/
@[expose]
public def IsAddLogSignature (β : AddCover M) : Prop :=
  Function.Bijective β.eval

/-- Cardinality of the index space equals `β.totalSize`. -/
public theorem card_index (β : AddCover M) : Fintype.card β.Index = β.totalSize := by
  simp [Index, totalSize, Fintype.card_pi]

end AddCover

/-- A tame (explicitly factorizable) additive logarithmic signature of `(M, +)`. -/
@[ext]
public structure TameAddLogSignature (M : Type*) [AddCommMonoid M] extends AddCover M where
  /-- Explicit factorization algorithm `m ↦ (j₁, ..., jₛ)`. -/
  factor : M → (∀ i : Fin len, Fin (blockSize i))
  /-- Factorization sums back to `m`. -/
  eval_factor : ∀ m : M, toAddCover.eval (factor m) = m
  /-- Factorization recovers the unique multi-index of any sum. -/
  factor_eval : ∀ idx : toAddCover.Index, factor (toAddCover.eval idx) = idx

namespace TameAddLogSignature

variable {M : Type*} [AddCommMonoid M]

/-- Every tame additive logarithmic signature is bijective. -/
public theorem isAddLogSignature (β : TameAddLogSignature M) : β.toAddCover.IsAddLogSignature :=
  Function.bijective_iff_has_inverse.mpr ⟨β.factor, β.factor_eval, β.eval_factor⟩

/-- Scalar mixed-radix factorization `M → Fin (∏ᵢ rᵢ)`. -/
@[expose]
public def factorNat (β : TameAddLogSignature M) (m : M) : Fin β.toAddCover.totalSize :=
  mixedRadixEncode β.blockSize (β.factor m)

/-- `evalNat (factorNat m) = m`. -/
public theorem evalNat_factorNat (β : TameAddLogSignature M) (m : M) :
    β.toAddCover.evalNat (β.factorNat m) = m := by
  unfold AddCover.evalNat factorNat
  rw [mixedRadixDecode_encode, β.eval_factor]

/-- `factorNat (evalNat R) = R`. -/
public theorem factorNat_evalNat (β : TameAddLogSignature M) (R : Fin β.toAddCover.totalSize) :
    β.factorNat (β.toAddCover.evalNat R) = R := by
  unfold AddCover.evalNat factorNat
  rw [β.factor_eval, mixedRadixEncode_decode]

/-- A finite additive monoid admitting a tame additive logarithmic signature has cardinality equal
to the product of the block sizes `∏ᵢ rᵢ`. -/
public theorem card_eq_totalSize [Fintype M] (β : TameAddLogSignature M) :
    Fintype.card M = β.toAddCover.totalSize := by
  let e : β.toAddCover.Index ≃ M :=
    { toFun := β.toAddCover.eval
      invFun := β.factor
      left_inv := β.factor_eval
      right_inv := β.eval_factor }
  rw [← Fintype.card_congr e, AddCover.card_index]

end TameAddLogSignature

end CoversAndLogSignatures

section Telescoping

variable {G : Type*} [Group G]

/-- Single-block conjugation telescoping:
`∏_{i=0}^{s-1} (tᵢ⁻¹ * cᵢ * tᵢ₊₁) = t₀⁻¹ * (∏_{i=0}^{s-1} cᵢ) * tₛ`. -/
public theorem list_prod_conj_telescope :
    ∀ {s : ℕ} (t : Fin (s + 1) → G) (c : Fin s → G),
      (List.ofFn fun i : Fin s => (t i.castSucc)⁻¹ * c i * t i.succ).prod =
        (t 0)⁻¹ * (List.ofFn c).prod * t (Fin.last s)
  | 0, t, c => by
    simp [Fin.last]
  | s + 1, t, c => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ (f := c), List.prod_cons]
    have ih := list_prod_conj_telescope (t := fun i => t i.succ) (c := fun i => c i.succ)
    have hcast : (fun i : Fin s => (t i.succ.castSucc)⁻¹ * c i.succ * t i.succ.succ) =
        (fun i : Fin s => (t i.castSucc.succ)⁻¹ * c i.succ * t i.succ.succ) := by
      funext i
      rw [Fin.succ_castSucc]
    rw [hcast, ih, Fin.succ_last]
    have h0 : (0 : Fin (s + 1)).castSucc = (0 : Fin (s + 2)) := rfl
    rw [h0]
    group

/-- Multi-block chained telescoping: given `m` consecutive blocks with `end_t w = start_t (w + 1)`,
the ordered product `∏_{w} (start_t w)⁻¹ * body w * end_t w` collapses to
`(start_t first)⁻¹ * (∏_{w} body w) * end_t last`. -/
public theorem list_prod_chain_telescope {ι : Type*} :
    ∀ (L : List ι) (hL : L ≠ []) (startT endT body : ι → G),
      L.IsChain (fun a b => endT a = startT b) →
      (L.map fun w => (startT w)⁻¹ * body w * endT w).prod =
        (startT (L.head hL))⁻¹ * (L.map body).prod * endT (L.getLast hL)
  | [], hL, _, _, _, _ => absurd rfl hL
  | [x], _, startT, endT, body, _ => by simp
  | x :: y :: rest, _, startT, endT, body, hchain => by
    rw [List.isChain_cons_cons] at hchain
    rcases hchain with ⟨hxy, hrest⟩
    have ih := list_prod_chain_telescope (y :: rest) (List.cons_ne_nil y rest)
      startT endT body hrest
    simp only [List.map_cons, List.prod_cons, List.head_cons,
      List.getLast_cons (List.cons_ne_nil y rest)] at ih ⊢
    rw [ih, hxy]
    group

omit [Group G] in
/-- Suffix chaining predicate on `(List.finRange l).drop k₀`: if `endT k = startT (k + 1)` for all
`k + 1 < l`, then `(List.finRange l).drop k₀` forms a valid chain. -/
public theorem isChain_drop_finRange {l : ℕ} (k₀ : ℕ) (startT endT : Fin l → G)
    (hchain : ∀ (k : ℕ) (hk : k + 1 < l), endT ⟨k, by omega⟩ = startT ⟨k + 1, hk⟩) :
    ((List.finRange l).drop k₀).IsChain (fun a b => endT a = startT b) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hlen : ((List.finRange l).drop k₀).length = l - k₀ := by simp
  have hi' : i + 1 < l - k₀ := by omega
  have hlt1 : k₀ + i < l := by omega
  have hlt2 : k₀ + (i + 1) < l := by omega
  simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk]
  have heq : k₀ + (i + 1) = (k₀ + i) + 1 := by omega
  have hfin : (⟨k₀ + (i + 1), hlt2⟩ : Fin l) = ⟨(k₀ + i) + 1, by omega⟩ := by
    ext
    exact heq
  rw [hfin]
  exact hchain (k₀ + i) (by omega)

/-- Multi-block chained telescoping specialized to the suffix `(List.finRange l).drop k₀`
(for `k₀ < l`), directly yielding
`t_{0, k₀} * (∏_{m=k₀}^{l-1} γ_m) * t_{s(l-1), l-1}⁻¹ = ∏_{m=k₀}^{l-1} body_m`. -/
public theorem suffix_chained_conj_cancel {l : ℕ} {k₀ : ℕ} (hk₀ : k₀ < l)
    (s : Fin l → ℕ)
    (t : (k : Fin l) → Fin (s k + 1) → G)
    (c : (k : Fin l) → Fin (s k) → G)
    (hchain : ∀ (k : ℕ) (hk : k + 1 < l),
      t ⟨k, by omega⟩ (Fin.last _) = t ⟨k + 1, hk⟩ 0) :
    let tail := (List.finRange l).drop k₀
    t ⟨k₀, hk₀⟩ 0 *
      (tail.map fun k =>
        (List.ofFn fun i : Fin (s k) => (t k i.castSucc)⁻¹ * c k i * t k i.succ).prod).prod *
      (t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹ =
      (tail.map fun k => (List.ofFn (c k)).prod).prod := by
  intro tail
  have hne : tail ≠ [] := by
    intro h
    have hlen : tail.length = 0 := by rw [h]; rfl
    simp [tail] at hlen
    omega
  have hmap :
      (tail.map fun k =>
        (List.ofFn fun i : Fin (s k) => (t k i.castSucc)⁻¹ * c k i * t k i.succ).prod) =
      (tail.map fun k =>
        (t k 0)⁻¹ * (List.ofFn (c k)).prod * t k (Fin.last _)) := by
    refine List.map_congr_left fun k _ => list_prod_conj_telescope (t k) (c k)
  rw [hmap]
  have htele := list_prod_chain_telescope tail hne
    (fun k => t k 0) (fun k => t k (Fin.last _)) (fun k => (List.ofFn (c k)).prod)
    (isChain_drop_finRange k₀ (fun k => t k 0) (fun k => t k (Fin.last _)) hchain)
  have hhead : tail.head hne = ⟨k₀, hk₀⟩ := by
    rw [List.head_eq_getElem_zero]
    simp [tail]
  have hlast : tail.getLast hne = ⟨l - 1, by omega⟩ := by
    rw [List.getLast_eq_getElem]
    simp only [tail, List.getElem_drop, List.getElem_finRange, List.length_drop,
      List.length_finRange]
    ext
    dsimp
    omega
  rw [htele, hhead, hlast]
  group

end Telescoping

end Papers.arxiv_2504_11804
