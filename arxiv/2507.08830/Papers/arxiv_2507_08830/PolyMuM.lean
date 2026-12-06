module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Tyagi, "Multiplicative Modular Nim
   (MuM)", arXiv:2507.08830 (v1), https://arxiv.org/abs/2507.08830. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.FieldTheory.Finite.Extension

/-!
# Polynomial Multiplicative Modular Nim (Poly-MuM) over $\mathbb{F}_{p^n}$

This module formalizes Section 6 ("Extension to Polynomial Fields: A Model for $\mathbb{F}_{p^n}$")
of Satyam Tyagi, *"Multiplicative Modular Nim (MuM)"* (`arXiv:2507.08830v1`) in Lean with
standard axioms, on Mathlib's canonical finite-field quotient carrier `AdjoinRoot I`
(`(ZMod p)[X] ⧸ Ideal.span {I}`):

1. **Base-$p$ Polynomial-Integer Bijection and Unbounded Representation**:
   - `polyOfNat`, `natOfCoords`, and base-$p$ digit round-trip identities (`natOfCoords_lt`,
     `natOfCoords_div_mod`, `natOfCoords_digits_eq`).
   - Unbounded base-$p$ encoding `rawPolyOfNat` and `rawFieldOfHeap`, together with agreement
     theorems `rawPolyOfNat_eq_polyOfNat` and `rawFieldOfHeap_eq_fieldOfHeap` below $p^n$.
   - `heapOfField`, `fieldOfHeap`, round-trip theorems `fieldOfHeap_heapOfField` and
     `heapOfField_fieldOfHeap`, zero characterization `heapOfField_eq_zero_iff`, and the explicit
     equivalence `canonicalHeapEquiv : (AdjoinRoot I)ˣ ≃ {h : ℕ // 1 ≤ h ∧ h < p ^ I.natDegree}`
     mapping `1` to `1` (`canonicalHeapEquiv_one`, `one_lt_canonicalHeapEquiv_of_ne_one`).
2. **Poly-MuM Game Digraphs and Consolidation**:
   - `CanonicalHeap`, `PolyMuMPos`, `polyProd`, `polyMuMSubDigraph`, `IsPolyStranded`,
     `two_le_card_of_isPolyStranded`, `polyMuMFullDigraph` (turn-consuming consolidation), and
     `polyMuMCompoundDigraph` (compound consolidation), together with reverse well-foundedness
     (`polyMuMSubDigraph_wellFounded_flip`, `polyMuMFullDigraph_wellFounded_flip`,
     `polyMuMCompoundDigraph_wellFounded_flip`).
3. **Winning/Losing Strategy, Kernel Characterization, and Consolidation Counterexamples**:
   - `poly_winning_to_losing`, `poly_losing_to_winning`, and the Berge kernel characterizations
     `isPPosition_polyMuMCompoundDigraph_iff` and `isNPosition_polyMuMCompoundDigraph_iff` for
     `polyMuMCompoundDigraph`.
   - Concrete counterexamples `erratum_poly_two_two_isPPosition` and
     `erratum_poly_two_five_isNPosition` in $\mathbb{F}_{2^3}$, and the universal disproof
     `not_isPPosition_polyMuMFullDigraph_iff_polyProd_eq_one` showing that standalone
     turn-consuming consolidation breaks the unit-product P-position characterization.
4. **Concrete $\mathbb{F}_{2^3}$ and AES $\mathbb{F}_{2^8}$ Realizations**:
   - `gf8Poly`, `irreducible_gf8Poly`, the synonym-move witness `synonym_move_gf8` ($9 \to 2$
     in $\mathbb{F}_{2^3}$), and complete 7-row verification `table_gf8_inverses`.
   - `aesPoly`, `irreducible_aesPoly`, `card_adjoinRoot_aesPoly` (`256` elements), and
     `aes_polyMuM_nonvacuity` witnessing a non-degenerate winning move to a losing position in the
     AES field using the multiplicative inverse pair `83` (`0x53`) and `202` (`0xCA`).

## Main declarations

- `polyOfNat`, `natOfCoords`, `natOfCoords_lt`, `natOfCoords_div_mod`, `natOfCoords_digits_eq`
- `rawPolyOfNat`, `rawFieldOfHeap`, `rawPolyOfNat_eq_polyOfNat`, `rawFieldOfHeap_eq_fieldOfHeap`
- `heapOfField`, `fieldOfHeap`, `fieldOfHeap_heapOfField`, `heapOfField_fieldOfHeap`,
  `heapOfField_eq_zero_iff`, `canonicalHeapEquiv`, `canonicalHeapEquiv_one`,
  `one_lt_canonicalHeapEquiv_of_ne_one`
- `CanonicalHeap`, `PolyMuMPos`, `polyProd`, `polyMuMSubDigraph`, `polyMuMSubDigraph_adj`,
  `IsPolyStranded`, `isPolyStranded_iff`, `two_le_card_of_isPolyStranded`,
  `polyMuMFullDigraph`, `polyMuMFullDigraph_adj`, `polyMuMCompoundDigraph`,
  `polyMuMCompoundDigraph_adj`
- `poly_winning_to_losing`, `poly_losing_to_winning`, `isPPosition_polyMuMCompoundDigraph_iff`,
  `isNPosition_polyMuMCompoundDigraph_iff`
- `erratum_poly_two_two_isPPosition`, `erratum_poly_two_five_isNPosition`,
  `not_isPPosition_polyMuMFullDigraph_iff_polyProd_eq_one`
- `gf8Poly`, `irreducible_gf8Poly`, `synonym_move_gf8`, `table_gf8_inverses`
- `aesPoly`, `irreducible_aesPoly`, `card_adjoinRoot_aesPoly`, `aes_polyMuM_nonvacuity`

## Source correspondence

- `myarticle.tex`:
  - Section 6: extension to $\mathbb{F}_{p^n}$.
  - Subsection 6.2: `rawPolyOfNat`, `rawFieldOfHeap`,
    `rawPolyOfNat_eq_polyOfNat`, `rawFieldOfHeap_eq_fieldOfHeap`, and `synonym_move_gf8`.
  - Subsection 6.3 ("The Canonical Heap Model for Poly-MuM", Definition 6.1): `CanonicalHeap`,
    `PolyMuMPos`, `polyProd`, `polyMuMSubDigraph`, `canonicalHeapEquiv`.
  - Subsection 6.4: `poly_winning_to_losing`, `poly_losing_to_winning`, `IsPolyStranded`,
    `polyMuMCompoundDigraph`, `isPPosition_polyMuMCompoundDigraph_iff`, counterexamples
    `erratum_poly_two_two_isPPosition`, `erratum_poly_two_five_isNPosition`, and universal disproof
    `not_isPPosition_polyMuMFullDigraph_iff_polyProd_eq_one`.
  - Subsection 6.5 and Table 2: `gf8Poly`, `irreducible_gf8Poly`,
    `table_gf8_inverses`, `aesPoly`, `irreducible_aesPoly`, `card_adjoinRoot_aesPoly`, and
    `aes_polyMuM_nonvacuity`.

## Formalization Notes

In Subsection 6.4 of `arXiv:2507.08830v1`, the consolidation rule for a stranded Poly-MuM position
replaces all heaps by the single consolidated heap $H_{\mathrm{new}} = C(P_{\mathrm{field}})$ and
states that a winning move is then guaranteed. If consolidation is modeled as a standalone
turn-consuming move (`polyMuMFullDigraph`, `H ↦ {C(P_field)}`), the unit-product characterization of
P-positions fails (`not_isPPosition_polyMuMFullDigraph_iff_polyProd_eq_one`): in
$\mathbb{F}_{2^3} \cong \mathbb{F}_2[x]/(x^3 + x + 1)$, the position `[2, 2]` has product
$x^2 \neq 1$ yet every option (`[1, 2]` and `[4]`) is an N-position, so `[2, 2]` is a P-position
(`erratum_poly_two_two_isPPosition`); consequently `[2, 5]` has product $x(x^2 + 1) = 1$ yet moves
to `[2, 2]`, so `[2, 5]` is an N-position (`erratum_poly_two_five_isNPosition`). Interpreting
consolidation as a compound move that replaces a stranded position with a single heap strictly
smaller than $C(P_{\mathrm{field}})$ (`polyMuMCompoundDigraph`) restores the exact equivalence
between P-positions and unit product (`isPPosition_polyMuMCompoundDigraph_iff`).
-/

namespace Papers.arxiv_2507_08830

public section

open Function Polynomial

/-! ### 1. Base-$p$ Polynomial-Integer Bijection -/

/-- Encode a natural number `h` as a degree-`< n` polynomial over `ZMod p` using its base-`p`
digits `h / p ^ i % p`. -/
@[expose] noncomputable def polyOfNat (p n h : ℕ) : Polynomial (ZMod p) :=
  ∑ i : Fin n, Polynomial.C ((h / p ^ i.val % p : ℕ) : ZMod p) * Polynomial.X ^ i.val

/-- Decode a length-`n` vector of `ZMod p` coordinates into a natural number via base-`p`
place values. -/
@[expose] def natOfCoords (p n : ℕ) (c : Fin n → ZMod p) : ℕ :=
  ∑ i : Fin n, (c i).val * p ^ i.val

/-- Every `n`-digit base-`p` number `natOfCoords p n c` is strictly less than `p ^ n` when
`1 < p`. -/
theorem natOfCoords_lt {p : ℕ} (hp : 1 < p) :
    ∀ (n : ℕ) (c : Fin n → ZMod p), natOfCoords p n c < p ^ n
  | 0, _ => by simp [natOfCoords]
  | n + 1, c => by
    have hne : NeZero p := ⟨by omega⟩
    rw [natOfCoords, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have htail :
        (∑ i : Fin n, (c i.succ).val * (p * p ^ i.val)) =
          p * natOfCoords p n (fun i ↦ c i.succ) := by
      rw [natOfCoords, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [htail]
    have h0 : (c 0).val < p := ZMod.val_lt (c 0)
    have hrec : natOfCoords p n (fun i ↦ c i.succ) + 1 ≤ p ^ n :=
      natOfCoords_lt hp n (fun i ↦ c i.succ)
    calc (c 0).val + p * natOfCoords p n (fun i ↦ c i.succ)
      _ < p + p * natOfCoords p n (fun i ↦ c i.succ) := Nat.add_lt_add_right h0 _
      _ = p * (natOfCoords p n (fun i ↦ c i.succ) + 1) := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_left p hrec

/-- Extracting the `j`-th base-`p` digit `(natOfCoords p n c / p ^ j.val) % p` recovers
`(c j).val` whenever `0 < p`. -/
theorem natOfCoords_div_mod {p : ℕ} (hp : 0 < p) :
    ∀ (n : ℕ) (c : Fin n → ZMod p) (j : Fin n),
      (natOfCoords p n c / p ^ j.val) % p = (c j).val
  | 0, _, j => Fin.elim0 j
  | n + 1, c, j => by
    have hne : NeZero p := ⟨by omega⟩
    let M : ℕ := natOfCoords p n (fun i ↦ c i.succ)
    have hdecomp : natOfCoords p (n + 1) c = (c 0).val + p * M := by
      rw [natOfCoords, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', M, natOfCoords,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdecomp]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (ZMod.val_lt (c 0))
    · intro k
      simp only [Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt (ZMod.val_lt (c 0)), zero_add]
      exact natOfCoords_div_mod hp n (fun i ↦ c i.succ) k

/-- Reconstructing a natural number `h < p ^ n` from its base-`p` digits recovers `h`. -/
theorem natOfCoords_digits_eq {p : ℕ} (hp : 0 < p) :
    ∀ (n h : ℕ), h < p ^ n → ∑ i : Fin n, (h / p ^ i.val % p) * p ^ i.val = h
  | 0, h, hh => by
    have hh0 : h = 0 := by simpa using hh
    subst hh0
    simp
  | n + 1, h, hh => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have hdiv_lt : h / p < p ^ n := by
      rw [pow_succ'] at hh
      exact Nat.div_lt_of_lt_mul hh
    have htail :
        (∑ i : Fin n, (h / (p * p ^ i.val) % p) * (p * p ^ i.val)) =
          (∑ i : Fin n, ((h / p) / p ^ i.val % p) * p ^ i.val) * p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Nat.div_div_eq_div_mul]
      ring
    rw [htail, natOfCoords_digits_eq hp n (h / p) hdiv_lt, mul_comm (h / p) p]
    exact Nat.mod_add_div h p

/-- Canonical natural-number representative of an element `s : AdjoinRoot I` via the power basis
of `AdjoinRoot I` over `ZMod p`. -/
@[expose]
noncomputable def heapOfField {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p)) (hI : I ≠ 0)
    (s : AdjoinRoot I) : ℕ :=
  natOfCoords p I.natDegree ((AdjoinRoot.powerBasisAux hI).repr s)

/-- Field element in `AdjoinRoot I` corresponding to the base-`p` polynomial of `h : ℕ`. -/
@[expose] noncomputable def fieldOfHeap (p : ℕ) (I : Polynomial (ZMod p)) (h : ℕ) : AdjoinRoot I :=
  AdjoinRoot.mk I (polyOfNat p I.natDegree h)

/-- Unbounded base-`p` polynomial encoding of a natural number `h : ℕ` via its base-`p` digits
`Nat.digits p h`. -/
noncomputable def rawPolyOfNat (p h : ℕ) : Polynomial (ZMod p) :=
  ∑ i : Fin (Nat.digits p h).length,
    Polynomial.C (((Nat.digits p h)[i] : ℕ) : ZMod p) * Polynomial.X ^ i.val

/-- Unbounded field element in `AdjoinRoot I` obtained by reducing `rawPolyOfNat p h` modulo
`I`. -/
noncomputable def rawFieldOfHeap (p : ℕ) (I : Polynomial (ZMod p)) (h : ℕ) : AdjoinRoot I :=
  AdjoinRoot.mk I (rawPolyOfNat p h)

private lemma getElem_digits_eq {p : ℕ} (hp : 1 < p) :
    ∀ (i h : ℕ) (hi : i < (Nat.digits p h).length), (Nat.digits p h)[i] = h / p ^ i % p
  | 0, h, hi => by
    have hpos : 0 < h := by
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · simp at hi
      · exact hpos
    have hdef := Nat.digits_def' hp hpos
    have hget : (Nat.digits p h)[0] = h % p := by
      have hopt := congrArg (fun l : List ℕ ↦ l[0]?) hdef
      rw [List.getElem?_eq_getElem hi, List.getElem?_cons_zero] at hopt
      exact Option.some.inj hopt
    simpa only [pow_zero, Nat.div_one] using hget
  | i + 1, h, hi => by
    have hpos : 0 < h := by
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · simp at hi
      · exact hpos
    have hdef := Nat.digits_def' hp hpos
    have hi' : i < (Nat.digits p (h / p)).length := by
      rw [hdef, List.length_cons] at hi
      omega
    have hget : (Nat.digits p h)[i + 1] = (Nat.digits p (h / p))[i] := by
      have hopt := congrArg (fun l : List ℕ ↦ l[i + 1]?) hdef
      rw [List.getElem?_eq_getElem hi, List.getElem?_cons_succ,
        List.getElem?_eq_getElem hi'] at hopt
      exact Option.some.inj hopt
    rw [hget, getElem_digits_eq hp i (h / p) hi', Nat.div_div_eq_div_mul, pow_succ']

/-- For any `h < p ^ n` with `1 < p`, the unbounded base-`p` polynomial `rawPolyOfNat p h`
agrees with the fixed-length encoding `polyOfNat p n h`. -/
theorem rawPolyOfNat_eq_polyOfNat {p n h : ℕ} (hp : 1 < p) (hh : h < p ^ n) :
    rawPolyOfNat p h = polyOfNat p n h := by
  have hlen : (Nat.digits p h).length ≤ n := (Nat.digits_length_le_iff hp h).mpr hh
  have hlt_len : h < p ^ (Nat.digits p h).length := (Nat.digits_length_le_iff hp h).mp le_rfl
  let f : ℕ → Polynomial (ZMod p) :=
    fun i ↦ Polynomial.C ((h / p ^ i % p : ℕ) : ZMod p) * Polynomial.X ^ i
  have hraw : rawPolyOfNat p h = ∑ i ∈ Finset.range (Nat.digits p h).length, f i := by
    rw [rawPolyOfNat]
    have hcongr :
        (∑ i : Fin (Nat.digits p h).length,
          Polynomial.C (((Nat.digits p h)[i] : ℕ) : ZMod p) * Polynomial.X ^ i.val) =
        ∑ i : Fin (Nat.digits p h).length, f i.val := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Polynomial.C (((Nat.digits p h)[i.val] : ℕ) : ZMod p) * Polynomial.X ^ i.val = f i.val
      rw [getElem_digits_eq hp i.val h i.isLt]
    rw [hcongr]
    exact Fin.sum_univ_eq_sum_range f (Nat.digits p h).length
  have hpoly : polyOfNat p n h = ∑ i ∈ Finset.range n, f i := by
    rw [polyOfNat]
    exact Fin.sum_univ_eq_sum_range f n
  rw [hraw, hpoly]
  refine Finset.sum_subset (Finset.range_mono hlen) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  have hpow_le : p ^ (Nat.digits p h).length ≤ p ^ i :=
    Nat.pow_le_pow_right (by omega) hi
  have hdiv : h / p ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt_len hpow_le)
  simp [f, hdiv]

/-- For any `h < p ^ I.natDegree` with `1 < p`, the unbounded field-element map
`rawFieldOfHeap p I h` agrees with the canonical heap map `fieldOfHeap p I h`. -/
theorem rawFieldOfHeap_eq_fieldOfHeap {p h : ℕ} (hp : 1 < p) (I : Polynomial (ZMod p))
    (hh : h < p ^ I.natDegree) : rawFieldOfHeap p I h = fieldOfHeap p I h := by
  rw [rawFieldOfHeap, fieldOfHeap, rawPolyOfNat_eq_polyOfNat hp hh]

private lemma mk_C_mul_X_pow {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p)) (hI : I ≠ 0)
    (a : ZMod p) (i : Fin I.natDegree) :
    AdjoinRoot.mk I (Polynomial.C a * Polynomial.X ^ i.val) =
      a • AdjoinRoot.powerBasisAux hI i := by
  rw [map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, Algebra.smul_def,
    AdjoinRoot.algebraMap_eq]
  congr 1
  simp [AdjoinRoot.powerBasisAux]

/-- Mapping a field element `s : AdjoinRoot I` to its canonical integer `heapOfField I hI s`
and back via `fieldOfHeap` recovers `s`. -/
@[simp]
theorem fieldOfHeap_heapOfField {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p)) (hI : I ≠ 0)
    (s : AdjoinRoot I) : fieldOfHeap p I (heapOfField I hI s) = s := by
  let b := AdjoinRoot.powerBasisAux hI
  let c := b.repr s
  rw [fieldOfHeap, polyOfNat, map_sum]
  have hterm :
      (∑ i : Fin I.natDegree,
        AdjoinRoot.mk I
          (Polynomial.C ((heapOfField I hI s / p ^ i.val % p : ℕ) : ZMod p) *
            Polynomial.X ^ i.val)) =
      ∑ i : Fin I.natDegree, c i • b i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mk_C_mul_X_pow I hI _ i]
    have hdig : heapOfField I hI s / p ^ i.val % p = (c i).val :=
      natOfCoords_div_mod (Fact.out : p.Prime).pos I.natDegree c i
    rw [hdig, ZMod.natCast_zmod_val]
  rw [hterm]
  exact b.sum_repr s

/-- Mapping a natural number `h < p ^ I.natDegree` to `AdjoinRoot I` via `fieldOfHeap` and back
via `heapOfField` recovers `h`. -/
theorem heapOfField_fieldOfHeap {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p)) (hI : I ≠ 0)
    {h : ℕ} (hh : h < p ^ I.natDegree) : heapOfField I hI (fieldOfHeap p I h) = h := by
  let b := AdjoinRoot.powerBasisAux hI
  have hrepr :
      b.repr (fieldOfHeap p I h) =
        ∑ i : Fin I.natDegree,
          ((h / p ^ i.val % p : ℕ) : ZMod p) • Finsupp.single i (1 : ZMod p) := by
    rw [fieldOfHeap, polyOfNat, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mk_C_mul_X_pow I hI _ i, map_smul, Module.Basis.repr_self]
  rw [heapOfField, natOfCoords]
  have hsum :
      (∑ j : Fin I.natDegree, (b.repr (fieldOfHeap p I h) j).val * p ^ j.val) =
        ∑ j : Fin I.natDegree, (h / p ^ j.val % p) * p ^ j.val := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord :
        b.repr (fieldOfHeap p I h) j = ((h / p ^ j.val % p : ℕ) : ZMod p) := by
      rw [hrepr]
      simp [Finsupp.single_apply]
    rw [hcoord, ZMod.val_natCast_of_lt (Nat.mod_lt _ (Fact.out : p.Prime).pos)]
  rw [hsum]
  exact natOfCoords_digits_eq (Fact.out : p.Prime).pos I.natDegree h hh

/-- For `h < p ^ I.natDegree`, `fieldOfHeap p I h = 0` holds if and only if `h = 0`. -/
theorem heapOfField_eq_zero_iff {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p)) (hI : I ≠ 0)
    {h : ℕ} (hh : h < p ^ I.natDegree) : fieldOfHeap p I h = 0 ↔ h = 0 := by
  constructor
  · intro hzero
    have h1 := congr_arg (heapOfField I hI) hzero
    rw [heapOfField_fieldOfHeap I hI hh] at h1
    simpa [heapOfField, natOfCoords] using h1
  · rintro rfl
    simp [fieldOfHeap, polyOfNat]

/-- Explicit equivalence between the unit group `(AdjoinRoot I)ˣ` of the finite field
`AdjoinRoot I` and canonical integer heaps `{h : ℕ // 1 ≤ h ∧ h < p ^ I.natDegree}`. -/
@[expose] noncomputable def canonicalHeapEquiv {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) :
    (AdjoinRoot I)ˣ ≃ {h : ℕ // 1 ≤ h ∧ h < p ^ I.natDegree} where
  toFun u :=
    let hI : I ≠ 0 := (Fact.out : Irreducible I).ne_zero
    let h := heapOfField I hI (u : AdjoinRoot I)
    have hlt : h < p ^ I.natDegree :=
      natOfCoords_lt (Fact.out : p.Prime).one_lt I.natDegree _
    have hne0 : h ≠ 0 := by
      intro hz
      have hpow_pos : 0 < p ^ I.natDegree :=
        zero_lt_one.trans (one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne')
      have hu0 : (u : AdjoinRoot I) = 0 := by
        calc (u : AdjoinRoot I)
          _ = fieldOfHeap p I h := (fieldOfHeap_heapOfField I hI u).symm
          _ = fieldOfHeap p I 0 := by rw [hz]
          _ = 0 := (heapOfField_eq_zero_iff I hI hpow_pos).mpr rfl
      exact u.ne_zero hu0
    ⟨h, Nat.one_le_iff_ne_zero.mpr hne0, hlt⟩
  invFun h :=
    let hI : I ≠ 0 := (Fact.out : Irreducible I).ne_zero
    have hne0 : fieldOfHeap p I h.1 ≠ 0 := by
      rw [ne_eq, heapOfField_eq_zero_iff I hI h.2.2]
      omega
    Units.mk0 (fieldOfHeap p I h.1) hne0
  left_inv u := by
    ext
    exact fieldOfHeap_heapOfField I (Fact.out : Irreducible I).ne_zero u
  right_inv h :=
    Subtype.ext (heapOfField_fieldOfHeap I (Fact.out : Irreducible I).ne_zero h.2.2)

@[simp]
theorem coe_canonicalHeapEquiv_symm {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree)
    (h : {h : ℕ // 1 ≤ h ∧ h < p ^ I.natDegree}) :
    ((canonicalHeapEquiv I hn).symm h : AdjoinRoot I) = fieldOfHeap p I h.1 :=
  rfl

/-- Helper lemma identifying `canonicalHeapEquiv I hn u` when `(u : AdjoinRoot I)` equals
`fieldOfHeap p I h`. -/
theorem canonicalHeapEquiv_eq_of_eq_fieldOfHeap {p : ℕ} [Fact p.Prime]
    (I : Polynomial (ZMod p)) [Fact (Irreducible I)] (hn : 0 < I.natDegree)
    {u : (AdjoinRoot I)ˣ} {h : ℕ} (h1 : 1 ≤ h) (hlt : h < p ^ I.natDegree)
    (hu : (u : AdjoinRoot I) = fieldOfHeap p I h) :
    canonicalHeapEquiv I hn u = ⟨h, h1, hlt⟩ := by
  rw [← (canonicalHeapEquiv I hn).eq_symm_apply]
  ext
  exact hu

/-- The multiplicative identity `1 : (AdjoinRoot I)ˣ` corresponds to canonical heap `1`. -/
@[simp]
theorem canonicalHeapEquiv_one {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) :
    (canonicalHeapEquiv I hn 1).1 = 1 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hlt : 1 < p ^ I.natDegree := one_lt_pow₀ hp1 hn.ne'
  have hpoly : polyOfNat p I.natDegree 1 = 1 := by
    rw [polyOfNat, Finset.sum_eq_single (⟨0, hn⟩ : Fin I.natDegree)]
    · simp [Nat.mod_eq_of_lt hp1]
    · intro i _ hi
      have hipos : 0 < i.val := Nat.pos_of_ne_zero fun hz ↦ hi (Fin.ext hz)
      have hgt : 1 < p ^ i.val := one_lt_pow₀ hp1 hipos.ne'
      rw [Nat.div_eq_of_lt hgt, Nat.zero_mod, Nat.cast_zero, map_zero, zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_univ (⟨0, hn⟩ : Fin I.natDegree))).elim
  have h1 : ((1 : (AdjoinRoot I)ˣ) : AdjoinRoot I) = fieldOfHeap p I 1 := by
    rw [Units.val_one, fieldOfHeap, hpoly, map_one]
  exact congr_arg Subtype.val
    (canonicalHeapEquiv_eq_of_eq_fieldOfHeap I hn le_rfl hlt h1)

/-- Any canonical heap with underlying value `1` maps under `(canonicalHeapEquiv I hn).symm` to
`1 : (AdjoinRoot I)ˣ`. -/
theorem canonicalHeapEquiv_symm_eq_one {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree)
    {h : {h : ℕ // 1 ≤ h ∧ h < p ^ I.natDegree}} (hh : h.1 = 1) :
    (canonicalHeapEquiv I hn).symm h = 1 := by
  apply (canonicalHeapEquiv I hn).injective
  rw [(canonicalHeapEquiv I hn).apply_symm_apply]
  exact Subtype.ext (hh.trans (canonicalHeapEquiv_one I hn).symm)

/-- Every non-identity unit `u ≠ 1` in `(AdjoinRoot I)ˣ` maps to a canonical heap strictly
greater than `1`. -/
theorem one_lt_canonicalHeapEquiv_of_ne_one {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) {u : (AdjoinRoot I)ˣ} (hu : u ≠ 1) :
    1 < (canonicalHeapEquiv I hn u).1 := by
  have hle : 1 ≤ (canonicalHeapEquiv I hn u).1 := (canonicalHeapEquiv I hn u).2.1
  refine lt_of_le_of_ne hle ?_
  intro h1
  apply hu
  have hsub : canonicalHeapEquiv I hn u = canonicalHeapEquiv I hn 1 :=
    Subtype.ext (h1.symm.trans (canonicalHeapEquiv_one I hn).symm)
  exact (canonicalHeapEquiv I hn).injective hsub

/-! ### 2. Poly-MuM Game Digraphs and Consolidation -/

/-- A canonical integer heap in `{1, ..., p ^ n - 1}` representing a nonzero element of
$\mathbb{F}_{p^n}$. -/
abbrev CanonicalHeap (p n : ℕ) := {h : ℕ // 1 ≤ h ∧ h < p ^ n}

/-- A Poly-MuM game position, represented as a multiset of canonical integer heaps. -/
abbrev PolyMuMPos (p n : ℕ) := Multiset (CanonicalHeap p n)

/-- The field-element product of a Poly-MuM position `H` in `(AdjoinRoot I)ˣ`. -/
noncomputable def polyProd {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) (H : PolyMuMPos p I.natDegree) :
    (AdjoinRoot I)ˣ :=
  (H.map (fun h ↦ (canonicalHeapEquiv I hn).symm h)).prod

@[simp]
theorem polyProd_zero {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) :
    polyProd I hn 0 = 1 := by
  simp [polyProd]

@[simp]
theorem polyProd_cons {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) (h : CanonicalHeap p I.natDegree)
    (H : PolyMuMPos p I.natDegree) :
    polyProd I hn (h ::ₘ H) = (canonicalHeapEquiv I hn).symm h * polyProd I hn H := by
  simp [polyProd]

@[simp]
theorem polyProd_singleton {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) (h : CanonicalHeap p I.natDegree) :
    polyProd I hn {h} = (canonicalHeapEquiv I hn).symm h := by
  simp [polyProd]

/-- The single-heap reduction digraph of Poly-MuM: a legal move replaces a heap `h ∈ H` with
any canonical heap `h'` strictly smaller than `h`. -/
def polyMuMSubDigraph (p n : ℕ) : Digraph (PolyMuMPos p n) where
  Adj H H' := ∃ h ∈ H, ∃ h' : CanonicalHeap p n, h'.1 < h.1 ∧ H' = h' ::ₘ (H.erase h)

/-- Adjacency characterization for `polyMuMSubDigraph`. -/
@[simp]
theorem polyMuMSubDigraph_adj {p n : ℕ} {H H' : PolyMuMPos p n} :
    (polyMuMSubDigraph p n).Adj H H' ↔
      ∃ h ∈ H, ∃ h' : CanonicalHeap p n, h'.1 < h.1 ∧ H' = h' ::ₘ (H.erase h) :=
  Iff.rfl

private lemma sum_lt_of_sub_adj {p n : ℕ} {H H' : PolyMuMPos p n}
    (hadj : (polyMuMSubDigraph p n).Adj H H') :
    (H'.map Subtype.val).sum < (H.map Subtype.val).sum := by
  rcases hadj with ⟨h, hh, h', hlt, rfl⟩
  have hcons : h ::ₘ H.erase h = H := Multiset.cons_erase hh
  have hsum : (H.map Subtype.val).sum = h.1 + ((H.erase h).map Subtype.val).sum := by
    conv_lhs => rw [← hcons]
    simp
  rw [Multiset.map_cons, Multiset.sum_cons, hsum]
  exact Nat.add_lt_add_right hlt _

/-- Reverse adjacency in `polyMuMSubDigraph p n` is well-founded, since every move strictly
decreases the sum of heap sizes. -/
theorem polyMuMSubDigraph_wellFounded_flip (p n : ℕ) :
    WellFounded (flip (polyMuMSubDigraph p n).Adj) :=
  Digraph.wellFounded_flip_of_measure sum_lt_of_sub_adj

/-- A Poly-MuM position `H` is *stranded* if its field product is not `1`, every heap is
strictly below `p ^ I.natDegree - 1`, and no single-heap reduction reaches field product `1`. -/
def IsPolyStranded {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) (H : PolyMuMPos p I.natDegree) : Prop :=
  polyProd I hn H ≠ 1 ∧
    (∀ h ∈ H, h.1 < p ^ I.natDegree - 1) ∧
    (∀ H', (polyMuMSubDigraph p I.natDegree).Adj H H' → polyProd I hn H' ≠ 1)

/-- Characterization of `IsPolyStranded`. -/
theorem isPolyStranded_iff {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) (H : PolyMuMPos p I.natDegree) :
    IsPolyStranded I hn H ↔
      polyProd I hn H ≠ 1 ∧
        (∀ h ∈ H, h.1 < p ^ I.natDegree - 1) ∧
        (∀ H', (polyMuMSubDigraph p I.natDegree).Adj H H' → polyProd I hn H' ≠ 1) :=
  Iff.rfl

/-- Every stranded Poly-MuM position has at least two heaps: the empty position has product `1`,
and any non-unit single heap `{h}` has `1 < h.1` and can reduce directly to `{1}`. -/
theorem two_le_card_of_isPolyStranded {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) {H : PolyMuMPos p I.natDegree}
    (hH : IsPolyStranded I hn H) : 2 ≤ H.card := by
  by_contra hlt
  have hcases : H.card = 0 ∨ H.card = 1 := by omega
  rcases hcases with h0 | h1
  · rw [Multiset.card_eq_zero] at h0
    subst h0
    exact hH.1 (polyProd_zero I hn)
  · obtain ⟨h, rfl⟩ := Multiset.card_eq_one.mp h1
    have hu : (canonicalHeapEquiv I hn).symm h ≠ 1 := by
      simpa using hH.1
    have hgt1 : 1 < h.1 := by
      have hgt := one_lt_canonicalHeapEquiv_of_ne_one I hn hu
      simpa using hgt
    have hlt_pow : 1 < p ^ I.natDegree := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
    let oneHeap : CanonicalHeap p I.natDegree := ⟨1, le_rfl, hlt_pow⟩
    have hadj : (polyMuMSubDigraph p I.natDegree).Adj {h} {oneHeap} := by
      refine ⟨h, Multiset.mem_singleton_self h, oneHeap, hgt1, ?_⟩
      simp
    have hprod1 : polyProd I hn {oneHeap} = 1 := by
      rw [polyProd_singleton]
      exact canonicalHeapEquiv_symm_eq_one I hn rfl
    exact hH.2.2 {oneHeap} hadj hprod1

/-- The turn-consuming consolidation Poly-MuM digraph: from a stranded position `H`, a player may
consolidate all heaps into the single heap `{canonicalHeapEquiv I hn (polyProd I hn H)}`. -/
def polyMuMFullDigraph {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) : Digraph (PolyMuMPos p I.natDegree) where
  Adj H H' :=
    (polyMuMSubDigraph p I.natDegree).Adj H H' ∨
      (IsPolyStranded I hn H ∧ H' = {canonicalHeapEquiv I hn (polyProd I hn H)})

/-- Adjacency characterization for `polyMuMFullDigraph`. -/
@[simp]
theorem polyMuMFullDigraph_adj {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) {H H' : PolyMuMPos p I.natDegree} :
    (polyMuMFullDigraph I hn).Adj H H' ↔
      (polyMuMSubDigraph p I.natDegree).Adj H H' ∨
        (IsPolyStranded I hn H ∧ H' = {canonicalHeapEquiv I hn (polyProd I hn H)}) :=
  Iff.rfl

/-- The repaired compound-consolidation Poly-MuM digraph: from a stranded position `H`, a player
consolidates all heaps into `H_new = canonicalHeapEquiv I hn (polyProd I hn H)` and reduces
`H_new` in the same turn to a canonical heap `h' < H_new`. -/
def polyMuMCompoundDigraph {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) : Digraph (PolyMuMPos p I.natDegree) where
  Adj H H' :=
    (polyMuMSubDigraph p I.natDegree).Adj H H' ∨
      (IsPolyStranded I hn H ∧
        ∃ h' : CanonicalHeap p I.natDegree,
          h'.1 < (canonicalHeapEquiv I hn (polyProd I hn H)).1 ∧ H' = {h'})

/-- Adjacency characterization for `polyMuMCompoundDigraph`. -/
@[simp]
theorem polyMuMCompoundDigraph_adj {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) {H H' : PolyMuMPos p I.natDegree} :
    (polyMuMCompoundDigraph I hn).Adj H H' ↔
      (polyMuMSubDigraph p I.natDegree).Adj H H' ∨
        (IsPolyStranded I hn H ∧
          ∃ h' : CanonicalHeap p I.natDegree,
            h'.1 < (canonicalHeapEquiv I hn (polyProd I hn H)).1 ∧ H' = {h'}) :=
  Iff.rfl

private lemma lex_lt_of_sub_or_singleton {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) {H H' : PolyMuMPos p I.natDegree}
    (hstep : (polyMuMSubDigraph p I.natDegree).Adj H H' ∨
      (IsPolyStranded I hn H ∧ ∃ x : CanonicalHeap p I.natDegree, H' = {x})) :
    Prod.Lex (· < ·) (· < ·)
      (H'.card, (H'.map Subtype.val).sum) (H.card, (H.map Subtype.val).sum) := by
  rcases hstep with hsub | ⟨hstr, x, rfl⟩
  · have hcard : H'.card = H.card := by
      rcases hsub with ⟨h, hh, h', _, rfl⟩
      rw [Multiset.card_cons, Multiset.card_erase_add_one hh]
    rw [hcard]
    exact Prod.Lex.right _ (sum_lt_of_sub_adj hsub)
  · have h2 : 2 ≤ H.card := two_le_card_of_isPolyStranded I hn hstr
    have hlt : ({x} : PolyMuMPos p I.natDegree).card < H.card := by
      rw [Multiset.card_singleton]
      omega
    exact Prod.Lex.left _ _ hlt

/-- Reverse adjacency in `polyMuMFullDigraph I hn` is well-founded via the lexicographic
potential `(H.card, (H.map Subtype.val).sum)`. -/
theorem polyMuMFullDigraph_wellFounded_flip {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) :
    WellFounded (flip (polyMuMFullDigraph I hn).Adj) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
      (fun H : PolyMuMPos p I.natDegree ↦ (H.card, (H.map Subtype.val).sum)))
    ?_ (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  rintro H' H (hsub | ⟨hstr, rfl⟩)
  · exact lex_lt_of_sub_or_singleton I hn (Or.inl hsub)
  · exact lex_lt_of_sub_or_singleton I hn (Or.inr ⟨hstr, _, rfl⟩)

/-- Reverse adjacency in `polyMuMCompoundDigraph I hn` is well-founded via the lexicographic
potential `(H.card, (H.map Subtype.val).sum)`. -/
theorem polyMuMCompoundDigraph_wellFounded_flip {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) :
    WellFounded (flip (polyMuMCompoundDigraph I hn).Adj) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
      (fun H : PolyMuMPos p I.natDegree ↦ (H.card, (H.map Subtype.val).sum)))
    ?_ (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  rintro H' H (hsub | ⟨hstr, x, _, rfl⟩)
  · exact lex_lt_of_sub_or_singleton I hn (Or.inl hsub)
  · exact lex_lt_of_sub_or_singleton I hn (Or.inr ⟨hstr, x, rfl⟩)

/-! ### 3. Winning-to-Losing, Losing-to-Winning, and Kernel Characterization -/

/-- **Winning-to-Losing Strategy:** If `polyProd I hn H ≠ 1` and some heap `h ∈ H` satisfies
`p ^ I.natDegree - 1 ≤ h.1`, then replacing `h` with
`k = canonicalHeapEquiv I hn ((canonicalHeapEquiv I hn).symm h * (polyProd I hn H)⁻¹)` is a legal
reduction in `polyMuMSubDigraph` reaching a position with `polyProd = 1`. -/
theorem poly_winning_to_losing {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) {H : PolyMuMPos p I.natDegree}
    (hprod : polyProd I hn H ≠ 1) (hlarge : ∃ h ∈ H, p ^ I.natDegree - 1 ≤ h.1) :
    ∃ h ∈ H, ∃ k : CanonicalHeap p I.natDegree,
      k = canonicalHeapEquiv I hn ((canonicalHeapEquiv I hn).symm h * (polyProd I hn H)⁻¹) ∧
      k.1 < h.1 ∧
      (polyMuMSubDigraph p I.natDegree).Adj H (k ::ₘ (H.erase h)) ∧
      polyProd I hn (k ::ₘ (H.erase h)) = 1 := by
  rcases hlarge with ⟨h, hh, hle⟩
  let u : (AdjoinRoot I)ˣ := (canonicalHeapEquiv I hn).symm h
  let P : (AdjoinRoot I)ˣ := polyProd I hn H
  let k : CanonicalHeap p I.natDegree := canonicalHeapEquiv I hn (u * P⁻¹)
  have hkne : k ≠ h := by
    intro heq
    have heq' : u * P⁻¹ = u := by
      have := congr_arg (canonicalHeapEquiv I hn).symm heq
      simpa [k, u] using this
    have hPinv : P⁻¹ = 1 := by simpa using heq'
    exact hprod (inv_eq_one.mp hPinv)
  have hk_lt_pow : k.1 < p ^ I.natDegree := k.2.2
  have hk_le_h : k.1 ≤ h.1 := by omega
  have hk_lt_h : k.1 < h.1 := lt_of_le_of_ne hk_le_h fun hval ↦ hkne (Subtype.ext hval)
  have hadj : (polyMuMSubDigraph p I.natDegree).Adj H (k ::ₘ (H.erase h)) :=
    ⟨h, hh, k, hk_lt_h, rfl⟩
  have hprod_new : polyProd I hn (k ::ₘ (H.erase h)) = 1 := by
    rw [polyProd_cons]
    have hsymm : (canonicalHeapEquiv I hn).symm k = u * P⁻¹ :=
      (canonicalHeapEquiv I hn).symm_apply_apply _
    have hH : P = u * polyProd I hn (H.erase h) := by
      change polyProd I hn H = (canonicalHeapEquiv I hn).symm h * polyProd I hn (H.erase h)
      conv_lhs => rw [← Multiset.cons_erase hh, polyProd_cons]
    rw [hsymm, hH]
    simp [mul_comm, mul_left_comm]
  exact ⟨h, hh, k, rfl, hk_lt_h, hadj, hprod_new⟩

/-- **Losing-to-Winning Strategy (SubDigraph):** If `polyProd I hn H = 1`, every move in
`polyMuMSubDigraph` reaches a position with `polyProd ≠ 1`. -/
theorem poly_losing_to_winning_sub {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) {H H' : PolyMuMPos p I.natDegree}
    (hprod : polyProd I hn H = 1) (hadj : (polyMuMSubDigraph p I.natDegree).Adj H H') :
    polyProd I hn H' ≠ 1 := by
  rcases hadj with ⟨h, hh, h', hlt, rfl⟩
  intro hprod'
  have hH : polyProd I hn H = (canonicalHeapEquiv I hn).symm h * polyProd I hn (H.erase h) := by
    conv_lhs => rw [← Multiset.cons_erase hh, polyProd_cons]
  rw [polyProd_cons] at hprod'
  have heq : (canonicalHeapEquiv I hn).symm h' = (canonicalHeapEquiv I hn).symm h :=
    mul_right_cancel (hprod'.trans (hprod.symm.trans hH))
  have hh' : h' = h := (canonicalHeapEquiv I hn).symm.injective heq
  rw [hh'] at hlt
  exact lt_irrefl _ hlt

/-- **Losing-to-Winning Strategy (FullDigraph):** If `polyProd I hn H = 1`, every move in
`polyMuMFullDigraph` reaches a position with `polyProd ≠ 1`. -/
theorem poly_losing_to_winning_full {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) {H H' : PolyMuMPos p I.natDegree}
    (hprod : polyProd I hn H = 1) (hadj : (polyMuMFullDigraph I hn).Adj H H') :
    polyProd I hn H' ≠ 1 := by
  rcases hadj with hsub | ⟨hstr, _⟩
  · exact poly_losing_to_winning_sub I hn hprod hsub
  · exact (hstr.1 hprod).elim

/-- **Losing-to-Winning Strategy (CompoundDigraph):** If `polyProd I hn H = 1`, every move in
`polyMuMCompoundDigraph` reaches a position with `polyProd ≠ 1`. -/
theorem poly_losing_to_winning_compound {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) {H H' : PolyMuMPos p I.natDegree}
    (hprod : polyProd I hn H = 1) (hadj : (polyMuMCompoundDigraph I hn).Adj H H') :
    polyProd I hn H' ≠ 1 := by
  rcases hadj with hsub | ⟨hstr, _⟩
  · exact poly_losing_to_winning_sub I hn hprod hsub
  · exact (hstr.1 hprod).elim

/-- **Losing-to-Winning Strategy:** If `polyProd I hn H = 1`, every move in
`polyMuMSubDigraph`, `polyMuMFullDigraph`, and `polyMuMCompoundDigraph` reaches a position with
`polyProd ≠ 1`. -/
theorem poly_losing_to_winning {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p))
    [Fact (Irreducible I)] (hn : 0 < I.natDegree) {H H' : PolyMuMPos p I.natDegree}
    (hprod : polyProd I hn H = 1) :
    ((polyMuMSubDigraph p I.natDegree).Adj H H' → polyProd I hn H' ≠ 1) ∧
    ((polyMuMFullDigraph I hn).Adj H H' → polyProd I hn H' ≠ 1) ∧
    ((polyMuMCompoundDigraph I hn).Adj H H' → polyProd I hn H' ≠ 1) :=
  ⟨poly_losing_to_winning_sub I hn hprod,
   poly_losing_to_winning_full I hn hprod,
   poly_losing_to_winning_compound I hn hprod⟩

/-- **Main Poly-MuM Kernel Theorem:** Under compound consolidation (`polyMuMCompoundDigraph`), a
position `H` is a P-position if and only if its field product equals `1`. -/
theorem isPPosition_polyMuMCompoundDigraph_iff {p : ℕ} [Fact p.Prime]
    (I : Polynomial (ZMod p)) [Fact (Irreducible I)] (hn : 0 < I.natDegree)
    (H : PolyMuMPos p I.natDegree) :
    (polyMuMCompoundDigraph I hn).IsPPosition
      (polyMuMCompoundDigraph_wellFounded_flip I hn) H ↔ polyProd I hn H = 1 := by
  refine Digraph.isPPosition_iff_of_kernel
    (polyMuMCompoundDigraph_wellFounded_flip I hn)
    (K := fun X ↦ polyProd I hn X = 1) ?_ ?_ H
  · intro X Y hX hXY
    exact poly_losing_to_winning_compound I hn hX hXY
  · intro X hX
    by_cases hlarge : ∃ h ∈ X, p ^ I.natDegree - 1 ≤ h.1
    · obtain ⟨h, hh, k, _, _, hadj, hprod'⟩ := poly_winning_to_losing I hn hX hlarge
      exact ⟨k ::ₘ (X.erase h), Or.inl hadj, hprod'⟩
    · push Not at hlarge
      by_cases hsub : ∃ Y, (polyMuMSubDigraph p I.natDegree).Adj X Y ∧ polyProd I hn Y = 1
      · obtain ⟨Y, hadj, hprodY⟩ := hsub
        exact ⟨Y, Or.inl hadj, hprodY⟩
      · push Not at hsub
        have hstr : IsPolyStranded I hn X := ⟨hX, hlarge, hsub⟩
        have hlt_pow : 1 < p ^ I.natDegree := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
        let oneHeap : CanonicalHeap p I.natDegree := ⟨1, le_rfl, hlt_pow⟩
        have hgt1 : 1 < (canonicalHeapEquiv I hn (polyProd I hn X)).1 :=
          one_lt_canonicalHeapEquiv_of_ne_one I hn hX
        have hadj : (polyMuMCompoundDigraph I hn).Adj X {oneHeap} :=
          Or.inr ⟨hstr, oneHeap, hgt1, rfl⟩
        have hprod1 : polyProd I hn {oneHeap} = 1 := by
          rw [polyProd_singleton]
          exact canonicalHeapEquiv_symm_eq_one I hn rfl
        exact ⟨{oneHeap}, hadj, hprod1⟩

/-- Under compound consolidation (`polyMuMCompoundDigraph`), a position `H` is an N-position if
and only if its field product does not equal `1`. -/
theorem isNPosition_polyMuMCompoundDigraph_iff {p : ℕ} [Fact p.Prime]
    (I : Polynomial (ZMod p)) [Fact (Irreducible I)] (hn : 0 < I.natDegree)
    (H : PolyMuMPos p I.natDegree) :
    (polyMuMCompoundDigraph I hn).IsNPosition
      (polyMuMCompoundDigraph_wellFounded_flip I hn) H ↔ polyProd I hn H ≠ 1 := by
  rw [Digraph.isNPosition_iff_not_isPPosition, isPPosition_polyMuMCompoundDigraph_iff]

/-! ### 4. Concrete $\mathbb{F}_{2^3}$ and AES $\mathbb{F}_{2^8}$ Realizations -/

private lemma zmod2_poly_two : (2 : (ZMod 2)[X]) = 0 := by
  have hz : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat Polynomial.C 2, hz, map_zero]

private lemma zmod2_poly_three : (3 : (ZMod 2)[X]) = 1 := by
  have hz : (3 : ZMod 2) = 1 := by decide
  rw [← map_ofNat Polynomial.C 3, hz, map_one]

private lemma zmod2_poly_four : (4 : (ZMod 2)[X]) = 0 := by
  have hz : (4 : ZMod 2) = 0 := by decide
  rw [← map_ofNat Polynomial.C 4, hz, map_zero]

private lemma irreducible_of_isCoprime_X_pow_sub_X {f : (ZMod 2)[X]}
    (hdeg : 0 < f.natDegree)
    (hcop : ∀ d : ℕ, 1 ≤ d → d ≤ f.natDegree / 2 → IsCoprime f (X ^ 2 ^ d - X)) :
    Irreducible f := by
  have hf0 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg
  have hnu : ¬ IsUnit f := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  by_contra hirr
  rw [irreducible_iff, not_and_or] at hirr
  rcases hirr with hunit | hfac
  · exact hunit hnu
  · push Not at hfac
    obtain ⟨a, b, hab, hau, hbu⟩ := hfac
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf0)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf0)
    have hadeg : 0 < a.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr
        (lt_of_le_of_ne (Polynomial.zero_le_degree_iff.mpr ha0)
          (fun h ↦ hau (Polynomial.isUnit_iff_degree_eq_zero.mpr h.symm)))
    have hbdeg : 0 < b.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr
        (lt_of_le_of_ne (Polynomial.zero_le_degree_iff.mpr hb0)
          (fun h ↦ hbu (Polynomial.isUnit_iff_degree_eq_zero.mpr h.symm)))
    have hsum : a.natDegree + b.natDegree = f.natDegree := by
      rw [hab, Polynomial.natDegree_mul ha0 hb0]
    have hex : ∃ c : (ZMod 2)[X], c ∣ f ∧ 0 < c.natDegree ∧ c.natDegree ≤ f.natDegree / 2 := by
      by_cases ha_le : a.natDegree ≤ f.natDegree / 2
      · exact ⟨a, ⟨b, hab⟩, hadeg, ha_le⟩
      · exact ⟨b, ⟨a, hab.trans (mul_comm a b)⟩, hbdeg, by omega⟩
    rcases hex with ⟨c, hcf, hcpos, hcle⟩
    have hc0 : c ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hcpos
    have hcu : ¬ IsUnit c := fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨r, hr_irr, hrc⟩ := WfDvdMonoid.exists_irreducible_factor hcu hc0
    have hrf : r ∣ f := hrc.trans hcf
    have hrpos : 1 ≤ r.natDegree := hr_irr.natDegree_pos
    have hrle : r.natDegree ≤ f.natDegree / 2 :=
      (Polynomial.natDegree_le_of_dvd hrc hc0).trans hcle
    have hrdvd : r ∣ X ^ 2 ^ r.natDegree - X := by
      have hdvd := hr_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
      simpa using hdvd
    exact hr_irr.not_isUnit ((hcop r.natDegree hrpos hrle).isUnit_of_dvd' hrf hrdvd)

/-- The irreducible polynomial $x^3 + x + 1 \in \mathbb{F}_2[x]$ defining $\mathbb{F}_{2^3}$. -/
noncomputable def gf8Poly : Polynomial (ZMod 2) :=
  X ^ 3 + X + 1

@[simp]
theorem natDegree_gf8Poly : gf8Poly.natDegree = 3 := by
  rw [gf8Poly]
  compute_degree!

theorem natDegree_gf8Poly_pos : 0 < gf8Poly.natDegree := by
  simp

/-- $x^3 + x + 1$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_gf8Poly : Irreducible gf8Poly := by
  refine irreducible_of_isCoprime_X_pow_sub_X natDegree_gf8Poly_pos fun d hd1 hd2 ↦ ?_
  rw [natDegree_gf8Poly] at hd2
  have hd : d = 1 := by omega
  subst hd
  refine ⟨1, X + 1, ?_⟩
  rw [gf8Poly]
  ring_nf
  simp only [zmod2_poly_two, mul_zero, add_zero]

scoped instance instFactIrreducibleGf8Poly : Fact (Irreducible gf8Poly) :=
  ⟨irreducible_gf8Poly⟩

/-- Canonical heap constructor in $\mathbb{F}_{2^3}$. -/
def gf8Heap (n : ℕ) (h1 : 1 ≤ n := by decide)
    (hlt : n < 2 ^ gf8Poly.natDegree := by rw [natDegree_gf8Poly]; decide) :
    CanonicalHeap 2 gf8Poly.natDegree :=
  ⟨n, h1, hlt⟩

/-- Unit in `(AdjoinRoot gf8Poly)ˣ` corresponding to canonical heap `n`. -/
noncomputable def gf8Unit (n : ℕ) (h1 : 1 ≤ n := by decide)
    (hlt : n < 2 ^ gf8Poly.natDegree := by rw [natDegree_gf8Poly]; decide) :
    (AdjoinRoot gf8Poly)ˣ :=
  (canonicalHeapEquiv gf8Poly natDegree_gf8Poly_pos).symm (gf8Heap n h1 hlt)

private lemma gf8_two_eq_zero : (2 : AdjoinRoot gf8Poly) = 0 := by
  have hz : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (AdjoinRoot.of gf8Poly) 2, hz, map_zero]

private lemma gf8_root_cubed :
    (AdjoinRoot.root gf8Poly) ^ 3 = AdjoinRoot.root gf8Poly + 1 := by
  have hzero : AdjoinRoot.mk gf8Poly (X ^ 3 + X + 1) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_add, map_pow, AdjoinRoot.mk_X, map_one] at hzero
  have h2 : (AdjoinRoot.root gf8Poly + 1) + (AdjoinRoot.root gf8Poly + 1) = 0 := by
    calc (AdjoinRoot.root gf8Poly + 1) + (AdjoinRoot.root gf8Poly + 1)
      _ = 2 * (AdjoinRoot.root gf8Poly + 1) := by ring
      _ = 0 * (AdjoinRoot.root gf8Poly + 1) := by rw [gf8_two_eq_zero]
      _ = 0 := zero_mul _
  calc (AdjoinRoot.root gf8Poly) ^ 3
    _ = AdjoinRoot.root gf8Poly ^ 3 + 0 := (add_zero _).symm
    _ = AdjoinRoot.root gf8Poly ^ 3 +
          ((AdjoinRoot.root gf8Poly + 1) + (AdjoinRoot.root gf8Poly + 1)) := by rw [h2]
    _ = (AdjoinRoot.root gf8Poly ^ 3 + AdjoinRoot.root gf8Poly + 1) +
          (AdjoinRoot.root gf8Poly + 1) := by ring
    _ = 0 + (AdjoinRoot.root gf8Poly + 1) := by rw [hzero]
    _ = AdjoinRoot.root gf8Poly + 1 := zero_add _

/-- **Synonym-Move Example in $\mathbb{F}_{2^3}$:** Under the unbounded base-2 representation
modulo $I(x) = x^3 + x + 1$, both $h = 9$ ($x^3 + 1$) and $h' = 2$ ($x$) map to the same field
element $x = \mathrm{root}(I)$, showing that naive integer reduction $9 \to 2$ leaves the field
element unchanged. -/
theorem synonym_move_gf8 :
    rawPolyOfNat 2 9 = X ^ 3 + 1 ∧
      rawPolyOfNat 2 2 = X ∧
      rawFieldOfHeap 2 gf8Poly 9 = AdjoinRoot.root gf8Poly ∧
      rawFieldOfHeap 2 gf8Poly 2 = AdjoinRoot.root gf8Poly ∧
      rawFieldOfHeap 2 gf8Poly 9 = rawFieldOfHeap 2 gf8Poly 2 := by
  have hp9 : rawPolyOfNat 2 9 = X ^ 3 + 1 := by
    rw [rawPolyOfNat_eq_polyOfNat (n := 4) (by decide) (by decide), polyOfNat, Fin.sum_univ_four]
    norm_num
    ring
  have hp2 : rawPolyOfNat 2 2 = X := by
    rw [rawPolyOfNat_eq_polyOfNat (n := 2) (by decide) (by decide), polyOfNat, Fin.sum_univ_two]
    norm_num
  have hf9 : rawFieldOfHeap 2 gf8Poly 9 = AdjoinRoot.root gf8Poly := by
    rw [rawFieldOfHeap, hp9, map_add, map_pow, AdjoinRoot.mk_X, map_one, gf8_root_cubed]
    calc (AdjoinRoot.root gf8Poly + 1) + 1
      _ = AdjoinRoot.root gf8Poly + 2 := by ring
      _ = AdjoinRoot.root gf8Poly + 0 := by rw [gf8_two_eq_zero]
      _ = AdjoinRoot.root gf8Poly := add_zero _
  have hf2 : rawFieldOfHeap 2 gf8Poly 2 = AdjoinRoot.root gf8Poly := by
    rw [rawFieldOfHeap, hp2, AdjoinRoot.mk_X]
  exact ⟨hp9, hp2, hf9, hf2, hf9.trans hf2.symm⟩

private lemma gf8_root_powers :
    let α := AdjoinRoot.root gf8Poly
    α ^ 4 = α ^ 2 + α ∧
    α ^ 5 = α ^ 2 + α + 1 ∧
    α ^ 6 = α ^ 2 + 1 ∧
    α ^ 7 = 1 := by
  intro α
  have h2 : ∀ x : AdjoinRoot gf8Poly, x + x = 0 := by
    intro x
    calc x + x
      _ = 2 * x := by ring
      _ = 0 * x := by rw [gf8_two_eq_zero]
      _ = 0 := zero_mul x
  have h3 : α ^ 3 = α + 1 := gf8_root_cubed
  have h4 : α ^ 4 = α ^ 2 + α := by
    calc α ^ 4
      _ = α * α ^ 3 := by ring
      _ = α * (α + 1) := by rw [h3]
      _ = α ^ 2 + α := by ring
  have h5 : α ^ 5 = α ^ 2 + α + 1 := by
    calc α ^ 5
      _ = α * α ^ 4 := by ring
      _ = α * (α ^ 2 + α) := by rw [h4]
      _ = α ^ 3 + α ^ 2 := by ring
      _ = (α + 1) + α ^ 2 := by rw [h3]
      _ = α ^ 2 + α + 1 := by ring
  have h6 : α ^ 6 = α ^ 2 + 1 := by
    calc α ^ 6
      _ = α * α ^ 5 := by ring
      _ = α * (α ^ 2 + α + 1) := by rw [h5]
      _ = α ^ 3 + α ^ 2 + α := by ring
      _ = (α + 1) + α ^ 2 + α := by rw [h3]
      _ = α ^ 2 + 1 + (α + α) := by ring
      _ = α ^ 2 + 1 := by rw [h2 α, add_zero]
  have h7 : α ^ 7 = 1 := by
    calc α ^ 7
      _ = α * α ^ 6 := by ring
      _ = α * (α ^ 2 + 1) := by rw [h6]
      _ = α ^ 3 + α := by ring
      _ = (α + 1) + α := by rw [h3]
      _ = 1 + (α + α) := by ring
      _ = 1 := by rw [h2 α, add_zero]
  exact ⟨h4, h5, h6, h7⟩

private lemma gf8_fieldOfHeap_formula (h : ℕ) :
    fieldOfHeap 2 gf8Poly h =
      AdjoinRoot.of gf8Poly ((h % 2 : ℕ) : ZMod 2) +
      AdjoinRoot.of gf8Poly ((h / 2 % 2 : ℕ) : ZMod 2) * AdjoinRoot.root gf8Poly +
      AdjoinRoot.of gf8Poly ((h / 4 % 2 : ℕ) : ZMod 2) * (AdjoinRoot.root gf8Poly) ^ 2 := by
  rw [fieldOfHeap, polyOfNat, natDegree_gf8Poly, Fin.sum_univ_three]
  simp [add_assoc]

private lemma gf8_fieldOfHeap_vals :
    let α := AdjoinRoot.root gf8Poly
    fieldOfHeap 2 gf8Poly 1 = 1 ∧
    fieldOfHeap 2 gf8Poly 2 = α ∧
    fieldOfHeap 2 gf8Poly 3 = α + 1 ∧
    fieldOfHeap 2 gf8Poly 4 = α ^ 2 ∧
    fieldOfHeap 2 gf8Poly 5 = α ^ 2 + 1 ∧
    fieldOfHeap 2 gf8Poly 6 = α ^ 2 + α ∧
    fieldOfHeap 2 gf8Poly 7 = α ^ 2 + α + 1 := by
  intro α
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gf8_fieldOfHeap_formula]; norm_num
  · rw [gf8_fieldOfHeap_formula]; norm_num; ring
  · rw [gf8_fieldOfHeap_formula]; norm_num; ring
  · rw [gf8_fieldOfHeap_formula]; norm_num; ring
  · rw [gf8_fieldOfHeap_formula]; norm_num; ring
  · rw [gf8_fieldOfHeap_formula]; norm_num; ring
  · rw [gf8_fieldOfHeap_formula]; norm_num; ring

private lemma gf8Unit_coe_eq {n : ℕ} (hn1 : 1 ≤ n) (hnlt : n < 2 ^ gf8Poly.natDegree) :
    (gf8Unit n hn1 hnlt : AdjoinRoot gf8Poly) = fieldOfHeap 2 gf8Poly n :=
  rfl

private lemma gf8Unit_inv_eq {a b : ℕ} (ha1 : 1 ≤ a) (halt : a < 2 ^ gf8Poly.natDegree)
    (hb1 : 1 ≤ b) (hblt : b < 2 ^ gf8Poly.natDegree)
    (hmul : fieldOfHeap 2 gf8Poly a * fieldOfHeap 2 gf8Poly b = 1) :
    canonicalHeapEquiv gf8Poly natDegree_gf8Poly_pos (gf8Unit a ha1 halt)⁻¹ =
      gf8Heap b hb1 hblt := by
  rw [← (canonicalHeapEquiv gf8Poly natDegree_gf8Poly_pos).eq_symm_apply]
  apply inv_eq_of_mul_eq_one_right
  ext
  simp only [Units.val_mul, Units.val_one, gf8Unit_coe_eq, coe_canonicalHeapEquiv_symm]
  exact hmul

/-- Complete verification of all 7 rows of the multiplicative inverse table in
$\mathbb{F}_{2^3} \cong \mathbb{F}_2[x]/(x^3 + x + 1)$ (`1 ↔ 1`, `2 ↔ 5`, `4 ↔ 7`, `3 ↔ 6`,
together with powers of $x$: $x^0 = x^7 = 1$, $x^1 \leftrightarrow x^6$, $x^2 \leftrightarrow x^5$,
$x^3 \leftrightarrow x^4$). -/
theorem table_gf8_inverses :
    let α := AdjoinRoot.root gf8Poly
    let hn := natDegree_gf8Poly_pos
    -- Row 1: 1 (int 1, x^0 or x^7) ↔ 1 (int 1, x^0 or x^7)
    ((gf8Unit 1 : AdjoinRoot gf8Poly) = 1 ∧
      α ^ 0 = 1 ∧ α ^ 7 = 1 ∧
      canonicalHeapEquiv gf8Poly hn (gf8Unit 1)⁻¹ = gf8Heap 1 ∧
      (1 : AdjoinRoot gf8Poly) * 1 = 1) ∧
    -- Row 2: x (int 2, x^1) ↔ x^2 + 1 (int 5, x^6)
    ((gf8Unit 2 : AdjoinRoot gf8Poly) = α ∧
      (gf8Unit 5 : AdjoinRoot gf8Poly) = α ^ 2 + 1 ∧
      (gf8Unit 5 : AdjoinRoot gf8Poly) = α ^ 6 ∧
      canonicalHeapEquiv gf8Poly hn (gf8Unit 2)⁻¹ = gf8Heap 5 ∧
      α ^ 1 * α ^ 6 = 1) ∧
    -- Row 3: x^2 (int 4, x^2) ↔ x^2 + x + 1 (int 7, x^5)
    ((gf8Unit 4 : AdjoinRoot gf8Poly) = α ^ 2 ∧
      (gf8Unit 7 : AdjoinRoot gf8Poly) = α ^ 2 + α + 1 ∧
      (gf8Unit 7 : AdjoinRoot gf8Poly) = α ^ 5 ∧
      canonicalHeapEquiv gf8Poly hn (gf8Unit 4)⁻¹ = gf8Heap 7 ∧
      α ^ 2 * α ^ 5 = 1) ∧
    -- Row 4: x + 1 (int 3, x^3) ↔ x^2 + x (int 6, x^4)
    ((gf8Unit 3 : AdjoinRoot gf8Poly) = α + 1 ∧
      (gf8Unit 3 : AdjoinRoot gf8Poly) = α ^ 3 ∧
      (gf8Unit 6 : AdjoinRoot gf8Poly) = α ^ 2 + α ∧
      (gf8Unit 6 : AdjoinRoot gf8Poly) = α ^ 4 ∧
      canonicalHeapEquiv gf8Poly hn (gf8Unit 3)⁻¹ = gf8Heap 6 ∧
      α ^ 3 * α ^ 4 = 1) ∧
    -- Row 5: x^2 + x (int 6, x^4) ↔ x + 1 (int 3, x^3)
    (canonicalHeapEquiv gf8Poly hn (gf8Unit 6)⁻¹ = gf8Heap 3 ∧
      α ^ 4 * α ^ 3 = 1) ∧
    -- Row 6: x^2 + x + 1 (int 7, x^5) ↔ x^2 (int 4, x^2)
    (canonicalHeapEquiv gf8Poly hn (gf8Unit 7)⁻¹ = gf8Heap 4 ∧
      α ^ 5 * α ^ 2 = 1) ∧
    -- Row 7: x^2 + 1 (int 5, x^6) ↔ x (int 2, x^1)
    (canonicalHeapEquiv gf8Poly hn (gf8Unit 5)⁻¹ = gf8Heap 2 ∧
      α ^ 6 * α ^ 1 = 1) := by
  intro α hn
  obtain ⟨h4, h5, h6, h7⟩ := gf8_root_powers
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := gf8_fieldOfHeap_vals
  have u1 : (gf8Unit 1 : AdjoinRoot gf8Poly) = 1 := (gf8Unit_coe_eq _ _).trans f1
  have u2 : (gf8Unit 2 : AdjoinRoot gf8Poly) = α := (gf8Unit_coe_eq _ _).trans f2
  have u3 : (gf8Unit 3 : AdjoinRoot gf8Poly) = α + 1 := (gf8Unit_coe_eq _ _).trans f3
  have u4 : (gf8Unit 4 : AdjoinRoot gf8Poly) = α ^ 2 := (gf8Unit_coe_eq _ _).trans f4
  have u5 : (gf8Unit 5 : AdjoinRoot gf8Poly) = α ^ 2 + 1 := (gf8Unit_coe_eq _ _).trans f5
  have u6 : (gf8Unit 6 : AdjoinRoot gf8Poly) = α ^ 2 + α := (gf8Unit_coe_eq _ _).trans f6
  have u7 : (gf8Unit 7 : AdjoinRoot gf8Poly) = α ^ 2 + α + 1 := (gf8Unit_coe_eq _ _).trans f7
  have h11 : fieldOfHeap 2 gf8Poly 1 * fieldOfHeap 2 gf8Poly 1 = 1 := by
    rw [f1, mul_one]
  have h25 : fieldOfHeap 2 gf8Poly 2 * fieldOfHeap 2 gf8Poly 5 = 1 := by
    rw [f2, f5, ← h6]
    calc α * α ^ 6
      _ = α ^ 7 := by ring
      _ = 1 := h7
  have h47 : fieldOfHeap 2 gf8Poly 4 * fieldOfHeap 2 gf8Poly 7 = 1 := by
    rw [f4, f7, ← h5]
    calc α ^ 2 * α ^ 5
      _ = α ^ 7 := by ring
      _ = 1 := h7
  have h36 : fieldOfHeap 2 gf8Poly 3 * fieldOfHeap 2 gf8Poly 6 = 1 := by
    rw [f3, f6, ← gf8_root_cubed, ← h4]
    calc α ^ 3 * α ^ 4
      _ = α ^ 7 := by ring
      _ = 1 := h7
  have h63 : fieldOfHeap 2 gf8Poly 6 * fieldOfHeap 2 gf8Poly 3 = 1 :=
    (mul_comm _ _).trans h36
  have h74 : fieldOfHeap 2 gf8Poly 7 * fieldOfHeap 2 gf8Poly 4 = 1 :=
    (mul_comm _ _).trans h47
  have h52 : fieldOfHeap 2 gf8Poly 5 * fieldOfHeap 2 gf8Poly 2 = 1 :=
    (mul_comm _ _).trans h25
  refine ⟨⟨u1, pow_zero α, h7, gf8Unit_inv_eq _ _ _ _ h11, mul_one 1⟩,
    ⟨u2, u5, u5.trans h6.symm, gf8Unit_inv_eq _ _ _ _ h25,
      by calc α ^ 1 * α ^ 6
        _ = α ^ 7 := by ring
        _ = 1 := h7⟩,
    ⟨u4, u7, u7.trans h5.symm, gf8Unit_inv_eq _ _ _ _ h47,
      by calc α ^ 2 * α ^ 5
        _ = α ^ 7 := by ring
        _ = 1 := h7⟩,
    ⟨u3, u3.trans gf8_root_cubed.symm, u6, u6.trans h4.symm, gf8Unit_inv_eq _ _ _ _ h36,
      by calc α ^ 3 * α ^ 4
        _ = α ^ 7 := by ring
        _ = 1 := h7⟩,
    ⟨gf8Unit_inv_eq _ _ _ _ h63,
      by calc α ^ 4 * α ^ 3
        _ = α ^ 7 := by ring
        _ = 1 := h7⟩,
    ⟨gf8Unit_inv_eq _ _ _ _ h74,
      by calc α ^ 5 * α ^ 2
        _ = α ^ 7 := by ring
        _ = 1 := h7⟩,
    ⟨gf8Unit_inv_eq _ _ _ _ h52,
      by calc α ^ 6 * α ^ 1
        _ = α ^ 7 := by ring
        _ = 1 := h7⟩⟩

private lemma gf8Unit_ne_one {n : ℕ} (hn1 : 1 ≤ n) (hnlt : n < 2 ^ gf8Poly.natDegree)
    (hne : n ≠ 1) : gf8Unit n hn1 hnlt ≠ 1 := by
  intro heq
  apply hne
  have h1 := congr_arg (fun u ↦ (canonicalHeapEquiv gf8Poly natDegree_gf8Poly_pos u).1) heq
  simpa [gf8Unit, gf8Heap] using h1

private lemma gf8_one_isSink :
    (polyMuMFullDigraph gf8Poly natDegree_gf8Poly_pos).IsSink {gf8Heap 1} := by
  rintro H' (⟨h, hh, h', hlt, _⟩ | ⟨hstr, _⟩)
  · rw [Multiset.mem_singleton] at hh
    subst hh
    have h1 : 1 ≤ h'.1 := h'.2.1
    change h'.1 < 1 at hlt
    omega
  · have hprod1 : polyProd gf8Poly natDegree_gf8Poly_pos {gf8Heap 1} = 1 := by
      rw [polyProd_singleton]
      exact canonicalHeapEquiv_symm_eq_one gf8Poly natDegree_gf8Poly_pos rfl
    exact hstr.1 hprod1

private lemma gf8_one_one_isSink :
    (polyMuMFullDigraph gf8Poly natDegree_gf8Poly_pos).IsSink {gf8Heap 1, gf8Heap 1} := by
  rintro H' (⟨h, hh, h', hlt, _⟩ | ⟨hstr, _⟩)
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hh
    subst hh
    have h1 : 1 ≤ h'.1 := h'.2.1
    change h'.1 < 1 at hlt
    omega
  · have hprod1 : polyProd gf8Poly natDegree_gf8Poly_pos {gf8Heap 1, gf8Heap 1} = 1 := by
      have hu1 : (canonicalHeapEquiv gf8Poly natDegree_gf8Poly_pos).symm (gf8Heap 1) = 1 :=
        canonicalHeapEquiv_symm_eq_one gf8Poly natDegree_gf8Poly_pos rfl
      simp [Multiset.insert_eq_cons, hu1]
    exact hstr.1 hprod1

private lemma gf8_not_isPPosition_of_gt_one {n : ℕ} (hn1 : 1 ≤ n)
    (hnlt : n < 2 ^ gf8Poly.natDegree) (hgt : 1 < n) :
    ¬ (polyMuMFullDigraph gf8Poly natDegree_gf8Poly_pos).IsPPosition
      (polyMuMFullDigraph_wellFounded_flip gf8Poly natDegree_gf8Poly_pos)
      {gf8Heap n hn1 hnlt} := by
  rw [Digraph.isPPosition_iff]
  push Not
  refine ⟨{gf8Heap 1}, Or.inl ⟨gf8Heap n hn1 hnlt, Multiset.mem_singleton_self _, gf8Heap 1,
    hgt, by simp⟩, Digraph.isPPosition_of_isSink gf8_one_isSink⟩

/-- **Turn-Consuming Consolidation Counterexample (`[2, 2]`):** In $\mathbb{F}_{2^3}$ with
$I(x) = x^3 + x + 1$, the position `{2, 2}` has field product $x^2 \neq 1$, yet every legal move in
`polyMuMFullDigraph` (`{1, 2}` and `{4}`) is an N-position, so `{2, 2}` is a P-position. -/
theorem erratum_poly_two_two_isPPosition :
    polyProd gf8Poly natDegree_gf8Poly_pos {gf8Heap 2, gf8Heap 2} ≠ 1 ∧
      (polyMuMFullDigraph gf8Poly natDegree_gf8Poly_pos).IsPPosition
        (polyMuMFullDigraph_wellFounded_flip gf8Poly natDegree_gf8Poly_pos)
        {gf8Heap 2, gf8Heap 2} := by
  have hn := natDegree_gf8Poly_pos
  obtain ⟨_, f2, _, f4, _⟩ := gf8_fieldOfHeap_vals
  have hprod_eq : polyProd gf8Poly hn {gf8Heap 2, gf8Heap 2} = gf8Unit 4 := by
    simp only [Multiset.insert_eq_cons, polyProd_cons, polyProd_singleton]
    ext
    simp only [Units.val_mul, coe_canonicalHeapEquiv_symm, gf8Unit_coe_eq]
    change fieldOfHeap 2 gf8Poly 2 * fieldOfHeap 2 gf8Poly 2 = fieldOfHeap 2 gf8Poly 4
    rw [f2, f4, sq]
  have hprod_ne : polyProd gf8Poly hn {gf8Heap 2, gf8Heap 2} ≠ 1 := by
    rw [hprod_eq]
    exact gf8Unit_ne_one _ _ (by decide)
  refine ⟨hprod_ne, ?_⟩
  rw [Digraph.isPPosition_iff]
  rintro H' (⟨h, hh, h', hlt, rfl⟩ | ⟨_, rfl⟩)
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hh
    subst hh
    have hh' : h' = gf8Heap 1 := by
      ext
      have h1 : 1 ≤ h'.1 := h'.2.1
      change h'.1 < 2 at hlt
      change h'.1 = 1
      omega
    rw [hh']
    have herase : ({gf8Heap 2, gf8Heap 2} : PolyMuMPos 2 gf8Poly.natDegree).erase (gf8Heap 2) =
        {gf8Heap 2} := by
      simp [Multiset.insert_eq_cons]
    rw [herase]
    rw [Digraph.isPPosition_iff]
    push Not
    have hadj11 : (polyMuMFullDigraph gf8Poly hn).Adj
        (gf8Heap 1 ::ₘ {gf8Heap 2}) {gf8Heap 1, gf8Heap 1} := by
      refine Or.inl ⟨gf8Heap 2, by simp, gf8Heap 1, by decide, ?_⟩
      have hne : gf8Heap 1 ≠ gf8Heap 2 := by decide
      rw [Multiset.erase_cons_tail _ hne, Multiset.erase_singleton]
      rfl
    exact ⟨{gf8Heap 1, gf8Heap 1}, hadj11, Digraph.isPPosition_of_isSink gf8_one_one_isSink⟩
  · have hcon : canonicalHeapEquiv gf8Poly hn (polyProd gf8Poly hn {gf8Heap 2, gf8Heap 2}) =
        gf8Heap 4 := by
      rw [hprod_eq]
      exact (canonicalHeapEquiv gf8Poly hn).apply_symm_apply _
    rw [hcon]
    exact gf8_not_isPPosition_of_gt_one _ _ (by decide)

/-- **Turn-Consuming Consolidation Counterexample (`[2, 5]`):** In $\mathbb{F}_{2^3}$ with
$I(x) = x^3 + x + 1$, the position `{2, 5}` has field product $x(x^2 + 1) = 1$, yet reducing
heap `5` to `2` reaches the P-position `{2, 2}`, so `{2, 5}` is an N-position in
`polyMuMFullDigraph`. -/
theorem erratum_poly_two_five_isNPosition :
    polyProd gf8Poly natDegree_gf8Poly_pos {gf8Heap 2, gf8Heap 5} = 1 ∧
      (polyMuMFullDigraph gf8Poly natDegree_gf8Poly_pos).IsNPosition
        (polyMuMFullDigraph_wellFounded_flip gf8Poly natDegree_gf8Poly_pos)
        {gf8Heap 2, gf8Heap 5} := by
  have hn := natDegree_gf8Poly_pos
  obtain ⟨_, _, h6, h7⟩ := gf8_root_powers
  obtain ⟨_, f2, _, _, f5, _⟩ := gf8_fieldOfHeap_vals
  have hprod1 : polyProd gf8Poly hn {gf8Heap 2, gf8Heap 5} = 1 := by
    simp only [Multiset.insert_eq_cons, polyProd_cons, polyProd_singleton]
    ext
    rw [Units.val_mul, Units.val_one, coe_canonicalHeapEquiv_symm, coe_canonicalHeapEquiv_symm]
    change fieldOfHeap 2 gf8Poly 2 * fieldOfHeap 2 gf8Poly 5 = 1
    rw [f2, f5, ← h6]
    calc AdjoinRoot.root gf8Poly * AdjoinRoot.root gf8Poly ^ 6
      _ = AdjoinRoot.root gf8Poly ^ 7 := by ring
      _ = 1 := h7
  refine ⟨hprod1, ?_⟩
  rw [Digraph.isNPosition_iff]
  have hadj :
      (polyMuMFullDigraph gf8Poly hn).Adj {gf8Heap 2, gf8Heap 5} {gf8Heap 2, gf8Heap 2} := by
    refine Or.inl ⟨gf8Heap 5, by simp, gf8Heap 2, by decide, ?_⟩
    have hne : gf8Heap 2 ≠ gf8Heap 5 := by decide
    change gf8Heap 2 ::ₘ {gf8Heap 2} =
      gf8Heap 2 ::ₘ (gf8Heap 2 ::ₘ {gf8Heap 5}).erase (gf8Heap 5)
    rw [Multiset.erase_cons_tail _ hne, Multiset.erase_singleton]
    rfl
  exact ⟨{gf8Heap 2, gf8Heap 2}, hadj, erratum_poly_two_two_isPPosition.2⟩

/-- **Disproof of Unit-Product Characterization under Turn-Consuming Consolidation:** The universal
equivalence `IsPPosition H ↔ polyProd I hn H = 1` fails for `polyMuMFullDigraph`, as witnessed by
`{2, 2}` in $\mathbb{F}_{2^3} \cong \mathbb{F}_2[x]/(x^3 + x + 1)$. -/
theorem not_isPPosition_polyMuMFullDigraph_iff_polyProd_eq_one :
    ¬ ∀ {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p)) [Fact (Irreducible I)]
      (hn : 0 < I.natDegree) (H : PolyMuMPos p I.natDegree),
      (polyMuMFullDigraph I hn).IsPPosition (polyMuMFullDigraph_wellFounded_flip I hn) H ↔
        polyProd I hn H = 1 := by
  intro hall
  have hiff := hall gf8Poly natDegree_gf8Poly_pos {gf8Heap 2, gf8Heap 2}
  exact erratum_poly_two_two_isPPosition.1 (hiff.mp erratum_poly_two_two_isPPosition.2)

/-- The AES irreducible polynomial $x^8 + x^4 + x^3 + x + 1 \in \mathbb{F}_2[x]$ defining
$\mathbb{F}_{2^8}$. -/
noncomputable def aesPoly : Polynomial (ZMod 2) :=
  X ^ 8 + X ^ 4 + X ^ 3 + X + 1

@[simp]
theorem natDegree_aesPoly : aesPoly.natDegree = 8 := by
  rw [aesPoly]
  compute_degree!

theorem natDegree_aesPoly_pos : 0 < aesPoly.natDegree := by
  simp

/-- The AES polynomial $x^8 + x^4 + x^3 + x + 1$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_aesPoly : Irreducible aesPoly := by
  refine irreducible_of_isCoprime_X_pow_sub_X natDegree_aesPoly_pos fun d hd1 hd2 ↦ ?_
  rw [natDegree_aesPoly] at hd2
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hd with rfl | rfl | rfl | rfl
  · refine ⟨1, X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X + 1, ?_⟩
    rw [aesPoly]
    ring_nf
    simp only [zmod2_poly_two, mul_zero, add_zero]
  · refine ⟨X ^ 3 + X + 1, X ^ 7 + X ^ 5 + X ^ 3 + X, ?_⟩
    rw [aesPoly]
    ring_nf
    simp only [zmod2_poly_two, mul_zero, add_zero]
  · refine ⟨X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1, X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1, ?_⟩
    rw [aesPoly]
    ring_nf
    simp only [zmod2_poly_two, zmod2_poly_four, mul_zero, add_zero]
  · refine ⟨X ^ 14 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 5 + X ^ 3 + 1, X ^ 6 + X ^ 4 + 1, ?_⟩
    rw [aesPoly]
    ring_nf
    simp only [zmod2_poly_two, zmod2_poly_four, mul_zero, add_zero]

scoped instance instFactIrreducibleAesPoly : Fact (Irreducible aesPoly) :=
  ⟨irreducible_aesPoly⟩

/-- Cardinality of `AdjoinRoot I` over `ZMod p` for any nonzero polynomial `I`. -/
theorem card_adjoinRoot_eq_pow {p : ℕ} [Fact p.Prime] (I : Polynomial (ZMod p)) (hI : I ≠ 0)
    [Fintype (AdjoinRoot I)] :
    Fintype.card (AdjoinRoot I) = p ^ I.natDegree := by
  have heq : Fintype.card (AdjoinRoot I) = Fintype.card (Fin I.natDegree → ZMod p) :=
    Fintype.card_congr (AdjoinRoot.powerBasisAux hI).equivFun.toEquiv
  rw [heq, Fintype.card_fun, ZMod.card p, Fintype.card_fin]

/-- Scoped `Fintype` instance on the AES quotient field `AdjoinRoot aesPoly`. -/
noncomputable scoped instance instFintypeAdjoinRootAesPoly : Fintype (AdjoinRoot aesPoly) :=
  Fintype.ofEquiv (Fin 8 → ZMod 2)
    ((AdjoinRoot.powerBasisAux irreducible_aesPoly.ne_zero).equivFun.toEquiv.trans
      (Equiv.piCongrLeft (fun _ ↦ ZMod 2) (finCongr natDegree_aesPoly))).symm

/-- The AES field `AdjoinRoot aesPoly` has cardinality `256`. -/
theorem card_adjoinRoot_aesPoly :
    Fintype.card (AdjoinRoot aesPoly) = 256 := by
  rw [card_adjoinRoot_eq_pow aesPoly irreducible_aesPoly.ne_zero, natDegree_aesPoly]
  norm_num

/-- Canonical heap constructor in the AES field $\mathbb{F}_{2^8}$. -/
def aesHeap (n : ℕ) (h1 : 1 ≤ n := by decide)
    (hlt : n < 2 ^ aesPoly.natDegree := by rw [natDegree_aesPoly]; decide) :
    CanonicalHeap 2 aesPoly.natDegree :=
  ⟨n, h1, hlt⟩

private lemma aes_polyOfNat_83 :
    polyOfNat 2 aesPoly.natDegree 83 = X ^ 6 + X ^ 4 + X + 1 := by
  rw [polyOfNat, natDegree_aesPoly, Fin.sum_univ_eight]
  norm_num
  ring

private lemma aes_polyOfNat_202 :
    polyOfNat 2 aesPoly.natDegree 202 = X ^ 7 + X ^ 6 + X ^ 3 + X := by
  rw [polyOfNat, natDegree_aesPoly, Fin.sum_univ_eight]
  norm_num
  ring

/-- **AES $\mathbb{F}_{2^8}$ Poly-MuM Non-Vacuity:** In the AES field
`AdjoinRoot (X ^ 8 + X ^ 4 + X ^ 3 + X + 1)`, the 2-heap position `{83, 210}` (where `83 = 0x53`
and `210 = 0xD2`) is a non-degenerate winning position (`polyProd ≠ 1`, `IsNPosition`) admitting
a legal reduction `210 → 202` (`0xCA`, the AES S-box multiplicative inverse of `0x53`) to the
losing position `{83, 202}` (`polyProd = 1`, `IsPPosition`). -/
theorem aes_polyMuM_nonvacuity :
    let hn := natDegree_aesPoly_pos
    let G := polyMuMCompoundDigraph aesPoly hn
    let hwf := polyMuMCompoundDigraph_wellFounded_flip aesPoly hn
    let H : PolyMuMPos 2 aesPoly.natDegree := {aesHeap 83, aesHeap 210}
    let H' : PolyMuMPos 2 aesPoly.natDegree := {aesHeap 83, aesHeap 202}
    polyProd aesPoly hn H ≠ 1 ∧
      G.IsNPosition hwf H ∧
      G.Adj H H' ∧
      polyProd aesPoly hn H' = 1 ∧
      G.IsPPosition hwf H' := by
  intro hn G hwf H H'
  have hmul_poly :
      (X ^ 6 + X ^ 4 + X + 1 : (ZMod 2)[X]) * (X ^ 7 + X ^ 6 + X ^ 3 + X) =
        1 + aesPoly * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1) := by
    rw [aesPoly]
    ring_nf
    simp only [zmod2_poly_two, zmod2_poly_three, zmod2_poly_four,
      mul_zero, mul_one, add_zero, zero_add]
  have hmul_field : fieldOfHeap 2 aesPoly 83 * fieldOfHeap 2 aesPoly 202 = 1 := by
    rw [fieldOfHeap, fieldOfHeap, aes_polyOfNat_83, aes_polyOfNat_202, ← map_mul, hmul_poly,
      map_add, map_one, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hprod' : polyProd aesPoly hn H' = 1 := by
    simp only [H', Multiset.insert_eq_cons, polyProd_cons, polyProd_singleton]
    ext
    rw [Units.val_mul, Units.val_one, coe_canonicalHeapEquiv_symm, coe_canonicalHeapEquiv_symm]
    exact hmul_field
  have hp' : G.IsPPosition hwf H' :=
    (isPPosition_polyMuMCompoundDigraph_iff aesPoly hn H').mpr hprod'
  have hadj : G.Adj H H' := by
    refine Or.inl ⟨aesHeap 210, by simp [H], aesHeap 202, by decide, ?_⟩
    have hne : aesHeap 83 ≠ aesHeap 210 := by decide
    simp only [H, H', Multiset.insert_eq_cons, Multiset.erase_cons_tail _ hne,
      Multiset.erase_singleton]
    exact Multiset.cons_swap _ _ 0
  have hnH : G.IsNPosition hwf H :=
    Digraph.isNPosition_iff.mpr ⟨H', hadj, hp'⟩
  have hprodH : polyProd aesPoly hn H ≠ 1 := by
    rw [ne_eq, ← isPPosition_polyMuMCompoundDigraph_iff aesPoly hn H,
      ← Digraph.isNPosition_iff_not_isPPosition]
    exact hnH
  exact ⟨hprodH, hnH, hadj, hprod', hp'⟩

attribute [nolint defsWithUnderscore]
  polyOfNat natOfCoords heapOfField fieldOfHeap rawPolyOfNat rawFieldOfHeap canonicalHeapEquiv
  CanonicalHeap PolyMuMPos polyProd polyMuMSubDigraph IsPolyStranded polyMuMFullDigraph
  polyMuMCompoundDigraph gf8Poly gf8Heap gf8Unit aesPoly instFintypeAdjoinRootAesPoly aesHeap

end

end Papers.arxiv_2507_08830
