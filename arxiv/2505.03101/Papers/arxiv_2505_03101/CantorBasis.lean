module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Multiplication of polynomials
   over the binary field", arXiv:2505.03101v1, https://arxiv.org/abs/2505.03101v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Defs

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Trace

/-!
# Cantor Bases and Basis-Independent Subspace Filtrations over $\mathrm{GF}(2^{2^L})$

This module formalizes the finite-field Cantor basis definition and basis-independent subspace
filtration from Section 2 of Chunlei Liu, "Multiplication of polynomials over the binary field"
(`arXiv:2505.03101`):

1. **The binary tower field (`GF2Pow`)**: `GF2Pow L := GaloisField 2 (2 ^ L)` has
   $\mathbb{F}_2$-dimension $2^L$, cardinality $2^{2^L}$, and characteristic $2$.
2. **The Frobenius difference operator (`frobDiff`, `frobDiffLinearMap`)**: $D(x) = x^2 - x$ is
   $\mathbb{F}_2$-linear in characteristic $2$, satisfies $D^{[2^r]}(x) = x^{2^{2^r}} - x$
   (`frobDiff_iterate_two_pow`), annihilates `GF2Pow L` at iterate $2^L$, and satisfies
   $D^{[2^L - 1]} = \mathrm{Tr}_{\mathrm{GF}(2^{2^L})/\mathbb{F}_2}$
   (`frobDiff_iterate_two_pow_sub_one_eq_trace`).
3. **Cantor bases (`IsCantorBasis`, `exists_cantorBasis`)**: zero-indexed tuples
   $\beta : \mathrm{Fin}(2^L) \to \mathrm{GF}(2^{2^L})$ (corresponding to
   $(\beta_1, \dots, \beta_{2^L})$ via $\beta_j \leftrightarrow \beta(j - 1)$) satisfying
   $\beta(0) = 1$ and $D(\beta(i)) = \beta(i - 1)$ for $i > 0$ are automatically
   $\mathbb{F}_2$-linearly independent bases (`isCantorBasis_of_recurrence`), and exist for every
   $L \in \mathbb{N}$ via trace surjectivity.
4. **Basis-independence of the filtration $W_i$ (`W`, `cantorSubspace`, `W_eq_cantorSubspace`)**:
   the spans $W_i = \mathrm{span}_{\mathbb{F}_2}\{\beta(j) : j < i\}$ coincide canonically with
   $\ker(D^i)$ for every $i$, hence are independent of the Cantor basis $\beta$, and transport
   complements under $D^{[2^r]}$ (`pow_two_pow_sub_notMem_W`).

## Source correspondence

* Section 2 (Definition 2.1 and basis-independence of $W_i$): `GF2Pow`, `frobDiff`,
  `frobDiffLinearMap`, `IsCantorBasis`, `isCantorBasis_of_recurrence`, `exists_cantorBasis`, `W`,
  `cantorSubspace`, `W_eq_cantorSubspace`, `W_eq_of_isCantorBasis`, `pow_two_pow_sub_notMem_W`.
-/

@[expose] public section

namespace Papers.arxiv_2505_03101

open Polynomial

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

/-! ### 1. The Binary Tower Field `GF2Pow` -/

/-- The finite field $\mathrm{GF}(2^{2^L})$ of order $2^{2^L}$ and degree $2^L$ over
$\mathbb{F}_2 = \mathrm{ZMod}\ 2$. -/
abbrev GF2Pow (L : ℕ) : Type := GaloisField 2 (2 ^ L)

/-- The $\mathbb{F}_2$-dimension of `GF2Pow L` equals $2^L$. -/
theorem gf2Pow_finrank (L : ℕ) : Module.finrank (ZMod 2) (GF2Pow L) = 2 ^ L :=
  GaloisField.finrank 2 (Nat.two_pow_pos L).ne'

/-- The cardinality of `GF2Pow L` equals $2^{2^L}$. -/
theorem gf2Pow_natCard (L : ℕ) : Nat.card (GF2Pow L) = 2 ^ (2 ^ L) :=
  GaloisField.card 2 (2 ^ L) (Nat.two_pow_pos L).ne'

/-- `Fintype.card` of `GF2Pow L` equals $2^{2^L}$. -/
theorem gf2Pow_fintypeCard (L : ℕ) [Fintype (GF2Pow L)] :
    Fintype.card (GF2Pow L) = 2 ^ (2 ^ L) := by
  rw [← Nat.card_eq_fintype_card, gf2Pow_natCard]

/-- `GF2Pow L` has characteristic $2$. -/
theorem gf2Pow_charP (L : ℕ) : CharP (GF2Pow L) 2 := inferInstance

/-- Every element of `GF2Pow L` satisfies $x^{2^{2^L}} = x$. -/
theorem gf2Pow_pow_card (L : ℕ) (x : GF2Pow L) : x ^ 2 ^ (2 ^ L) = x := by
  let _ : Fintype (GF2Pow L) := Fintype.ofFinite (GF2Pow L)
  rw [← gf2Pow_fintypeCard L]
  exact FiniteField.pow_card x

/-! ### 2. The Frobenius Difference Operator $D(x) = x^2 - x$ -/

/-- The Frobenius difference operator $D(x) = x^2 - x$ on a ring $K$. -/
def frobDiff {K : Type*} [Ring K] (x : K) : K := x ^ 2 - x

/-- Definitional unfolding of `frobDiff`. -/
theorem frobDiff_def {K : Type*} [Ring K] (x : K) : frobDiff x = x ^ 2 - x := rfl

/-- `frobDiff` sends $0$ to $0$. -/
@[simp]
theorem frobDiff_zero {K : Type*} [Ring K] : frobDiff (0 : K) = 0 := by
  rw [frobDiff_def, zero_pow two_ne_zero, sub_zero]

/-- `frobDiff` sends $1$ to $0$. -/
@[simp]
theorem frobDiff_one {K : Type*} [Ring K] : frobDiff (1 : K) = 0 := by
  rw [frobDiff_def, one_pow, sub_self]

/-- In characteristic $2$, $x^2 - x = x^2 + x$. -/
theorem frobDiff_eq_add {K : Type*} [Ring K] [CharP K 2] (x : K) :
    frobDiff x = x ^ 2 + x := by
  rw [frobDiff_def, CharTwo.sub_eq_add]

/-- In a commutative ring of characteristic $2$, `frobDiff` is additive. -/
theorem frobDiff_add {K : Type*} [CommRing K] [CharP K 2] (x y : K) :
    frobDiff (x + y) = frobDiff x + frobDiff y := by
  rw [frobDiff_eq_add, frobDiff_eq_add, frobDiff_eq_add, CharTwo.add_sq]
  ring

/-- In a commutative ring of characteristic $2$, `frobDiff` preserves subtraction. -/
theorem frobDiff_sub {K : Type*} [CommRing K] [CharP K 2] (x y : K) :
    frobDiff (x - y) = frobDiff x - frobDiff y := by
  simp only [CharTwo.sub_eq_add, frobDiff_add]

/-- Over a commutative $\mathbb{F}_2$-algebra, `frobDiff` commutes with scalar multiplication
by $\mathbb{F}_2$. -/
theorem frobDiff_smul {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (c : ZMod 2) (x : K) :
    frobDiff (c • x) = c • frobDiff x := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp [frobDiff_zero]

/-- The Frobenius difference operator $x \mapsto x^2 - x$ bundled as an $\mathbb{F}_2$-linear
endomorphism of a commutative $\mathbb{F}_2$-algebra of characteristic $2$. -/
def frobDiffLinearMap (K : Type*) [CommRing K] [Algebra (ZMod 2) K] [CharP K 2] :
    K →ₗ[ZMod 2] K where
  toFun := frobDiff
  map_add' := frobDiff_add
  map_smul' := frobDiff_smul

/-- Explicit unfolding of `frobDiffLinearMap`. -/
theorem frobDiffLinearMap_def (K : Type*) [CommRing K] [Algebra (ZMod 2) K] [CharP K 2] :
    frobDiffLinearMap K =
      { toFun := frobDiff
        map_add' := frobDiff_add
        map_smul' := frobDiff_smul } := rfl

/-- Pointwise evaluation of `frobDiffLinearMap` equals `frobDiff`. -/
@[simp, grind =]
theorem frobDiffLinearMap_apply (K : Type*) [CommRing K] [Algebra (ZMod 2) K] [CharP K 2]
    (x : K) :
    frobDiffLinearMap K x = frobDiff x := rfl

/-- Powers of `frobDiffLinearMap` coincide with iterates of `frobDiff`. -/
theorem frobDiffLinearMap_pow_apply (K : Type*) [CommRing K] [Algebra (ZMod 2) K] [CharP K 2]
    (k : ℕ) (x : K) :
    (frobDiffLinearMap K ^ k) x = frobDiff^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, frobDiffLinearMap_apply, ih,
      Function.iterate_succ_apply']

private theorem add_pow_two_pow_char_two {K : Type*} [CommRing K] [CharP K 2]
    (k : ℕ) (x y : K) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul, ← pow_succ]

/-- Iterating `frobDiff` $2^r$ times in characteristic $2$ yields $x^{2^{2^r}} - x$. -/
theorem frobDiff_iterate_two_pow {K : Type*} [CommRing K] [CharP K 2] (r : ℕ) (x : K) :
    frobDiff^[2 ^ r] x = x ^ 2 ^ (2 ^ r) - x := by
  induction r generalizing x with
  | zero => simp [frobDiff_def]
  | succ r ih =>
    have hsplit : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    rw [hsplit, Function.iterate_add_apply, ih, ih, CharTwo.sub_eq_add, CharTwo.sub_eq_add,
      add_pow_two_pow_char_two, ← pow_mul, ← Nat.pow_add, ← two_mul, ← pow_succ', add_assoc,
      CharTwo.add_cancel_left, CharTwo.sub_eq_add]

/-- Symmetric form: in characteristic $2$, $x^{2^{2^r}} - x$ equals `frobDiff^[2 ^ r] x`. -/
theorem pow_two_pow_sub_eq_frobDiff_iterate {K : Type*} [CommRing K] [CharP K 2]
    (r : ℕ) (x : K) :
    x ^ 2 ^ (2 ^ r) - x = frobDiff^[2 ^ r] x :=
  (frobDiff_iterate_two_pow r x).symm

/-- On `GF2Pow L`, the $(2^L)$-th iterate of `frobDiff` vanishes identically. -/
theorem frobDiff_iterate_two_pow_eq_zero (L : ℕ) (x : GF2Pow L) :
    frobDiff^[2 ^ L] x = 0 := by
  rw [frobDiff_iterate_two_pow, gf2Pow_pow_card, sub_self]

/-- On `GF2Pow L`, `frobDiffLinearMap (GF2Pow L) ^ (2 ^ L) = 0`. -/
theorem frobDiffLinearMap_pow_two_pow_eq_zero (L : ℕ) :
    frobDiffLinearMap (GF2Pow L) ^ (2 ^ L) = 0 := by
  ext x
  rw [frobDiffLinearMap_pow_apply, frobDiff_iterate_two_pow_eq_zero, LinearMap.zero_apply]

private noncomputable def frobEnd (L : ℕ) : GF2Pow L →ₗ[ZMod 2] GF2Pow L where
  toFun x := x ^ 2
  map_add' := CharTwo.add_sq
  map_smul' c x := by
    rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

private lemma frobEnd_pow_apply (L j : ℕ) (x : GF2Pow L) :
    (frobEnd L ^ j) x = x ^ (2 ^ j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change (x ^ 2 ^ j) ^ 2 = x ^ 2 ^ (j + 1)
    rw [← pow_mul, mul_comm, ← pow_succ']

private lemma frobDiffLinearMap_eq_frobEnd_add_one (L : ℕ) :
    frobDiffLinearMap (GF2Pow L) = frobEnd L + 1 := by
  ext x
  rw [frobDiffLinearMap_apply, frobDiff_eq_add]
  rfl

private lemma X_add_one_pow_two_pow_sub_one (L : ℕ) :
    (X + 1 : (ZMod 2)[X]) ^ (2 ^ L - 1) = ∑ j ∈ Finset.range (2 ^ L), X ^ j := by
  have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
  have hmul : (X - 1 : (ZMod 2)[X]) * (X + 1) ^ (2 ^ L - 1) =
      (X - 1 : (ZMod 2)[X]) * ∑ j ∈ Finset.range (2 ^ L), X ^ j := by
    have hchar : (X - 1 : (ZMod 2)[X]) = X + 1 := by rw [CharTwo.sub_eq_add]
    have hpow : (X + 1 : (ZMod 2)[X]) ^ (2 ^ L) = X ^ (2 ^ L) + 1 := by
      rw [add_pow_two_pow_char_two, one_pow]
    calc
      (X - 1 : (ZMod 2)[X]) * (X + 1) ^ (2 ^ L - 1)
        = (X + 1) * (X + 1) ^ (2 ^ L - 1) := by rw [hchar]
      _ = (X + 1) ^ (2 ^ L) := by
            conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      _ = X ^ (2 ^ L) + 1 := hpow
      _ = X ^ (2 ^ L) - 1 := by rw [CharTwo.sub_eq_add]
      _ = (X - 1) * ∑ j ∈ Finset.range (2 ^ L), X ^ j :=
            (mul_geom_sum (X : (ZMod 2)[X]) (2 ^ L)).symm
  have hne : (X - 1 : (ZMod 2)[X]) ≠ 0 := by
    simpa using X_sub_C_ne_zero (1 : ZMod 2)
  exact mul_left_cancel₀ hne hmul

/-- On `GF2Pow L`, iterating `frobDiff` $2^L - 1$ times computes the absolute trace
$\mathrm{Tr}_{\mathrm{GF}(2^{2^L})/\mathbb{F}_2}$. -/
theorem frobDiff_iterate_two_pow_sub_one_eq_trace (L : ℕ) (x : GF2Pow L) :
    frobDiff^[2 ^ L - 1] x =
      algebraMap (ZMod 2) (GF2Pow L) (Algebra.trace (ZMod 2) (GF2Pow L) x) := by
  rw [← frobDiffLinearMap_pow_apply, frobDiffLinearMap_eq_frobEnd_add_one]
  have hL : frobEnd L + 1 = Polynomial.aeval (frobEnd L) (X + 1 : (ZMod 2)[X]) := by
    simp [map_add, map_one]
  rw [hL, ← map_pow, X_add_one_pow_two_pow_sub_one, map_sum]
  simp_rw [map_pow, aeval_X]
  rw [LinearMap.sum_apply, FiniteField.algebraMap_trace_eq_sum_pow, gf2Pow_finrank, Nat.card_zmod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact frobEnd_pow_apply L j x

private lemma finrank_ker_frobDiffLinearMap (L : ℕ) :
    Module.finrank (ZMod 2) (LinearMap.ker (frobDiffLinearMap (GF2Pow L))) = 1 := by
  have hker : LinearMap.ker (frobDiffLinearMap (GF2Pow L)) =
      Submodule.span (ZMod 2) {(1 : GF2Pow L)} := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [LinearMap.mem_ker, frobDiffLinearMap_apply, frobDiff_def] at hx
      have hfac : x * (x - 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp hfac with rfl | hx1
      · exact Submodule.zero_mem _
      · rw [sub_eq_zero] at hx1
        rw [hx1]
        exact Submodule.subset_span rfl
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, frobDiffLinearMap_apply,
        frobDiff_one]
  rw [hker, finrank_span_singleton (one_ne_zero : (1 : GF2Pow L) ≠ 0)]

private lemma finrank_ker_frobDiffLinearMap_pow_le (L i : ℕ) :
    Module.finrank (ZMod 2) (LinearMap.ker (frobDiffLinearMap (GF2Pow L) ^ i)) ≤ i := by
  let D := frobDiffLinearMap (GF2Pow L)
  change Module.finrank (ZMod 2) (LinearMap.ker (D ^ i)) ≤ i
  induction i with
  | zero => simp [Module.End.one_eq_id]
  | succ i ih =>
    let f : LinearMap.ker (D ^ (i + 1)) →ₗ[ZMod 2] LinearMap.ker (D ^ i) :=
      { toFun x := ⟨D x.1, by
          have hx := LinearMap.mem_ker.mp x.2
          rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ]
          exact hx⟩
        map_add' x y := Subtype.ext (D.map_add x.1 y.1)
        map_smul' c x := Subtype.ext (D.map_smul c x.1) }
    have hnull := LinearMap.finrank_range_add_finrank_ker f
    have hrange : Module.finrank (ZMod 2) (LinearMap.range f) ≤
        Module.finrank (ZMod 2) (LinearMap.ker (D ^ i)) :=
      Submodule.finrank_le _
    let g : LinearMap.ker f →ₗ[ZMod 2] LinearMap.ker D :=
      { toFun x := ⟨x.1.1, by
          have hx : f x.1 = 0 := LinearMap.mem_ker.mp x.2
          exact LinearMap.mem_ker.mpr (congrArg Subtype.val hx)⟩
        map_add' x y := rfl
        map_smul' c x := rfl }
    have hker_inj : Function.Injective g :=
      fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker D ↦ z.1) h))
    have hker_le : Module.finrank (ZMod 2) (LinearMap.ker f) ≤
        Module.finrank (ZMod 2) (LinearMap.ker D) :=
      LinearMap.finrank_le_finrank_of_injective hker_inj
    have hker1 : Module.finrank (ZMod 2) (LinearMap.ker D) = 1 :=
      finrank_ker_frobDiffLinearMap L
    omega

/-! ### 3. Cantor Bases and Existence -/

/-- A tuple $\beta : \mathrm{Fin}(2^L) \to \mathrm{GF}(2^{2^L})$ is a *Cantor basis* over
$\mathbb{F}_2$ if $\beta(0) = 1$, $D(\beta(i)) = \beta(i - 1)$ for every $i > 0$, and $\beta$ is
an $\mathbb{F}_2$-basis of $\mathrm{GF}(2^{2^L})$. -/
structure IsCantorBasis (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) : Prop where
  zero_eq_one : β ⟨0, Nat.two_pow_pos L⟩ = 1
  frobDiff_succ : ∀ i : Fin (2 ^ L), 0 < (i : ℕ) →
    frobDiff (β i) = β ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  linearIndependent : LinearIndependent (ZMod 2) β
  span_eq_top : Submodule.span (ZMod 2) (Set.range β) = ⊤

/-- Predicate equivalence characterizing `IsCantorBasis`. -/
theorem isCantorBasis_iff (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) :
    IsCantorBasis L β ↔
      β ⟨0, Nat.two_pow_pos L⟩ = 1 ∧
      (∀ i : Fin (2 ^ L), 0 < (i : ℕ) →
        frobDiff (β i) = β ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ∧
      LinearIndependent (ZMod 2) β ∧
      Submodule.span (ZMod 2) (Set.range β) = ⊤ :=
  ⟨fun h ↦ ⟨h.zero_eq_one, h.frobDiff_succ, h.linearIndependent, h.span_eq_top⟩,
   fun ⟨h0, hrec, hli, hsp⟩ ↦ ⟨h0, hrec, hli, hsp⟩⟩

private lemma frobDiff_iterate_of_recurrence {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hrec : ∀ i : Fin (2 ^ L), 0 < (i : ℕ) →
      frobDiff (β i) = β ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
    (i : Fin (2 ^ L)) {k : ℕ} (hk : k ≤ (i : ℕ)) :
    frobDiff^[k] (β i) = β ⟨(i : ℕ) - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.sub_zero, Fin.eta]
  | succ k ih =>
    have hk' : k ≤ (i : ℕ) := Nat.le_of_succ_le hk
    have hpos : 0 < (i : ℕ) - k := Nat.sub_pos_of_lt hk
    rw [Function.iterate_succ_apply', ih hk', hrec _ hpos]
    rfl

/-- Iterating `frobDiff` $k \le i$ times on $\beta(i)$ shifts down to $\beta(i - k)$. -/
theorem IsCantorBasis.frobDiff_iterate {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) (i : Fin (2 ^ L)) {k : ℕ} (hk : k ≤ (i : ℕ)) :
    frobDiff^[k] (β i) = β ⟨(i : ℕ) - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ :=
  frobDiff_iterate_of_recurrence hβ.frobDiff_succ i hk

/-- Iterating `frobDiff` $i$ times on $\beta(i)$ yields $\beta(0) = 1$. -/
theorem IsCantorBasis.frobDiff_iterate_eq_one {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) (i : Fin (2 ^ L)) :
    frobDiff^[(i : ℕ)] (β i) = 1 := by
  rw [hβ.frobDiff_iterate i le_rfl]
  simp only [Nat.sub_self]
  exact hβ.zero_eq_one

/-- Iterating `frobDiff` more than $i$ times annihilates $\beta(i)$. -/
theorem IsCantorBasis.frobDiff_iterate_eq_zero {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) (i : Fin (2 ^ L)) {k : ℕ} (hk : (i : ℕ) < k) :
    frobDiff^[k] (β i) = 0 := by
  have hk_split : k = (k - ((i : ℕ) + 1)) + 1 + (i : ℕ) := by omega
  rw [hk_split, Function.iterate_add_apply, Function.iterate_add_apply,
    hβ.frobDiff_iterate_eq_one i, Function.iterate_one, frobDiff_one]
  clear hk_split
  induction k - ((i : ℕ) + 1) with
  | zero => rfl
  | succ m hm => rw [Function.iterate_succ_apply', hm, frobDiff_zero]

/-- Every element of a Cantor basis is nonzero. -/
theorem IsCantorBasis.ne_zero {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    (i : Fin (2 ^ L)) : β i ≠ 0 :=
  hβ.linearIndependent.ne_zero i

/-- Any tuple $\beta : \mathrm{Fin}(2^L) \to \mathrm{GF}(2^{2^L})$ satisfying $\beta(0) = 1$ and
$D(\beta(i)) = \beta(i - 1)$ for $i > 0$ is automatically $\mathbb{F}_2$-linearly independent and
spans $\mathrm{GF}(2^{2^L})$, hence is a Cantor basis. -/
theorem isCantorBasis_of_recurrence {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (h0 : β ⟨0, Nat.two_pow_pos L⟩ = 1)
    (hrec : ∀ i : Fin (2 ^ L), 0 < (i : ℕ) →
      frobDiff (β i) = β ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) :
    IsCantorBasis L β := by
  have hli : LinearIndependent (ZMod 2) β := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i₀ ↦ ?_
    by_contra hc0
    let S : Finset (Fin (2 ^ L)) := Finset.univ.filter fun j ↦ c j ≠ 0
    have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hc0⟩⟩
    let m : Fin (2 ^ L) := S.max' hSne
    have hm_mem : m ∈ S := Finset.max'_mem S hSne
    have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hpow := congrArg (frobDiffLinearMap (GF2Pow L) ^ (m : ℕ)) hc
    rw [map_zero, map_sum] at hpow
    simp_rw [map_smul, frobDiffLinearMap_pow_apply] at hpow
    have hterm : ∀ j : Fin (2 ^ L), j ≠ m → c j • frobDiff^[(m : ℕ)] (β j) = 0 := by
      intro j hjm
      rcases lt_or_gt_of_ne hjm with hlt | hgt
      · have hzero : frobDiff^[(m : ℕ)] (β j) = 0 := by
          have hsplit : (m : ℕ) = ((m : ℕ) - ((j : ℕ) + 1)) + 1 + (j : ℕ) := by
            have hlt' : (j : ℕ) < (m : ℕ) := hlt
            omega
          have hi1 : frobDiff^[(j : ℕ)] (β j) = 1 := by
            rw [frobDiff_iterate_of_recurrence hrec j le_rfl]
            simpa only [Nat.sub_self] using h0
          rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, hi1,
            Function.iterate_one, frobDiff_one]
          clear hsplit hi1 hlt
          induction (m : ℕ) - ((j : ℕ) + 1) with
          | zero => rfl
          | succ n hn => rw [Function.iterate_succ_apply', hn, frobDiff_zero]
        rw [hzero, smul_zero]
      · have hcj : c j = 0 := by
          by_contra hne
          have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          exact hgt.not_ge (Finset.le_max' S j hjS)
        rw [hcj, zero_smul]
    rw [Finset.sum_eq_single m (fun j _ hjm ↦ hterm j hjm) (fun hm_abs ↦
      False.elim (hm_abs (Finset.mem_univ m)))] at hpow
    have hmm : frobDiff^[(m : ℕ)] (β m) = 1 := by
      rw [frobDiff_iterate_of_recurrence hrec m le_rfl]
      simpa only [Nat.sub_self] using h0
    rw [hmm, Algebra.smul_def, mul_one] at hpow
    have hc_eq : c m = 0 :=
      (algebraMap (ZMod 2) (GF2Pow L)).injective (hpow.trans (map_zero _).symm)
    exact hcm hc_eq
  have hspan : Submodule.span (ZMod 2) (Set.range β) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, gf2Pow_finrank]
  exact ⟨h0, hrec, hli, hspan⟩

/-- The `Module.Basis` of `GF2Pow L` over `ZMod 2` associated to a Cantor basis. -/
noncomputable def IsCantorBasis.basis {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) : Module.Basis (Fin (2 ^ L)) (ZMod 2) (GF2Pow L) :=
  let _ : Nonempty (Fin (2 ^ L)) := ⟨⟨0, Nat.two_pow_pos L⟩⟩
  basisOfLinearIndependentOfCardEqFinrank hβ.linearIndependent
    (by rw [Fintype.card_fin, gf2Pow_finrank])

/-- Coercion of `IsCantorBasis.basis` recovers the tuple $\beta$. -/
@[simp, grind =]
theorem IsCantorBasis.coe_basis {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β) :
    ⇑hβ.basis = β := by
  let _ : Nonempty (Fin (2 ^ L)) := ⟨⟨0, Nat.two_pow_pos L⟩⟩
  exact coe_basisOfLinearIndependentOfCardEqFinrank hβ.linearIndependent
    (by rw [Fintype.card_fin, gf2Pow_finrank])

/-- Pointwise evaluation of `IsCantorBasis.basis` at index `i`. -/
@[simp, grind =]
theorem IsCantorBasis.basis_apply {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    (i : Fin (2 ^ L)) :
    hβ.basis i = β i := by
  rw [hβ.coe_basis]

/-- Every binary extension `GF2Pow L` admits a Cantor basis over $\mathbb{F}_2$. -/
theorem exists_cantorBasis (L : ℕ) : ∃ β : Fin (2 ^ L) → GF2Pow L, IsCantorBasis L β := by
  obtain ⟨γ, hγ⟩ := Algebra.trace_surjective (ZMod 2) (GF2Pow L) 1
  let β : Fin (2 ^ L) → GF2Pow L := fun i ↦ frobDiff^[2 ^ L - 1 - (i : ℕ)] γ
  refine ⟨β, isCantorBasis_of_recurrence ?_ ?_⟩
  · dsimp [β]
    simp only [frobDiff_iterate_two_pow_sub_one_eq_trace, hγ, map_one]
  · intro i hi
    dsimp [β]
    have hstep : 2 ^ L - 1 - ((i : ℕ) - 1) = (2 ^ L - 1 - (i : ℕ)) + 1 := by
      have hiLt : (i : ℕ) < 2 ^ L := i.isLt
      omega
    rw [hstep, Function.iterate_succ_apply']

/-! ### 4. The Subspace Filtration $W_i$ and Basis-Independence -/

/-- The $\mathbb{F}_2$-subspace $W_i \subseteq \mathrm{GF}(2^{2^L})$ spanned by the first $i$
vectors $\{\beta(j) : j < i\}$ of a tuple $\beta$. -/
noncomputable def W (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (i : ℕ) :
    Submodule (ZMod 2) (GF2Pow L) :=
  Submodule.span (ZMod 2) (Set.range fun j : {j : Fin (2 ^ L) // (j : ℕ) < i} ↦ β j.1)

/-- Definitional unfolding of `W`. -/
theorem W_def (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (i : ℕ) :
    W L β i =
      Submodule.span (ZMod 2) (Set.range fun j : {j : Fin (2 ^ L) // (j : ℕ) < i} ↦ β j.1) := rfl

/-- `W L β i` is the $\mathbb{F}_2$-span of
`{x | ∃ j : Fin (2 ^ L), (j : ℕ) < i ∧ β j = x}`. -/
theorem W_eq_span_setOf (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (i : ℕ) :
    W L β i =
      Submodule.span (ZMod 2) {x : GF2Pow L | ∃ j : Fin (2 ^ L), (j : ℕ) < i ∧ β j = x} := by
  rw [W_def]
  congr 1
  ext x
  simp only [Set.mem_range, Subtype.exists, Set.mem_ofPred_eq]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, hx⟩⟩

/-- Every basis vector $\beta(j)$ with $j < i$ belongs to `W L β i`. -/
theorem mem_W_of_lt {L : ℕ} (β : Fin (2 ^ L) → GF2Pow L) {i : ℕ} {j : Fin (2 ^ L)}
    (hj : (j : ℕ) < i) : β j ∈ W L β i := by
  rw [W_def]
  exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

/-- At $i = 0$, $W_0 = \bot$. -/
@[simp]
theorem W_zero (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) : W L β 0 = ⊥ := by
  rw [W_def]
  have hempty : Set.range (fun j : {j : Fin (2 ^ L) // (j : ℕ) < 0} ↦ β j.1) = ∅ := by
    ext x
    simp
  rw [hempty, Submodule.span_empty]

/-- The filtration `W L β` is monotone in $i$. -/
theorem W_mono (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) : Monotone (W L β) := by
  intro i₁ i₂ hi
  rw [W_def, W_def]
  refine Submodule.span_mono ?_
  rintro x ⟨⟨j, hj⟩, rfl⟩
  exact ⟨⟨j, lt_of_lt_of_le hj hi⟩, rfl⟩

/-- For a Cantor basis, $W_i = \top$ whenever $2^L \le i$ (in particular, $W_{2^L} = \top$). -/
theorem W_eq_top {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {i : ℕ} (hi : 2 ^ L ≤ i) : W L β i = ⊤ := by
  rw [W_def]
  have hrange : Set.range (fun j : {j : Fin (2 ^ L) // (j : ℕ) < i} ↦ β j.1) = Set.range β := by
    ext x
    simp only [Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨j, _, hx⟩ ↦ ⟨j, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j, lt_of_lt_of_le j.isLt hi, hx⟩⟩
  rw [hrange]
  exact hβ.span_eq_top

/-- For a Cantor basis, $\dim_{\mathbb{F}_2}(W_i) = \min(i, 2^L)$. -/
theorem finrank_W {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β) (i : ℕ) :
    Module.finrank (ZMod 2) (W L β i) = min i (2 ^ L) := by
  rw [W_def]
  have hli : LinearIndependent (ZMod 2)
      (fun j : {j : Fin (2 ^ L) // (j : ℕ) < i} ↦ β j.1) :=
    hβ.linearIndependent.comp Subtype.val Subtype.val_injective
  have heq : {j : Fin (2 ^ L) // (j : ℕ) < i} ≃ Fin (min i (2 ^ L)) :=
    { toFun j := ⟨j.1, lt_min j.2 j.1.isLt⟩
      invFun k := ⟨⟨k.1, lt_of_lt_of_le k.2 (min_le_right _ _)⟩,
        lt_of_lt_of_le k.2 (min_le_left _ _)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [finrank_span_eq_card hli, Fintype.card_congr heq, Fintype.card_fin]

/-- The canonical basis-independent Cantor subspace $\ker(D^i) \subseteq \mathrm{GF}(2^{2^L})$. -/
noncomputable def cantorSubspace (L i : ℕ) : Submodule (ZMod 2) (GF2Pow L) :=
  LinearMap.ker (frobDiffLinearMap (GF2Pow L) ^ i)

/-- Definitional unfolding of `cantorSubspace`. -/
theorem cantorSubspace_def (L i : ℕ) :
    cantorSubspace L i = LinearMap.ker (frobDiffLinearMap (GF2Pow L) ^ i) := rfl

/-- Membership in `cantorSubspace L i` holds iff $D^{[i]}(x) = 0$. -/
@[simp, grind =]
theorem mem_cantorSubspace_iff (L i : ℕ) (x : GF2Pow L) :
    x ∈ cantorSubspace L i ↔ frobDiff^[i] x = 0 := by
  rw [cantorSubspace_def, LinearMap.mem_ker, frobDiffLinearMap_pow_apply]

/-- For every Cantor basis $\beta$ and every $i \in \mathbb{N}$,
$W_i = \ker(D^i) = \mathrm{cantorSubspace}(L, i)$. -/
theorem W_eq_cantorSubspace {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    (i : ℕ) : W L β i = cantorSubspace L i := by
  have hle : W L β i ≤ cantorSubspace L i := by
    rw [W_def, Submodule.span_le]
    rintro x ⟨⟨j, hj⟩, rfl⟩
    rw [SetLike.mem_coe, mem_cantorSubspace_iff]
    exact hβ.frobDiff_iterate_eq_zero j hj
  by_cases hi : i ≤ 2 ^ L
  · refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [finrank_W hβ i, min_eq_left hi, cantorSubspace_def]
    exact finrank_ker_frobDiffLinearMap_pow_le L i
  · have hi' : 2 ^ L ≤ i := Nat.le_of_not_ge hi
    have hsplit : i = (i - 2 ^ L) + 2 ^ L := by omega
    have htop : cantorSubspace L i = ⊤ := by
      rw [cantorSubspace_def, hsplit, pow_add, frobDiffLinearMap_pow_two_pow_eq_zero, mul_zero,
        LinearMap.ker_zero]
    rw [W_eq_top hβ hi', htop]

/-- Basis-independent kernel characterization of $W_i$. -/
theorem W_eq_ker_frobDiffLinearMap_pow {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) (i : ℕ) :
    W L β i = LinearMap.ker (frobDiffLinearMap (GF2Pow L) ^ i) :=
  (W_eq_cantorSubspace hβ i).trans (cantorSubspace_def L i)

/-- **Basis-independence of $W_i$**: any two Cantor bases of `GF2Pow L` generate the exact same
filtration $W_i$. -/
theorem W_eq_of_isCantorBasis {L : ℕ} {β₁ β₂ : Fin (2 ^ L) → GF2Pow L}
    (hβ₁ : IsCantorBasis L β₁) (hβ₂ : IsCantorBasis L β₂) (i : ℕ) :
    W L β₁ i = W L β₂ i := by
  rw [W_eq_cantorSubspace hβ₁ i, W_eq_cantorSubspace hβ₂ i]

/-- At $i = 0$, `cantorSubspace L 0 = ⊥`. -/
@[simp]
theorem cantorSubspace_zero (L : ℕ) : cantorSubspace L 0 = ⊥ := by
  rw [cantorSubspace_def, pow_zero, Module.End.one_eq_id, LinearMap.ker_id]

/-- For $2^L \le i$, `cantorSubspace L i = ⊤`. -/
theorem cantorSubspace_eq_top {L i : ℕ} (hi : 2 ^ L ≤ i) : cantorSubspace L i = ⊤ := by
  obtain ⟨β, hβ⟩ := exists_cantorBasis L
  rw [← W_eq_cantorSubspace hβ, W_eq_top hβ hi]

/-- The $\mathbb{F}_2$-dimension of `cantorSubspace L i` equals $\min(i, 2^L)$. -/
theorem finrank_cantorSubspace (L i : ℕ) :
    Module.finrank (ZMod 2) (cantorSubspace L i) = min i (2 ^ L) := by
  obtain ⟨β, hβ⟩ := exists_cantorBasis L
  rw [← W_eq_cantorSubspace hβ, finrank_W hβ i]

/-- Shifting by $D^{[s]}$ preserves and reflects membership between `cantorSubspace L m` and
`cantorSubspace L (m - s)` whenever $s \le m$. -/
theorem frobDiff_iterate_mem_cantorSubspace_iff {L s m : ℕ} (hsm : s ≤ m) (x : GF2Pow L) :
    frobDiff^[s] x ∈ cantorSubspace L (m - s) ↔ x ∈ cantorSubspace L m := by
  rw [mem_cantorSubspace_iff, mem_cantorSubspace_iff, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hsm]

/-- Shifting by $D^{[s]}$ preserves and reflects membership between $W_m$ and $W_{m - s}$
whenever $s \le m$. -/
theorem frobDiff_iterate_mem_W_iff {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {s m : ℕ} (hsm : s ≤ m) (x : GF2Pow L) :
    frobDiff^[s] x ∈ W L β (m - s) ↔ x ∈ W L β m := by
  rw [W_eq_cantorSubspace hβ, W_eq_cantorSubspace hβ, frobDiff_iterate_mem_cantorSubspace_iff hsm]

/-- If $a \notin W_m$ and $2^r \le m$, then $a^{2^{2^r}} - a \notin W_{m - 2^r}$. -/
theorem pow_two_pow_sub_notMem_W {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {r m : ℕ} (hrm : 2 ^ r ≤ m) {a : GF2Pow L} (ha : a ∉ W L β m) :
    a ^ 2 ^ (2 ^ r) - a ∉ W L β (m - 2 ^ r) := by
  rw [pow_two_pow_sub_eq_frobDiff_iterate, frobDiff_iterate_mem_W_iff hβ hrm]
  exact ha

end Papers.arxiv_2505_03101
