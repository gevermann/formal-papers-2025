module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Vega, Félix Hernández, "The
   Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two",
   arXiv:2506.11349, https://arxiv.org/abs/2506.11349, DOI:
   https://doi.org/10.1109/tit.2025.3639204. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.InformationTheory.Coding.CompleteWeight
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import TauCeti.InformationTheory.Coding.Weight.Enumerator
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Cyclotomic Classes, Irreducible Cyclic Codes of Dimension Two, and Polynomial Divisors

Standing finite-field notation, cyclotomic classes in $\mathbb{F}_{q^2}$, trace representation of
irreducible cyclic codes $\mathcal{C}_N$ of length $n$ ($nN = q^2 - 1$), and polynomial divisor
characterizations for $x^{q+1} - c$ over $\mathbb{F}_q$.

## Source correspondence

* `GVegaIEEE25.tex`:
  - Section II (`\label{secdos}`, lines 84–95): finite-field setup and cyclotomic classes.
  - Definition 2 (`\label{defuno}`, lines 144–156): `traceCodeword`, `irreducibleCyclicCode`, and
    `isCyclicCode_irreducibleCyclicCode`.
  - Proposition 1 (`\label{prouno}`, lines 181–199): divisors of $x^{q+1} - c$
    in $\mathbb{F}_q[x]$ (`X_pow_succ_sub_C_eq_prod_cyclotomicClass`,
    `quadratic_sub_dvd_X_pow_succ_sub_C_iff`, `quadratic_add_dvd_X_pow_succ_sub_C_iff`,
    `linear_sub_dvd_X_pow_succ_sub_C_iff`, `linear_add_dvd_X_pow_succ_sub_C_iff`,
    `monic_irreducible_dvd_X_pow_succ_sub_C_dichotomy`).

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2506_11349

/-! ### Standing finite-field setup and quadratic Frobenius identities -/

section FiniteFieldSetup

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

private lemma one_lt_card_field : 1 < Fintype.card F := Fintype.one_lt_card

private lemma sq_sub_one_pos {q : ℕ} (hq : 1 < q) : 0 < q ^ 2 - 1 := by
  have : 4 ≤ q ^ 2 := by nlinarith
  omega

private lemma prod_succ_sub_one {q : ℕ} (hq : 1 < q) : (q + 1) * (q - 1) = q ^ 2 - 1 := by
  zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring

private lemma pow_add_mul_eq {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (r t : ℕ) : ζ ^ (r + n * t) = ζ ^ r := by
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private lemma char_eq_two_of_even_card {K : Type*} [Field K] [Fintype K]
    (heven : Even (Fintype.card K)) : ringChar K = 2 := by
  rcases FiniteField.card' K with ⟨p, hcharp, _, hp', hcard⟩; rw [hcard] at heven
  exact (CharP.eq K (ringChar.of_eq rfl) hcharp).trans ((Nat.prime_dvd_prime_iff_eq
    Nat.prime_two hp').mp (Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp heven))).symm

omit [Field F] [Algebra F E] in
private lemma charP_two_of_card_sq {q : ℕ} (hq2 : Fintype.card E = q ^ 2) (hq_even : Even q) :
    CharP E 2 := ringChar.of_eq (char_eq_two_of_even_card
  (by rcases hq_even with ⟨t, ht⟩; exact ⟨2 * t ^ 2, by rw [hq2, ht]; ring⟩))

/-- If `Fintype.card E = Fintype.card F ^ 2`, then `Module.finrank F E = 2`. -/
theorem finrank_eq_two (hq2 : Fintype.card E = Fintype.card F ^ 2) : Module.finrank F E = 2 := by
  have hcard : Fintype.card E = Fintype.card F ^ Module.finrank F E := Module.card_eq_pow_finrank
  rw [hq2] at hcard; exact Nat.pow_right_injective one_lt_card_field hcard.symm

/-- If `γ` is a primitive `(q^2 - 1)`-st root of unity in `E` and
`algebraMap F E α = γ ^ (q + 1)`, then `α` is a primitive `(q - 1)`-st root of unity in `F`. -/
theorem isPrimitiveRoot_alpha {γ : E} (hq2 : Fintype.card E = Fintype.card F ^ 2)
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) :
    IsPrimitiveRoot α (Fintype.card F - 1) := by
  have _ := hq2; have hq : 1 < Fintype.card F := one_lt_card_field
  have hpow := hγ.pow (sq_sub_one_pos hq) (prod_succ_sub_one hq).symm
  rw [← hα] at hpow; exact hpow.of_map_of_injective (RingHom.injective (algebraMap F E))

private noncomputable def frobeniusAlgEquiv : E ≃ₐ[F] E :=
  AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom F E)
    ⟨RingHom.injective _, Finite.surjective_of_injective (RingHom.injective _)⟩

private lemma frobeniusAlgEquiv_apply (x : E) :
    (frobeniusAlgEquiv : E ≃ₐ[F] E) x = x ^ Fintype.card F :=
  FiniteField.coe_frobeniusAlgHom F E ▸ rfl

private lemma refl_ne_frobeniusAlgEquiv (hq2 : Fintype.card E = Fintype.card F ^ 2) :
    (AlgEquiv.refl : E ≃ₐ[F] E) ≠ frobeniusAlgEquiv := by
  intro heq; have hcard_eq := Fintype.card_of_bijective
    (TauCeti.algebraMap_bijective_of_pow_card_eq_self (K := F) (L := E) fun x : E ↦ by
      rw [← frobeniusAlgEquiv_apply, ← heq, AlgEquiv.coe_refl, id_eq])
  have hq : 1 < Fintype.card F := one_lt_card_field; rw [hq2] at hcard_eq; nlinarith

private lemma trace_and_norm_eq (hq2 : Fintype.card E = Fintype.card F ^ 2) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + x ^ Fintype.card F ∧
      algebraMap F E (Algebra.norm F x) = x ^ (Fintype.card F + 1) := by
  have : FiniteDimensional F E :=
    FiniteDimensional.of_finrank_pos (by rw [finrank_eq_two hq2]; omega)
  classical
  have huniv : ({AlgEquiv.refl, frobeniusAlgEquiv} : Finset (E ≃ₐ[F] E)) = Finset.univ :=
    Finset.eq_univ_of_card _ ((Finset.card_pair (refl_ne_frobeniusAlgEquiv hq2)).trans
      (by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F E, finrank_eq_two hq2]))
  exact ⟨by rw [trace_eq_sum_automorphisms, ← huniv, Finset.sum_pair
      (refl_ne_frobeniusAlgEquiv hq2), AlgEquiv.coe_refl, id_eq, frobeniusAlgEquiv_apply],
    by rw [Algebra.norm_eq_prod_automorphisms, ← huniv, Finset.prod_pair
      (refl_ne_frobeniusAlgEquiv hq2), AlgEquiv.coe_refl, id_eq, frobeniusAlgEquiv_apply,
      pow_succ']⟩

/-- In a quadratic extension `E / F` with `Fintype.card E = Fintype.card F ^ 2`, the field trace
satisfies `algebraMap F E (Algebra.trace F E x) = x + x ^ Fintype.card F`. -/
theorem algebraMap_trace_eq (hq2 : Fintype.card E = Fintype.card F ^ 2) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + x ^ Fintype.card F := (trace_and_norm_eq hq2 x).1

/-- In a quadratic extension `E / F` with `Fintype.card E = Fintype.card F ^ 2`, the field norm
satisfies `algebraMap F E (Algebra.norm F x) = x ^ (Fintype.card F + 1)`. -/
theorem algebraMap_norm_eq (hq2 : Fintype.card E = Fintype.card F ^ 2) (x : E) :
    algebraMap F E (Algebra.norm F x) = x ^ (Fintype.card F + 1) := (trace_and_norm_eq hq2 x).2

/-- Discrete logarithm in a finite field `K` with respect to a primitive `(card K - 1)`-st root
of unity `ζ`. -/
theorem exists_pow_eq_of_isPrimitiveRoot {K : Type*} [Field K] [Fintype K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (Fintype.card K - 1)) {x : K} (hx : x ≠ 0) :
    ∃ k < Fintype.card K - 1, ζ ^ k = x := by
  classical
  set m := Fintype.card K - 1; have hK : 1 < Fintype.card K := one_lt_card_field
  have hsub : (Finset.range m).image (fun k ↦ ζ ^ k) ⊆ Finset.univ.erase 0 := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨pow_ne_zero _ (hζ.ne_zero (by omega)), Finset.mem_univ _⟩
  have hcard : (Finset.univ.erase (0 : K)).card ≤
      ((Finset.range m).image (fun k ↦ ζ ^ k)).card := by
    rw [Finset.card_image_of_injOn fun a ha b hb hab ↦
        hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab,
      Finset.card_range, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  rcases Finset.mem_image.mp (heq ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
    with ⟨k, hk, hkx⟩
  exact ⟨k, Finset.mem_range.mp hk, hkx⟩

/-- In odd characteristic, `-1` equals `ζ ^ ((card K - 1) / 2)` for any primitive
`(card K - 1)`-st root of unity `ζ`. -/
theorem neg_one_eq_pow_half {K : Type*} [Field K] [Fintype K] {ζ : K}
    (hodd : Odd (Fintype.card K)) (hζ : IsPrimitiveRoot ζ (Fintype.card K - 1)) :
    (-1 : K) = ζ ^ ((Fintype.card K - 1) / 2) := by
  set m := Fintype.card K - 1; have hK : 1 < Fintype.card K := one_lt_card_field
  rcases hodd with ⟨t, ht⟩; have hm_eq : m = 2 * t := by dsimp [m]; omega
  have hsq : (ζ ^ (m / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show m / 2 = t by omega, mul_comm t 2, ← hm_eq]; exact hζ.pow_eq_one
  exact ((sq_eq_one_iff.mp hsq).resolve_left
    (hζ.pow_ne_one_of_pos_of_lt (by omega : m / 2 ≠ 0) (by omega : m / 2 < m))).symm

private lemma pow_eq_pow_iff_modEq {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn_pos : 0 < n) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ a ≡ b [MOD n] := by
  rw [Nat.ModEq]; have hsplit : ∀ k : ℕ, ζ ^ k = ζ ^ (k % n) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k n, add_comm, pow_add_mul_eq hζ]
  rw [hsplit a, hsplit b]
  exact ⟨fun h ↦ hζ.pow_inj (Nat.mod_lt a hn_pos) (Nat.mod_lt b hn_pos) h, fun h ↦ by rw [h]⟩

omit [Algebra F E] in
private lemma one_lt_of_card_sq {q : ℕ} (hq2 : Fintype.card E = q ^ 2) : 1 < q := by
  have hE : 1 < Fintype.card E := one_lt_card_field; rw [hq2] at hE; nlinarith

omit [Algebra F E] in
/-- Arithmetic and primitive-root identities for a quadratic extension `E / F` with
`Fintype.card E = Fintype.card F ^ 2`. -/
theorem quad_cyclotomic_setup (hq2 : Fintype.card E = Fintype.card F ^ 2)
    {γ : E} (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) :
    1 < Fintype.card F ∧ IsPrimitiveRoot γ (Fintype.card E - 1) ∧ 0 < Fintype.card F - 1 ∧
      (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 ∧
      (Fintype.card F - 1) ∣ Fintype.card E - 1 ∧
      (Fintype.card E - 1) / (Fintype.card F - 1) = Fintype.card F + 1 := by
  set q := Fintype.card F; have hq : 1 < q := one_lt_card_field
  have hq_sub_pos : 0 < q - 1 := by omega
  have hprod_q := prod_succ_sub_one hq
  refine ⟨hq, by rwa [hq2], hq_sub_pos, hprod_q,
    hq2 ▸ ⟨q + 1, hprod_q.symm.trans (mul_comm _ _)⟩,
    by rw [hq2, ← hprod_q, mul_comm, Nat.mul_div_cancel_left _ hq_sub_pos]⟩

end FiniteFieldSetup

/-! ### Cyclotomic classes in $\mathbb{F}_{q^2}$ -/

section CyclotomicClasses

section MonoidCyclotomic

variable {E : Type*} [Monoid E]

/-- The `i`-th cyclotomic class of order `N` generated by `γ`, defined as
`{x | ∃ k : ℕ, x = γ ^ (i + N * k)}`. -/
@[expose] def cyclotomicClass (γ : E) (N : ℕ) (i : ℕ) : Set E :=
  {x : E | ∃ k : ℕ, x = γ ^ (i + N * k)}

theorem cyclotomicClass_def (γ : E) (N : ℕ) (i : ℕ) :
    cyclotomicClass γ N i = {x : E | ∃ k : ℕ, x = γ ^ (i + N * k)} := rfl

@[simp, grind =]
theorem mem_cyclotomicClass_iff {γ : E} {N i : ℕ} {x : E} :
    x ∈ cyclotomicClass γ N i ↔ ∃ k : ℕ, x = γ ^ (i + N * k) := Iff.rfl

/-- Coset refinement: when `1 < q`, `N ∣ q - 1`, and `0 < N`, `cyclotomicClass γ N l` decomposes
into the union of `(q - 1) / N` cyclotomic classes of order `q - 1`. -/
theorem cyclotomicClass_sub_union (γ : E) {q N : ℕ} (hq : 1 < q)
    (hN_pos : 0 < N) (hN_dvd : N ∣ q - 1) (l : ℕ) :
    cyclotomicClass γ N l =
      ⋃ m ∈ Finset.range ((q - 1) / N), cyclotomicClass γ (q - 1) (l + N * m) := by
  set d := (q - 1) / N; have hNd : N * d = q - 1 := Nat.mul_div_cancel' hN_dvd
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hN_dvd) hN_pos
  ext x; simp only [mem_cyclotomicClass_iff, Finset.mem_range, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k % d, Nat.mod_lt k hd_pos, k / d, hk.trans (congrArg (γ ^ ·) ?_)⟩,
    fun ⟨m, _, j, hx⟩ ↦ ⟨m + d * j, hx.trans (congrArg (γ ^ ·) (by rw [← hNd]; ring))⟩⟩
  calc l + N * k = l + N * (d * (k / d) + k % d) := by rw [Nat.div_add_mod]
    _ = l + N * (k % d) + (q - 1) * (k / d) := by rw [← hNd]; ring

end MonoidCyclotomic

section FinsetCyclotomic

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]

/-- Finset realization of the `i`-th cyclotomic class of order `N` in a finite field `E`. -/
@[expose] def cyclotomicClassFinset (γ : E) (N : ℕ) (i : ℕ) : Finset E :=
  (Finset.range ((Fintype.card E - 1) / N)).image (fun r ↦ γ ^ (i + N * r))

theorem cyclotomicClassFinset_def (γ : E) (N : ℕ) (i : ℕ) :
    cyclotomicClassFinset γ N i =
      (Finset.range ((Fintype.card E - 1) / N)).image (fun r ↦ γ ^ (i + N * r)) := rfl

/-- When `N ∣ card E - 1` and `0 < N`, `cyclotomicClassFinset γ N i` coerces to
`cyclotomicClass γ N i`. -/
theorem coe_cyclotomicClassFinset {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) {N : ℕ} (hN_pos : 0 < N)
    (hN_dvd : N ∣ Fintype.card E - 1) (i : ℕ) :
    (cyclotomicClassFinset γ N i : Set E) = cyclotomicClass γ N i := by
  ext x; rw [cyclotomicClassFinset_def]
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
    mem_cyclotomicClass_iff]
  refine ⟨fun ⟨r, _, hrx⟩ ↦ ⟨r, hrx.symm⟩, fun ⟨k, hx⟩ ↦ ?_⟩
  subst hx
  set m := Fintype.card E - 1; set d := m / N; have hE : 1 < Fintype.card E := one_lt_card_field
  have hNd : N * d = m := Nat.mul_div_cancel' hN_dvd
  refine ⟨k % d, Nat.mod_lt k (Nat.div_pos (Nat.le_of_dvd (by omega) hN_dvd) hN_pos), ?_⟩
  rw [← pow_add_mul_eq hγ (i + N * (k % d)) (k / d)]
  congr 1
  calc i + N * (k % d) + m * (k / d) = i + N * (k % d) + (N * d) * (k / d) := by rw [← hNd]
    _ = i + N * (d * (k / d) + k % d) := by ring
    _ = i + N * k := by rw [Nat.div_add_mod]

@[simp, grind =]
theorem mem_cyclotomicClassFinset_iff {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) {N : ℕ} (hN_pos : 0 < N)
    (hN_dvd : N ∣ Fintype.card E - 1) (i : ℕ) {x : E} :
    x ∈ cyclotomicClassFinset γ N i ↔ x ∈ cyclotomicClass γ N i := by
  rw [← Finset.mem_coe, coe_cyclotomicClassFinset hγ hN_pos hN_dvd]

/-- Exact cardinality `(card E - 1) / N` of a cyclotomic class of order `N`. -/
theorem card_cyclotomicClassFinset {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) {N : ℕ} (hN_pos : 0 < N)
    (hN_dvd : N ∣ Fintype.card E - 1) (i : ℕ) :
    (cyclotomicClassFinset γ N i).card = (Fintype.card E - 1) / N := by
  set m := Fintype.card E - 1; have hE : 1 < Fintype.card E := one_lt_card_field
  have hNd : N * (m / N) = m := Nat.mul_div_cancel' hN_dvd
  rw [cyclotomicClassFinset_def, Finset.card_image_of_injOn, Finset.card_range]
  exact fun a ha b hb hab ↦ Nat.eq_of_mul_eq_mul_left hN_pos (hγ.pow_inj
    (hNd ▸ Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp ha) hN_pos)
    (hNd ▸ Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hb) hN_pos)
    (mul_left_cancel₀ (pow_ne_zero i (hγ.ne_zero (by omega))) (by simpa [pow_add] using hab)))

end FinsetCyclotomic

section FieldCyclotomic

variable {E : Type*} [Field E] [Fintype E]

/-- Cyclotomic classes depend only on the residue of the index modulo `N`. -/
theorem cyclotomicClass_mod {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) {N : ℕ} (hN_pos : 0 < N)
    (hN_dvd : N ∣ Fintype.card E - 1) (i : ℕ) :
    cyclotomicClass γ N i = cyclotomicClass γ N (i % N) := by
  set m := Fintype.card E - 1; set d := m / N; have hE : 1 < Fintype.card E := one_lt_card_field
  have hNd : N * d = m := Nat.mul_div_cancel' hN_dvd
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hN_dvd) hN_pos
  have hi : N * (i / N) + i % N = i := Nat.div_add_mod i N
  ext x; simp only [mem_cyclotomicClass_iff]; constructor
  · rintro ⟨k, rfl⟩; refine ⟨i / N + k, congrArg (γ ^ ·) ?_⟩
    calc i + N * k = N * (i / N) + i % N + N * k := by rw [hi]
      _ = i % N + N * (i / N + k) := by ring
  · rintro ⟨k, rfl⟩; refine ⟨k + (i / N) * (d - 1), ?_⟩
    have hd1 : N * (d - 1) + N = m := by
      rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right N hd_pos), hNd]
    have hexp : i + N * (k + (i / N) * (d - 1)) = (i % N + N * k) + m * (i / N) := by
      calc i + N * (k + (i / N) * (d - 1)) =
            (N * (i / N) + i % N) + N * (k + (i / N) * (d - 1)) := by rw [hi]
        _ = (i % N + N * k) + (N * (d - 1) + N) * (i / N) := by ring
        _ = (i % N + N * k) + m * (i / N) := by rw [hd1]
    rw [hexp, pow_add_mul_eq hγ]

/-- Pairwise disjointness of the `(q - 1) / N` cyclotomic classes of order `q - 1` partitioning
`cyclotomicClass γ N l`. -/
theorem pairwiseDisjoint_cyclotomicClass_sub {γ : E} {q N : ℕ}
    (hq2 : Fintype.card E = q ^ 2) (hγ : IsPrimitiveRoot γ (q ^ 2 - 1))
    (hN_pos : 0 < N) (hN_dvd : N ∣ q - 1) (l : ℕ) :
    Set.PairwiseDisjoint (Finset.range ((q - 1) / N) : Set ℕ)
      (fun m ↦ cyclotomicClass γ (q - 1) (l + N * m)) := by
  have hq : 1 < q := one_lt_of_card_sq hq2; have hprod := prod_succ_sub_one hq
  intro m₁ hm₁ m₂ hm₂ hne; rw [Function.onFun, Set.disjoint_left]; rintro x ⟨j₁, rfl⟩ ⟨j₂, hxeq⟩
  have hpow_eq : γ ^ (N * m₁ + (q - 1) * j₁) = γ ^ (N * m₂ + (q - 1) * j₂) := by
    apply mul_left_cancel₀ (pow_ne_zero l (hγ.ne_zero (sq_sub_one_pos hq).ne'))
    rw [← pow_add, ← pow_add, ← add_assoc, ← add_assoc]
    exact hxeq
  have hmod := Nat.ModEq.of_dvd ⟨q + 1, by rw [← hprod, mul_comm]⟩
    ((pow_eq_pow_iff_modEq hγ (sq_sub_one_pos hq) _ _).mp hpow_eq)
  rw [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ((Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hm₁) hN_pos).trans_eq
      (Nat.mul_div_cancel' hN_dvd)),
    Nat.mod_eq_of_lt ((Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hm₂) hN_pos).trans_eq
      (Nat.mul_div_cancel' hN_dvd))] at hmod
  exact hne (Nat.eq_of_mul_eq_mul_left hN_pos hmod)

/-- Negation stability of `cyclotomicClass γ (q - 1) i`: `r ∈ C_i ↔ -r ∈ C_i`. -/
theorem neg_mem_cyclotomicClass_iff {γ : E} {q : ℕ}
    (hq2 : Fintype.card E = q ^ 2) (hγ : IsPrimitiveRoot γ (q ^ 2 - 1)) (i : ℕ) (r : E) :
    r ∈ cyclotomicClass γ (q - 1) i ↔ -r ∈ cyclotomicClass γ (q - 1) i := by
  suffices h : ∀ x : E, x ∈ cyclotomicClass γ (q - 1) i → -x ∈ cyclotomicClass γ (q - 1) i from
    ⟨h r, fun hr ↦ neg_neg r ▸ h (-r) hr⟩
  rintro x ⟨k, rfl⟩; rcases Nat.even_or_odd q with ⟨t, rfl⟩ | hq_odd
  · have : CharP E 2 := charP_two_of_card_sq hq2 ⟨t, rfl⟩; rw [CharTwo.neg_eq]; exact ⟨k, rfl⟩
  · have hq : 1 < q := one_lt_of_card_sq hq2
    have hm1 : (-1 : E) = γ ^ ((q ^ 2 - 1) / 2) := by
      have := neg_one_eq_pow_half (hq2 ▸ hq_odd.pow) (by rwa [hq2] : IsPrimitiveRoot γ _)
      rwa [hq2] at this
    have hprod : (q - 1) * ((q + 1) / 2) = (q ^ 2 - 1) / 2 := by
      rcases hq_odd.add_odd odd_one with ⟨t, ht⟩
      have hsq : q ^ 2 - 1 = 2 * ((q - 1) * t) := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
        have ht' : (q : ℤ) + 1 = 2 * (t : ℤ) := by exact_mod_cast (by omega : q + 1 = 2 * t)
        nlinarith
      rw [show (q + 1) / 2 = t by omega, hsq, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨k + (q + 1) / 2, ?_⟩; rw [← neg_one_mul, hm1, ← pow_add]; congr 1; rw [← hprod]; ring

/-- Frobenius stability of `cyclotomicClass γ (q - 1) i`: `r ∈ C_i ↔ r ^ q ∈ C_i`. -/
theorem frobenius_mem_cyclotomicClass_iff {γ : E} {q : ℕ}
    (hq2 : Fintype.card E = q ^ 2) (hγ : IsPrimitiveRoot γ (q ^ 2 - 1)) (i : ℕ) (r : E) :
    r ∈ cyclotomicClass γ (q - 1) i ↔ r ^ q ∈ cyclotomicClass γ (q - 1) i := by
  have _ := hγ; have hq : 1 < q := one_lt_of_card_sq hq2
  have hqq : ∀ x : E, (x ^ q) ^ q = x := fun x ↦ by
    rw [← pow_mul, ← sq, ← hq2]; exact FiniteField.pow_card x
  suffices h : ∀ x : E, x ∈ cyclotomicClass γ (q - 1) i → x ^ q ∈ cyclotomicClass γ (q - 1) i from
    ⟨h r, fun hr ↦ hqq r ▸ h (r ^ q) hr⟩
  rintro x ⟨k, rfl⟩; refine ⟨i + q * k, ?_⟩
  rw [← pow_mul]; congr 1; zify [show 1 ≤ q by omega]; ring

/-- Orbit parametrization: if `a ∈ cyclotomicClass γ (q - 1) i`, then
`cyclotomicClass γ (q - 1) i`
is the image of `k : Fin (q + 1) ↦ a * γ ^ ((q - 1) * (k : ℕ))`. -/
theorem cyclotomicClass_eq_range_mul_pow {γ : E} {q : ℕ}
    (hq2 : Fintype.card E = q ^ 2) (hγ : IsPrimitiveRoot γ (q ^ 2 - 1)) {i : ℕ} {a : E}
    (ha : a ∈ cyclotomicClass γ (q - 1) i) :
    cyclotomicClass γ (q - 1) i =
      Set.range (fun k : Fin (q + 1) ↦ a * γ ^ ((q - 1) * (k : ℕ))) := by
  classical
  have hq : 1 < q := one_lt_of_card_sq hq2; have hq_sub_pos : 0 < q - 1 := by omega
  have hγ' : IsPrimitiveRoot γ (Fintype.card E - 1) := by rwa [hq2]
  have hprod : (q + 1) * (q - 1) = q ^ 2 - 1 := prod_succ_sub_one hq
  have hq_sub_dvd : (q - 1) ∣ Fintype.card E - 1 := hq2 ▸ ⟨q + 1, hprod.symm.trans (mul_comm _ _)⟩
  have hdiv : (Fintype.card E - 1) / (q - 1) = q + 1 := by
    rw [hq2, ← hprod, mul_comm, Nat.mul_div_cancel_left _ hq_sub_pos]
  rcases ha with ⟨j, rfl⟩; ext x
  rw [← mem_cyclotomicClassFinset_iff hγ' hq_sub_pos hq_sub_dvd, cyclotomicClassFinset_def, hdiv]
  simp only [Finset.mem_image, Finset.mem_range, Set.mem_range, ← pow_add]; constructor
  · rintro ⟨r, hr, rfl⟩; let k : ℕ := ((q + 1) + r - j % (q + 1)) % (q + 1)
    refine ⟨⟨k, Nat.mod_lt _ (by omega)⟩, ?_⟩
    have hj_lt : j % (q + 1) < q + 1 := Nat.mod_lt j (by omega)
    have hmod_eq : (j + k) % (q + 1) = r := by
      dsimp only [k]; rw [Nat.add_mod_mod, Nat.add_mod j, Nat.add_mod_mod,
        show j % (q + 1) + (q + 1 + r - j % (q + 1)) = r + (q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    rw [← pow_add_mul_eq hγ (i + (q - 1) * r) ((j + k) / (q + 1))]; congr 1
    rw [show i + (q - 1) * j + (q - 1) * k = i + (q - 1) * (j + k) by ring]
    nth_rw 1 [← Nat.div_add_mod (j + k) (q + 1)]; rw [hmod_eq, ← hprod]; ring
  · rintro ⟨⟨k, _⟩, rfl⟩
    have hmem : γ ^ (i + (q - 1) * (j + k)) ∈ cyclotomicClass γ (q - 1) i := ⟨j + k, rfl⟩
    rw [← mem_cyclotomicClassFinset_iff hγ' hq_sub_pos hq_sub_dvd,
      cyclotomicClassFinset_def, hdiv] at hmem
    simpa [add_assoc, mul_add] using hmem

/-- The orbit map `k : Fin (q + 1) ↦ a * γ ^ ((q - 1) * (k : ℕ))` is injective when `a ≠ 0`. -/
theorem injective_mul_pow_sub_one {γ : E} {q : ℕ}
    (hq2 : Fintype.card E = q ^ 2) (hγ : IsPrimitiveRoot γ (q ^ 2 - 1)) {a : E} (ha : a ≠ 0) :
    Function.Injective (fun k : Fin (q + 1) ↦ a * γ ^ ((q - 1) * (k : ℕ))) := by
  have hq : 1 < q := one_lt_of_card_sq hq2; have hq_sub_pos : 0 < q - 1 := by omega
  have hprod : (q - 1) * (q + 1) = q ^ 2 - 1 := (prod_succ_sub_one hq).symm ▸ mul_comm _ _
  exact fun k₁ k₂ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_left hq_sub_pos
    (hγ.pow_inj (hprod ▸ Nat.mul_lt_mul_of_pos_left k₁.2 hq_sub_pos)
      (hprod ▸ Nat.mul_lt_mul_of_pos_left k₂.2 hq_sub_pos) (mul_left_cancel₀ ha h)))

end FieldCyclotomic

end CyclotomicClasses

/-! ### Irreducible cyclic codes of dimension at most two (Definition 2) -/

section IrreducibleCyclicCodeDef

section TraceCode

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- The trace codeword `c_N(a) = (Tr_{E/F}(a * γ^(N * k)))_{k=0}^{n-1}` in `Fin n → F`. -/
@[expose] noncomputable def traceCodeword (γ : E) (N n : ℕ) (a : E) : Fin n → F :=
  fun k ↦ Algebra.trace F E (a * γ ^ (N * (k : ℕ)))

theorem traceCodeword_def (γ : E) (N n : ℕ) (a : E) :
    traceCodeword F γ N n a = fun k : Fin n ↦ Algebra.trace F E (a * γ ^ (N * (k : ℕ))) := rfl

@[simp, grind =]
theorem traceCodeword_apply (γ : E) (N n : ℕ) (a : E) (k : Fin n) :
    traceCodeword F γ N n a k = Algebra.trace F E (a * γ ^ (N * (k : ℕ))) := rfl

/-- `traceCodeword F γ N n a` equals `TauCeti.cyclicEvalMap n (γ ^ N) (Algebra.trace F E) a`. -/
theorem traceCodeword_eq_cyclicEvalMap (γ : E) (N n : ℕ) (a : E) :
    traceCodeword F γ N n a = TauCeti.cyclicEvalMap n (γ ^ N) (Algebra.trace F E) a := by
  ext k; rw [traceCodeword_apply, TauCeti.cyclicEvalMap_apply, ← pow_mul]

/-- The irreducible cyclic code `C_N = {c_N(a) | a ∈ E}` of length `n` over `F`. -/
@[expose] noncomputable def irreducibleCyclicCode (γ : E) (N n : ℕ) :
    TauCeti.LinearCode F (Fin n) :=
  LinearMap.range (TauCeti.cyclicEvalMap n (γ ^ N) (Algebra.trace F E))

theorem irreducibleCyclicCode_def (γ : E) (N n : ℕ) :
    irreducibleCyclicCode F γ N n =
      LinearMap.range (TauCeti.cyclicEvalMap n (γ ^ N) (Algebra.trace F E)) := rfl

/-- `irreducibleCyclicCode F γ N n` equals
`TauCeti.cyclicEvalCode n (γ ^ N) (Algebra.trace F E)`. -/
theorem irreducibleCyclicCode_eq_cyclicEvalCode (γ : E) (N n : ℕ) :
    irreducibleCyclicCode F γ N n = TauCeti.cyclicEvalCode n (γ ^ N) (Algebra.trace F E) := rfl

theorem traceCodeword_mem_irreducibleCyclicCode (γ : E) (N n : ℕ) (a : E) :
    traceCodeword F γ N n a ∈ irreducibleCyclicCode F γ N n := by
  rw [irreducibleCyclicCode_def, LinearMap.mem_range, traceCodeword_eq_cyclicEvalMap]
  exact ⟨a, rfl⟩

end TraceCode

@[simp, grind =]
theorem mem_irreducibleCyclicCode_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {γ : E} {N n : ℕ} {v : Fin n → F} :
    v ∈ irreducibleCyclicCode F γ N n ↔ ∃ a : E, traceCodeword F γ N n a = v := by
  simp only [irreducibleCyclicCode_def, LinearMap.mem_range, traceCodeword_eq_cyclicEvalMap]

/-- Right circular shift on `traceCodeword F γ N n a` multiplies `a` by `γ ^ (N * (n - 1))`. -/
theorem cyclicShift_traceCodeword (F : Type*) {E : Type*} [Field F] [Fintype E] [Field E]
    [Algebra F E] {γ : E} (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card E - 1) (a : E) :
    TauCeti.cyclicShift F n (traceCodeword F γ N n a) =
      traceCodeword F γ N n (a * γ ^ (N * (n - 1))) := by
  have hE : 1 < Fintype.card E := one_lt_card_field
  have : NeZero n := ⟨fun h ↦ by rw [h, zero_mul] at hnN; omega⟩
  rw [traceCodeword_eq_cyclicEvalMap, TauCeti.cyclicShift_cyclicEvalMap
    (by rw [← pow_mul, mul_comm, hnN]; exact hγ.pow_eq_one),
    traceCodeword_eq_cyclicEvalMap, ← pow_mul]

/-- For `n * N = card E - 1`, `irreducibleCyclicCode F γ N n` is a cyclic linear code. -/
theorem isCyclicCode_irreducibleCyclicCode (F : Type*) {E : Type*} [Field F] [Fintype E] [Field E]
    [Algebra F E] {γ : E} (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card E - 1) :
    TauCeti.IsCyclicCode (irreducibleCyclicCode F γ N n) := by
  have hE : 1 < Fintype.card E := one_lt_card_field
  have : NeZero n := ⟨fun h ↦ by rw [h, zero_mul] at hnN; omega⟩
  exact TauCeti.isCyclicCode_cyclicEvalCode
    (by rw [← pow_mul, mul_comm, hnN]; exact hγ.pow_eq_one) (Algebra.trace F E)

end IrreducibleCyclicCodeDef

/-! ### Preliminary polynomial divisor results (Proposition 1) -/

section PreliminaryResults

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

omit [Fintype F] [Fintype E] in
/-- Any `e : F` whose image under `algebraMap F E` lies in `cyclotomicClass γ N i` is nonzero. -/
theorem ne_zero_of_algebraMap_mem_cyclotomicClass {γ : E} {N i : ℕ}
    (hγ_ne : γ ≠ 0) {e : F} (hmem : algebraMap F E e ∈ cyclotomicClass γ N i) : e ≠ 0 := by
  rintro rfl; rcases hmem with ⟨k, hk⟩; rw [map_zero] at hk; exact pow_ne_zero _ hγ_ne hk.symm

omit [Fintype F] [Fintype E] in
private lemma eq_minpoly_of_irreducible_dvd {r : E} (hint : IsIntegral F r) {f : F[X]}
    (hf_monic : f.Monic) (hf_irr : Irreducible f) (haeval : Polynomial.aeval r f = 0) :
    f = minpoly F r := by
  obtain ⟨u, hu_eq⟩ := minpoly.dvd F r haeval; have hu_unit : IsUnit u :=
    (hf_irr.isUnit_or_isUnit hu_eq).resolve_left (minpoly.irreducible hint).not_isUnit
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (p := minpoly F r) (q := f)
    (minpoly.monic hint) hf_monic (minpoly.dvd F r haeval) (by
      rw [hu_eq, Polynomial.natDegree_mul (minpoly.ne_zero hint) hu_unit.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit hu_unit, add_zero])

omit [Field F] [Algebra F E] in
private lemma neg_one_pow_succ_card_eq_one (hq2 : Fintype.card E = Fintype.card F ^ 2) :
    (-1 : E) ^ (Fintype.card F + 1) = 1 := by
  rcases Nat.even_or_odd (Fintype.card F) with hq_even | hq_odd
  · have : CharP E 2 := charP_two_of_card_sq hq2 hq_even; rw [CharTwo.neg_eq, one_pow]
  · exact (hq_odd.add_odd odd_one).neg_one_pow

/-- Every element `r ∈ cyclotomicClass γ (q - 1) i` satisfies
`r ^ (q + 1) = algebraMap F E (α ^ i)`. -/
theorem pow_succ_card_eq_of_mem_cyclotomicClass
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {i : ℕ} {r : E}
    (hr : r ∈ cyclotomicClass γ (Fintype.card F - 1) i) :
    r ^ (Fintype.card F + 1) = algebraMap F E (α ^ i) := by
  set q := Fintype.card F; obtain ⟨_, _, _, hprod_q, _, _⟩ := quad_cyclotomic_setup hq2 hγ
  have hγq : IsPrimitiveRoot γ (q ^ 2 - 1) := hγ
  rcases hr with ⟨k, rfl⟩
  rw [← pow_mul, show (i + (q - 1) * k) * (q + 1) = (q + 1) * i + (q ^ 2 - 1) * k by
    rw [← hprod_q]; ring, pow_add_mul_eq hγq, pow_mul, ← hα, ← map_pow]

/-- **Proposition 1**: in `E[X]`, `X ^ (q + 1) - C (algebraMap F E c)` factors
as `∏ r ∈ cyclotomicClassFinset γ (q - 1) i, (X - C r)` whenever `c = α ^ i`. -/
theorem X_pow_succ_sub_C_eq_prod_cyclotomicClass
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {c : F} {i : ℕ} (hc : c = α ^ i)
    [DecidableEq E] :
    (X : E[X]) ^ (Fintype.card F + 1) - Polynomial.C (algebraMap F E c) =
      ∏ r ∈ cyclotomicClassFinset γ (Fintype.card F - 1) i, (X - Polynomial.C r) := by
  set q := Fintype.card F
  obtain ⟨_, hγ', hq_sub_pos, hprod_q, hq_sub_dvd, _⟩ := quad_cyclotomic_setup hq2 hγ
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
    (Polynomial.monic_X_pow_sub_C _ (Nat.succ_ne_zero q))
    (Finset.prod_dvd_of_coprime (fun _ _ _ _ hne ↦
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)))
      (fun r hr ↦ by
        rw [mem_cyclotomicClassFinset_iff hγ' hq_sub_pos hq_sub_dvd] at hr
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        rw [pow_succ_card_eq_of_mem_cyclotomicClass hq2 hγ hα hr, hc, sub_self])) ?_
  rw [Polynomial.natDegree_X_pow_sub_C,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  dsimp only [q]
  rw [card_cyclotomicClassFinset hγ' hq_sub_pos hq_sub_dvd i, hq2, ← hprod_q,
    Nat.mul_div_cancel _ hq_sub_pos]

private lemma exists_root_in_cyclotomicClass_of_dvd_X_pow_succ_sub_C
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {c : F} {i : ℕ} (hc : c = α ^ i)
    {f : F[X]} (hf_monic : f.Monic) (hf_deg : 0 < f.natDegree)
    (hf_dvd : f ∣ X ^ (Fintype.card F + 1) - Polynomial.C c) :
    ∃ r ∈ cyclotomicClass γ (Fintype.card F - 1) i, Polynomial.aeval r f = 0 := by
  classical
  set q := Fintype.card F
  obtain ⟨_, hγ', hq_sub_pos, _, hq_sub_dvd, _⟩ := quad_cyclotomic_setup hq2 hγ
  have hmap_dvd : Polynomial.map (algebraMap F E) f ∣
      ∏ r ∈ cyclotomicClassFinset γ (q - 1) i, (X - Polynomial.C r) := by
    have hd := Polynomial.map_dvd (algebraMap F E) hf_dvd
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at hd
    rwa [← X_pow_succ_sub_C_eq_prod_cyclotomicClass hq2 hγ hα hc]
  obtain ⟨r, hr_mem_roots⟩ := Multiset.card_pos_iff_exists_mem.mp (by
    rw [Polynomial.splits_iff_card_roots.mp (Polynomial.Splits.of_dvd
        (Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _)
        (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
        hmap_dvd), Polynomial.natDegree_map]; exact hf_deg)
  have hr_root : Polynomial.IsRoot (Polynomial.map (algebraMap F E) f) r :=
    (Polynomial.mem_roots (hf_monic.map (algebraMap F E)).ne_zero).mp hr_mem_roots
  have hr_prod := hr_root.dvd hmap_dvd
  rw [Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hr_prod
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := hr_prod
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr₀_eq
  subst hr₀_eq; rw [mem_cyclotomicClassFinset_iff hγ' hq_sub_pos hq_sub_dvd] at hr₀_mem
  exact ⟨r, hr₀_mem, by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hr_root⟩

private lemma map_quadratic_sub_trace_norm (hq2 : Fintype.card E = Fintype.card F ^ 2) (r : E) :
    Polynomial.map (algebraMap F E)
        (X ^ 2 - Polynomial.C (Algebra.trace F E r) * X + Polynomial.C (Algebra.norm F r)) =
      (X - Polynomial.C r) * (X - Polynomial.C (r ^ Fintype.card F)) := by
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, algebraMap_trace_eq hq2, algebraMap_norm_eq hq2,
    C_add, pow_succ', map_mul]; ring

private lemma minpoly_eq_quadratic_of_notMem_range
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {r : E} (hr : r ∉ Set.range (algebraMap F E)) :
    minpoly F r =
      X ^ 2 - Polynomial.C (Algebra.trace F E r) * X + Polynomial.C (Algebra.norm F r) := by
  let g : F[X] := X ^ 2 - Polynomial.C (Algebra.trace F E r) * X + Polynomial.C (Algebra.norm F r)
  have hg_monic : g.Monic := by dsimp only [g]; monicity!
  have hg_deg : g.natDegree = 2 := by dsimp only [g]; compute_degree!
  have hint : IsIntegral F r := Algebra.IsIntegral.isIntegral r
  have hdvd : minpoly F r ∣ g := minpoly.dvd F r (by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, map_quadratic_sub_trace_norm hq2 r]; simp)
  have hdeg_le := hg_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hg_monic.ne_zero
  have hdeg_pos := (minpoly.irreducible hint).natDegree_pos
  have hdeg_ne_one : (minpoly F r).natDegree ≠ 1 := fun h1 ↦ by
    have heq := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
    rw [show (minpoly F r).coeff 1 = 1 from h1 ▸ minpoly.monic hint, Polynomial.C_1, one_mul]
      at heq
    have hroot : Polynomial.aeval r (minpoly F r) = 0 := minpoly.aeval F r
    rw [heq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
    exact hr ⟨-((minpoly F r).coeff 0),
      by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hroot).symm⟩
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (p := minpoly F r) (q := g)
    (minpoly.monic hint) hg_monic hdvd (by omega)).symm

/-- **Proposition 1**: characterization of monic irreducible quadratic divisors
`X ^ 2 - C b * X + C c` of `X ^ (q + 1) - C c`. -/
theorem quadratic_sub_dvd_X_pow_succ_sub_C_iff
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {c : F} {i : ℕ} (hc : c = α ^ i) (b : F) :
    (Irreducible (X ^ 2 - Polynomial.C b * X + Polynomial.C c) ∧
      (X ^ 2 - Polynomial.C b * X + Polynomial.C c) ∣
        X ^ (Fintype.card F + 1) - Polynomial.C c) ↔
      ∃ r ∈ cyclotomicClass γ (Fintype.card F - 1) i,
        r ∉ Set.range (algebraMap F E) ∧ b = Algebra.trace F E r ∧ c = Algebra.norm F r := by
  classical
  set q := Fintype.card F
  obtain ⟨_, hγ', hq_sub_pos, _, hq_sub_dvd, _⟩ := quad_cyclotomic_setup hq2 hγ
  let g : F[X] := X ^ 2 - Polynomial.C b * X + Polynomial.C c
  have hg_monic : g.Monic := by dsimp only [g]; monicity!
  have hg_deg : g.natDegree = 2 := by dsimp only [g]; compute_degree!
  constructor
  · rintro ⟨hg_irr, hdvd⟩
    obtain ⟨r, hr₀_mem, haeval⟩ :=
      exists_root_in_cyclotomicClass_of_dvd_X_pow_succ_sub_C hq2 hγ hα hc hg_monic (by omega) hdvd
    have hr_notMem : r ∉ Set.range (algebraMap F E) := by
      rintro ⟨e, rfl⟩; rw [Polynomial.aeval_def, Polynomial.eval₂_hom] at haeval
      obtain ⟨u, hu_eq⟩ := Polynomial.dvd_iff_isRoot.mpr
        ((algebraMap F E).injective (haeval.trans (map_zero _).symm))
      rcases (hg_irr : Irreducible g).isUnit_or_isUnit hu_eq with hunit | hunit
      · exact (Polynomial.irreducible_X_sub_C e).not_isUnit hunit
      · have hdeg := congrArg Polynomial.natDegree hu_eq
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero e) hunit.ne_zero,
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hunit, hg_deg]
          at hdeg; omega
    have hmin_eq := (minpoly_eq_quadratic_of_notMem_range hq2 hr_notMem).symm.trans
      (eq_minpoly_of_irreducible_dvd (Algebra.IsIntegral.isIntegral r) hg_monic hg_irr
        haeval).symm
    have hc1 := congrArg (fun p : F[X] ↦ p.coeff 1) hmin_eq
    have hc0 := congrArg (fun p : F[X] ↦ p.coeff 0) hmin_eq; dsimp only [g] at hc1 hc0
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc1 hc0
    norm_num at hc1 hc0; exact ⟨r, hr₀_mem, hr_notMem, hc1.symm, hc0.symm⟩
  · rintro ⟨r, hr_mem, hr_notMem, rfl, rfl⟩
    have hmin_eq := minpoly_eq_quadratic_of_notMem_range hq2 hr_notMem
    refine ⟨hmin_eq ▸ minpoly.irreducible (Algebra.IsIntegral.isIntegral r), ?_⟩
    rw [← hmin_eq]; apply minpoly.dvd F r
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C,
      X_pow_succ_sub_C_eq_prod_cyclotomicClass hq2 hγ hα hc, Polynomial.eval_prod]
    exact Finset.prod_eq_zero
      ((mem_cyclotomicClassFinset_iff hγ' hq_sub_pos hq_sub_dvd i).mpr hr_mem) (by simp)

/-- **Proposition 1**: characterization of monic irreducible quadratic divisors
`X ^ 2 + C b * X + C c` of `X ^ (q + 1) - C c`. -/
theorem quadratic_add_dvd_X_pow_succ_sub_C_iff
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {c : F} {i : ℕ} (hc : c = α ^ i) (b : F) :
    (Irreducible (X ^ 2 + Polynomial.C b * X + Polynomial.C c) ∧
      (X ^ 2 + Polynomial.C b * X + Polynomial.C c) ∣
        X ^ (Fintype.card F + 1) - Polynomial.C c) ↔
      ∃ r ∈ cyclotomicClass γ (Fintype.card F - 1) i,
        r ∉ Set.range (algebraMap F E) ∧ b = Algebra.trace F E r ∧ c = Algebra.norm F r := by
  have hnorm_neg : ∀ r : E, Algebra.norm F (-r) = Algebra.norm F r := fun r ↦
    (algebraMap F E).injective (by rw [algebraMap_norm_eq hq2, algebraMap_norm_eq hq2,
      ← neg_one_mul r, mul_pow, neg_one_pow_succ_card_eq_one hq2, one_mul])
  rw [show X ^ 2 + Polynomial.C b * X + Polynomial.C c =
      X ^ 2 - Polynomial.C (-b) * X + Polynomial.C c by rw [map_neg]; ring,
    quadratic_sub_dvd_X_pow_succ_sub_C_iff hq2 hγ hα hc (-b)]
  exact ⟨fun ⟨r, hm, hnm, hb, hc'⟩ ↦ ⟨-r, (neg_mem_cyclotomicClass_iff hq2 hγ i r).mp hm,
      fun ⟨e, he⟩ ↦ hnm ⟨-e, by rw [map_neg, he, neg_neg]⟩,
      by rw [map_neg]; exact neg_eq_iff_eq_neg.mp hb, (hnorm_neg r).symm ▸ hc'⟩,
    fun ⟨r, hm, hnm, hb, hc'⟩ ↦ ⟨-r, (neg_mem_cyclotomicClass_iff hq2 hγ i r).mp hm,
      fun ⟨e, he⟩ ↦ hnm ⟨-e, by rw [map_neg, he, neg_neg]⟩,
      by rw [map_neg, hb], (hnorm_neg r).symm ▸ hc'⟩⟩

/-- **Proposition 1**: characterization of linear divisors `X - C e` of
`X ^ (q + 1) - C c`. -/
theorem linear_sub_dvd_X_pow_succ_sub_C_iff
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {c : F} {i : ℕ} (hc : c = α ^ i) (e : F) :
    (X - Polynomial.C e) ∣ X ^ (Fintype.card F + 1) - Polynomial.C c ↔
      algebraMap F E e ∈ cyclotomicClass γ (Fintype.card F - 1) i ∧ e ^ 2 = c := by
  classical
  set q := Fintype.card F
  obtain ⟨hq, hγ', hq_sub_pos, _, hq_sub_dvd, _⟩ := quad_cyclotomic_setup hq2 hγ
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, ← (algebraMap F E).injective.eq_iff,
    map_pow]
  have hiff_mem : algebraMap F E e ^ (Fintype.card F + 1) = algebraMap F E c ↔
      algebraMap F E e ∈ cyclotomicClass γ (q - 1) i := by
    refine ⟨fun hpow ↦ ?_, fun hmem ↦ by
      rw [pow_succ_card_eq_of_mem_cyclotomicClass hq2 hγ hα hmem, hc, map_pow]⟩
    have heval : (∏ r ∈ cyclotomicClassFinset γ (q - 1) i, (X - Polynomial.C r)).eval
        (algebraMap F E e) = 0 := by
      rw [← X_pow_succ_sub_C_eq_prod_cyclotomicClass hq2 hγ hα hc]; simp [hpow]
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval; obtain ⟨r, hr, her⟩ := heval
    rw [mem_cyclotomicClassFinset_iff hγ' hq_sub_pos hq_sub_dvd] at hr
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at her; rwa [her]
  rw [hiff_mem]; refine ⟨fun hmem ↦ ⟨hmem, ?_⟩, fun h ↦ h.1⟩; have he_ne :=
    ne_zero_of_algebraMap_mem_cyclotomicClass (hγ.ne_zero (sq_sub_one_pos hq).ne') hmem
  have hmap_eq := hiff_mem.mpr hmem; rw [← map_pow, (algebraMap F E).injective.eq_iff] at hmap_eq
  calc e ^ 2 = e ^ 2 * e ^ (q - 1) := by rw [FiniteField.pow_card_sub_one_eq_one e he_ne, mul_one]
    _ = e ^ (Fintype.card F + 1) := by rw [← pow_add]; congr 1; dsimp [q]; omega
    _ = c := hmap_eq

/-- **Proposition 1**: characterization of linear divisors `X + C e` of
`X ^ (q + 1) - C c`. -/
theorem linear_add_dvd_X_pow_succ_sub_C_iff
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {c : F} {i : ℕ} (hc : c = α ^ i) (e : F) :
    (X + Polynomial.C e) ∣ X ^ (Fintype.card F + 1) - Polynomial.C c ↔
      algebraMap F E e ∈ cyclotomicClass γ (Fintype.card F - 1) i ∧ e ^ 2 = c := by
  rw [show X + Polynomial.C e = X - Polynomial.C (-e) by rw [map_neg]; ring,
    linear_sub_dvd_X_pow_succ_sub_C_iff hq2 hγ hα hc (-e), map_neg,
    ← neg_mem_cyclotomicClass_iff hq2 hγ i, neg_sq]

/-- **Proposition 1**: every monic irreducible divisor `f` of
`X ^ (q + 1) - C c` in `F[X]` is either quadratic `X ^ 2 ± C b * X + C c` or linear `X ± C e`. -/
theorem monic_irreducible_dvd_X_pow_succ_sub_C_dichotomy
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {c : F} {i : ℕ} (hc : c = α ^ i)
    {f : F[X]} (hf_monic : f.Monic) (hf_irr : Irreducible f)
    (hf_dvd : f ∣ X ^ (Fintype.card F + 1) - Polynomial.C c) :
    (∃ b : F, (f = X ^ 2 + Polynomial.C b * X + Polynomial.C c ∨
        f = X ^ 2 - Polynomial.C b * X + Polynomial.C c) ∧
      ∃ r ∈ cyclotomicClass γ (Fintype.card F - 1) i,
        r ∉ Set.range (algebraMap F E) ∧ b = Algebra.trace F E r ∧ c = Algebra.norm F r) ∨
    (∃ e : F, (f = X + Polynomial.C e ∨ f = X - Polynomial.C e) ∧
      algebraMap F E e ∈ cyclotomicClass γ (Fintype.card F - 1) i ∧ IsSquare c ∧ e ^ 2 = c) := by
  obtain ⟨r, hr₀_mem, haeval⟩ := exists_root_in_cyclotomicClass_of_dvd_X_pow_succ_sub_C
    hq2 hγ hα hc hf_monic hf_irr.natDegree_pos hf_dvd
  have hf_eq_min :=
    eq_minpoly_of_irreducible_dvd (Algebra.IsIntegral.isIntegral r) hf_monic hf_irr haeval
  by_cases hr_mem : r ∈ Set.range (algebraMap F E)
  · rcases hr_mem with ⟨e, rfl⟩
    have hf_sub : f = X - Polynomial.C e := hf_eq_min.trans (minpoly.eq_of_irreducible_of_monic
      (Polynomial.irreducible_X_sub_C e) (by simp) (Polynomial.monic_X_sub_C e)).symm
    obtain ⟨_, he_sq⟩ :=
      (linear_sub_dvd_X_pow_succ_sub_C_iff hq2 hγ hα hc e).mp (hf_sub ▸ hf_dvd)
    exact Or.inr ⟨e, Or.inr hf_sub, hr₀_mem, ⟨e, by rw [← sq]; exact he_sq.symm⟩, he_sq⟩
  · rw [minpoly_eq_quadratic_of_notMem_range hq2 hr_mem] at hf_eq_min
    have hc_eq : c = Algebra.norm F r := (algebraMap F E).injective (by
      rw [algebraMap_norm_eq hq2, pow_succ_card_eq_of_mem_cyclotomicClass hq2 hγ hα hr₀_mem, hc,
        map_pow])
    exact Or.inl ⟨Algebra.trace F E r, Or.inr (by rw [hf_eq_min, hc_eq]),
      r, hr₀_mem, hr_mem, rfl, hc_eq⟩

end PreliminaryResults

end Papers.arxiv_2506_11349
