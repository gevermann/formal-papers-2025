module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divya Acharya, Prasanna Poojary, Vadiraja
   Bhatta G. R, "Reversible and Reversible-Complement Double Cyclic Codes over F4+vF4 and its
   Application to DNA Codes", arXiv:2512.13295v1, https://arxiv.org/abs/2512.13295v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13295.Preliminaries
public import PaperLib.InformationTheory.Coding.DoubleCyclic

/-!
# Double Cyclic Codes over F₄ and Their Reversibility Criterion

Formalization of Section 3 of Acharya, Poojary, and Bhatta G. R on double cyclic
codes of block lengths `(m, n)` over the four-element finite field `F4`:

1. `F4`-double linear codes `F4DoubleLinearCode m n`, simultaneous cyclic shifts `f4DoubleShift`,
   double cyclic codes `IsF4DoubleCyclicCode`, canonical projections `f4DoubleFstCode` and
   `f4DoubleSndCode`, and separability `IsSeparableF4DoubleCode`.
2. The polynomial-pair quotient module
   `F4DoublePolyQuot m n = (F4[X] / ⟨X^m - 1⟩) × (F4[X] / ⟨X^n - 1⟩)`,
   the `F4`-linear isomorphism `f4DoubleCodewordPolyEquiv`, shift-action intertwining
   `f4DoubleCodewordPolyEquiv_shift`, and generator-pair codes `f4DoubleCyclicCodeOfPolys`.
3. Generator-pair structure, explicit spanning basis
   `doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a`,
   cardinality `4 ^ (m + n - b.natDegree - a.natDegree)`
   (`exists_generators_of_isF4DoubleCyclicCode`),
   and minimal generating set property (`minimal_generating_set_f4DoubleCyclic`).
4. Reversed double codes `f4ReverseDoubleCode`, closure of `F4`-double cyclic codes under reversal
   (`isF4DoubleCyclicCode_f4ReverseDoubleCode`), and the necessary and sufficient reversibility
   criterion over `F4` (`isReversibleF4DoubleCode_iff`).

## Main declarations

* `Papers.arxiv_2512_13295.F4DoubleLinearCode`,
  `Papers.arxiv_2512_13295.IsF4DoubleCyclicCode`,
  `Papers.arxiv_2512_13295.f4DoubleShift`,
  `Papers.arxiv_2512_13295.f4DoubleFstCode`,
  `Papers.arxiv_2512_13295.f4DoubleSndCode`,
  `Papers.arxiv_2512_13295.isCyclicCode_f4DoubleFstCode`,
  `Papers.arxiv_2512_13295.isCyclicCode_f4DoubleSndCode`,
  `Papers.arxiv_2512_13295.IsSeparableF4DoubleCode`.
* `Papers.arxiv_2512_13295.F4DoublePolyQuot`,
  `Papers.arxiv_2512_13295.f4DoubleCodewordPolyEquiv`,
  `Papers.arxiv_2512_13295.f4DoubleCodewordPolyEquiv_shift`,
  `Papers.arxiv_2512_13295.f4DoubleCodewordPolyEquiv_pow_shift`,
  `Papers.arxiv_2512_13295.isF4DoubleCyclicCode_iff_submodule`,
  `Papers.arxiv_2512_13295.f4DoubleCyclicCodeOfPolys`.
* `Papers.arxiv_2512_13295.exists_generators_of_isF4DoubleCyclicCode`,
  `Papers.arxiv_2512_13295.f4DoubleCyclicCodeOfPolys_span_and_card`,
  `Papers.arxiv_2512_13295.minimal_generating_set_f4DoubleCyclic`.
* `Papers.arxiv_2512_13295.f4ReverseDoubleCode`,
  `Papers.arxiv_2512_13295.IsReversibleF4DoubleCode`,
  `Papers.arxiv_2512_13295.isF4DoubleCyclicCode_f4ReverseDoubleCode`,
  `Papers.arxiv_2512_13295.isReversibleF4DoubleCode_iff`,
  `Papers.arxiv_2512_13295.isReversibleF4DoubleCode_zero_iff`,
  `Papers.arxiv_2512_13295.example_f4DoubleCyclic_nondegenerate`.

## Source correspondence

* `DNA_Codes.tex`:
  `\label{Sec3}`, `\label{thm3}`.
-/

public section

namespace Papers.arxiv_2512_13295

open CodingTheory Finset Polynomial TauCeti
open scoped Papers.arxiv_2512_13295

/-! ### `F4`-double cyclic codes, shifts, projections, and polynomial-pair module -/

/-- An `F4`-double linear code of block lengths `(m, n)` is an `F4`-linear subspace of
`(Fin m → F4) × (Fin n → F4)`. -/
abbrev F4DoubleLinearCode (m n : ℕ) : Type :=
  DoubleLinearCode F4 m n

/-- An `F4`-double linear code `C` of length `(m, n)` is an `F4`-double cyclic code if it is
invariant under the simultaneous right cyclic shift on the first `m` and last `n` coordinates. -/
abbrev IsF4DoubleCyclicCode {m n : ℕ} (C : F4DoubleLinearCode m n) : Prop :=
  IsDoubleCyclicCode C

/-- The `i`-th simultaneous cyclic shift (`i : ℤ`) of a codeword in
`(Fin m → F4) × (Fin n → F4)`. -/
@[expose] noncomputable def f4DoubleShift {m n : ℕ} (i : ℤ) (w : (Fin m → F4) × (Fin n → F4)) :
    (Fin m → F4) × (Fin n → F4) :=
  doubleShiftInt F4 m n i w

/-- Defining equation for `f4DoubleShift`. -/
theorem f4DoubleShift_def {m n : ℕ} (i : ℤ) (w : (Fin m → F4) × (Fin n → F4)) :
    f4DoubleShift i w = doubleShiftInt F4 m n i w := (rfl)

/-- Coordinate formula for the first `m` entries of `f4DoubleShift i w` (`m ≠ 0`). -/
theorem f4DoubleShift_fst_apply {m n : ℕ} [NeZero m] (i : ℤ)
    (w : (Fin m → F4) × (Fin n → F4)) (j : Fin m) :
    (f4DoubleShift i w).1 j = w.1 ⟨((((j : ℕ) : ℤ) - i) % (m : ℤ)).toNat, by
      have hm : (0 : ℤ) < m := Nat.cast_pos.mpr (NeZero.pos m)
      have := Int.emod_lt_of_pos (((j : ℕ) : ℤ) - i) hm
      have := Int.emod_nonneg (((j : ℕ) : ℤ) - i) hm.ne'; omega⟩ :=
  doubleShiftInt_fst_apply i w j

/-- Coordinate formula for the last `n` entries of `f4DoubleShift i w` (`n ≠ 0`). -/
theorem f4DoubleShift_snd_apply {m n : ℕ} [NeZero n] (i : ℤ)
    (w : (Fin m → F4) × (Fin n → F4)) (k : Fin n) :
    (f4DoubleShift i w).2 k = w.2 ⟨((((k : ℕ) : ℤ) - i) % (n : ℤ)).toNat, by
      have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have := Int.emod_lt_of_pos (((k : ℕ) : ℤ) - i) hn
      have := Int.emod_nonneg (((k : ℕ) : ℤ) - i) hn.ne'; omega⟩ :=
  doubleShiftInt_snd_apply i w k

/-- Every `F4`-double cyclic code is closed under `f4DoubleShift i` for all `i : ℤ`. -/
theorem IsF4DoubleCyclicCode.f4DoubleShift_mem {m n : ℕ} {C : F4DoubleLinearCode m n}
    (hC : IsF4DoubleCyclicCode C) (i : ℤ) {w : (Fin m → F4) × (Fin n → F4)} (hw : w ∈ C) :
    f4DoubleShift i w ∈ C :=
  hC.doubleShiftInt_mem i hw

/-- Canonical projection of an `F4`-double linear code onto its first `m` coordinates. -/
@[expose] noncomputable def f4DoubleFstCode {m n : ℕ} (C : F4DoubleLinearCode m n) :
    LinearCode F4 (Fin m) :=
  doubleFstCode C

/-- Defining equation for `f4DoubleFstCode`. -/
theorem f4DoubleFstCode_def {m n : ℕ} (C : F4DoubleLinearCode m n) :
    f4DoubleFstCode C = doubleFstCode C := (rfl)

/-- Canonical projection of an `F4`-double linear code onto its last `n` coordinates. -/
@[expose] noncomputable def f4DoubleSndCode {m n : ℕ} (C : F4DoubleLinearCode m n) :
    LinearCode F4 (Fin n) :=
  doubleSndCode C

/-- Defining equation for `f4DoubleSndCode`. -/
theorem f4DoubleSndCode_def {m n : ℕ} (C : F4DoubleLinearCode m n) :
    f4DoubleSndCode C = doubleSndCode C := (rfl)

/-- The canonical projection `f4DoubleFstCode C` of an `F4`-double cyclic code `C` is a cyclic code
of length `m` over `F4`. -/
theorem isCyclicCode_f4DoubleFstCode {m n : ℕ} {C : F4DoubleLinearCode m n}
    (hC : IsF4DoubleCyclicCode C) : IsCyclicCode (f4DoubleFstCode C) :=
  hC.isCyclicCode_doubleFstCode

/-- The canonical projection `f4DoubleSndCode C` of an `F4`-double cyclic code `C` is a cyclic code
of length `n` over `F4`. -/
theorem isCyclicCode_f4DoubleSndCode {m n : ℕ} {C : F4DoubleLinearCode m n}
    (hC : IsF4DoubleCyclicCode C) : IsCyclicCode (f4DoubleSndCode C) :=
  hC.isCyclicCode_doubleSndCode

/-- An `F4`-double linear code `C` is separable if it equals the direct product of its canonical
projections `f4DoubleFstCode C` and `f4DoubleSndCode C`. -/
abbrev IsSeparableF4DoubleCode {m n : ℕ} (C : F4DoubleLinearCode m n) : Prop :=
  IsSeparableDoubleCode C

/-- The polynomial-pair quotient `F4[X]`-module
`A_{m,n} = (F4[X] / ⟨X ^ m - 1⟩) × (F4[X] / ⟨X ^ n - 1⟩)`. -/
abbrev F4DoublePolyQuot (m n : ℕ) : Type :=
  DoublePolyQuot F4 m n

/-- The `F4`-linear isomorphism identifying `(Fin m → F4) × (Fin n → F4)` with
`F4DoublePolyQuot m n` via `(u, v) ↦ (u(X) mod X^m - 1, v(X) mod X^n - 1)`. -/
@[expose] noncomputable def f4DoubleCodewordPolyEquiv (m n : ℕ) [NeZero m] [NeZero n] :
    ((Fin m → F4) × (Fin n → F4)) ≃ₗ[F4] F4DoublePolyQuot m n :=
  doubleCodewordPolyEquiv F4 m n

/-- Defining equation for `f4DoubleCodewordPolyEquiv`. -/
theorem f4DoubleCodewordPolyEquiv_def (m n : ℕ) [NeZero m] [NeZero n] :
    f4DoubleCodewordPolyEquiv m n = doubleCodewordPolyEquiv F4 m n := (rfl)

/-- Multiplying by `X` in `F4DoublePolyQuot m n` corresponds to a single simultaneous cyclic shift
`f4DoubleShift 1`. -/
theorem f4DoubleCodewordPolyEquiv_shift (m n : ℕ) [NeZero m] [NeZero n]
    (w : (Fin m → F4) × (Fin n → F4)) :
    f4DoubleCodewordPolyEquiv m n (f4DoubleShift 1 w) =
      (X : F4[X]) • f4DoubleCodewordPolyEquiv m n w := by
  have h1 : f4DoubleShift 1 w = doubleCyclicShift F4 m n w := by
    rw [f4DoubleShift_def, doubleShiftInt_def, zpow_one]; rfl
  rw [h1, f4DoubleCodewordPolyEquiv_def, doubleCodewordPolyEquiv_doubleCyclicShift]

/-- Multiplying by `X ^ i` (`i : ℕ`) in `F4DoublePolyQuot m n` corresponds to the `i`-th
simultaneous cyclic shift `f4DoubleShift i`. -/
theorem f4DoubleCodewordPolyEquiv_pow_shift (m n : ℕ) [NeZero m] [NeZero n] (i : ℕ)
    (w : (Fin m → F4) × (Fin n → F4)) :
    f4DoubleCodewordPolyEquiv m n (f4DoubleShift (i : ℤ) w) =
      (X ^ i : F4[X]) • f4DoubleCodewordPolyEquiv m n w := by
  rw [f4DoubleShift_def, doubleShiftInt_natCast, f4DoubleCodewordPolyEquiv_def,
    doubleCodewordPolyEquiv_pow_shift]

/-- An `F4`-double linear code `C` of positive block lengths `(m, n)` is double cyclic if and only
if its image under `f4DoubleCodewordPolyEquiv m n` is an `F4[X]`-submodule of
`F4DoublePolyQuot m n`. -/
theorem isF4DoubleCyclicCode_iff_submodule {m n : ℕ} [NeZero m] [NeZero n]
    {C : F4DoubleLinearCode m n} :
    IsF4DoubleCyclicCode C ↔ ∃ M : Submodule F4[X] (F4DoublePolyQuot m n),
      C = (M.restrictScalars F4).comap (f4DoubleCodewordPolyEquiv m n).toLinearMap :=
  isDoubleCyclicCode_iff_exists_submodule

/-- The `F4`-double cyclic code `⟨(b(X) | 0), (l(X) | a(X))⟩` of length `(m, n)` generated by
polynomial pairs `(b | 0)` and `(l | a)` over `F4`. -/
@[expose] noncomputable def f4DoubleCyclicCodeOfPolys (m n : ℕ) [NeZero m] [NeZero n]
    (b l a : F4[X]) : F4DoubleLinearCode m n :=
  doubleCyclicCodeOfPolys m n b l a

/-- Defining equation for `f4DoubleCyclicCodeOfPolys`. -/
theorem f4DoubleCyclicCodeOfPolys_def (m n : ℕ) [NeZero m] [NeZero n] (b l a : F4[X]) :
    f4DoubleCyclicCodeOfPolys m n b l a = doubleCyclicCodeOfPolys m n b l a := (rfl)

/-- Every generator-pair code `f4DoubleCyclicCodeOfPolys m n b l a` is an `F4`-double cyclic
code. -/
theorem isF4DoubleCyclicCode_f4DoubleCyclicCodeOfPolys (m n : ℕ) [NeZero m] [NeZero n]
    (b l a : F4[X]) :
    IsF4DoubleCyclicCode (f4DoubleCyclicCodeOfPolys m n b l a) :=
  isDoubleCyclicCode_doubleCyclicCodeOfPolys m n b l a

/-! ### Generator-pair structure, basis, minimal generating set, and cardinality -/

/-- **Generator-pair structure theorem over `F4`**: every `F4`-double cyclic code `C` of positive
block lengths `(m, n)` has the form `C = f4DoubleCyclicCodeOfPolys m n b l a` for monic divisors
`b ∣ X ^ m - 1` and `a ∣ X ^ n - 1` and a polynomial `l : F4[X]` satisfying `l.degree < b.degree`
and `b ∣ l * ((X ^ n - 1) / a)`. -/
theorem exists_generators_of_isF4DoubleCyclicCode {m n : ℕ} [NeZero m] [NeZero n]
    {C : F4DoubleLinearCode m n} (hC : IsF4DoubleCyclicCode C) :
    ∃ b l a : F4[X], b.Monic ∧ a.Monic ∧ b ∣ X ^ m - 1 ∧ a ∣ X ^ n - 1 ∧
      C = f4DoubleCyclicCodeOfPolys m n b l a ∧ l.degree < b.degree ∧
      b ∣ l * ((X ^ n - 1) / a) :=
  exists_generators_of_isDoubleCyclicCode hC

/-- **Spanning set, dimension, and cardinality over `F4`**: for `b ∣ X ^ m - 1`, `a ∣ X ^ n - 1`,
and `b ∣ l * ((X ^ n - 1) / a)`, the code `C = f4DoubleCyclicCodeOfPolys m n b l a` is spanned over
`F4` by `doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a`, has `F4`-dimension
`(m - b.natDegree) + (n - a.natDegree)`, and has cardinality
`4 ^ (m + n - b.natDegree - a.natDegree)`. -/
theorem f4DoubleCyclicCodeOfPolys_span_and_card {m n : ℕ} [NeZero m] [NeZero n] {b l a : F4[X]}
    (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1) (hdiv : b ∣ l * ((X ^ n - 1) / a)) :
    Submodule.span F4 ((doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a :
        Finset ((Fin m → F4) × (Fin n → F4))) : Set ((Fin m → F4) × (Fin n → F4))) =
      f4DoubleCyclicCodeOfPolys m n b l a ∧
      Module.finrank F4 (f4DoubleCyclicCodeOfPolys m n b l a) =
        (m - b.natDegree) + (n - a.natDegree) ∧
      Nat.card (f4DoubleCyclicCodeOfPolys m n b l a) =
        4 ^ (m + n - b.natDegree - a.natDegree) := by
  refine ⟨span_doubleGenSet hb ha hdiv, finrank_doubleCyclicCodeOfPolys hb ha hdiv, ?_⟩
  rw [f4DoubleCyclicCodeOfPolys_def, natCard_doubleCyclicCodeOfPolys hb ha hdiv, card_f4]

/-- **Minimal generating set over `F4`**: for `b ∣ X ^ m - 1`, `a ∣ X ^ n - 1`, and
`b ∣ l * ((X ^ n - 1) / a)`, the union `doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a` is an
`F4`-basis of `f4DoubleCyclicCodeOfPolys m n b l a`, and every proper subset `T` spans a strictly
smaller `F4`-subspace. -/
theorem minimal_generating_set_f4DoubleCyclic {m n : ℕ} [NeZero m] [NeZero n] {b l a : F4[X]}
    (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1) (hdiv : b ∣ l * ((X ^ n - 1) / a)) :
    Submodule.span F4 ((doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a :
        Finset ((Fin m → F4) × (Fin n → F4))) : Set ((Fin m → F4) × (Fin n → F4))) =
      f4DoubleCyclicCodeOfPolys m n b l a ∧
      LinearIndepOn F4 id ((doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a :
        Finset ((Fin m → F4) × (Fin n → F4))) : Set ((Fin m → F4) × (Fin n → F4))) ∧
      ∀ T : Set ((Fin m → F4) × (Fin n → F4)),
        T ⊂ ((doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a :
          Finset ((Fin m → F4) × (Fin n → F4))) : Set ((Fin m → F4) × (Fin n → F4))) →
        Submodule.span F4 T < f4DoubleCyclicCodeOfPolys m n b l a :=
  ⟨span_doubleGenSet hb ha hdiv, linearIndependent_doubleGenSet l hb ha,
    fun _ hT ↦ span_lt_of_ssubset_doubleGenSet hb ha hdiv hT⟩

/-! ### Reversed `F4`-double cyclic codes and reversibility criterion -/

/-- The reversed code `C^r` of an `F4`-double linear code `C`, obtained by reversing the first `m`
and last `n` coordinates independently. -/
@[expose] noncomputable def f4ReverseDoubleCode {m n : ℕ} (C : F4DoubleLinearCode m n) :
    F4DoubleLinearCode m n :=
  reverseDoubleCode C

/-- Defining equation for `f4ReverseDoubleCode`. -/
theorem f4ReverseDoubleCode_def {m n : ℕ} (C : F4DoubleLinearCode m n) :
    f4ReverseDoubleCode C = reverseDoubleCode C := (rfl)

/-- An `F4`-double linear code `C` is reversible if `C` is closed under double coordinate reversal
`doubleReverse F4 m n`. -/
abbrev IsReversibleF4DoubleCode {m n : ℕ} (C : F4DoubleLinearCode m n) : Prop :=
  IsReversibleDoubleCode C

/-- The reverse `C^r` of any `F4`-double cyclic code `C` is again an `F4`-double cyclic code. -/
theorem isF4DoubleCyclicCode_f4ReverseDoubleCode {m n : ℕ} {C : F4DoubleLinearCode m n}
    (hC : IsF4DoubleCyclicCode C) : IsF4DoubleCyclicCode (f4ReverseDoubleCode C) :=
  hC.reverseDoubleCode

/-- **Necessary and sufficient reversibility criterion for `F4`-double cyclic codes**: let
`C = f4DoubleCyclicCodeOfPolys m n b l a` satisfy `b ∣ X ^ m - 1`, `a ∣ X ^ n - 1`,
`l.degree < b.degree`, `b ∣ l * ((X ^ n - 1) / a)`, and `n - a.natDegree ≤ m - l.natDegree`.
Then `C` is reversible if and only if `b = b.reverse`, `a = a.reverse`, and
`b ∣ X ^ ((m + a.natDegree) - (n + l.natDegree)) * l.reverse - l`. -/
theorem isReversibleF4DoubleCode_iff {m n : ℕ} [NeZero m] [NeZero n] {b l a : F4[X]}
    (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1) (hdeg : l.degree < b.degree)
    (hdiv : b ∣ l * ((X ^ n - 1) / a)) (hlen : n - a.natDegree ≤ m - l.natDegree) :
    IsReversibleF4DoubleCode (f4DoubleCyclicCodeOfPolys m n b l a) ↔
      b = b.reverse ∧ a = a.reverse ∧
        b ∣ X ^ ((m + a.natDegree) - (n + l.natDegree)) * l.reverse - l :=
  isReversibleDoubleCode_doubleCyclicCodeOfPolys_iff hb ha hdeg hdiv hlen

private lemma mem_f4DoubleCyclicCodeOfPolys_zero_iff {m n : ℕ} [NeZero m] [NeZero n]
    {b a : F4[X]} (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1)
    {w : (Fin m → F4) × (Fin n → F4)} :
    w ∈ f4DoubleCyclicCodeOfPolys m n b 0 a ↔
      b ∣ codewordToPoly w.1 ∧ a ∣ codewordToPoly w.2 := by
  rw [f4DoubleCyclicCodeOfPolys_def, mem_doubleCyclicCodeOfPolys_iff]
  constructor
  · rintro ⟨p, q, hpq⟩
    rw [doubleCodewordPolyEquiv_apply, mul_zero, add_zero, mkDoublePolyQuot_eq_iff] at hpq
    have h1 : b ∣ codewordToPoly w.1 := by
      rw [show codewordToPoly w.1 = (codewordToPoly w.1 - p * b) + p * b by ring]
      exact dvd_add (dvd_trans hb hpq.1) (dvd_mul_left b p)
    have h2 : a ∣ codewordToPoly w.2 := by
      rw [show codewordToPoly w.2 = (codewordToPoly w.2 - q * a) + q * a by ring]
      exact dvd_add (dvd_trans ha hpq.2) (dvd_mul_left a q)
    exact ⟨h1, h2⟩
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨p, q, ?_⟩
    rw [doubleCodewordPolyEquiv_apply, hp, hq, mul_zero, add_zero, mul_comm b p, mul_comm a q]

private lemma f4DoubleCyclicCodeOfPolys_zero_eq_prod {m n : ℕ} [NeZero m] [NeZero n]
    {b a : F4[X]} (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1) :
    f4DoubleCyclicCodeOfPolys m n b 0 a =
      (cyclicCodeOfGenPoly m b).prod (cyclicCodeOfGenPoly n a) := by
  ext w
  rw [mem_f4DoubleCyclicCodeOfPolys_zero_iff hb ha, Submodule.mem_prod, mem_cyclicCodeOfGenPoly,
    mem_cyclicCodeOfGenPoly]

private lemma isReversibleF4DoubleCode_prod_iff {m n : ℕ}
    (C₁ : LinearCode F4 (Fin m)) (C₂ : LinearCode F4 (Fin n)) :
    IsReversibleF4DoubleCode (C₁.prod C₂) ↔
      (∀ u ∈ C₁, wordReverse F4 m u ∈ C₁) ∧ (∀ v ∈ C₂, wordReverse F4 n v ∈ C₂) := by
  dsimp only [IsReversibleF4DoubleCode]
  rw [isReversibleDoubleCode_iff]
  constructor
  · intro h
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have hmem := h (u, 0) (Submodule.mem_prod.mpr ⟨hu, C₂.zero_mem⟩)
      rw [doubleReverse_apply, Submodule.mem_prod] at hmem
      exact hmem.1
    · have hmem := h (0, v) (Submodule.mem_prod.mpr ⟨C₁.zero_mem, hv⟩)
      rw [doubleReverse_apply, Submodule.mem_prod] at hmem
      exact hmem.2
  · rintro ⟨h₁, h₂⟩ w hw
    rw [Submodule.mem_prod] at hw
    rw [doubleReverse_apply, Submodule.mem_prod]
    exact ⟨h₁ w.1 hw.1, h₂ w.2 hw.2⟩

private lemma forall_wordReverse_mem_cyclicCodeOfGenPoly_iff {s : ℕ} [NeZero s] {g : F4[X]}
    (hg : g ∣ X ^ s - 1) :
    (∀ u ∈ cyclicCodeOfGenPoly s g, wordReverse F4 s u ∈ cyclicCodeOfGenPoly s g) ↔
      g = g.reverse := by
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hdeg : (0 : F4[X]).degree < g.degree := by
    rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hg0]
    exact WithBot.bot_lt_coe _
  have hdiv : g ∣ (0 : F4[X]) * ((X ^ s - 1) / g) := by
    rw [zero_mul]
    exact dvd_zero g
  have hlen : s - g.natDegree ≤ s - (0 : F4[X]).natDegree := by
    rw [Polynomial.natDegree_zero]
    omega
  have hiff := isReversibleF4DoubleCode_iff (m := s) (n := s) (b := g) (l := 0) (a := g)
    hg hg hdeg hdiv hlen
  rw [f4DoubleCyclicCodeOfPolys_zero_eq_prod hg hg, isReversibleF4DoubleCode_prod_iff,
    Polynomial.reverse_zero, mul_zero, sub_zero] at hiff
  exact ⟨fun h ↦ (hiff.mp ⟨h, h⟩).1, fun h ↦ (hiff.mpr ⟨h, h, dvd_zero g⟩).1⟩

/-- **Separable `l = 0` reversibility criterion over `F4`**: for `b ∣ X ^ m - 1` and
`a ∣ X ^ n - 1`, `f4DoubleCyclicCodeOfPolys m n b 0 a` is reversible if and only if
`b = b.reverse` and `a = a.reverse`, without requiring the length-degree inequality
`n - a.natDegree ≤ m`. -/
theorem isReversibleF4DoubleCode_zero_iff {m n : ℕ} [NeZero m] [NeZero n] {b a : F4[X]}
    (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1) :
    IsReversibleF4DoubleCode (f4DoubleCyclicCodeOfPolys m n b 0 a) ↔
      b = b.reverse ∧ a = a.reverse := by
  rw [f4DoubleCyclicCodeOfPolys_zero_eq_prod hb ha, isReversibleF4DoubleCode_prod_iff,
    forall_wordReverse_mem_cyclicCodeOfGenPoly_iff hb,
    forall_wordReverse_mem_cyclicCodeOfGenPoly_iff ha]

/-- **Non-degenerate reversible `F4`-double cyclic code witness**: the code
`C₁ = f4DoubleCyclicCodeOfPolys 2 2 (X + 1) (C (gamma + 1)) 1` of block lengths `(2, 2)` is
double cyclic, reversible, has cardinality `64` (`4^3 < 4^4`), and is proper and nontrivial
(`C₁ ≠ ⊥` and `C₁ ≠ ⊤`). -/
theorem example_f4DoubleCyclic_nondegenerate :
    let C₁ : F4DoubleLinearCode 2 2 := f4DoubleCyclicCodeOfPolys 2 2 (X + 1) (C (gamma + 1)) 1
    IsF4DoubleCyclicCode C₁ ∧
      IsReversibleF4DoubleCode C₁ ∧
      Nat.card C₁ = 64 ∧
      C₁ ≠ ⊥ ∧
      C₁ ≠ ⊤ := by
  intro C₁
  have h2 : (2 : F4[X]) = 0 := CharP.cast_eq_zero _ 2
  have hX2 : (X + 1 : F4[X]) * (X + 1) = X ^ 2 - 1 := by
    calc (X + 1 : F4[X]) * (X + 1) = (X ^ 2 - 1) + 2 * (X + 1) := by ring
      _ = X ^ 2 - 1 := by rw [h2]; ring
  have hb : (X + 1 : F4[X]) ∣ X ^ 2 - 1 := ⟨X + 1, hX2.symm⟩
  have ha : (1 : F4[X]) ∣ X ^ 2 - 1 := one_dvd _
  have hdeg_x1 : (X + 1 : F4[X]).natDegree = 1 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]
  have hrev_x1 : (X + 1 : F4[X]) = (X + 1 : F4[X]).reverse := by
    ext k
    rcases k with _ | _ | k
    · rw [coeff_reverse_of_le (X + 1 : F4[X]) (by omega)]
      simp [hdeg_x1, Polynomial.coeff_one]
    · rw [coeff_reverse_of_le (X + 1 : F4[X]) (by omega)]
      simp [hdeg_x1, Polynomial.coeff_one]
    · simp [Polynomial.coeff_reverse, Polynomial.coeff_one, revAt]
  have hrev_1 : (1 : F4[X]) = (1 : F4[X]).reverse := by
    rw [← Polynomial.C_1, Polynomial.reverse_C]
  have hdeg : (C (gamma + 1) : F4[X]).degree < (X + 1 : F4[X]).degree := by
    rw [Polynomial.degree_eq_natDegree (ne_zero_of_dvd_X_pow_sub_one hb), hdeg_x1]
    exact Polynomial.degree_C_le.trans_lt (by decide)
  have hdiv : (X + 1 : F4[X]) ∣ C (gamma + 1) * ((X ^ 2 - 1) / 1) := by
    rw [EuclideanDomain.div_one, ← hX2]
    exact ⟨C (gamma + 1) * (X + 1), by ring⟩
  have hlen : 2 - (1 : F4[X]).natDegree ≤ 2 - (C (gamma + 1) : F4[X]).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_C]
  have hcyc : IsF4DoubleCyclicCode C₁ :=
    isF4DoubleCyclicCode_f4DoubleCyclicCodeOfPolys 2 2 (X + 1) (C (gamma + 1)) 1
  have hrev : IsReversibleF4DoubleCode C₁ := by
    rw [isReversibleF4DoubleCode_iff hb ha hdeg hdiv hlen]
    refine ⟨hrev_x1, hrev_1, ?_⟩
    rw [Polynomial.natDegree_one, Polynomial.natDegree_C, Polynomial.reverse_C]
    simp
  have hcard : Nat.card C₁ = 64 := by
    have hsp := (f4DoubleCyclicCodeOfPolys_span_and_card hb ha hdiv).2.2
    rw [hdeg_x1, Polynomial.natDegree_one] at hsp
    exact hsp
  have hne_bot : C₁ ≠ ⊥ := by
    intro hbot
    have h1 : Nat.card (⊥ : F4DoubleLinearCode 2 2) = 1 := Nat.card_unique
    rw [hbot, h1] at hcard
    exact absurd hcard (by decide)
  have hne_top : C₁ ≠ ⊤ := by
    intro htop
    have htop_card : Nat.card (⊤ : F4DoubleLinearCode 2 2) = 256 := by
      rw [Nat.card_congr (Submodule.topEquiv (R := F4)
        (M := (Fin 2 → F4) × (Fin 2 → F4))).toEquiv, Nat.card_prod, Nat.card_fun,
        natCard_f4, Nat.card_fin]
      rfl
    rw [htop, htop_card] at hcard
    exact absurd hcard (by decide)
  exact ⟨hcyc, hrev, hcard, hne_bot, hne_top⟩

end Papers.arxiv_2512_13295
