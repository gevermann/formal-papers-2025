module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Maximal Palindromes in
   MPC: Simple and Optimal", arXiv:2511.13014, https://arxiv.org/abs/2511.13014. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.HashFamily.Polynomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Karp–Rabin Fingerprints (Facts 2.2 and 2.3)

Formalizes the Karp–Rabin (KR) polynomial fingerprints from Section 2 (`sec:prel`) of
Solon P. Pissis, *Maximal Palindromes in MPC: Simple and Optimal* (`arXiv:2511.13014`):

* Fact 2.2 (`fct:KR`): collision-freeness probabilities for uniform base `x` modulo a prime `p`.
  We prove the exact root-counting union bound for any family of equal-length fragment pairs,
  yielding `≥ 1 - n^{-c}` under `p ≥ max(|Σ|, n^{3+c})` for all fixed-length fragments (used in
  Theorem 3.6) and all power-of-two (dyadic) fragments (used in Corollary 3.7), and under
  `p ≥ max(|Σ|, n^{4+c})` (specifically `p ≥ max(|Σ|, (n + 1).choose 4 * n^c)`) for all
  equal-length fragments simultaneously.
* Fact 2.3 (`fct:fastKR`): `O(1)`-time composition (`concat`), prefix extraction (`prefixOf`),
  and suffix extraction (`suffixOf`) for `UV = W`, together with the associative monoid structure
  used in the AMPC prefix-sum tree.

## Main definitions

* `Papers.arxiv_2511_13014.krHash`: polynomial fingerprint
  `ϕ(S) = (∑_{i=0}^{n-1} S[i] · x^i) mod p`, directly reusing `Cslib.Probability.polynomialHash`.
* `Papers.arxiv_2511_13014.KRFingerprint`: maintained tuple `(ϕ(S), x^{|S|}, x^{-|S|}, |S|)`.
* `Papers.arxiv_2511_13014.IsCollisionFreeOn`, `IsFixedLenCollisionFree`,
  `IsDyadicCollisionFree`, `IsEqualLenCollisionFree`.

## Main results

* `Papers.arxiv_2511_13014.fact_fastKR_concat`, `fact_fastKR_prefix`, `fact_fastKR_suffix`:
  Fact 2.3 (`fct:fastKR`).
* `Papers.arxiv_2511_13014.fact_KR_fixedLen`, `fact_KR_dyadic`, `fact_KR_allEqualLen`:
  Fact 2.2 (`fct:KR`) collision-freeness guarantees under `PMF.uniformOfFintype`.
-/

public section

namespace Papers.arxiv_2511_13014

open Finset Polynomial

/-! ### Polynomial Karp–Rabin Hash -/

/-- Karp–Rabin polynomial fingerprint `ϕ(w) = (∑_{i=0}^{|w|-1} w[i] · x^i) mod p`, defined directly
via `Cslib.Probability.polynomialHash`. -/
@[expose] def krHash (p : ℕ) (x : ZMod p) (w : List ℕ) : ZMod p :=
  Cslib.Probability.polynomialHash (fun i : Fin w.length => (w[i] : ZMod p)) x

/-- The KR hash of the empty string is `0`. -/
@[simp] theorem krHash_nil (p : ℕ) (x : ZMod p) : krHash p x [] = 0 := by
  simp [krHash, Cslib.Probability.polynomialHash]

/-- The KR hash of a single-character string `[a]` is `(a : ZMod p)`. -/
@[simp] theorem krHash_singleton (p : ℕ) (x : ZMod p) (a : ℕ) :
    krHash p x [a] = (a : ZMod p) := by
  simp [krHash, Cslib.Probability.polynomialHash]

/-- Concatenation law for Karp–Rabin fingerprints: `ϕ(u ++ v) = ϕ(u) + x^{|u|} · ϕ(v)`. -/
theorem krHash_append (p : ℕ) (x : ZMod p) (u v : List ℕ) :
    krHash p x (u ++ v) = krHash p x u + x ^ u.length * krHash p x v := by
  unfold krHash Cslib.Probability.polynomialHash
  dsimp only
  have h1 : ∀ (w : List ℕ),
      (∑ i : Fin w.length, (w[i] : ZMod p) * x ^ (i : ℕ)) =
        ∑ i ∈ Finset.range w.length, ((w.getD i 0 : ℕ) : ZMod p) * x ^ i := by
    intro w
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [List.getD_eq_getElem?_getD]
  rw [h1 (u ++ v), h1 u, h1 v, List.length_append, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hge : u.length ≤ u.length + j := Nat.le_add_right _ _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, Nat.add_sub_cancel_left,
      pow_add]
    ring

/-! ### Maintained Fingerprint Tuple and Fact 2.3 (`fct:fastKR`) -/

/-- A Karp–Rabin fingerprint tuple maintaining `(ϕ(U), x^{|U|}, x^{-|U|}, |U|)` over `ZMod p`.
For nonempty strings (`len ≥ 1`), `x^{len-1} = powLen * x⁻¹` and `x^{-(len-1)} = invPowLen * x`. -/
@[ext] structure KRFingerprint (p : ℕ) where
  /-- Polynomial hash `ϕ(U) mod p`. -/
  hash : ZMod p
  /-- Power `x^{|U|} mod p`. -/
  powLen : ZMod p
  /-- Inverse power `x^{-|U|} mod p`. -/
  invPowLen : ZMod p
  /-- Length `|U|` of the fingerprinted string. -/
  len : ℕ
  deriving DecidableEq

/-- Fingerprint of the empty string. -/
@[expose] def KRFingerprint.empty (p : ℕ) : KRFingerprint p :=
  ⟨0, 1, 1, 0⟩

/-- Fingerprint of a single character `a` with invertible base `x : (ZMod p)ˣ`. -/
@[expose] def KRFingerprint.singleton {p : ℕ} (x : (ZMod p)ˣ) (a : ℕ) : KRFingerprint p :=
  ⟨(a : ZMod p), (x : ZMod p), ((x⁻¹ : (ZMod p)ˣ) : ZMod p), 1⟩

/-- Full maintained fingerprint of a string `w : List ℕ` with invertible base `x : (ZMod p)ˣ`. -/
@[expose] def KRFingerprint.ofList {p : ℕ} (x : (ZMod p)ˣ) (w : List ℕ) : KRFingerprint p :=
  ⟨krHash p (x : ZMod p) w,
    (x : ZMod p) ^ w.length,
    ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ w.length,
    w.length⟩

/-- `O(1)`-time concatenation of two KR fingerprints: computes `ϕ(UV)` from `ϕ(U)` and `ϕ(V)`
using `3` field multiplications, `1` field addition, and `1` integer addition. -/
@[expose] def KRFingerprint.concat {p : ℕ} (fpU fpV : KRFingerprint p) : KRFingerprint p :=
  ⟨fpU.hash + fpU.powLen * fpV.hash,
    fpU.powLen * fpV.powLen,
    fpU.invPowLen * fpV.invPowLen,
    fpU.len + fpV.len⟩

/-- `O(1)`-time prefix extraction: computes `ϕ(U)` from `ϕ(UV)` and `ϕ(V)` using `3` field
multiplications, `1` field subtraction, and `1` integer subtraction. -/
@[expose] def KRFingerprint.prefixOf {p : ℕ} (fpW fpV : KRFingerprint p) : KRFingerprint p :=
  let powU := fpW.powLen * fpV.invPowLen
  ⟨fpW.hash - powU * fpV.hash,
    powU,
    fpW.invPowLen * fpV.powLen,
    fpW.len - fpV.len⟩

/-- `O(1)`-time suffix extraction: computes `ϕ(V)` from `ϕ(UV)` and `ϕ(U)` using `3` field
multiplications, `1` field subtraction, and `1` integer subtraction. -/
@[expose] def KRFingerprint.suffixOf {p : ℕ} (fpW fpU : KRFingerprint p) : KRFingerprint p :=
  ⟨(fpW.hash - fpU.hash) * fpU.invPowLen,
    fpW.powLen * fpU.invPowLen,
    fpW.invPowLen * fpU.powLen,
    fpW.len - fpU.len⟩

/-- Constant operation count (`5` elementary arithmetic ops) for each Fact 2.3 primitive. -/
@[expose] def fastKROpCount : ℕ := 5

/-- Upper bound `fastKROpCount ≤ 5` for Fact 2.3 constant-time operations. -/
theorem fastKROpCount_le : fastKROpCount ≤ 5 := le_rfl

/-- Hash field projection of `KRFingerprint.ofList`. -/
@[simp] theorem KRFingerprint.hash_ofList {p : ℕ} (x : (ZMod p)ˣ) (w : List ℕ) :
    (KRFingerprint.ofList x w).hash = krHash p (x : ZMod p) w := rfl

/-- Length field projection of `KRFingerprint.ofList`. -/
@[simp] theorem KRFingerprint.len_ofList {p : ℕ} (x : (ZMod p)ˣ) (w : List ℕ) :
    (KRFingerprint.ofList x w).len = w.length := rfl

/-- Left identity for `KRFingerprint.concat`. -/
@[simp] theorem KRFingerprint.empty_concat {p : ℕ} (a : KRFingerprint p) :
    (KRFingerprint.empty p).concat a = a := by
  ext <;> simp [KRFingerprint.empty, KRFingerprint.concat]

/-- Right identity for `KRFingerprint.concat`. -/
@[simp] theorem KRFingerprint.concat_empty {p : ℕ} (a : KRFingerprint p) :
    a.concat (KRFingerprint.empty p) = a := by
  ext <;> simp [KRFingerprint.empty, KRFingerprint.concat]

/-- Associativity of `KRFingerprint.concat`, making maintained fingerprints a monoid for
parallel prefix-sum evaluation. -/
theorem KRFingerprint.concat_assoc {p : ℕ} (a b c : KRFingerprint p) :
    (a.concat b).concat c = a.concat (b.concat c) := by
  ext <;> simp only [KRFingerprint.concat] <;> ring

/-- `ofList` of `[]` is `empty`. -/
@[simp] theorem KRFingerprint.ofList_nil {p : ℕ} (x : (ZMod p)ˣ) :
    KRFingerprint.ofList x [] = KRFingerprint.empty p := by
  ext <;> simp [KRFingerprint.ofList, KRFingerprint.empty]

/-- `ofList` of `[a]` is `singleton`. -/
@[simp] theorem KRFingerprint.ofList_singleton {p : ℕ} (x : (ZMod p)ˣ) (a : ℕ) :
    KRFingerprint.ofList x [a] = KRFingerprint.singleton x a := by
  ext <;> simp [KRFingerprint.ofList, KRFingerprint.singleton]

/-- **Fact 2.3 (`fct:fastKR`, concatenation)**: Given `ϕ(U)` and `ϕ(V)`, `concat` computes
`ϕ(UV)` in `O(1)` operations. -/
theorem fact_fastKR_concat {p : ℕ} (x : (ZMod p)ˣ) (U V : List ℕ) :
    (KRFingerprint.ofList x U).concat (KRFingerprint.ofList x V) =
      KRFingerprint.ofList x (U ++ V) := by
  ext
  · simp [KRFingerprint.ofList, KRFingerprint.concat, krHash_append]
  · simp [KRFingerprint.ofList, KRFingerprint.concat, pow_add]
  · simp [KRFingerprint.ofList, KRFingerprint.concat, pow_add]
  · simp [KRFingerprint.ofList, KRFingerprint.concat]

/-- **Fact 2.3 (`fct:fastKR`, prefix extraction)**: Given `ϕ(W)` and `ϕ(V)` where `W = UV`,
`prefixOf` computes `ϕ(U)` in `O(1)` operations. -/
theorem fact_fastKR_prefix {p : ℕ} (x : (ZMod p)ˣ) (U V : List ℕ) :
    (KRFingerprint.ofList x (U ++ V)).prefixOf (KRFingerprint.ofList x V) =
      KRFingerprint.ofList x U := by
  have hmul : (x : ZMod p) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
    exact_mod_cast Units.mul_inv x
  have hmul' : ((x⁻¹ : (ZMod p)ˣ) : ZMod p) * (x : ZMod p) = 1 := by
    exact_mod_cast Units.inv_mul x
  have hpow : (x : ZMod p) ^ V.length * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ V.length = 1 := by
    rw [← mul_pow, hmul, one_pow]
  have hpow' : ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ V.length * (x : ZMod p) ^ V.length = 1 := by
    rw [← mul_pow, hmul', one_pow]
  ext
  · simp only [KRFingerprint.ofList, KRFingerprint.prefixOf, krHash_append, List.length_append,
      pow_add]
    calc
      krHash p (↑x) U + (↑x) ^ U.length * krHash p (↑x) V -
          (↑x) ^ U.length * (↑x) ^ V.length * (↑x⁻¹) ^ V.length * krHash p (↑x) V =
          krHash p (↑x) U + (↑x) ^ U.length * krHash p (↑x) V -
            (↑x) ^ U.length * ((↑x) ^ V.length * (↑x⁻¹) ^ V.length) * krHash p (↑x) V := by ring
      _ = krHash p (↑x) U := by rw [hpow]; ring
  · simp only [KRFingerprint.ofList, KRFingerprint.prefixOf, List.length_append, pow_add]
    calc
      (x : ZMod p) ^ U.length * (x : ZMod p) ^ V.length * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ V.length =
          (x : ZMod p) ^ U.length *
            ((x : ZMod p) ^ V.length * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ V.length) := by ring
      _ = (x : ZMod p) ^ U.length := by rw [hpow, mul_one]
  · simp only [KRFingerprint.ofList, KRFingerprint.prefixOf, List.length_append, pow_add]
    calc
      ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ U.length * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ V.length *
          (x : ZMod p) ^ V.length =
          ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ U.length *
            (((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ V.length * (x : ZMod p) ^ V.length) := by ring
      _ = ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ U.length := by rw [hpow', mul_one]
  · simp [KRFingerprint.ofList, KRFingerprint.prefixOf]

/-- **Fact 2.3 (`fct:fastKR`, suffix extraction)**: Given `ϕ(W)` and `ϕ(U)` where `W = UV`,
`suffixOf` computes `ϕ(V)` in `O(1)` operations. -/
theorem fact_fastKR_suffix {p : ℕ} (x : (ZMod p)ˣ) (U V : List ℕ) :
    (KRFingerprint.ofList x (U ++ V)).suffixOf (KRFingerprint.ofList x U) =
      KRFingerprint.ofList x V := by
  have hmul : (x : ZMod p) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
    exact_mod_cast Units.mul_inv x
  have hmul' : ((x⁻¹ : (ZMod p)ˣ) : ZMod p) * (x : ZMod p) = 1 := by
    exact_mod_cast Units.inv_mul x
  have hpow : (x : ZMod p) ^ U.length * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ U.length = 1 := by
    rw [← mul_pow, hmul, one_pow]
  have hpow' : ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ U.length * (x : ZMod p) ^ U.length = 1 := by
    rw [← mul_pow, hmul', one_pow]
  ext
  · simp only [KRFingerprint.ofList, KRFingerprint.suffixOf, krHash_append]
    calc
      (krHash p (↑x) U + (↑x) ^ U.length * krHash p (↑x) V - krHash p (↑x) U) *
          (↑x⁻¹) ^ U.length =
          ((↑x) ^ U.length * (↑x⁻¹) ^ U.length) * krHash p (↑x) V := by ring
      _ = krHash p (↑x) V := by rw [hpow, one_mul]
  · simp only [KRFingerprint.ofList, KRFingerprint.suffixOf, List.length_append, pow_add]
    calc
      (x : ZMod p) ^ U.length * (x : ZMod p) ^ V.length * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ U.length =
          ((x : ZMod p) ^ U.length * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ U.length) *
            (x : ZMod p) ^ V.length := by ring
      _ = (x : ZMod p) ^ V.length := by rw [hpow, one_mul]
  · simp only [KRFingerprint.ofList, KRFingerprint.suffixOf, List.length_append, pow_add]
    calc
      ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ U.length * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ V.length *
          (x : ZMod p) ^ U.length =
          (((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ U.length * (x : ZMod p) ^ U.length) *
            ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ V.length := by ring
      _ = ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ V.length := by rw [hpow', one_mul]
  · simp [KRFingerprint.ofList, KRFingerprint.suffixOf]

/-- Substring extraction from prefix fingerprints: for `i ≤ j ≤ S.length`,
`(ofList x (S.take j)).suffixOf (ofList x (S.take i)) = ofList x (S.extract i j)`. -/
theorem KRFingerprint.suffixOf_take {p : ℕ} (x : (ZMod p)ˣ) {S : List ℕ} {i j : ℕ}
    (hij : i ≤ j) :
    (KRFingerprint.ofList x (S.take j)).suffixOf (KRFingerprint.ofList x (S.take i)) =
      KRFingerprint.ofList x (S.extract i j) := by
  have hsplit : S.take j = S.take i ++ S.extract i j := by
    rw [List.extract_eq_take_drop]
    conv_lhs => rw [← List.take_append_drop i (S.take j)]
    rw [List.take_take, Nat.min_eq_left hij, List.drop_take]
  conv_lhs => rw [hsplit]
  exact fact_fastKR_suffix x (S.take i) (S.extract i j)

/-- Left-fold evaluation of `KRFingerprint.ofList`. -/
theorem KRFingerprint.ofList_eq_foldl {p : ℕ} (x : (ZMod p)ˣ) (w : List ℕ) :
    KRFingerprint.ofList x w =
      w.foldl (fun acc a => acc.concat (KRFingerprint.singleton x a)) (KRFingerprint.empty p) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih,
      ← KRFingerprint.ofList_singleton x a, fact_fastKR_concat]

/-! ### Collision-Freeness Predicates and Fact 2.2 (`fct:KR`) -/

/-- Collision-freeness of `krHash p x` on a finite set `Q` of equal-length fragment pairs
`(i, j, m)` of `S` (comparing `S.extract i (i + m)` and `S.extract j (j + m)`). -/
@[expose] def IsCollisionFreeOn (p : ℕ) (x : ZMod p) (S : List ℕ) (Q : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ Q, t.1 + t.2.2 ≤ S.length → t.2.1 + t.2.2 ≤ S.length →
    krHash p x (S.extract t.1 (t.1 + t.2.2)) = krHash p x (S.extract t.2.1 (t.2.1 + t.2.2)) →
      S.extract t.1 (t.1 + t.2.2) = S.extract t.2.1 (t.2.1 + t.2.2)

/-- Collision-freeness on all fragments of `S` of a fixed length `L`. -/
@[expose] def IsFixedLenCollisionFree (p : ℕ) (x : ZMod p) (S : List ℕ) (L : ℕ) : Prop :=
  ∀ i j, i + L ≤ S.length → j + L ≤ S.length →
    krHash p x (S.extract i (i + L)) = krHash p x (S.extract j (j + L)) →
      S.extract i (i + L) = S.extract j (j + L)

/-- Collision-freeness on all fragments of `S` whose length is a power of two `2^k`. -/
@[expose] def IsDyadicCollisionFree (p : ℕ) (x : ZMod p) (S : List ℕ) : Prop :=
  ∀ k : ℕ, IsFixedLenCollisionFree p x S (2 ^ k)

/-- Collision-freeness on all equal-length fragments of `S` (equivalently, full `KRFingerprint`
tuples `(ϕ(U), x^{|U|}, x^{-|U|}, |U|)`). -/
@[expose] def IsEqualLenCollisionFree (p : ℕ) (x : ZMod p) (S : List ℕ) : Prop :=
  ∀ m : ℕ, IsFixedLenCollisionFree p x S m

/-- Single-pair root bound: over a prime field `ZMod p`, two distinct strings `u, v` of equal
length `m` over `[0, p)` collide for at most `m - 1` values of `x : ZMod p`. -/
theorem card_filter_krHash_eq_le {p : ℕ} [Fact p.Prime] {u v : List ℕ}
    (hlen : u.length = v.length) (hne : u ≠ v)
    (hu : ∀ a ∈ u, a < p) (hv : ∀ b ∈ v, b < p) :
    (Finset.univ.filter fun x : ZMod p => krHash p x u = krHash p x v).card ≤ u.length - 1 := by
  classical
  set m := u.length with hm_def
  have hdiff : ∃ k : Fin m, u[k.val] ≠ v[k.val]'(hlen ▸ k.isLt) := by
    by_contra hall
    push Not at hall
    apply hne
    exact List.ext_getElem hlen fun i hi _ => hall ⟨i, hi⟩
  obtain ⟨k₀, hk₀⟩ := hdiff
  let P : (ZMod p)[X] :=
    ∑ i : Fin m, C ((u[i.val] : ZMod p) - (v[i.val]'(hlen ▸ i.isLt) : ZMod p)) * X ^ (i : ℕ)
  have hP_coeff : ∀ j : ℕ, P.coeff j =
      if hj : j < m then (u[j] : ZMod p) - (v[j]'(hlen ▸ hj) : ZMod p) else 0 := by
    intro j
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j < m
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro i _ hi
        have hne' : j ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_zero]
      intro i _
      have hne' : j ≠ (i : ℕ) := fun h => hj (h ▸ i.isLt)
      simp [hne']
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : (ZMod p)[X] => q.coeff k₀.val) h0
    simp only [hP_coeff k₀.val, k₀.isLt, ↓reduceDIte, Polynomial.coeff_zero, sub_eq_zero] at hc
    have hu_lt : u[k₀.val] < p := hu _ (List.getElem_mem k₀.isLt)
    have hv_lt : v[k₀.val]'(hlen ▸ k₀.isLt) < p := hv _ (List.getElem_mem (hlen ▸ k₀.isLt))
    have hval := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt hu_lt, ZMod.val_natCast_of_lt hv_lt] at hval
    exact hk₀ hval
  have hP_deg : P.natDegree ≤ m - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_X_pow_le (i : ℕ)).trans (by omega)
  have hP_eval : ∀ x : ZMod p, P.eval x = krHash p x u - krHash p x v := by
    intro x
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      sub_mul, Finset.sum_sub_distrib, krHash, Cslib.Probability.polynomialHash]
    congr 1
    exact Fin.sum_congr' (fun i : Fin v.length => (v[i.val] : ZMod p) * x ^ (i : ℕ)) hlen
  calc
    (Finset.univ.filter fun x : ZMod p => krHash p x u = krHash p x v).card
        ≤ P.roots.toFinset.card := by
      refine Finset.card_le_card fun x hx => ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval,
        sub_eq_zero]
      exact (Finset.mem_filter.mp hx).2
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ m - 1 := hP_deg

/-- General query-set bad-key cardinality bound over `ZMod p`. -/
theorem card_bad_zmod_le_on {p : ℕ} [Fact p.Prime] {S : List ℕ}
    (hS : ∀ a ∈ S, a < p) (Q : Finset (ℕ × ℕ × ℕ))
    [DecidablePred fun x : ZMod p => ¬ IsCollisionFreeOn p x S Q] :
    (Finset.univ.filter fun x : ZMod p => ¬ IsCollisionFreeOn p x S Q).card ≤
      ∑ t ∈ Q, (t.2.2 - 1) := by
  classical
  have hsub :
      (Finset.univ.filter fun x : ZMod p => ¬ IsCollisionFreeOn p x S Q) ⊆
        Q.biUnion fun t =>
          if h : t.1 + t.2.2 ≤ S.length ∧ t.2.1 + t.2.2 ≤ S.length ∧
              S.extract t.1 (t.1 + t.2.2) ≠ S.extract t.2.1 (t.2.1 + t.2.2) then
            Finset.univ.filter fun x : ZMod p =>
              krHash p x (S.extract t.1 (t.1 + t.2.2)) =
                krHash p x (S.extract t.2.1 (t.2.1 + t.2.2))
          else ∅ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    unfold IsCollisionFreeOn at hx
    push Not at hx
    obtain ⟨_, t, htQ, h1, h2, hhash, hne⟩ := hx
    rw [Finset.mem_biUnion]
    refine ⟨t, htQ, ?_⟩
    split_ifs with hc
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhash⟩
    · exact absurd ⟨h1, h2, hne⟩ hc
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with h
  · obtain ⟨h1, h2, hne⟩ := h
    have hlen1 : (S.extract t.1 (t.1 + t.2.2)).length = t.2.2 := by
      simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.length_take,
        List.length_drop]
      omega
    have hlen2 : (S.extract t.2.1 (t.2.1 + t.2.2)).length = t.2.2 := by
      simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.length_take,
        List.length_drop]
      omega
    have hmem : ∀ a b c, c ∈ S.extract a b → c < p := fun a b c hc => by
      rw [List.extract_eq_take_drop] at hc
      exact hS c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
    have hcard := card_filter_krHash_eq_le (hlen1.trans hlen2.symm) hne
      (hmem t.1 (t.1 + t.2.2)) (hmem t.2.1 (t.2.1 + t.2.2))
    rwa [hlen1] at hcard
  · simp

/-- General query-set bad-key cardinality bound over `(ZMod p)ˣ`. -/
theorem card_bad_units_le_on {p : ℕ} [Fact p.Prime] {S : List ℕ}
    (hS : ∀ a ∈ S, a < p) (Q : Finset (ℕ × ℕ × ℕ))
    [DecidablePred fun x : (ZMod p)ˣ => ¬ IsCollisionFreeOn p (x : ZMod p) S Q] :
    (Finset.univ.filter fun x : (ZMod p)ˣ => ¬ IsCollisionFreeOn p (x : ZMod p) S Q).card ≤
      ∑ t ∈ Q, (t.2.2 - 1) := by
  classical
  have hinj : Function.Injective (Units.val : (ZMod p)ˣ → ZMod p) := Units.val_injective
  calc
    (Finset.univ.filter fun x : (ZMod p)ˣ => ¬ IsCollisionFreeOn p (x : ZMod p) S Q).card
        = ((Finset.univ.filter fun x : (ZMod p)ˣ =>
            ¬ IsCollisionFreeOn p (x : ZMod p) S Q).image Units.val).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.filter fun x : ZMod p => ¬ IsCollisionFreeOn p x S Q).card := by
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    _ ≤ ∑ t ∈ Q, (t.2.2 - 1) := card_bad_zmod_le_on hS Q

/-! ### Helper Combinatorial Sums -/

/-- Finset of ordered pairs `(i, j)` with `i < j < k`. -/
private def orderedPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k ×ˢ Finset.range k).filter fun pq => pq.1 < pq.2

private theorem card_orderedPairs (k : ℕ) : (orderedPairs k).card = k.choose 2 := by
  induction k with
  | zero => simp [orderedPairs]
  | succ k ih =>
    have hsplit : orderedPairs (k + 1) =
        orderedPairs k ∪ (Finset.range k).image (fun i => (i, k)) := by
      ext ⟨i, j⟩
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hij⟩
        by_cases hjk : j < k
        · exact Or.inl ⟨⟨by omega, hjk⟩, hij⟩
        · exact Or.inr ⟨i, by omega, rfl, by omega⟩
      · rintro (⟨⟨hi, hj⟩, hij⟩ | ⟨i', hi', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hij⟩
        · exact ⟨⟨by omega, Nat.lt_succ_self k⟩, hi'⟩
    have hdisj : Disjoint (orderedPairs k) ((Finset.range k).image (fun i => (i, k))) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      obtain ⟨_, _, _, rfl⟩ := h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Fixed-length query set `Q_L` of unordered pairs of starting indices for length `L`. -/
private def fixedLenQueries (n L : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (orderedPairs (n - L + 1)).image fun pq => (pq.1, pq.2, L)

private theorem isFixedLenCollisionFree_iff_on {p : ℕ} {x : ZMod p} {S : List ℕ} {L : ℕ} :
    IsFixedLenCollisionFree p x S L ↔ IsCollisionFreeOn p x S (fixedLenQueries S.length L) := by
  constructor
  · intro h t ht h1 h2 hhash
    simp only [fixedLenQueries, Finset.mem_image] at ht
    obtain ⟨pq, _, rfl⟩ := ht
    exact h pq.1 pq.2 h1 h2 hhash
  · intro h i j hi hj hhash
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hmem : (i, j, L) ∈ fixedLenQueries S.length L := by
        simp only [fixedLenQueries, orderedPairs, Finset.mem_image, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]
        exact ⟨(i, j), ⟨⟨by omega, by omega⟩, hij⟩, rfl⟩
      exact h (i, j, L) hmem hi hj hhash
    · rfl
    · have hmem : (j, i, L) ∈ fixedLenQueries S.length L := by
        simp only [fixedLenQueries, orderedPairs, Finset.mem_image, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]
        exact ⟨(j, i), ⟨⟨by omega, by omega⟩, hji⟩, rfl⟩
      exact (h (j, i, L) hmem hj hi hhash.symm).symm

private theorem sum_fixedLenQueries (n L : ℕ) :
    ∑ t ∈ fixedLenQueries n L, (t.2.2 - 1) = (n - L + 1).choose 2 * (L - 1) := by
  have hinj : Function.Injective (fun pq : ℕ × ℕ => (pq.1, pq.2, L)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  rw [fixedLenQueries, Finset.sum_image (fun a _ b _ h => hinj h)]
  dsimp only
  rw [Finset.sum_const, card_orderedPairs, smul_eq_mul]

/-- Exact bad-key count for fixed length `L` over `ZMod p`. -/
theorem card_bad_fixedLen_zmod_le {p : ℕ} [Fact p.Prime] {S : List ℕ}
    (hS : ∀ a ∈ S, a < p) (L : ℕ)
    [DecidablePred fun x : ZMod p => ¬ IsFixedLenCollisionFree p x S L] :
    (Finset.univ.filter fun x : ZMod p => ¬ IsFixedLenCollisionFree p x S L).card ≤
      (S.length - L + 1).choose 2 * (L - 1) := by
  classical
  have heq : (Finset.univ.filter fun x : ZMod p => ¬ IsFixedLenCollisionFree p x S L) =
      (Finset.univ.filter fun x : ZMod p =>
        ¬ IsCollisionFreeOn p x S (fixedLenQueries S.length L)) := by
    ext x; simp [isFixedLenCollisionFree_iff_on]
  rw [heq, ← sum_fixedLenQueries]
  exact card_bad_zmod_le_on hS _

/-- Exact bad-key count for fixed length `L` over `(ZMod p)ˣ`. -/
theorem card_bad_fixedLen_units_le {p : ℕ} [Fact p.Prime] {S : List ℕ}
    (hS : ∀ a ∈ S, a < p) (L : ℕ)
    [DecidablePred fun x : (ZMod p)ˣ => ¬ IsFixedLenCollisionFree p (x : ZMod p) S L] :
    (Finset.univ.filter fun x : (ZMod p)ˣ => ¬ IsFixedLenCollisionFree p (x : ZMod p) S L).card ≤
      (S.length - L + 1).choose 2 * (L - 1) := by
  classical
  have heq :
      (Finset.univ.filter fun x : (ZMod p)ˣ => ¬ IsFixedLenCollisionFree p (x : ZMod p) S L) =
      (Finset.univ.filter fun x : (ZMod p)ˣ =>
        ¬ IsCollisionFreeOn p (x : ZMod p) S (fixedLenQueries S.length L)) := by
    ext x; simp [isFixedLenCollisionFree_iff_on]
  rw [heq, ← sum_fixedLenQueries]
  exact card_bad_units_le_on hS _

/-- Elementary bound `2 * (n - L + 1).choose 2 * (L - 1) ≤ n ^ 3` for `1 ≤ L ≤ n`. -/
theorem two_mul_choose_two_mul_le_cube {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L ≤ n) :
    2 * ((n - L + 1).choose 2 * (L - 1)) ≤ n ^ 3 := by
  have h1 : 2 * (n - L + 1).choose 2 = (n - L + 1) * (n - L) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ (n - L + 1) * (n - L) := by
      rcases Nat.even_or_odd (n - L) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨(n - L + 1) * k, by nlinarith⟩
      · exact ⟨(k + 1) * (n - L), by nlinarith⟩
    have := Nat.mul_div_cancel' heven
    simpa only [Nat.add_sub_cancel] using this
  have h2 : 2 * ((n - L + 1).choose 2 * (L - 1)) = (n - L + 1) * (n - L) * (L - 1) := by
    rw [← mul_assoc, h1]
  rw [h2, pow_three, ← mul_assoc]
  have ha : n - L + 1 ≤ n := by omega
  have hb : n - L ≤ n := by omega
  have hc : L - 1 ≤ n := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc

/-- Hockey-stick sum: `∑ m ∈ Icc 1 n, (n - m + 1).choose 2 * (m - 1) = (n + 1).choose 4`. -/
theorem sum_choose_two_mul_pred (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (n - m + 1).choose 2 * (m - 1) = (n + 1).choose 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hsplit : ∑ m ∈ Finset.Icc 1 (n + 1), (n + 1 - m + 1).choose 2 * (m - 1) =
        ∑ m ∈ Finset.Icc 1 n, (n + 1 - m + 1).choose 2 * (m - 1) +
          (n + 1 - (n + 1) + 1).choose 2 * n := by
      have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp), add_comm]
      simp
    rw [hsplit]
    have hlast : (n + 1 - (n + 1) + 1).choose 2 * n = 0 := by simp
    rw [hlast, add_zero]
    have hstep : ∀ m ∈ Finset.Icc 1 n,
        (n + 1 - m + 1).choose 2 * (m - 1) =
          (n - m + 1).choose 2 * (m - 1) + (n - m + 1) * (m - 1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have h1 : n + 1 - m + 1 = (n - m + 1) + 1 := by omega
      have hch : ((n - m + 1) + 1).choose 2 = (n - m + 1).choose 1 + (n - m + 1).choose 2 :=
        Nat.choose_succ_succ (n - m + 1) 1
      rw [h1, hch, Nat.choose_one_right, add_mul, add_comm]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih]
    have hmid : ∑ m ∈ Finset.Icc 1 n, (n - m + 1) * (m - 1) = (n + 1).choose 3 := by
      clear ih hsplit hlast hstep
      induction n with
      | zero => decide
      | succ k ihk =>
        have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), add_comm]
        have hstep2 : ∀ m ∈ Finset.Icc 1 k,
            (k + 1 - m + 1) * (m - 1) = (k - m + 1) * (m - 1) + (m - 1) := by
          intro m hm
          rw [Finset.mem_Icc] at hm
          have : k + 1 - m + 1 = (k - m + 1) + 1 := by omega
          rw [this, add_mul, one_mul]
        rw [Finset.sum_congr rfl hstep2, Finset.sum_add_distrib, ihk]
        have hsum_pred : ∑ m ∈ Finset.Icc 1 k, (m - 1) + 1 * k = (k + 1).choose 2 := by
          clear ihk hstep2 hs
          induction k with
          | zero => decide
          | succ r ihr =>
            have hs' : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hs', Finset.sum_insert (by simp)]
            have hr : r + 1 - 1 = r := by omega
            have hch : (r + 1 + 1).choose 2 = (r + 1).choose 1 + (r + 1).choose 2 :=
              Nat.choose_succ_succ (r + 1) 1
            rw [hr, hch, Nat.choose_one_right]
            omega
        have hlast2 : (k + 1 - (k + 1) + 1) * (k + 1 - 1) = 1 * k := by
          rw [Nat.sub_self, Nat.zero_add, Nat.add_sub_cancel]
        have hch3 : (k + 1 + 1).choose 3 = (k + 1).choose 2 + (k + 1).choose 3 :=
          Nat.choose_succ_succ (k + 1) 2
        rw [hlast2, add_assoc, hsum_pred, hch3, add_comm]
    have hch4 : (n + 1 + 1).choose 4 = (n + 1).choose 3 + (n + 1).choose 4 :=
      Nat.choose_succ_succ (n + 1) 3
    rw [hmid, hch4, add_comm]

/-- Elementary bound `24 * (n + 1).choose 4 ≤ n ^ 4`. -/
theorem twentyFour_mul_choose_four_le (n : ℕ) :
    24 * (n + 1).choose 4 ≤ n ^ 4 := by
  have hfact : 24 * (n + 1).choose 4 = (n + 1) * n * (n - 1) * (n - 2) := by
    have h4 : Nat.factorial 4 = 24 := by decide
    have := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 4
    rw [h4] at this
    rw [← this]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel, Nat.sub_zero]
    have h2 : n + 1 - 2 = n - 1 := by omega
    have h3 : n + 1 - 3 = n - 2 := by omega
    rw [h2, h3]
    ring
  rw [hfact]
  rcases n with _ | _ | _ | k
  · simp
  · simp
  · simp
  · have h1 : (k + 3 + 1) * (k + 3 - 1) ≤ (k + 3) * (k + 3) := by
      have : k + 3 - 1 = k + 2 := by omega
      rw [this]; nlinarith
    have h2 : (k + 3) * (k + 3 - 2) ≤ (k + 3) * (k + 3) := by
      have : k + 3 - 2 = k + 1 := by omega
      rw [this]; nlinarith
    calc
      (k + 3 + 1) * (k + 3) * (k + 3 - 1) * (k + 3 - 2)
          = ((k + 3 + 1) * (k + 3 - 1)) * ((k + 3) * (k + 3 - 2)) := by ring
      _ ≤ ((k + 3) * (k + 3)) * ((k + 3) * (k + 3)) := Nat.mul_le_mul h1 h2
      _ = (k + 3) ^ 4 := by ring

/-- Exact bad-key count for all equal-length fragments over `ZMod p`. -/
theorem card_bad_allEqualLen_zmod_le {p : ℕ} [Fact p.Prime] {S : List ℕ}
    (hS : ∀ a ∈ S, a < p)
    [DecidablePred fun x : ZMod p => ¬ IsEqualLenCollisionFree p x S] :
    (Finset.univ.filter fun x : ZMod p => ¬ IsEqualLenCollisionFree p x S).card ≤
      (S.length + 1).choose 4 := by
  classical
  have hsub :
      (Finset.univ.filter fun x : ZMod p => ¬ IsEqualLenCollisionFree p x S) ⊆
        (Finset.Icc 1 S.length).biUnion fun m =>
          Finset.univ.filter fun x : ZMod p => ¬ IsFixedLenCollisionFree p x S m := by
    intro x hx
    rw [Finset.mem_filter] at hx
    unfold IsEqualLenCollisionFree at hx
    push Not at hx
    obtain ⟨_, m, hm⟩ := hx
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      apply hm
      intro i j _ _ _
      simp [List.extract_eq_take_drop]
    have hmn : m ≤ S.length := by
      by_contra hgt
      apply hm
      intro i j hi _ _
      omega
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc
    ∑ m ∈ Finset.Icc 1 S.length,
        (Finset.univ.filter fun x : ZMod p => ¬ IsFixedLenCollisionFree p x S m).card
        ≤ ∑ m ∈ Finset.Icc 1 S.length, (S.length - m + 1).choose 2 * (m - 1) :=
      Finset.sum_le_sum fun m _ => card_bad_fixedLen_zmod_le hS m
    _ = (S.length + 1).choose 4 := sum_choose_two_mul_pred S.length

/-- Exact bad-key count for all equal-length fragments over `(ZMod p)ˣ`. -/
theorem card_bad_allEqualLen_units_le {p : ℕ} [Fact p.Prime] {S : List ℕ}
    (hS : ∀ a ∈ S, a < p)
    [DecidablePred fun x : (ZMod p)ˣ => ¬ IsEqualLenCollisionFree p (x : ZMod p) S] :
    (Finset.univ.filter fun x : (ZMod p)ˣ => ¬ IsEqualLenCollisionFree p (x : ZMod p) S).card ≤
      (S.length + 1).choose 4 := by
  classical
  have hinj : Function.Injective (Units.val : (ZMod p)ˣ → ZMod p) := Units.val_injective
  calc
    (Finset.univ.filter fun x : (ZMod p)ˣ => ¬ IsEqualLenCollisionFree p (x : ZMod p) S).card
        = ((Finset.univ.filter fun x : (ZMod p)ˣ =>
            ¬ IsEqualLenCollisionFree p (x : ZMod p) S).image Units.val).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.filter fun x : ZMod p => ¬ IsEqualLenCollisionFree p x S).card := by
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    _ ≤ (S.length + 1).choose 4 := card_bad_allEqualLen_zmod_le hS

/-- Exact bad-key count for all power-of-two (dyadic) lengths over `ZMod p`. -/
theorem card_bad_dyadic_zmod_le {p : ℕ} [Fact p.Prime] {S : List ℕ}
    (hS : ∀ a ∈ S, a < p)
    [DecidablePred fun x : ZMod p => ¬ IsDyadicCollisionFree p x S] :
    (Finset.univ.filter fun x : ZMod p => ¬ IsDyadicCollisionFree p x S).card ≤
      S.length ^ 3 := by
  classical
  set n := S.length
  by_cases hn0 : n = 0
  · have hemp : (Finset.univ.filter fun x : ZMod p => ¬ IsDyadicCollisionFree p x S) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_not]
      intro k i j hi _ _
      have : 2 ^ k ≥ 1 := Nat.one_le_two_pow
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  have hn1 : 1 ≤ n := by omega
  set K := Nat.log 2 n + 1
  have hsub :
      (Finset.univ.filter fun x : ZMod p => ¬ IsDyadicCollisionFree p x S) ⊆
        (Finset.range K).biUnion fun k =>
          Finset.univ.filter fun x : ZMod p => ¬ IsFixedLenCollisionFree p x S (2 ^ k) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    unfold IsDyadicCollisionFree at hx
    push Not at hx
    obtain ⟨_, k, hk⟩ := hx
    have h2k : 2 ^ k ≤ n := by
      by_contra hgt
      apply hk
      intro i j hi _ _
      omega
    have hklt : k < K := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h2k)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hklt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hsum_le :
      ∑ k ∈ Finset.range K,
          (Finset.univ.filter fun x : ZMod p => ¬ IsFixedLenCollisionFree p x S (2 ^ k)).card ≤
        ∑ k ∈ Finset.range K, n.choose 2 * (2 ^ k - 1) := by
    refine Finset.sum_le_sum fun k _ => (card_bad_fixedLen_zmod_le hS (2 ^ k)).trans ?_
    refine Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 ?_)
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  refine hsum_le.trans ?_
  rw [← Finset.mul_sum]
  have hpow_sum : ∑ k ∈ Finset.range K, (2 ^ k - 1) ≤ 2 * n := by
    have h1 : ∑ k ∈ Finset.range K, (2 ^ k - 1) ≤ ∑ k ∈ Finset.range K, 2 ^ k :=
      Finset.sum_le_sum fun k _ => Nat.sub_le _ _
    have hgeom : ∀ r : ℕ, ∑ k ∈ Finset.range r, 2 ^ k = 2 ^ r - 1 := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr, pow_succ]
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
    have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
    rw [hgeom K] at h1
    have hKpow : 2 ^ K = 2 * 2 ^ Nat.log 2 n := by rw [pow_succ, mul_comm]
    omega
  have hchoose2 : n.choose 2 * 2 = n * (n - 1) := by
    rw [mul_comm, Nat.choose_two_right]
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (n - 1), by nlinarith⟩
      · exact ⟨n * r, by rw [show n - 1 = 2 * r by omega]; ring⟩
    exact Nat.mul_div_cancel' heven
  calc
    n.choose 2 * ∑ k ∈ Finset.range K, (2 ^ k - 1)
        ≤ n.choose 2 * (2 * n) := Nat.mul_le_mul_left _ hpow_sum
    _ = (n.choose 2 * 2) * n := by ring
    _ = n * (n - 1) * n := by rw [hchoose2]
    _ ≤ n * n * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = n ^ 3 := by ring

/-- Exact bad-key count for all power-of-two (dyadic) lengths over `(ZMod p)ˣ`. -/
theorem card_bad_dyadic_units_le {p : ℕ} [Fact p.Prime] {S : List ℕ}
    (hS : ∀ a ∈ S, a < p)
    [DecidablePred fun x : (ZMod p)ˣ => ¬ IsDyadicCollisionFree p (x : ZMod p) S] :
    (Finset.univ.filter fun x : (ZMod p)ˣ => ¬ IsDyadicCollisionFree p (x : ZMod p) S).card ≤
      S.length ^ 3 := by
  classical
  have hinj : Function.Injective (Units.val : (ZMod p)ˣ → ZMod p) := Units.val_injective
  calc
    (Finset.univ.filter fun x : (ZMod p)ˣ => ¬ IsDyadicCollisionFree p (x : ZMod p) S).card
        = ((Finset.univ.filter fun x : (ZMod p)ˣ =>
            ¬ IsDyadicCollisionFree p (x : ZMod p) S).image Units.val).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.filter fun x : ZMod p => ¬ IsDyadicCollisionFree p x S).card := by
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    _ ≤ S.length ^ 3 := card_bad_dyadic_zmod_le hS

/-! ### Uniform Probability Helper and Fact 2.2 (`fct:KR`) Theorems -/

/-- Exact real probability of a predicate under `Cslib.Probability.PMF.uniformOfFintype α`. -/
theorem uniformOfFintype_prob_toReal {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum :
      ∑ a : α, Set.indicator {a | P a} (Cslib.Probability.PMF.uniformOfFintype α) a =
        ((Finset.univ.filter P).card : ENNReal) / (Fintype.card α : ENNReal) := by
    have hconst : ∀ a ∈ Finset.univ.filter P,
        Cslib.Probability.PMF.uniformOfFintype α a = (Fintype.card α : ENNReal)⁻¹ := fun a _ =>
      Cslib.Probability.PMF.uniformOfFintype_apply a
    calc
      ∑ a ∈ Finset.univ, Set.indicator {a | P a} (Cslib.Probability.PMF.uniformOfFintype α) a
          = ∑ a ∈ Finset.univ.filter P, Cslib.Probability.PMF.uniformOfFintype α a := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : P a <;> simp [ha]
      _ = ∑ _a ∈ Finset.univ.filter P, (Fintype.card α : ENNReal)⁻¹ :=
        Finset.sum_congr rfl hconst
      _ = ((Finset.univ.filter P).card : ENNReal) / (Fintype.card α : ENNReal) := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Probability complement identity for `Cslib.Probability.PMF.uniformOfFintype`. -/
theorem uniformOfFintype_prob_ge_of_bad_le {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] {ε : ℝ}
    (hbad : ((Finset.univ.filter fun a => ¬ P a).card : ℝ) / (Fintype.card α : ℝ) ≤ ε) :
    1 - ε ≤ ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal := by
  rw [uniformOfFintype_prob_toReal]
  have htot : (Finset.univ.filter P).card + (Finset.univ.filter fun a => ¬ P a).card =
      Fintype.card α := by
    classical
    have hdisj : Disjoint (Finset.univ.filter P) (Finset.univ.filter fun a => ¬ P a) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter P) ∪ (Finset.univ.filter fun a => ¬ P a) = Finset.univ := by
      ext a; by_cases ha : P a <;> simp [ha]
    rw [hunion, Finset.card_univ]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) +
      ((Finset.univ.filter fun a => ¬ P a).card : ℝ) / (Fintype.card α : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, htot, div_self hpos.ne']
  linarith

/-- Cardinality of `(ZMod p)ˣ` for prime `p` is `p - 1`. -/
private theorem card_units_zmod_prime (p : ℕ) [Fact p.Prime] :
    Fintype.card (ZMod p)ˣ = p - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

/-- Shared probability-bound reduction over `(ZMod p)ˣ` from a scaled bad-key count bound. -/
private theorem units_prob_ge_of_mul_bad_le {p n k d : ℕ} [Fact p.Prime] {c : ℝ}
    (P : (ZMod p)ˣ → Prop) [DecidablePred P]
    (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hbad : d * (Finset.univ.filter fun x : (ZMod p)ˣ => ¬ P x).card ≤ n ^ k)
    (hp : 2 * (n : ℝ) ^ ((k : ℝ) + c) ≤ (d : ℝ) * (p : ℝ)) :
    1 - (n : ℝ) ^ (-c) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure {x | P x}).toReal := by
  apply uniformOfFintype_prob_ge_of_bad_le
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_sub : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
    have : p ≤ 2 * (p - 1) := by omega
    exact_mod_cast this
  rw [card_units_zmod_prime]
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 0 < p - 1 := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hpm1_pos]
  have hbad_real : (d : ℝ) * ((Finset.univ.filter fun x : (ZMod p)ˣ => ¬ P x).card : ℝ) ≤
      (n : ℝ) ^ k := by
    exact_mod_cast hbad
  have hrpow : (n : ℝ) ^ (-c) * (n : ℝ) ^ ((k : ℝ) + c) = (n : ℝ) ^ k := by
    rw [← Real.rpow_add hn_pos, show -c + ((k : ℝ) + c) = (k : ℝ) by ring, Real.rpow_natCast]
  have hstep1 : 2 * (n : ℝ) ^ k ≤ (d : ℝ) * ((n : ℝ) ^ (-c) * (p : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hn_pos.le (-c))
    calc
      2 * (n : ℝ) ^ k = 2 * ((n : ℝ) ^ (-c) * (n : ℝ) ^ ((k : ℝ) + c)) := by rw [hrpow]
      _ = (n : ℝ) ^ (-c) * (2 * (n : ℝ) ^ ((k : ℝ) + c)) := by ring
      _ ≤ (n : ℝ) ^ (-c) * ((d : ℝ) * (p : ℝ)) := hmul
      _ = (d : ℝ) * ((n : ℝ) ^ (-c) * (p : ℝ)) := by ring
  have hstep2 : (n : ℝ) ^ (-c) * (p : ℝ) ≤ (n : ℝ) ^ (-c) * (2 * ((p - 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hp_sub (Real.rpow_nonneg hn_pos.le _)
  have hcomb : (d : ℝ) * ((Finset.univ.filter fun x : (ZMod p)ˣ => ¬ P x).card : ℝ) ≤
      (d : ℝ) * ((n : ℝ) ^ (-c) * ((p - 1 : ℕ) : ℝ)) := by
    nlinarith
  exact le_of_mul_le_mul_left hcomb hd_pos

/-- **Fact 2.2 (`fct:KR`, fixed-length fragments over `(ZMod p)ˣ`)**: For any string `S` of length
`n ≥ 1` over `[0, σ)`, fixed fragment length `1 ≤ L ≤ n`, `c ≥ 0`, and prime
`p ≥ max(σ, n^{3+c})`, a uniformly random invertible base `x ∈ (ZMod p)ˣ` is collision-free on
all length-`L` fragments of `S` with probability at least `1 - n^{-c}`. -/
theorem fact_KR_fixedLen {p σ L : ℕ} [Fact p.Prime] {S : List ℕ} {c : ℝ}
    (hn : 1 ≤ S.length) (hL1 : 1 ≤ L) (hLn : L ≤ S.length)
    (hS : ∀ a ∈ S, a < σ) (hσ : σ ≤ p)
    (hp : (S.length : ℝ) ^ (3 + c) ≤ (p : ℝ)) :
    1 - (S.length : ℝ) ^ (-c) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure
        {x | IsFixedLenCollisionFree p (x : ZMod p) S L}).toReal := by
  classical
  refine units_prob_ge_of_mul_bad_le (k := 3) (d := 2) _ hn (by decide) ?_ ?_
  · have h1 := card_bad_fixedLen_units_le (p := p) (fun a ha => lt_of_lt_of_le (hS a ha) hσ) L
    have h2 := two_mul_choose_two_mul_le_cube hL1 hLn
    omega
  · push_cast; linarith

/-- **Fact 2.2 (`fct:KR`, dyadic power-of-two fragments over `ZMod p`)**: For any string `S` of
length `n ≥ 1` over `[0, σ)`, `c ∈ ℝ`, and prime `p ≥ max(σ, n^{3+c})`, a uniformly random base
`x ∈ ZMod p` is collision-free on all power-of-two-length fragments of `S` with probability at
least `1 - n^{-c}`. -/
theorem fact_KR_dyadic_zmod {p σ : ℕ} [Fact p.Prime] {S : List ℕ} {c : ℝ}
    (hn : 1 ≤ S.length) (hS : ∀ a ∈ S, a < σ) (hσ : σ ≤ p)
    (hp : (S.length : ℝ) ^ (3 + c) ≤ (p : ℝ)) :
    1 - (S.length : ℝ) ^ (-c) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (ZMod p)).toOuterMeasure
        {x | IsDyadicCollisionFree p x S}).toReal := by
  classical
  apply uniformOfFintype_prob_ge_of_bad_le
  have hcard : (Fintype.card (ZMod p) : ℝ) = (p : ℝ) := by rw [ZMod.card]
  rw [hcard]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hn_pos : (0 : ℝ) < (S.length : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hp_pos]
  have hbad : ((Finset.univ.filter fun x : ZMod p =>
      ¬ IsDyadicCollisionFree p x S).card : ℝ) ≤ (S.length : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast card_bad_dyadic_zmod_le (p := p) (fun a ha => lt_of_lt_of_le (hS a ha) hσ)
  have hrpow : (S.length : ℝ) ^ (-c) * (S.length : ℝ) ^ (3 + c) = (S.length : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_add hn_pos, show -c + (3 + c) = (3 : ℕ) by ring, Real.rpow_natCast]
  calc
    ((Finset.univ.filter fun x : ZMod p => ¬ IsDyadicCollisionFree p x S).card : ℝ)
        ≤ (S.length : ℝ) ^ (3 : ℕ) := hbad
    _ = (S.length : ℝ) ^ (-c) * (S.length : ℝ) ^ (3 + c) := hrpow.symm
    _ ≤ (S.length : ℝ) ^ (-c) * (p : ℝ) :=
      mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hn_pos.le _)

/-- **Fact 2.2 (`fct:KR`, dyadic power-of-two fragments over `(ZMod p)ˣ`)**: With invertible base
`x ∈ (ZMod p)ˣ` and prime `p ≥ max(σ, 2 * n^{3+c})`, dyadic collision-freeness holds with
probability at least `1 - n^{-c}`. -/
theorem fact_KR_dyadic_units {p σ : ℕ} [Fact p.Prime] {S : List ℕ} {c : ℝ}
    (hn : 1 ≤ S.length) (hS : ∀ a ∈ S, a < σ) (hσ : σ ≤ p)
    (hp : 2 * (S.length : ℝ) ^ (3 + c) ≤ (p : ℝ)) :
    1 - (S.length : ℝ) ^ (-c) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure
        {x | IsDyadicCollisionFree p (x : ZMod p) S}).toReal := by
  classical
  refine units_prob_ge_of_mul_bad_le (k := 3) (d := 1) _ hn (by decide) ?_ ?_
  · rw [one_mul]
    exact card_bad_dyadic_units_le (p := p) (fun a ha => lt_of_lt_of_le (hS a ha) hσ)
  · push_cast; linarith

/-- **Fact 2.2 (`fct:KR`, all equal-length fragments over `(ZMod p)ˣ`)**: For any string `S` of
length `n ≥ 1` over `[0, σ)` and prime `p ≥ max(σ, n^{4+c})`, a uniformly random invertible base
`x ∈ (ZMod p)ˣ` is collision-free on ALL equal-length fragments of `S` simultaneously with
probability at least `1 - n^{-c}` (in fact `≥ 1 - (n + 1).choose 4 / (p - 1)`). -/
theorem fact_KR_allEqualLen_units {p σ : ℕ} [Fact p.Prime] {S : List ℕ} {c : ℝ}
    (hn : 1 ≤ S.length) (hS : ∀ a ∈ S, a < σ) (hσ : σ ≤ p)
    (hp : (S.length : ℝ) ^ (4 + c) ≤ (p : ℝ)) :
    1 - (S.length : ℝ) ^ (-c) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure
        {x | IsEqualLenCollisionFree p (x : ZMod p) S}).toReal := by
  classical
  refine units_prob_ge_of_mul_bad_le (k := 4) (d := 24) _ hn (by decide) ?_ ?_
  · have h1 := card_bad_allEqualLen_units_le (p := p) (fun a ha => lt_of_lt_of_le (hS a ha) hσ)
    have h2 := twentyFour_mul_choose_four_le S.length
    omega
  · have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
    push_cast; linarith

/-- Witness showing why length maintenance (`KRFingerprint.len`) is needed for variable-length
comparison: the raw scalar `krHash` collides on `[0]` and `[0, 0]` for every prime `p` and
every base `x`. -/
theorem krHash_unequal_len_collision_witness (p : ℕ) (x : ZMod p) :
    krHash p x [0] = krHash p x [0, 0] ∧ ([0] : List ℕ) ≠ [0, 0] := by
  refine ⟨?_, by decide⟩
  simp [krHash, Cslib.Probability.polynomialHash, Fin.sum_univ_two]

/-- Bertrand's postulate helper: for any threshold `M`, there exists a prime `p` with
`max M 2 ≤ p ≤ 2 * max M 2`. -/
theorem exists_prime_ge_le_two_mul (M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ max M 2 ≤ p ∧ p ≤ 2 * max M 2 := by
  set m := max M 2
  have hm : m ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul m hm
  exact ⟨p, hp, hlt.le, hle⟩

end Papers.arxiv_2511_13014
