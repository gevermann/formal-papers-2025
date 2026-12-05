module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengen Fang, Lanqiang Li, Fuyin Tian, Li
   Liu, "Several new classes of optimal p-ary cyclic codes", arXiv:2509.09951 (v1),
   https://arxiv.org/abs/2509.09951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Computable Polynomial Arithmetic, Rabin Certificates, and Primitive Roots over `ZMod p`

Generic computable little-endian polynomial arithmetic over `ZMod p`, Rabin irreducibility
certificates for monic polynomials in `(ZMod p)[X]`, and `AdjoinRoot` primitive-root and
minimal-polynomial certificates used across Sections 3 and 4 of `arXiv:2509.09951v1`
(*Several new classes of optimal $p$-ary cyclic codes*).

## Main declarations

* `Papers.«arxiv-2509.09951».polyOfList`
* `Papers.«arxiv-2509.09951».zpTrim`
* `Papers.«arxiv-2509.09951».zpAdd`
* `Papers.«arxiv-2509.09951».zpSub`
* `Papers.«arxiv-2509.09951».zpMul`
* `Papers.«arxiv-2509.09951».zpPow`
* `Papers.«arxiv-2509.09951».zpDivModAux`
* `Papers.«arxiv-2509.09951».zpEvalMod`
* `Papers.«arxiv-2509.09951».monic_and_natDegree_polyOfList`
* `Papers.«arxiv-2509.09951».irreducible_polyOfList`
* `Papers.«arxiv-2509.09951».adjoinRoot_isPrimitiveRoot_of_cert`
* `Papers.«arxiv-2509.09951».minpoly_adjoinRoot_pow_of_cert`

## Source correspondence

* `Fang_Mengen.tex` (`arXiv:2509.09951v1`), Sections 3–4
  (irreducibility and generator polynomial certificates in Examples 3.5, 3.8, 3.9, 3.12, 3.13
  and Theorems 4.3, 4.5, 4.7, 4.9).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_09951

open Finset Polynomial

/-! ### Little-Endian Polynomial Arithmetic over `ZMod p` -/

section ComputableZModPoly

/-- Convert a little-endian list of coefficients `[c₀, c₁, ...]` to `(ZMod p)[X]`. -/
@[expose] noncomputable def polyOfList {p : ℕ} (cs : List (ZMod p)) : (ZMod p)[X] :=
  cs.foldr (fun c acc ↦ C c + X * acc) 0

/-- Trim trailing zeros from a little-endian coefficient list over `ZMod p`. -/
@[expose] def zpTrim {p : ℕ} : List (ZMod p) → List (ZMod p)
  | [] => []
  | c :: cs =>
    match zpTrim cs with
    | [] => if c = 0 then [] else [c]
    | cs' => c :: cs'

/-- Little-endian polynomial addition over `ZMod p`. -/
@[expose] def zpAdd {p : ℕ} : List (ZMod p) → List (ZMod p) → List (ZMod p)
  | [], bs => zpTrim bs
  | as, [] => zpTrim as
  | a :: as, b :: bs => zpTrim ((a + b) :: zpAdd as bs)

/-- Little-endian polynomial subtraction over `ZMod p`. -/
@[expose] def zpSub {p : ℕ} : List (ZMod p) → List (ZMod p) → List (ZMod p)
  | [], bs => zpTrim (bs.map Neg.neg)
  | as, [] => zpTrim as
  | a :: as, b :: bs => zpTrim ((a - b) :: zpSub as bs)

/-- Little-endian polynomial multiplication over `ZMod p`. -/
@[expose] def zpMul {p : ℕ} : List (ZMod p) → List (ZMod p) → List (ZMod p)
  | [], _ => []
  | a :: as, bs => zpAdd (zpTrim (bs.map (a * ·))) (0 :: zpMul as bs)

/-- Little-endian polynomial exponentiation over `ZMod p`. -/
@[expose] def zpPow {p : ℕ} (as : List (ZMod p)) : ℕ → List (ZMod p)
  | 0 => [1]
  | n + 1 => zpMul (zpPow as n) as

/-- Auxiliary fuel-bounded Euclidean division on little-endian `ZMod p` coefficient lists. -/
@[expose] def zpDivModAux {p : ℕ} :
    ℕ → List (ZMod p) → List (ZMod p) → List (ZMod p) × List (ZMod p)
  | 0, r, _ => ([], zpTrim r)
  | fuel + 1, r, m =>
    let r' := zpTrim r
    let m' := zpTrim m
    if m'.isEmpty || r'.length < m'.length then
      ([], r')
    else
      let shift := r'.length - m'.length
      let lc := r'.getLastD 0 * (m'.getLastD 1)⁻¹
      let term := List.replicate shift 0 ++ [lc]
      let rNext := zpSub r' (zpMul term m')
      let (qRest, rem) := zpDivModAux fuel rNext m'
      (zpAdd term qRest, rem)

/-- Little-endian polynomial Euclidean division `(quotient, remainder)` over `ZMod p`. -/
@[expose] def zpDivMod {p : ℕ} (a m : List (ZMod p)) : List (ZMod p) × List (ZMod p) :=
  zpDivModAux (a.length + 1) a m

/-- Modular binary exponentiation `(a ^ e) mod m` on `ZMod p` coefficient lists. -/
@[expose] def zpPowMod {p : ℕ} (a : List (ZMod p)) (e : ℕ) (m : List (ZMod p)) : List (ZMod p) :=
  if e = 0 then (zpDivMod [1] m).2
  else
    let half := zpPowMod a (e / 2) m
    let sq := (zpDivMod (zpMul half half) m).2
    if e % 2 = 0 then sq else (zpDivMod (zpMul sq a) m).2

/-- Repeated `p`-th power residue `X ^ (p ^ k) mod m` on coefficient lists over `ZMod p`. -/
@[expose] def zpFrobPowMod (p : ℕ) (m : List (ZMod p)) : ℕ → List (ZMod p)
  | 0 => (zpDivMod [0, 1] m).2
  | k + 1 => (zpDivMod (zpPow (zpFrobPowMod p m k) p) m).2

/-- Auxiliary fuel-bounded extended Euclidean algorithm on `ZMod p` coefficient lists. -/
@[expose] def zpExtGcdAux {p : ℕ} :
    ℕ → List (ZMod p) → List (ZMod p) → List (ZMod p) × List (ZMod p) × List (ZMod p)
  | 0, a, _ => (zpTrim a, [1], [])
  | fuel + 1, a, b =>
    let b' := zpTrim b
    if b'.isEmpty then
      (zpTrim a, [1], [])
    else
      let (q, r) := zpDivMod a b'
      let (g, u, v) := zpExtGcdAux fuel b' r
      (g, v, zpSub u (zpMul q v))

/-- Horner evaluation `f(x) mod m` on `ZMod p` coefficient lists. -/
@[expose] def zpEvalMod {p : ℕ} (f x m : List (ZMod p)) : List (ZMod p) :=
  f.foldr (fun c acc ↦ (zpDivMod (zpAdd [c] (zpMul x acc)) m).2) []

@[simp] theorem polyOfList_nil {p : ℕ} : polyOfList (p := p) [] = 0 := rfl

@[simp] theorem polyOfList_cons {p : ℕ} (c : ZMod p) (cs : List (ZMod p)) :
    polyOfList (c :: cs) = C c + X * polyOfList cs := rfl

theorem polyOfList_trim {p : ℕ} (cs : List (ZMod p)) :
    polyOfList (zpTrim cs) = polyOfList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [zpTrim]
    cases h : zpTrim cs with
    | nil =>
      rw [h] at ih
      by_cases hc : c = 0
      · subst hc; simp [← ih]
      · simp [hc, ← ih]
    | cons _ _ =>
      rw [h] at ih
      simp [← ih]

theorem polyOfList_add {p : ℕ} (a b : List (ZMod p)) :
    polyOfList (zpAdd a b) = polyOfList a + polyOfList b := by
  induction a generalizing b with
  | nil => simp [zpAdd, polyOfList_trim]
  | cons a as ih =>
    cases b with
    | nil => simp [zpAdd, polyOfList_trim]
    | cons b bs =>
      simp only [zpAdd, polyOfList_trim, polyOfList_cons, ih, map_add, mul_add]
      ring

private lemma polyOfList_map_neg {p : ℕ} (b : List (ZMod p)) :
    polyOfList (b.map Neg.neg) = -polyOfList b := by
  induction b with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, polyOfList_cons, ih, map_neg, mul_neg]
    ring

theorem polyOfList_sub {p : ℕ} (a b : List (ZMod p)) :
    polyOfList (zpSub a b) = polyOfList a - polyOfList b := by
  induction a generalizing b with
  | nil => simp [zpSub, polyOfList_trim, polyOfList_map_neg]
  | cons a as ih =>
    cases b with
    | nil => simp [zpSub, polyOfList_trim]
    | cons b bs =>
      simp only [zpSub, polyOfList_trim, polyOfList_cons, ih, map_sub, mul_sub]
      ring

private lemma polyOfList_map_mul {p : ℕ} (c : ZMod p) (b : List (ZMod p)) :
    polyOfList (b.map (c * ·)) = C c * polyOfList b := by
  induction b with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, polyOfList_cons, ih, map_mul, mul_add]
    ring

theorem polyOfList_mul {p : ℕ} (a b : List (ZMod p)) :
    polyOfList (zpMul a b) = polyOfList a * polyOfList b := by
  induction a generalizing b with
  | nil => simp [zpMul]
  | cons a as ih =>
    simp only [zpMul, polyOfList_add, polyOfList_trim, polyOfList_map_mul,
      polyOfList_cons, ih, map_zero, zero_add, add_mul]
    ring

theorem polyOfList_pow {p : ℕ} (a : List (ZMod p)) (n : ℕ) :
    polyOfList (zpPow a n) = (polyOfList a) ^ n := by
  induction n with
  | zero => simp [zpPow]
  | succ k ih => simp [zpPow, polyOfList_mul, ih, pow_succ]

private lemma polyOfList_divModAux {p : ℕ} (fuel : ℕ) (r m : List (ZMod p)) :
    polyOfList r = polyOfList m * polyOfList (zpDivModAux fuel r m).1 +
      polyOfList (zpDivModAux fuel r m).2 := by
  induction fuel generalizing r m with
  | zero => simp [zpDivModAux, polyOfList_trim]
  | succ f ih =>
    simp only [zpDivModAux]
    split
    · simp [polyOfList_trim]
    · set r' := zpTrim r
      set m' := zpTrim m
      set term := List.replicate (r'.length - m'.length) 0 ++
        [r'.getLastD 0 * (m'.getLastD 1)⁻¹]
      have hrec := ih (zpSub r' (zpMul term m')) m'
      simp only [polyOfList_sub, polyOfList_mul] at hrec
      simp only [polyOfList_add, mul_add]
      have hr : polyOfList r = polyOfList r' := (polyOfList_trim r).symm
      have hm : polyOfList m = polyOfList m' := (polyOfList_trim m).symm
      rw [hr, hm]
      linear_combination hrec

private lemma polyOfList_divMod {p : ℕ} (a m : List (ZMod p)) :
    polyOfList a = polyOfList m * polyOfList (zpDivMod a m).1 +
      polyOfList (zpDivMod a m).2 :=
  polyOfList_divModAux (a.length + 1) a m

theorem polyOfList_dvd_pow_sub_powMod {p : ℕ} (a : List (ZMod p)) (e : ℕ) (m : List (ZMod p)) :
    polyOfList m ∣ (polyOfList a) ^ e - polyOfList (zpPowMod a e m) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [zpPowMod]
    split_ifs with h0 heven
    · subst h0
      have hdm := polyOfList_divMod [1] m
      have h1 : polyOfList (p := p) [1] = 1 := by simp [polyOfList_cons, polyOfList_nil]
      rw [h1] at hdm
      exact ⟨polyOfList (zpDivMod (p := p) [1] m).1, by simp; linear_combination hdm⟩
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      have hhalf := ih (e / 2) hlt
      have hsq : polyOfList m ∣ (polyOfList a) ^ (2 * (e / 2)) -
          polyOfList (zpPowMod a (e / 2) m) ^ 2 := by
        rw [mul_comm 2 (e / 2), pow_mul]
        exact dvd_trans hhalf (sub_dvd_pow_sub_pow _ _ 2)
      have hdm := polyOfList_divMod (zpMul (zpPowMod a (e / 2) m) (zpPowMod a (e / 2) m)) m
      rw [polyOfList_mul, ← sq] at hdm
      have h2e : 2 * (e / 2) = e := by omega
      rw [h2e] at hsq
      rcases hsq with ⟨q, hq⟩
      refine ⟨q + polyOfList (zpDivMod
        (zpMul (zpPowMod a (e / 2) m) (zpPowMod a (e / 2) m)) m).1, ?_⟩
      calc
        polyOfList a ^ e -
            polyOfList (zpDivMod (zpMul (zpPowMod a (e / 2) m) (zpPowMod a (e / 2) m)) m).2
            = (polyOfList a ^ e - polyOfList (zpPowMod a (e / 2) m) ^ 2) +
                (polyOfList (zpPowMod a (e / 2) m) ^ 2 -
                  polyOfList (zpDivMod (zpMul (zpPowMod a (e / 2) m)
                    (zpPowMod a (e / 2) m)) m).2) := by ring
        _ = polyOfList m * q + polyOfList m *
              polyOfList (zpDivMod (zpMul (zpPowMod a (e / 2) m) (zpPowMod a (e / 2) m)) m).1 := by
            rw [hq]; congr 1; linear_combination hdm
        _ = polyOfList m * (q + polyOfList
              (zpDivMod (zpMul (zpPowMod a (e / 2) m) (zpPowMod a (e / 2) m)) m).1) := by ring
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      have hhalf := ih (e / 2) hlt
      have hsq : polyOfList m ∣ (polyOfList a) ^ (2 * (e / 2)) -
          polyOfList (zpPowMod a (e / 2) m) ^ 2 := by
        rw [mul_comm 2 (e / 2), pow_mul]
        exact dvd_trans hhalf (sub_dvd_pow_sub_pow _ _ 2)
      have hdm1 := polyOfList_divMod (zpMul (zpPowMod a (e / 2) m) (zpPowMod a (e / 2) m)) m
      rw [polyOfList_mul, ← sq] at hdm1
      set sqList := (zpDivMod (zpMul (zpPowMod a (e / 2) m) (zpPowMod a (e / 2) m)) m).2
      have hdvd_sq : polyOfList m ∣ (polyOfList a) ^ (2 * (e / 2)) - polyOfList sqList := by
        rcases hsq with ⟨q, hq⟩
        exact ⟨q + polyOfList (zpDivMod (zpMul (zpPowMod a (e / 2) m) (zpPowMod a (e / 2) m)) m).1,
          by linear_combination hq + hdm1⟩
      have hdvd_mul : polyOfList m ∣ (polyOfList a) ^ (2 * (e / 2) + 1) -
          polyOfList (zpMul sqList a) := by
        rw [polyOfList_mul, pow_succ]
        rcases hdvd_sq with ⟨q, hq⟩
        exact ⟨q * polyOfList a, by linear_combination polyOfList a * hq⟩
      have h2e : 2 * (e / 2) + 1 = e := by omega
      rw [h2e] at hdvd_mul
      have hdm2 := polyOfList_divMod (zpMul sqList a) m
      rcases hdvd_mul with ⟨q, hq⟩
      exact ⟨q + polyOfList (zpDivMod (zpMul sqList a) m).1, by linear_combination hq + hdm2⟩

private lemma polyOfList_dvd_sub_frobPowMod (p : ℕ) (m : List (ZMod p)) (k : ℕ) :
    polyOfList m ∣ X ^ (p ^ k) - polyOfList (zpFrobPowMod p m k) := by
  induction k with
  | zero =>
    have hdm := polyOfList_divMod [0, 1] m
    have h01 : polyOfList (p := p) [0, 1] = X := by simp [polyOfList]
    rw [h01] at hdm
    exact ⟨polyOfList (zpDivMod (p := p) [0, 1] m).1,
      by simp only [zpFrobPowMod]; linear_combination hdm⟩
  | succ k ih =>
    have hpowp : polyOfList m ∣ (X ^ (p ^ k)) ^ p - (polyOfList (zpFrobPowMod p m k)) ^ p :=
      dvd_trans ih (sub_dvd_pow_sub_pow _ _ p)
    have hdm := polyOfList_divMod (zpPow (zpFrobPowMod p m k) p) m
    rw [polyOfList_pow] at hdm
    rw [pow_succ, pow_mul, zpFrobPowMod]
    rcases hpowp with ⟨q1, hq1⟩
    exact ⟨q1 + polyOfList (zpDivMod (zpPow (zpFrobPowMod p m k) p) m).1,
      by linear_combination hq1 + hdm⟩

private lemma polyOfList_extGcdAux {p : ℕ} (fuel : ℕ) (a b : List (ZMod p)) :
    polyOfList (zpExtGcdAux fuel a b).1 =
      polyOfList a * polyOfList (zpExtGcdAux fuel a b).2.1 +
        polyOfList b * polyOfList (zpExtGcdAux fuel a b).2.2 := by
  induction fuel generalizing a b with
  | zero => simp [zpExtGcdAux, polyOfList_trim]
  | succ f ih =>
    simp only [zpExtGcdAux]
    split
    · simp [polyOfList_trim]
    · set b' := zpTrim b
      have hdm := polyOfList_divMod a b'
      have hrec := ih b' (zpDivMod a b').2
      simp only [polyOfList_sub, polyOfList_mul] at hrec ⊢
      have hb : polyOfList b = polyOfList b' := (polyOfList_trim b).symm
      rw [hb]
      linear_combination hrec - polyOfList (zpExtGcdAux f b' (zpDivMod a b').2).2.2 * hdm

theorem polyOfList_dvd_comp_sub_evalMod {p : ℕ} (f x m : List (ZMod p)) :
    polyOfList m ∣ (polyOfList f).comp (polyOfList x) - polyOfList (zpEvalMod f x m) := by
  induction f with
  | nil => simp [zpEvalMod]
  | cons c cs ih =>
    simp only [polyOfList_cons]
    have hcomp : (C c + X * polyOfList cs).comp (polyOfList x) =
        C c + polyOfList x * (polyOfList cs).comp (polyOfList x) := by
      simp [add_comp, mul_comp, C_comp, X_comp]
    have hdm := polyOfList_divMod (zpAdd [c] (zpMul x (zpEvalMod cs x m))) m
    rw [polyOfList_add, polyOfList_mul] at hdm
    have hc : polyOfList [c] = C c := by simp [polyOfList_cons, polyOfList_nil]
    rcases ih with ⟨q, hq⟩
    refine ⟨polyOfList x * q +
      polyOfList (zpDivMod (zpAdd [c] (zpMul x (zpEvalMod cs x m))) m).1, ?_⟩
    rw [hcomp]
    calc
      C c + polyOfList x * (polyOfList cs).comp (polyOfList x) -
          polyOfList (zpDivMod (zpAdd [c] (zpMul x (zpEvalMod cs x m))) m).2
          = polyOfList x * ((polyOfList cs).comp (polyOfList x) -
              polyOfList (zpEvalMod cs x m)) +
            (polyOfList [c] + polyOfList x * polyOfList (zpEvalMod cs x m) -
              polyOfList (zpDivMod (zpAdd [c] (zpMul x (zpEvalMod cs x m))) m).2) := by
            rw [hc]; ring
      _ = polyOfList x * (polyOfList m * q) +
            polyOfList m * polyOfList (zpDivMod (zpAdd [c] (zpMul x (zpEvalMod cs x m))) m).1 := by
          rw [hq]; congr 1; linear_combination hdm
      _ = polyOfList m * (polyOfList x * q +
            polyOfList (zpDivMod (zpAdd [c] (zpMul x (zpEvalMod cs x m))) m).1) := by ring

end ComputableZModPoly

/-! ### Monicity, Rabin Irreducibility, and `AdjoinRoot` Certificates -/

section Certificates

private lemma polyOfList_natDegree_le {p : ℕ} :
    ∀ l : List (ZMod p), (polyOfList l).natDegree ≤ l.length - 1
  | [] => by simp
  | [c] => by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, List.length_singleton,
      Nat.sub_self, natDegree_C, le_refl]
  | c :: d :: ds => by
    have ih := polyOfList_natDegree_le (d :: ds)
    rw [polyOfList_cons]
    refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
    have hmul : (X * polyOfList (d :: ds)).natDegree ≤
        X.natDegree + (polyOfList (d :: ds)).natDegree := natDegree_mul_le
    have hX : (X : (ZMod p)[X]).natDegree ≤ 1 := natDegree_X_le
    simp only [List.length_cons] at ih ⊢
    omega

private lemma polyOfList_eq_zero_iff_trim {p : ℕ} [Fact (Nat.Prime p)] :
    ∀ l : List (ZMod p), polyOfList l = 0 ↔ zpTrim l = []
  | [] => by simp [zpTrim]
  | c :: cs => by
    have hcoeff0 : (C c + X * polyOfList cs).coeff 0 = c := by simp
    constructor
    · intro h
      rw [polyOfList_cons] at h
      have hc0 : c = 0 := by rw [← hcoeff0, h, coeff_zero]
      subst hc0
      simp only [map_zero, zero_add] at h
      have hcs0 : polyOfList cs = 0 := (mul_eq_zero.mp h).resolve_left X_ne_zero
      have htr : zpTrim cs = [] := (polyOfList_eq_zero_iff_trim cs).mp hcs0
      simp [zpTrim, htr]
    · intro h
      simp only [zpTrim] at h
      cases htr : zpTrim cs with
      | nil =>
        rw [htr] at h
        have hc0 : c = 0 := by by_contra hc; simp [hc] at h
        have hcs0 : polyOfList cs = 0 := (polyOfList_eq_zero_iff_trim cs).mpr htr
        simp [hc0, hcs0]
      | cons d ds =>
        rw [htr] at h
        simp at h

private lemma polyOfList_eq_one_iff_trim {p : ℕ} [Fact (Nat.Prime p)] :
    ∀ l : List (ZMod p), polyOfList l = 1 ↔ zpTrim l = [1]
  | [] => by
    simp [zpTrim]
  | c :: cs => by
    have hcoeff0 : (C c + X * polyOfList cs).coeff 0 = c := by simp
    constructor
    · intro h
      rw [polyOfList_cons] at h
      have hc1 : c = 1 := by rw [← hcoeff0, h]; simp
      subst hc1
      simp only [map_one] at h
      have hmul : X * polyOfList cs = 0 := by linear_combination h
      have hcs0 : polyOfList cs = 0 := (mul_eq_zero.mp hmul).resolve_left X_ne_zero
      have htr : zpTrim cs = [] := (polyOfList_eq_zero_iff_trim cs).mp hcs0
      simp [zpTrim, htr, one_ne_zero]
    · intro h
      simp only [zpTrim] at h
      cases htr : zpTrim cs with
      | nil =>
        rw [htr] at h
        by_cases hc : c = 0
        · simp [hc] at h
        · simp only [hc, ↓reduceIte, List.cons.injEq, and_true] at h
          have hcs0 : polyOfList cs = 0 := (polyOfList_eq_zero_iff_trim cs).mpr htr
          simp [h, hcs0]
      | cons d ds =>
        rw [htr] at h
        simp at h

/-- Any little-endian `ZMod p` list with last element `1` (`[Fact (Nat.Prime p)]`) represents
a monic polynomial of degree `cs.length - 1`. -/
theorem monic_and_natDegree_polyOfList {p : ℕ} [Fact (Nat.Prime p)] :
    ∀ cs : List (ZMod p), cs.getLastD 0 = 1 →
      (polyOfList cs).Monic ∧ (polyOfList cs).natDegree = cs.length - 1
  | [], h => by
    have h01 : (0 : ZMod p) = 1 := h
    exact absurd h01 zero_ne_one
  | [c], h => by
    have hc : c = 1 := by simpa using h
    subst hc
    simp [polyOfList_cons, polyOfList_nil]
  | c :: d :: ds, h => by
    have htail : (d :: ds).getLastD 0 = 1 := by simpa using h
    obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_polyOfList (d :: ds) htail
    have hXmon : (X * polyOfList (d :: ds)).Monic := monic_X.mul hmon
    have hXdeg : (X * polyOfList (d :: ds)).natDegree = (d :: ds).length := by
      rw [Polynomial.natDegree_X_mul hmon.ne_zero, hdeg]
      simp
    have hlt : (C c).natDegree < (X * polyOfList (d :: ds)).natDegree := by
      rw [hXdeg, Polynomial.natDegree_C]
      simp
    refine ⟨?_, ?_⟩
    · rw [polyOfList_cons, add_comm]
      exact hXmon.add_of_left (Polynomial.degree_lt_degree hlt)
    · rw [polyOfList_cons, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hXdeg]
      simp

/-- Computable Rabin irreducibility certificate for monic `polyOfList cs : (ZMod p)[X]`. -/
theorem irreducible_polyOfList {p : ℕ} [Fact (Nat.Prime p)] {cs : List (ZMod p)}
    (hlast : cs.getLastD 0 = 1) (hdeg : 1 < cs.length)
    (hdvd_top : zpTrim (zpFrobPowMod p cs (cs.length - 1)) = [0, 1])
    (hcop : ∀ d ∈ Finset.Ico 1 (cs.length - 1), d ∣ cs.length - 1 →
      (zpExtGcdAux 20 cs (zpSub (zpFrobPowMod p cs d) [0, 1])).1 = [1]) :
    Irreducible (polyOfList cs) := by
  have hdeg_eq : (polyOfList cs).natDegree = cs.length - 1 :=
    (monic_and_natDegree_polyOfList cs hlast).2
  have hdeg_pos : 0 < cs.length - 1 := by omega
  rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
    (hdeg_eq.symm ▸ hdeg_pos), Nat.card_zmod, hdeg_eq]
  refine ⟨?_, fun d hd hd_ne ↦ ?_⟩
  · have h1 := polyOfList_dvd_sub_frobPowMod p cs (cs.length - 1)
    have h2 : polyOfList (zpFrobPowMod p cs (cs.length - 1)) = X := by
      rw [← polyOfList_trim (zpFrobPowMod p cs (cs.length - 1)), hdvd_top]
      simp [polyOfList_cons, polyOfList_nil]
    rwa [h2] at h1
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd; omega
    have hd_lt : d < cs.length - 1 := lt_of_le_of_ne (Nat.le_of_dvd hdeg_pos hd) hd_ne
    have hgcd1 := hcop d (Finset.mem_Ico.mpr ⟨hd_pos, hd_lt⟩) hd
    have hbez := polyOfList_extGcdAux 20 cs (zpSub (zpFrobPowMod p cs d) [0, 1])
    rw [hgcd1, polyOfList_sub] at hbez
    have h1 : polyOfList (p := p) [1] = 1 := by simp [polyOfList_cons, polyOfList_nil]
    have h01 : polyOfList (p := p) [0, 1] = X := by simp [polyOfList_cons, polyOfList_nil]
    rw [h1, h01] at hbez
    rcases polyOfList_dvd_sub_frobPowMod p cs d with ⟨q, hq⟩
    refine ⟨polyOfList (zpExtGcdAux 20 cs (zpSub (zpFrobPowMod p cs d) [0, 1])).2.1 -
        q * polyOfList (zpExtGcdAux 20 cs (zpSub (zpFrobPowMod p cs d) [0, 1])).2.2,
      polyOfList (zpExtGcdAux 20 cs (zpSub (zpFrobPowMod p cs d) [0, 1])).2.2, ?_⟩
    linear_combination hbez.symm +
      polyOfList (zpExtGcdAux 20 cs (zpSub (zpFrobPowMod p cs d) [0, 1])).2.2 * hq

private lemma zpTrim_idem {p : ℕ} : ∀ l : List (ZMod p), zpTrim (zpTrim l) = zpTrim l
  | [] => rfl
  | c :: cs => by
    have ih := zpTrim_idem cs
    cases h : zpTrim cs with
    | nil =>
      by_cases hc : c = 0 <;> simp [zpTrim, h, hc]
    | cons d ds =>
      have h1 : zpTrim (c :: cs) = c :: d :: ds := by simp [zpTrim, h]
      have h2 : zpTrim (d :: ds) = d :: ds := by simpa [h] using ih
      rw [h1]
      exact show (match zpTrim (d :: ds) with | [] => _ | cs' => c :: cs') = c :: d :: ds by
        rw [h2]

/-- Certify that `AdjoinRoot.root (polyOfList cs)` is a primitive `n`-th root of unity via a
list of prime divisors `primes` of `n` and `zpPowMod` remainder checks. -/
theorem adjoinRoot_isPrimitiveRoot_of_cert {p n : ℕ} [Fact (Nat.Prime p)] {cs : List (ZMod p)}
    (hlast : cs.getLastD 0 = 1) (hirr : Irreducible (polyOfList cs)) (hn : 0 < n)
    (htop : zpTrim (zpPowMod [0, 1] n cs) = [1])
    (primes : List ℕ) (hprimes : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ primes)
    (hproper : ∀ q ∈ primes,
      (zpTrim (zpPowMod [0, 1] (n / q) cs)).length < cs.length ∧
        zpTrim (zpPowMod [0, 1] (n / q) cs) ≠ [1]) :
    let _ : Fact (Irreducible (polyOfList cs)) := ⟨hirr⟩
    IsPrimitiveRoot (AdjoinRoot.root (polyOfList cs)) n := by
  have _ : Fact (Irreducible (polyOfList cs)) := ⟨hirr⟩
  set α : AdjoinRoot (polyOfList cs) := AdjoinRoot.root (polyOfList cs)
  have haeval_zero : ∀ f : (ZMod p)[X], polyOfList cs ∣ f → aeval α f = 0 := fun f hf ↦ by
    dsimp [α]
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr hf
  have hpow_mod : ∀ e : ℕ, α ^ e = aeval α (polyOfList (zpPowMod [0, 1] e cs)) := by
    intro e
    have h01 : polyOfList (p := p) [0, 1] = X := by simp [polyOfList_cons, polyOfList_nil]
    have hdvd := polyOfList_dvd_pow_sub_powMod (p := p) [0, 1] e cs
    rw [h01] at hdvd
    have hz := haeval_zero _ hdvd
    rw [map_sub, map_pow, aeval_X, sub_eq_zero] at hz
    exact hz
  have htop_eq : α ^ n = 1 := by
    rw [hpow_mod n, ← polyOfList_trim (zpPowMod [0, 1] n cs), htop]
    simp [polyOfList_cons, polyOfList_nil]
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨htop_eq, fun l hl ↦ ?_⟩
  by_contra hndvd
  set d := Nat.gcd n l
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n l
  have hd_dvd_l : d ∣ l := Nat.gcd_dvd_right n l
  have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hd_dvd_n) fun hdn ↦
    hndvd (hdn ▸ hd_dvd_l)
  have hpow_d : α ^ d = 1 := pow_gcd_eq_one.mpr ⟨htop_eq, hl⟩
  have hdiv_gt1 : 1 < n / d := by
    have hmul := Nat.mul_div_cancel' hd_dvd_n
    by_contra hle
    have hle1 : n / d ≤ 1 := by omega
    have hle_d : n ≤ d * 1 := by rw [← hmul]; exact Nat.mul_le_mul_left d hle1
    omega
  set q := (n / d).minFac
  have hq : q.Prime := Nat.minFac_prime hdiv_gt1.ne'
  have hq_dvd_nd : q ∣ n / d := Nat.minFac_dvd (n / d)
  have hqn : q ∣ n := hq_dvd_nd.trans (Nat.div_dvd_of_dvd hd_dvd_n)
  have hd_dvd_nq : d ∣ n / q := by
    rcases hq_dvd_nd with ⟨k, hk⟩
    have hn_eq : n = d * (q * k) := by
      calc n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd_n).symm
        _ = d * (q * k) := by rw [hk]
    have hnq_eq : n / q = d * k := by
      rw [hn_eq, mul_left_comm, Nat.mul_div_cancel_left _ hq.pos]
    exact ⟨k, hnq_eq⟩
  have hbad : α ^ (n / q) = 1 := by
    rcases hd_dvd_nq with ⟨k, hk⟩
    rw [hk, pow_mul, hpow_d, one_pow]
  rw [hpow_mod (n / q), ← polyOfList_trim (zpPowMod [0, 1] (n / q) cs)] at hbad
  set rem := zpTrim (zpPowMod [0, 1] (n / q) cs)
  have hdiff : AdjoinRoot.mk (polyOfList cs) (polyOfList rem - 1) = 0 := by
    rw [← AdjoinRoot.aeval_eq, map_sub, map_one, hbad, sub_self]
  have hdvd_diff : polyOfList cs ∣ polyOfList rem - 1 := AdjoinRoot.mk_eq_zero.mp hdiff
  obtain ⟨hlen, hne⟩ := hproper q (hprimes q hq hqn)
  have hdeg_cs : (polyOfList cs).natDegree = cs.length - 1 :=
    (monic_and_natDegree_polyOfList cs hlast).2
  have hdeg_pos : 0 < (polyOfList cs).natDegree := by
    by_contra h0
    have hdeg0 : (polyOfList cs).natDegree = 0 := by omega
    have hmon := (monic_and_natDegree_polyOfList cs hlast).1
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have h1 : (polyOfList cs).coeff 0 = 1 := by
      rw [← hdeg0]
      exact hmon.coeff_natDegree
    rw [h1, map_one] at hC
    exact hirr.not_isUnit (hC ▸ isUnit_one)
  have hdeg_diff : (polyOfList rem - 1).natDegree < (polyOfList cs).natDegree := by
    have hrem := polyOfList_natDegree_le rem
    have hsub := natDegree_sub_le (polyOfList rem) 1
    have h1 : (1 : (ZMod p)[X]).natDegree = 0 := natDegree_one
    have hrem_lt : rem.length < cs.length := hlen
    have hmax : max (polyOfList rem).natDegree (1 : (ZMod p)[X]).natDegree ≤ rem.length - 1 := by
      rw [h1]
      exact max_le hrem (Nat.zero_le _)
    have hlt_len : rem.length - 1 < cs.length - 1 := by omega
    exact lt_of_le_of_lt (le_trans hsub hmax) (hdeg_cs ▸ hlt_len)
  have hzero : polyOfList rem - 1 = 0 := by
    by_contra hnz
    have hle := Polynomial.natDegree_le_of_dvd hdvd_diff hnz
    omega
  have hone : polyOfList rem = 1 := sub_eq_zero.mp hzero
  have htrim_rem : zpTrim rem = [1] := (polyOfList_eq_one_iff_trim rem).mp hone
  exact hne (by rwa [zpTrim_idem] at htrim_rem)

/-- Certify `minpoly (ZMod p) (AdjoinRoot.root (polyOfList prim) ^ j) = polyOfList f`
from irreducibility and monicity of `polyOfList f` plus `zpEvalMod` divisibility. -/
theorem minpoly_adjoinRoot_pow_of_cert {p : ℕ} [Fact (Nat.Prime p)] {prim f : List (ZMod p)}
    (hirr_prim : Irreducible (polyOfList prim)) (hlast : f.getLastD 0 = 1)
    (hirr_f : Irreducible (polyOfList f)) (j : ℕ)
    (heval : zpTrim (zpEvalMod f (zpPowMod [0, 1] j prim) prim) = []) :
    let _ : Fact (Irreducible (polyOfList prim)) := ⟨hirr_prim⟩
    minpoly (ZMod p) ((AdjoinRoot.root (polyOfList prim)) ^ j) = polyOfList f := by
  have _ : Fact (Irreducible (polyOfList prim)) := ⟨hirr_prim⟩
  set α : AdjoinRoot (polyOfList prim) := AdjoinRoot.root (polyOfList prim)
  set xList := zpPowMod [0, 1] j prim
  have hx : α ^ j = aeval α (polyOfList xList) := by
    have h01 : polyOfList (p := p) [0, 1] = X := by simp [polyOfList_cons, polyOfList_nil]
    have hdvd := polyOfList_dvd_pow_sub_powMod (p := p) [0, 1] j prim
    rw [h01] at hdvd
    have hz : aeval α (X ^ j - polyOfList xList) = 0 := by
      dsimp [α]
      rw [AdjoinRoot.aeval_eq]
      exact AdjoinRoot.mk_eq_zero.mpr hdvd
    rw [map_sub, map_pow, aeval_X, sub_eq_zero] at hz
    exact hz
  have hcomp_zero : aeval (α ^ j) (polyOfList f) = 0 := by
    rw [hx, ← aeval_comp]
    have hdvd := polyOfList_dvd_comp_sub_evalMod f xList prim
    have hrem0 : polyOfList (zpEvalMod f xList prim) = 0 :=
      (polyOfList_eq_zero_iff_trim _).mpr heval
    rw [hrem0, sub_zero] at hdvd
    dsimp [α]
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr hdvd
  exact (minpoly.eq_of_irreducible_of_monic hirr_f hcomp_zero
    (monic_and_natDegree_polyOfList f hlast).1).symm

end Certificates

end Papers.arxiv_2509_09951
