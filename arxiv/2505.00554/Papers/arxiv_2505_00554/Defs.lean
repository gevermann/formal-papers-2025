module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcom Mohamed, "Protocols for Univariate
   Sumcheck", arXiv:2505.00554, https://arxiv.org/abs/2505.00554. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Interactive.Basic
public import CslibFrontier.Computability.Interactive.Sequential
public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Crypto.Protocols.FRI.Folding
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for "Protocols for Univariate Sumcheck"

Core algebraic and interactive-proof definitions for Malcom Mohamed, *Protocols for Univariate
Sumcheck* (`arXiv:2505.00554`, Section 2, `main.tex:265-339`):

- Degree-bounded univariate polynomials (`BoundedPoly`) and black-box polynomial evaluation
  oracle interfaces (`polyOracle`, `polyVecOracle`) inside `Cslib.Interactive`.
- Univariate extensions `unex` (Lagrange interpolation over `{w^(2^(m - k) * i)}`) and multilinear
  extensions `mlex` (via `Cslib.BitString.multilinearExtension` and `Cslib.BitString.equivFin`,
  where coordinate `0` is the least significant bit).
- Inverse Kronecker substitution `mlin` and even-odd decomposition (`evenPart`, `oddPart`,
  `iterFoldPoly`) built directly on `Cslib.Crypto.Protocols.FRI.polyComp` and `FRI.foldPoly`,
  with the Gemini folding identities and the root-of-unity Kronecker evaluation identity
  `f(w^i) = mlin[f](w^i, w^(2i), ..., w^(2^(m-1) i))`.
- Primitive `2^m`-th root of unity lemmas (including monicity helpers `monic_X_pow_sub_one` and
  `monic_X_pow_add_one`), the DFT coefficient-extraction identity, the Aurora sum-over-roots
  identity `∑ i, f(w^i) = 2^m * (f %ₘ (X^(2^m) - 1)).eval 0`, and nonzero uniform Schwartz-Zippel
  probability bounds.
- Protocol 1 (`proto:sumcheck`): general finite-domain multivariate sumcheck reduction step and
  a direct recall of `Cslib.Interactive.Sumcheck` for the Boolean hypercube `{0, 1}^m`.
-/

public section

namespace Papers.arxiv_2505_00554

open Polynomial MvPolynomial Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Crypto.Protocols.FRI
open scoped BigOperators ENNReal

/-! ### Degree-bounded polynomial oracles -/

/-- A univariate polynomial over `F` with degree bounded by `D`. -/
@[ext]
public structure BoundedPoly (F : Type*) [Semiring F] (D : ℕ) where
  /-- The underlying univariate polynomial. -/
  poly : Polynomial F
  /-- Upper bound on the polynomial's `natDegree`. -/
  natDegree_le : poly.natDegree ≤ D

/-- Zero polynomial as a `BoundedPoly F D`. -/
@[expose] noncomputable def BoundedPoly.zero {F : Type*} [Semiring F] (D : ℕ) :
    BoundedPoly F D :=
  ⟨0, by simp⟩

/-- The underlying polynomial of `BoundedPoly.zero` is `0`. -/
theorem BoundedPoly.zero_poly {F : Type*} [Semiring F] (D : ℕ) :
    (BoundedPoly.zero (F := F) D).poly = 0 :=
  rfl

noncomputable instance {F : Type*} [Semiring F] (D : ℕ) : Inhabited (BoundedPoly F D) :=
  ⟨BoundedPoly.zero D⟩

/-- Black-box evaluation oracle interface for a single degree-`≤ D` polynomial. -/
@[expose] def polyOracle (F : Type) [Semiring F] (D : ℕ) :
    OracleInterface (BoundedPoly F D) where
  Query := F
  Response _ := F
  answer p x := p.poly.eval x

/-- Black-box evaluation oracle interface for an indexed family of degree-`≤ D` polynomials. -/
@[expose] def polyVecOracle (F : Type) [Semiring F] (D : ℕ) (ι : Type) :
    OracleInterface (ι → BoundedPoly F D) where
  Query := ι × F
  Response _ := F
  answer ps q := (ps q.1).poly.eval q.2

/-! ### Primitive `2^m`-th roots of unity -/

section RootsOfUnity

variable {F : Type*} [Field F]

/-- Raising a primitive `2^(m + 1)`-th root of unity to `2^m` gives `-1`. -/
theorem pow_two_pow_eq_neg_one {w : F} {m : ℕ} (hw : IsPrimitiveRoot w (2 ^ (m + 1))) :
    w ^ (2 ^ m) = -1 := by
  have hsq : (w ^ (2 ^ m)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ]
    exact hw.pow_eq_one
  have hne : w ^ (2 ^ m) ≠ 1 := by
    intro h1
    have hdvd : 2 ^ (m + 1) ∣ 2 ^ m := hw.dvd_of_pow_eq_one (2 ^ m) h1
    have hle : 2 ^ (m + 1) ≤ 2 ^ m := Nat.le_of_dvd (by positivity) hdvd
    have hlt : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m)
    omega
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h hne
  · exact h

/-- Any field containing a primitive `2^m`-th root of unity with `1 ≤ m` has `(2 : F) ≠ 0`. -/
theorem two_ne_zero_of_isPrimitiveRoot_two_pow {w : F} {m : ℕ} (hm : 1 ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) : (2 : F) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hneg : w ^ (2 ^ k) = -1 := pow_two_pow_eq_neg_one hw
  have hne : w ^ (2 ^ k) ≠ 1 := by
    intro h1
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ k := hw.dvd_of_pow_eq_one (2 ^ k) h1
    have hle : 2 ^ (k + 1) ≤ 2 ^ k := Nat.le_of_dvd (by positivity) hdvd
    have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
    omega
  intro h2
  apply hne
  rw [hneg]
  have h1 : (1 : F) + 1 = 0 := by rwa [one_add_one_eq_two]
  exact (eq_neg_of_add_eq_zero_left h1).symm

/-- For `1 ≤ m`, `(2^k : F) ≠ 0` in any field with a primitive `2^m`-th root of unity. -/
theorem two_pow_ne_zero_of_isPrimitiveRoot {w : F} {m : ℕ} (hm : 1 ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) (k : ℕ) : ((2 ^ k : ℕ) : F) ≠ 0 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact pow_ne_zero k (two_ne_zero_of_isPrimitiveRoot_two_pow hm hw)

/-- A finite field with a primitive `2^m`-th root of unity has at least `2^m + 1` elements. -/
theorem two_pow_add_one_le_card [Fintype F] {w : F} {m : ℕ}
    (hw : IsPrimitiveRoot w (2 ^ m)) : 2 ^ m + 1 ≤ Fintype.card F := by
  classical
  have hinj : Function.Injective (fun i : Fin (2 ^ m) => w ^ i.val) :=
    fun i j hij => Fin.ext (hw.pow_inj i.isLt j.isLt hij)
  have hmem : ∀ i : Fin (2 ^ m), w ^ i.val ≠ 0 :=
    fun i => pow_ne_zero i.val (hw.ne_zero (by positivity))
  let s : Finset F := Finset.univ.image (fun i : Fin (2 ^ m) => w ^ i.val)
  have hscard : s.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have h0 : (0 : F) ∉ s := by
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i hi => hmem i hi
  have hsub : insert (0 : F) s ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem h0, hscard, Finset.card_univ] at hle
  omega

/-- Geometric sum over a primitive `N`-th root of unity: `∑ i : Fin N, (w^k)^i = 0` when
`¬ (N ∣ k)`. -/
theorem sum_pow_eq_zero_of_not_dvd {w : F} {N k : ℕ}
    (hw : IsPrimitiveRoot w N) (hdvd : ¬ N ∣ k) :
    ∑ i : Fin N, (w ^ k) ^ i.val = 0 := by
  have hne : w ^ k ≠ 1 := fun h1 => hdvd (hw.dvd_of_pow_eq_one k h1)
  have hmul : (w ^ k - 1) * ∑ i : Fin N, (w ^ k) ^ i.val = (w ^ k) ^ N - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (w ^ k) ^ i), mul_comm, geom_sum_mul]
  have hrhs : (w ^ k) ^ N - 1 = 0 := by
    rw [← pow_mul, mul_comm k N, pow_mul, hw.pow_eq_one, one_pow, sub_self]
  rw [hrhs] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-- Orthogonality of powers of a primitive `N`-th root of unity over `Fin N`. -/
theorem sum_pow_eq_ite {w : F} {N : ℕ} (hN : 0 < N) (hw : IsPrimitiveRoot w N)
    (j l : Fin N) :
    ∑ i : Fin N, (w ^ j.val * (w ^ l.val)⁻¹) ^ i.val = if j = l then (N : F) else 0 := by
  split_ifs with hjl
  · subst hjl
    have hne : w ^ j.val ≠ 0 := pow_ne_zero j.val (hw.ne_zero (by omega))
    simp [mul_inv_cancel₀ hne]
  · have hwn : w ≠ 0 := hw.ne_zero (by omega)
    have hrew : w ^ j.val * (w ^ l.val)⁻¹ = w ^ (j.val + N - l.val) := by
      rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero l.val hwn), ← pow_add]
      have hadd : j.val + N - l.val + l.val = j.val + N := by omega
      rw [hadd, pow_add, hw.pow_eq_one, mul_one]
    rw [hrew]
    refine sum_pow_eq_zero_of_not_dvd hw ?_
    intro hdvd
    have hmod : (j.val + N - l.val) % N = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjl) with hlt | hgt
    · have hlt' : j.val + N - l.val < N := by omega
      rw [Nat.mod_eq_of_lt hlt'] at hmod
      omega
    · have heq : j.val + N - l.val = (j.val - l.val) + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - l.val < N)] at hmod
      omega

/-- **DFT coefficient extraction** (`main.tex:751-756`): for `deg(h) < N` and a primitive
`N`-th root of unity `ω`, `∑ i : Fin N, (ω^l)⁻¹ ^ i * h(ω^i) = N * h[l]`. -/
theorem dft_coeff_extraction {ω : F} {N : ℕ} (hN : 0 < N) (hω : IsPrimitiveRoot ω N)
    {h : Polynomial F} (hdeg : h.degree < N) (l : Fin N) :
    ∑ i : Fin N, ((ω ^ l.val)⁻¹) ^ i.val * h.eval (ω ^ i.val) = (N : F) * h.coeff l.val := by
  have hnat : h.natDegree < N := by
    by_cases h0 : h = 0
    · simp [h0, hN]
    · rw [Polynomial.degree_eq_natDegree h0] at hdeg
      exact_mod_cast hdeg
  have heval : ∀ i : Fin N,
      h.eval (ω ^ i.val) = ∑ k : Fin N, h.coeff k.val * (ω ^ k.val) ^ i.val := by
    intro i
    rw [Polynomial.eval_eq_sum_range' hnat, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul, mul_comm i.val k.val, pow_mul]
  calc ∑ i : Fin N, ((ω ^ l.val)⁻¹) ^ i.val * h.eval (ω ^ i.val)
      = ∑ i : Fin N, ∑ k : Fin N,
          h.coeff k.val * (ω ^ k.val * (ω ^ l.val)⁻¹) ^ i.val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [heval i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow]; ring
    _ = ∑ k : Fin N, h.coeff k.val *
          ∑ i : Fin N, (ω ^ k.val * (ω ^ l.val)⁻¹) ^ i.val := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
    _ = ∑ k : Fin N, h.coeff k.val * (if k = l then (N : F) else 0) := by
        refine Finset.sum_congr rfl fun k _ => by rw [sum_pow_eq_ite hN hω k l]
    _ = (N : F) * h.coeff l.val := by
        simp [mul_comm]

/-- **Aurora sum-over-roots identity** (`main.tex:773-776`): for `deg(h) < N` and a primitive
`N`-th root of unity `ω`, `∑ i : Fin N, h(ω^i) = N * h(0)`. -/
theorem sum_eval_eq_card_mul_eval_zero {ω : F} {N : ℕ} (hN : 0 < N)
    (hω : IsPrimitiveRoot ω N) {h : Polynomial F} (hdeg : h.degree < N) :
    ∑ i : Fin N, h.eval (ω ^ i.val) = (N : F) * h.eval 0 := by
  have hdft := dft_coeff_extraction hN hω hdeg ⟨0, hN⟩
  simpa [Polynomial.coeff_zero_eq_eval_zero] using hdft

/-- Monicity of `X ^ N - 1` for `0 < N`. -/
theorem monic_X_pow_sub_one {N : ℕ} (hN : 0 < N) :
    (Polynomial.X ^ N - 1 : Polynomial F).Monic :=
  Polynomial.monic_X_pow_sub_C 1 (by omega)

/-- Monicity of `X ^ N + 1` for `0 < N`. -/
theorem monic_X_pow_add_one {N : ℕ} (hN : 0 < N) :
    (Polynomial.X ^ N + 1 : Polynomial F).Monic := by
  simpa [sub_neg_eq_add] using Polynomial.monic_X_pow_sub_C (-1 : F) (by omega)

/-- Evaluating `p %ₘ (X ^ N - 1)` at any `N`-th root of unity agrees with `p`. -/
theorem eval_modByMonic_X_pow_sub_one {N : ℕ} {x : F} (hx : x ^ N = 1)
    (p : Polynomial F) :
    (p %ₘ (Polynomial.X ^ N - 1)).eval x = p.eval x := by
  have h := congrArg (Polynomial.eval x) (Polynomial.modByMonic_add_div p (Polynomial.X ^ N - 1))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hx, sub_self, zero_mul,
    add_zero] at h
  exact h

/-- Evaluating `p %ₘ (X ^ N + 1)` at any `x` with `x ^ N = -1` agrees with `p`. -/
theorem eval_modByMonic_X_pow_add_one {N : ℕ} {x : F} (hx : x ^ N = -1)
    (p : Polynomial F) :
    (p %ₘ (Polynomial.X ^ N + 1)).eval x = p.eval x := by
  have h := congrArg (Polynomial.eval x) (Polynomial.modByMonic_add_div p (Polynomial.X ^ N + 1))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, hx, neg_add_cancel, zero_mul, add_zero] at h
  exact h

/-- Two polynomials agree on all `N`-th roots of unity `ω^i` iff they have the same remainder
modulo `X ^ N - 1`. -/
theorem modByMonic_X_pow_sub_one_eq_iff {ω : F} {N : ℕ} (hN : 0 < N)
    (hω : IsPrimitiveRoot ω N) (p q : Polynomial F) :
    p %ₘ (Polynomial.X ^ N - 1) = q %ₘ (Polynomial.X ^ N - 1) ↔
      ∀ i : Fin N, p.eval (ω ^ i.val) = q.eval (ω ^ i.val) := by
  have hmon : (Polynomial.X ^ N - 1 : Polynomial F).Monic := monic_X_pow_sub_one hN
  have hdeg : (Polynomial.X ^ N - 1 : Polynomial F).degree = N := by
    rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F)]
  have hinj : Set.InjOn (fun i : Fin N => ω ^ i.val) (Finset.univ : Finset (Fin N)) :=
    fun i _ j _ hij => Fin.ext (hω.pow_inj i.isLt j.isLt hij)
  constructor
  · intro heq i
    have hpow : (ω ^ i.val) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    rw [← eval_modByMonic_X_pow_sub_one hpow p, ← eval_modByMonic_X_pow_sub_one hpow q, heq]
  · intro hvals
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj ?_ ?_ fun i _ => ?_
    · rw [Finset.card_univ, Fintype.card_fin, ← hdeg]
      exact Polynomial.degree_modByMonic_lt p hmon
    · rw [Finset.card_univ, Fintype.card_fin, ← hdeg]
      exact Polynomial.degree_modByMonic_lt q hmon
    · have hpow : (ω ^ i.val) ^ N = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      rw [eval_modByMonic_X_pow_sub_one hpow, eval_modByMonic_X_pow_sub_one hpow]
      exact hvals i

/-- For any polynomial `p`, `∑ i : Fin N, p(ω^i) = N * (p %ₘ (X^N - 1)).eval 0`. -/
theorem sum_eval_eq_card_mul_modByMonic_eval_zero {ω : F} {N : ℕ} (hN : 0 < N)
    (hω : IsPrimitiveRoot ω N) (p : Polynomial F) :
    ∑ i : Fin N, p.eval (ω ^ i.val) = (N : F) * (p %ₘ (Polynomial.X ^ N - 1)).eval 0 := by
  have hdeg : (p %ₘ (Polynomial.X ^ N - 1)).degree < N := by
    have h := Polynomial.degree_modByMonic_lt p (monic_X_pow_sub_one (F := F) hN)
    rwa [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F)] at h
  rw [← sum_eval_eq_card_mul_eval_zero hN hω hdeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpow : (ω ^ i.val) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  exact (eval_modByMonic_X_pow_sub_one hpow p).symm

/-- Univariate Schwartz-Zippel on the nonzero elements `Fˣ`: a nonzero polynomial of
`natDegree ≤ d` vanishes at a uniformly random nonzero field element with probability at most
`d / (|F| - 1)`. -/
theorem toOuterMeasure_uniform_units_le_of_eval_zero [Fintype F] [DecidableEq F]
    {p : Polynomial F} {d : ℕ} (hne : p ≠ 0) (hd : p.natDegree ≤ d)
    {S : Set Fˣ} (hS : ∀ t ∈ S, p.eval (t : F) = 0) :
    (Cslib.Probability.PMF.uniformOfFintype Fˣ).toOuterMeasure S ≤
      (d : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_units, div_eq_mul_inv]
  gcongr
  have hsub : (Finset.univ.filter (· ∈ S)).image (fun u : Fˣ => (u : F)) ⊆ p.roots.toFinset := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hS x (Finset.mem_filter.mp hx).2
  have hle : (Finset.univ.filter (· ∈ S)).card ≤ d := by
    calc (Finset.univ.filter (· ∈ S)).card
        = ((Finset.univ.filter (· ∈ S)).image (fun u : Fˣ => (u : F))).card :=
          (Finset.card_image_of_injective _ Units.val_injective).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ d := hd
  exact_mod_cast hle

end RootsOfUnity

/-! ### Univariate extension `unex` and multilinear extension `mlex` -/

section Extensions

variable {F : Type*} [Field F]

/-- The `k`-bit root-of-unity domain node `i ↦ (w ^ (2 ^ (m - k))) ^ i` for `k ≤ m`
(`main.tex:270-271`). -/
@[expose] def domainNode (w : F) (m k : ℕ) (i : Fin (2 ^ k)) : F :=
  (w ^ (2 ^ (m - k))) ^ i.val

/-- On the `2^(m - j)`-element subgroup (`j ≤ m`), `domainNode` evaluates to
`(w ^ (2 ^ j)) ^ i.val`. -/
theorem domainNode_sub (w : F) {m j : ℕ} (hj : j ≤ m) (i : Fin (2 ^ (m - j))) :
    domainNode w m (m - j) i = (w ^ (2 ^ j)) ^ i.val := by
  rw [domainNode, Nat.sub_sub_self hj]

/-- Distinct indices yield distinct domain nodes when `w` is a primitive `2^m`-th root of unity
and `k ≤ m`. -/
theorem domainNode_injective {w : F} {m k : ℕ} (hk : k ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) : Function.Injective (domainNode w m k) := by
  have hω : IsPrimitiveRoot (w ^ (2 ^ (m - k))) (2 ^ k) := by
    have h := isPrimitiveRoot_pow_two_pow hw (Nat.sub_le m k)
    rwa [Nat.sub_sub_self hk] at h
  intro i j hij
  exact Fin.ext (hω.pow_inj i.isLt j.isLt hij)

/-- The **univariate extension** `unex[v]` (`main.tex:270-271`): the Lagrange interpolation
polynomial of `v : Fin (2 ^ k) → F` over `{w^(2^(m - k) * i) | i ∈ [0, 2^k - 1]}`. -/
noncomputable def unex (w : F) (m k : ℕ) (v : Fin (2 ^ k) → F) : Polynomial F :=
  Lagrange.interpolate Finset.univ (domainNode w m k) v

/-- `unex w m k v` interpolates `v` on the domain `{w^(2^(m - k) * i)}`. -/
theorem eval_unex {w : F} {m k : ℕ} (hk : k ≤ m) (hw : IsPrimitiveRoot w (2 ^ m))
    (v : Fin (2 ^ k) → F) (i : Fin (2 ^ k)) :
    (unex w m k v).eval (domainNode w m k i) = v i :=
  Lagrange.eval_interpolate_at_node v
    (Set.injOn_of_injective (domainNode_injective hk hw)) (Finset.mem_univ i)

/-- `unex w m k v` has degree strictly less than `2 ^ k`. -/
theorem degree_unex_lt {w : F} {m k : ℕ} (hk : k ≤ m) (hw : IsPrimitiveRoot w (2 ^ m))
    (v : Fin (2 ^ k) → F) : (unex w m k v).degree < (2 ^ k : ℕ) := by
  have h := Lagrange.degree_interpolate_lt (s := Finset.univ) v
    (Set.injOn_of_injective (domainNode_injective hk hw))
  rw [unex]
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- `unex w m k v` has `natDegree ≤ 2 ^ k - 1`. -/
theorem natDegree_unex_le {w : F} {m k : ℕ} (hk : k ≤ m) (hw : IsPrimitiveRoot w (2 ^ m))
    (v : Fin (2 ^ k) → F) : (unex w m k v).natDegree ≤ 2 ^ k - 1 := by
  have h := Lagrange.degree_interpolate_le (s := Finset.univ) v
    (Set.injOn_of_injective (domainNode_injective hk hw))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact Polynomial.natDegree_le_of_degree_le h

/-- Uniqueness of `unex`: any polynomial of degree `< 2 ^ k` agreeing with `v` on the domain
nodes equals `unex w m k v`. -/
theorem eq_unex_of_degree_lt_of_eval_eq {w : F} {m k : ℕ} (hk : k ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {f : Polynomial F} {v : Fin (2 ^ k) → F}
    (hdeg : f.degree < (2 ^ k : ℕ))
    (heval : ∀ i : Fin (2 ^ k), f.eval (domainNode w m k i) = v i) :
    f = unex w m k v := by
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ
    (Set.injOn_of_injective (domainNode_injective hk hw)) ?_ ?_ fun i _ => ?_
  · simpa using hdeg
  · simpa using degree_unex_lt hk hw v
  · rw [heval i, eval_unex hk hw v i]

/-- For `k = 0`, `unex w m 0 v` is the constant polynomial `C (v 0)`. -/
theorem unex_zero (w : F) (m : ℕ) (v : Fin (2 ^ 0) → F) :
    unex w m 0 v = Polynomial.C (v ⟨0, by simp⟩) := by
  have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by simp⟩} := by
    ext x; simp [Fin.ext_iff]
  rw [unex, huniv, Lagrange.interpolate_singleton]

/-- The **multilinear extension** `mlex[v]` (`main.tex:270-271`): the multilinear Lagrange
interpolation polynomial of `v : Fin (2 ^ k) → F` over `{0, 1}^k`, where coordinate `0` is the
least significant bit (`Cslib.BitString.equivFin`). -/
noncomputable def mlex (k : ℕ) (v : Fin (2 ^ k) → F) : MvPolynomial (Fin k) F :=
  Cslib.BitString.multilinearExtension (v ∘ Cslib.BitString.equivFin k)

/-- `mlex k v` agrees with `v` on the Boolean hypercube `{0, 1}^k` (LSB at index `0`). -/
theorem eval_mlex_bitPoint (k : ℕ) (v : Fin (2 ^ k) → F) (b : Fin k → Bool) :
    MvPolynomial.eval (Cslib.BitString.bitPoint b) (mlex k v) =
      v (Cslib.BitString.equivFin k b) :=
  Cslib.BitString.eval_multilinearExtension (v ∘ Cslib.BitString.equivFin k) b

/-- `mlex k v` has degree at most `1` in every variable. -/
theorem mlex_mem_restrictDegree (k : ℕ) (v : Fin (2 ^ k) → F) :
    mlex k v ∈ MvPolynomial.restrictDegree (Fin k) F 1 :=
  Cslib.BitString.multilinearExtension_mem_restrictDegree _

/-- Folding a vector `v : Fin (2 ^ (k + 1)) → F` along its least-significant bit with challenge
`z : F`: `foldVec z v i = (1 - z) * v (2 * i) + z * v (2 * i + 1)`. -/
@[expose] def foldVec {k : ℕ} (z : F) (v : Fin (2 ^ (k + 1)) → F) : Fin (2 ^ k) → F :=
  fun i => (1 - z) * v ⟨2 * i.val, by rw [pow_succ']; omega⟩ +
    z * v ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩

/-- Partial evaluation identity for `mlex` (`main.tex:357-360`): fixing the first (LSB)
coordinate of `mlex (k + 1) v` to `z` gives `mlex k (foldVec z v)`. -/
theorem eval_mlex_cons {k : ℕ} (v : Fin (2 ^ (k + 1)) → F) (z : F) (xs : Fin k → F) :
    MvPolynomial.eval (Fin.cons z xs) (mlex (k + 1) v) =
      MvPolynomial.eval xs (mlex k (foldVec z v)) := by
  rw [mlex, mlex, Cslib.BitString.eval_multilinearExtension_eq_sum,
    Cslib.BitString.eval_multilinearExtension_eq_sum]
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rw [add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hprod : ∀ c : Bool,
      MvPolynomial.eval (Fin.cons z xs) (Cslib.BitString.indicatorPoly (Fin.cons c b)) =
        (if c then z else 1 - z) * MvPolynomial.eval xs (Cslib.BitString.indicatorPoly b) := by
    intro c
    rw [Cslib.BitString.eval_indicatorPoly_apply, Cslib.BitString.eval_indicatorPoly_apply,
      Fin.prod_univ_succ]
    simp
  have h0 : (Cslib.BitString.equivFin (k + 1) (Fin.cons false b) : Fin (2 ^ (k + 1))) =
      ⟨2 * (Cslib.BitString.equivFin k b).val, by rw [pow_succ']; omega⟩ := by
    ext
    simp [Cslib.BitString.val_equivFin_cons]
  have h1 : (Cslib.BitString.equivFin (k + 1) (Fin.cons true b) : Fin (2 ^ (k + 1))) =
      ⟨2 * (Cslib.BitString.equivFin k b).val + 1, by rw [pow_succ']; omega⟩ := by
    ext
    have hc := Cslib.BitString.val_equivFin_cons true b
    simp only [Bool.toNat_true] at hc
    dsimp
    omega
  simp only [Function.comp_apply, Fin.consEquiv_apply, hprod, h0, h1, foldVec,
    Bool.false_eq_true, ↓reduceIte]
  ring

/-- Base case: `mlex 0 v` evaluates to `v 0` at any `xs : Fin 0 → F`. -/
theorem eval_mlex_zero (v : Fin (2 ^ 0) → F) (xs : Fin 0 → F) :
    MvPolynomial.eval xs (mlex 0 v) = v ⟨0, by simp⟩ := by
  have hxs : xs = Cslib.BitString.bitPoint (fun i : Fin 0 => i.elim0) := by
    funext i; exact i.elim0
  rw [hxs, eval_mlex_bitPoint]
  exact congrArg v (Fin.ext (Nat.lt_one_iff.mp (Cslib.BitString.equivFin 0 _).isLt))

end Extensions

/-! ### Inverse Kronecker substitution `mlin` and even-odd decomposition -/

section MlinAndParity

variable {F : Type*} [Field F]

/-- The even-coefficient polynomial `f_ev` of `f` (`f(X) = f_ev(X^2) + X * f_od(X^2)`),
defined directly via `Cslib.Crypto.Protocols.FRI.polyComp`. -/
@[expose] noncomputable def evenPart (f : Polynomial F) : Polynomial F :=
  polyComp 2 f ⟨0, by omega⟩

/-- The odd-coefficient polynomial `f_od` of `f` (`f(X) = f_ev(X^2) + X * f_od(X^2)`),
defined directly via `Cslib.Crypto.Protocols.FRI.polyComp`. -/
@[expose] noncomputable def oddPart (f : Polynomial F) : Polynomial F :=
  polyComp 2 f ⟨1, by omega⟩

/-- Coefficient of `evenPart f` at `t` is `f.coeff (2 * t)`. -/
theorem coeff_evenPart (f : Polynomial F) (t : ℕ) :
    (evenPart f).coeff t = f.coeff (2 * t) := by
  simpa [evenPart] using coeff_polyComp (by omega : 0 < 2) f ⟨0, by omega⟩ t

/-- Coefficient of `oddPart f` at `t` is `f.coeff (2 * t + 1)`. -/
theorem coeff_oddPart (f : Polynomial F) (t : ℕ) :
    (oddPart f).coeff t = f.coeff (2 * t + 1) := by
  simpa [oddPart] using coeff_polyComp (by omega : 0 < 2) f ⟨1, by omega⟩ t

/-- Exact polynomial even-odd decomposition (`main.tex:335`):
`f = (evenPart f).comp (X^2) + X * (oddPart f).comp (X^2)`. -/
theorem evenPart_add_X_mul_oddPart (f : Polynomial F) :
    (evenPart f).comp (Polynomial.X ^ 2) + Polynomial.X * (oddPart f).comp (Polynomial.X ^ 2) =
      f := by
  have h := reconstructPoly_polyComp (by omega : 0 < 2) f
  simpa [reconstructPoly, evenPart, oddPart, Fin.sum_univ_two] using h

/-- Pointwise evaluation form: `f(x) = f_ev(x^2) + x * f_od(x^2)`. -/
theorem eval_eq_evenPart_add_oddPart (f : Polynomial F) (x : F) :
    f.eval x = (evenPart f).eval (x ^ 2) + x * (oddPart f).eval (x ^ 2) := by
  have h := congrArg (Polynomial.eval x) (evenPart_add_X_mul_oddPart f)
  simpa [Polynomial.eval_comp] using h.symm

/-- Uniqueness of the even-odd decomposition (`main.tex:335`): if
`f = p.comp (X^2) + X * q.comp (X^2)`, then `p = evenPart f` and `q = oddPart f`. -/
theorem evenPart_oddPart_unique {f p q : Polynomial F}
    (h : p.comp (Polynomial.X ^ 2) + Polynomial.X * q.comp (Polynomial.X ^ 2) = f) :
    p = evenPart f ∧ q = oddPart f := by
  have hcoeff : ∀ n, (p.comp (Polynomial.X ^ 2) +
      Polynomial.X * q.comp (Polynomial.X ^ 2)).coeff n = f.coeff n :=
    fun n => congrArg (fun r => r.coeff n) h
  constructor
  · ext t
    rw [coeff_evenPart, ← hcoeff (2 * t)]
    rw [Polynomial.coeff_add, ← Polynomial.expand_eq_comp_X_pow, ← Polynomial.expand_eq_comp_X_pow]
    rcases t with _ | t
    · simp [Polynomial.coeff_expand (by omega : 0 < 2)]
    · rw [Polynomial.coeff_expand (by omega : 0 < 2),
        show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Polynomial.coeff_X_mul,
        Polynomial.coeff_expand (by omega : 0 < 2)]
      have hd1 : 2 ∣ (2 * t + 1) + 1 := ⟨t + 1, by omega⟩
      have hd2 : ¬ 2 ∣ (2 * t + 1) := by omega
      have hdiv : ((2 * t + 1) + 1) / 2 = t + 1 := by omega
      simp [hd1, hd2, hdiv]
  · ext t
    rw [coeff_oddPart, ← hcoeff (2 * t + 1)]
    rw [Polynomial.coeff_add, ← Polynomial.expand_eq_comp_X_pow, ← Polynomial.expand_eq_comp_X_pow,
      Polynomial.coeff_expand (by omega : 0 < 2), Polynomial.coeff_X_mul,
      Polynomial.coeff_expand (by omega : 0 < 2)]
    have hnd : ¬ 2 ∣ (2 * t + 1) := by omega
    have hd : 2 ∣ 2 * t := dvd_mul_right 2 t
    simp [hnd, hd]

/-- `f_ev(x^2) = (f(x) + f(-x)) / 2` when `(2 : F) ≠ 0` (`main.tex:335`). -/
theorem eval_evenPart_sq (h2 : (2 : F) ≠ 0) (f : Polynomial F) (x : F) :
    (evenPart f).eval (x ^ 2) = (f.eval x + f.eval (-x)) / 2 := by
  have hpos := eval_eq_evenPart_add_oddPart f x
  have hneg := eval_eq_evenPart_add_oddPart f (-x)
  rw [neg_sq] at hneg
  rw [eq_div_iff h2, hpos, hneg]
  ring

/-- `f_od(x^2) = (f(x) - f(-x)) / (2 * x)` when `(2 : F) ≠ 0` and `x ≠ 0` (`main.tex:335`). -/
theorem eval_oddPart_sq (h2 : (2 : F) ≠ 0) (f : Polynomial F) {x : F} (hx : x ≠ 0) :
    (oddPart f).eval (x ^ 2) = (f.eval x - f.eval (-x)) / (2 * x) := by
  have hpos := eval_eq_evenPart_add_oddPart f x
  have hneg := eval_eq_evenPart_add_oddPart f (-x)
  rw [neg_sq] at hneg
  rw [eq_div_iff (mul_ne_zero h2 hx), hpos, hneg]
  ring

/-- Degree preservation of `evenPart` and `oddPart`: if `deg(f) < 2 * k`, both have
degree `< k`. -/
theorem degree_evenPart_lt {k : ℕ} {f : Polynomial F} (hf : f.degree < (2 * k : ℕ)) :
    (evenPart f).degree < k :=
  degree_polyComp_lt (by omega : 0 < 2) hf ⟨0, by omega⟩

/-- Degree preservation of `oddPart`: if `deg(f) < 2 * k`, then `deg(oddPart f) < k`. -/
theorem degree_oddPart_lt {k : ℕ} {f : Polynomial F} (hf : f.degree < (2 * k : ℕ)) :
    (oddPart f).degree < k :=
  degree_polyComp_lt (by omega : 0 < 2) hf ⟨1, by omega⟩

/-- Two-way polynomial folding `evenPart f + C r * oddPart f`, equal to `FRI.foldPoly 2 f r`. -/
theorem foldPoly_two_eq (f : Polynomial F) (r : F) :
    foldPoly 2 f r = evenPart f + Polynomial.C r * oddPart f := by
  simp [foldPoly, evenPart, oddPart, Fin.sum_univ_two]

/-- Iterated Gemini even-odd folding `f ↦ f_ev + r_i * f_od` over a list/vector of `k`
challenges `r : Fin k → F`. -/
noncomputable def iterFoldPoly : {k : ℕ} → Polynomial F → (Fin k → F) → Polynomial F
  | 0, f, _ => f
  | _ + 1, f, r => iterFoldPoly (foldPoly 2 f (r 0)) (Fin.tail r)

/-- Zero-step iterated folding is the identity. -/
theorem iterFoldPoly_zero (f : Polynomial F) (r : Fin 0 → F) :
    iterFoldPoly f r = f := by
  rfl

/-- Step recurrence for `iterFoldPoly` peeling off the first challenge. -/
theorem iterFoldPoly_succ {k : ℕ} (f : Polynomial F) (r : Fin (k + 1) → F) :
    iterFoldPoly f r = iterFoldPoly (foldPoly 2 f (r 0)) (Fin.tail r) := by
  rfl

/-- Appending one challenge to `iterFoldPoly` applies one additional `foldPoly 2`. -/
theorem iterFoldPoly_snoc : ∀ {k : ℕ} (f : Polynomial F) (r : Fin k → F) (c : F),
    iterFoldPoly f (Fin.snoc r c) = foldPoly 2 (iterFoldPoly f r) c
  | 0, f, r, c => by
    have h0 : (Fin.snoc r c : Fin 1 → F) 0 = c := by simp [Fin.snoc]
    rw [iterFoldPoly_succ, h0, iterFoldPoly_zero, iterFoldPoly_zero]
  | k + 1, f, r, c => by
    have h0 : (Fin.snoc r c : Fin (k + 2) → F) 0 = r 0 := by simp [Fin.snoc]
    have htail : Fin.tail (Fin.snoc r c : Fin (k + 2) → F) = Fin.snoc (Fin.tail r) c := by
      funext j
      simp only [Fin.tail, Fin.snoc, Fin.val_succ]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    rw [iterFoldPoly_succ, h0, htail, iterFoldPoly_snoc (foldPoly 2 f (r 0)) (Fin.tail r) c,
      ← iterFoldPoly_succ]

/-- Degree bound for `iterFoldPoly`: if `deg(f) < 2 ^ (k + n)`, then
`deg(iterFoldPoly f r) < 2 ^ n`. -/
theorem degree_iterFoldPoly_lt : ∀ {k n : ℕ} {f : Polynomial F} (r : Fin k → F),
    f.degree < (2 ^ (k + n) : ℕ) → (iterFoldPoly f r).degree < (2 ^ n : ℕ)
  | 0, _, _, _, hf => by simpa [iterFoldPoly] using hf
  | k + 1, n, f, r, hf => by
    have hf' : f.degree < (2 * 2 ^ (k + n) : ℕ) := by
      have : 2 ^ (k + 1 + n) = 2 * 2 ^ (k + n) := by
        rw [show k + 1 + n = (k + n) + 1 by omega, pow_succ']
      rwa [← this]
    exact degree_iterFoldPoly_lt (Fin.tail r) (degree_foldPoly_lt (by omega : 0 < 2) hf' (r 0))

/-- The **inverse Kronecker substitution** `mlin[f]` (`main.tex:275`): reinterprets the first
`2 ^ m` coefficients of `f : Polynomial F` as the `m`-variate multilinear polynomial
`∑ b : Fin m → Bool, f[equivFin m b] * ∏ j, X_j^{b j}`. -/
noncomputable def mlin (m : ℕ) (f : Polynomial F) : MvPolynomial (Fin m) F :=
  ∑ b : Fin m → Bool,
    MvPolynomial.C (f.coeff (Cslib.BitString.equivFin m b).val) *
      ∏ j : Fin m, if b j then MvPolynomial.X j else 1

/-- Evaluation formula for `mlin m f`. -/
theorem eval_mlin (m : ℕ) (f : Polynomial F) (x : Fin m → F) :
    MvPolynomial.eval x (mlin m f) =
      ∑ b : Fin m → Bool,
        f.coeff (Cslib.BitString.equivFin m b).val * ∏ j : Fin m, if b j then x j else 1 := by
  simp [mlin, map_sum, map_mul, map_prod, apply_ite]

/-- Base case `m = 0`: `mlin 0 f` evaluates to `f.coeff 0`. -/
theorem eval_mlin_zero (f : Polynomial F) (x : Fin 0 → F) :
    MvPolynomial.eval x (mlin 0 f) = f.coeff 0 := by
  rw [eval_mlin]
  have h1 : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
    ext b; simp [funext_iff]
  rw [h1, Finset.sum_singleton]
  simp

/-- **Gemini decomposition identity** (`main.tex:336`):
`mlin[f](x₀, x₁, ..., xₘ) = mlin[f_ev](x₁, ..., xₘ) + x₀ * mlin[f_od](x₁, ..., xₘ)`. -/
theorem eval_mlin_cons {m : ℕ} (f : Polynomial F) (x₀ : F) (xs : Fin m → F) :
    MvPolynomial.eval (Fin.cons x₀ xs) (mlin (m + 1) f) =
      MvPolynomial.eval xs (mlin m (evenPart f)) +
        x₀ * MvPolynomial.eval xs (mlin m (oddPart f)) := by
  rw [eval_mlin, eval_mlin, eval_mlin, Finset.mul_sum]
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hidx : (Cslib.BitString.equivFin (m + 1) (Fin.cons false b)).val =
        2 * (Cslib.BitString.equivFin m b).val := by
      simpa using Cslib.BitString.val_equivFin_cons false b
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ, hidx, coeff_evenPart]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hidx : (Cslib.BitString.equivFin (m + 1) (Fin.cons true b)).val =
        2 * (Cslib.BitString.equivFin m b).val + 1 := by
      have hc := Cslib.BitString.val_equivFin_cons true b
      simp only [Bool.toNat_true] at hc
      omega
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ↓reduceIte,
      hidx, coeff_oddPart]
    ring

/-- **Gemini single-step folding identity**: folding `f` with `r` corresponds to partially
evaluating the first variable of `mlin (m + 1) f` at `r`. -/
theorem eval_mlin_foldPoly {m : ℕ} (f : Polynomial F) (r : F) (xs : Fin m → F) :
    MvPolynomial.eval xs (mlin m (foldPoly 2 f r)) =
      MvPolynomial.eval (Fin.cons r xs) (mlin (m + 1) f) := by
  rw [eval_mlin_cons, eval_mlin, eval_mlin, eval_mlin, foldPoly_two_eq, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
  ring

/-- **Gemini `m`-step folding identity** (`main.tex:609-611`): after `m` even-odd folds with
`r : Fin m → F`, a polynomial `f` of degree `< 2 ^ m` reduces to the constant polynomial
`C (mlin[f](r))`. -/
theorem iterFoldPoly_eq_C_eval_mlin : ∀ {m : ℕ} {f : Polynomial F} (r : Fin m → F),
    f.degree < (2 ^ m : ℕ) → iterFoldPoly f r = Polynomial.C (MvPolynomial.eval r (mlin m f))
  | 0, f, r, hf => by
    rw [iterFoldPoly, eval_mlin_zero]
    refine Polynomial.eq_C_of_degree_le_zero ?_
    by_cases h0 : f = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hf ⊢
      have hlt : f.natDegree < 1 := by simpa using hf
      exact_mod_cast Nat.le_zero.mpr (Nat.lt_one_iff.mp hlt)
  | m + 1, f, r, hf => by
    rw [iterFoldPoly]
    have hf' : f.degree < (2 * 2 ^ m : ℕ) := by rwa [← pow_succ']
    have hdeg := degree_foldPoly_lt (by omega : 0 < 2) hf' (r 0)
    rw [iterFoldPoly_eq_C_eval_mlin (Fin.tail r) hdeg, eval_mlin_foldPoly, Fin.cons_self_tail]

/-- **Kronecker power evaluation identity** (`main.tex:787-791`): for any polynomial `f` of
degree `< 2 ^ m` and any `a : F`, `f.eval a = mlin[f](a, a^2, a^4, ..., a^(2^(m-1)))`. -/
theorem eval_eq_eval_mlin_pow (m : ℕ) {f : Polynomial F} (hf : f.degree < (2 ^ m : ℕ)) (a : F) :
    f.eval a = MvPolynomial.eval (fun j : Fin m => a ^ (2 ^ j.val)) (mlin m f) := by
  rw [eval_mlin]
  have hnat : f.natDegree < 2 ^ m := by
    by_cases h0 : f = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hf
      exact_mod_cast hf
  rw [Polynomial.eval_eq_sum_range' hnat, ← Fin.sum_univ_eq_sum_range]
  refine (Fintype.sum_equiv (Cslib.BitString.equivFin m) _ _ fun b => ?_).symm
  congr 1
  calc ∏ j : Fin m, (if b j then a ^ (2 ^ j.val) else 1)
      = ∏ j : Fin m, a ^ ((b j).toNat * 2 ^ j.val) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        cases b j <;> simp
    _ = a ^ (∑ j : Fin m, (b j).toNat * 2 ^ j.val) := Finset.prod_pow_eq_pow_sum ..
    _ = a ^ (Cslib.BitString.equivFin m b).val := by rw [Cslib.BitString.val_equivFin_eq_sum]

/-- `mlin m f` is multilinear: every variable has degree at most `1`. -/
theorem mlin_mem_restrictDegree (m : ℕ) (f : Polynomial F) :
    mlin m f ∈ MvPolynomial.restrictDegree (Fin m) F 1 := by
  classical
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [MvPolynomial.C_mul']
  refine Submodule.smul_mem _ _ ?_
  rw [MvPolynomial.mem_restrictDegree]
  intro s hs j
  refine (MvPolynomial.degreeOf_le_iff.mp ?_) s hs
  refine (MvPolynomial.degreeOf_prod_le j _ _).trans ?_
  calc ∑ k : Fin m,
        MvPolynomial.degreeOf j (if b k then MvPolynomial.X k else (1 : MvPolynomial (Fin m) F))
      ≤ ∑ k : Fin m, if j = k then 1 else 0 := Finset.sum_le_sum fun k _ => by
        cases b k
        · simp [MvPolynomial.degreeOf_one]
        · simp [MvPolynomial.degreeOf_X]
    _ = 1 := by simp

end MlinAndParity

/-! ### Protocol 1: Multivariate sumcheck over arbitrary finite domains and `Cslib` recall -/

section MultivariateSumcheckDomain

variable {F : Type} [Field F]

/-- General finite-domain partial sum over `H_{i}, ..., H_{n - 1}` with prefix `r : Fin i → F`
(`main.tex:303-325`). -/
noncomputable def domainPartialSum {n : ℕ} (H : Fin n → Finset F) (P : MvPolynomial (Fin n) F)
    {i : ℕ} (r : Fin i → F) : F :=
  ∑ x ∈ Fintype.piFinset (fun j : Fin (n - i) => H ⟨i + j.val, by omega⟩),
    MvPolynomial.eval
      (fun j : Fin n => if h : j.val < i then r ⟨j.val, h⟩ else x ⟨j.val - i, by omega⟩) P

/-- Honest round polynomial of Protocol 1 (`proto:sumcheck`, `main.tex:319`) over domains `H`. -/
noncomputable def domainRoundPoly {n : ℕ} (H : Fin n → Finset F) (P : MvPolynomial (Fin n) F)
    {i : ℕ} (r : Fin i → F) : Polynomial F :=
  ∑ x ∈ Fintype.piFinset (fun j : Fin (n - (i + 1)) => H ⟨i + 1 + j.val, by omega⟩),
    MvPolynomial.aeval
      (fun j : Fin n =>
        if h : j.val < i then Polynomial.C (r ⟨j.val, h⟩)
        else if h' : j.val = i then Polynomial.X
        else Polynomial.C (x ⟨j.val - (i + 1), by omega⟩)) P

/-- Evaluating the Protocol 1 round polynomial at `z` gives the next-round partial sum. -/
theorem eval_domainRoundPoly {n : ℕ} (H : Fin n → Finset F) (P : MvPolynomial (Fin n) F)
    {i : ℕ} (r : Fin i → F) (z : F) :
    (domainRoundPoly H P r).eval z = domainPartialSum H P (Fin.snoc r z) := by
  rw [domainRoundPoly, Polynomial.eval_finsetSum, domainPartialSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  congr 2 with j : 1
  simp only [Fin.snoc]
  split_ifs <;> first | omega | simp

/-- Verifier check identity for Protocol 1 (`main.tex:321`): summing `p_i` over `H_i` equals the
round-`i` partial sum. -/
theorem sum_eval_domainRoundPoly {n : ℕ} (H : Fin n → Finset F) (P : MvPolynomial (Fin n) F)
    {i : ℕ} (hi : i < n) (r : Fin i → F) :
    ∑ a ∈ H ⟨i, hi⟩, (domainRoundPoly H P r).eval a = domainPartialSum H P r := by
  classical
  simp_rw [eval_domainRoundPoly, domainPartialSum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (p : Σ _ : F, Fin (n - (i + 1)) → F) _ =>
      fun j : Fin (n - i) => if hj : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩)
    ?_ ?_ ?_ ?_
  · intro ⟨a, x⟩ hp
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp ⊢
    intro j
    split_ifs with hj
    · have hidx : (⟨i + j.val, by omega⟩ : Fin n) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact hp.1
    · have hidx : (⟨i + j.val, by omega⟩ : Fin n) = ⟨i + 1 + (j.val - 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact hp.2 ⟨j.val - 1, by omega⟩
  · intro ⟨a₁, x₁⟩ _ ⟨a₂, x₂⟩ _ h
    have ha : a₁ = a₂ := by
      have := congrFun h ⟨0, by omega⟩
      simpa using this
    subst ha
    congr 1
    funext j
    have := congrFun h ⟨j.val + 1, by omega⟩
    simpa using this
  · intro y hy
    rw [Fintype.mem_piFinset] at hy
    refine ⟨⟨y ⟨0, by omega⟩, fun j => y ⟨j.val + 1, by omega⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Fintype.mem_piFinset]
      refine ⟨?_, fun j => ?_⟩
      · have hidx : (⟨i, hi⟩ : Fin n) = ⟨i + (⟨0, by omega⟩ : Fin (n - i)).val, by omega⟩ :=
          Fin.ext (Nat.add_zero i).symm
        rw [hidx]; exact hy ⟨0, by omega⟩
      · have hidx : (⟨i + 1 + j.val, by omega⟩ : Fin n) =
            ⟨i + (⟨j.val + 1, by omega⟩ : Fin (n - i)).val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hy ⟨j.val + 1, by omega⟩
    · funext j
      split_ifs with hj
      · exact congrArg y (Fin.ext (by dsimp; omega))
      · exact congrArg y (Fin.ext (by dsimp; omega))
  · intro ⟨a, x⟩ _
    congr 2
    funext j
    simp only [Fin.snoc]
    split_ifs <;> first | rfl | omega

end MultivariateSumcheckDomain

section MultivariateSumcheckRecall

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Protocol 1 (`proto:sumcheck`, `main.tex:312-326`) on the Boolean hypercube `{0, 1}^n`:
direct recall of `Cslib.Interactive.Sumcheck.proof`. -/
noncomputable abbrev multivariateSumcheck {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) :=
  Cslib.Interactive.Sumcheck.proof d P

/-- Completeness of multivariate sumcheck over `{0, 1}^n` (`Cslib.Interactive.Sumcheck`). -/
theorem multivariateSumcheck_complete {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) F)
    (hP : ∀ j, P.degreeOf j ≤ d) :
    (multivariateSumcheck d P).Complete World.plain
      (Cslib.Interactive.Sumcheck.rel P 0) Accept 0 :=
  Cslib.Interactive.Sumcheck.proof_complete d P hP

/-- Soundness of multivariate sumcheck over `{0, 1}^n` (`Cslib.Interactive.Sumcheck`). -/
theorem multivariateSumcheck_sound {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) F)
    (hP : ∀ j, P.degreeOf j ≤ d) :
    (multivariateSumcheck d P).verifier.Sound (oP := Cslib.OracleSpec.empty) World.plain
      (language (Cslib.Interactive.Sumcheck.rel P 0)) Set.univ
      (n * ((d : ℝ≥0∞) / Fintype.card F)) :=
  Cslib.Interactive.Sumcheck.proof_sound d P hP

end MultivariateSumcheckRecall

end Papers.arxiv_2505_00554
