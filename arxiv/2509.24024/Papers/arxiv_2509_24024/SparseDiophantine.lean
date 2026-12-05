module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.Primrec.List
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Dioph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.Primrec.Bitwise

/-!
# Sparse Diophantine Polynomials, Exponentiation, and Bitwise Masking

This module constructs a self-contained primitive recursive reduction from binary Post's
Correspondence Problem (`Cslib.PostCorrespondence.Solvable` on `List (Domino Bool)`) to solvability
of multivariate integer polynomial equations over `ℕ` (`SparsePoly`), used to prove Corollary 5
(`main.tex:701-703`) in `NoPEUndecidability.lean` on standard Lean axioms alone:

- `IntCoeff`, `SparsePoly`, `evalSparse`, `allVarsLt`: `Primcodable` sparse representation of
  multivariate integer polynomials with primitive recursive ring and substitution operations.
- `choose_dioph`, `odd_choose_iff_bitSub`, `bitSub_dioph`: Diophantine definability of binomial
  coefficients (via the binomial expansion of `(2^(n+1) + 1)^n`) and bitwise inclusion
  `BitSub a b` (`∀ i, a.testBit i = true → b.testBit i = true`, via Lucas's theorem mod 2),
  extracting two fixed Diophantine polynomials `powDiophPoly` and `bitSubDiophPoly` from
  `Mathlib.NumberTheory.Dioph`.
- `pcpToDioph`: primitive recursive compilation of any `P : List (Domino Bool)` into
  `(numVars, Q : SparsePoly)` via a base-`2^(b₀ + h)` carry-free domino-step encoding, with
  `primrec_pcpToDioph`, `allVarsLt_pcpToDioph`, and `solvable_iff_pcpToDioph`.
-/

public section

namespace Papers.arxiv_2509_24024


/-! ### `Primcodable` sparse integer polynomials (`SparsePoly`) -/

/-- Signed natural number coefficient `(neg, mag)` representing `if neg then -mag else mag`. -/
abbrev IntCoeff := Bool × ℕ

/-- Integer value of a signed coefficient `IntCoeff`. -/
@[expose]
def IntCoeff.toInt (c : IntCoeff) : ℤ :=
  if c.1 then -(c.2 : ℤ) else (c.2 : ℤ)

/-- Negate an `IntCoeff`. -/
@[expose]
def IntCoeff.neg (c : IntCoeff) : IntCoeff := (!c.1, c.2)

/-- Multiply two `IntCoeff`s. -/
@[expose]
def IntCoeff.mul (a b : IntCoeff) : IntCoeff := (xor a.1 b.1, a.2 * b.2)

lemma IntCoeff.toInt_neg (c : IntCoeff) : c.neg.toInt = -c.toInt := by
  cases c with
  | mk b n => cases b <;> simp [IntCoeff.neg, IntCoeff.toInt]

lemma IntCoeff.toInt_mul (a b : IntCoeff) : (a.mul b).toInt = a.toInt * b.toInt := by
  cases a with
  | mk ba na =>
    cases b with
    | mk bb nb =>
      cases ba <;> cases bb <;> simp [IntCoeff.mul, IntCoeff.toInt]

/-- Sparse multivariate integer polynomial: a list of `(coefficient, list of variable indices)`. -/
abbrev SparsePoly := List (IntCoeff × List ℕ)

/-- Evaluate a monomial (list of variable indices) on `v : ℕ → ℕ`. -/
@[expose]
def evalMonom (m : List ℕ) (v : ℕ → ℕ) : ℤ :=
  (m.map fun i => (v i : ℤ)).prod

/-- Evaluate a `SparsePoly` on `v : ℕ → ℕ`. -/
@[expose]
def evalSparse (Q : SparsePoly) (v : ℕ → ℕ) : ℤ :=
  (Q.map fun t => t.1.toInt * evalMonom t.2 v).sum

/-- All variable indices appearing in `Q` are strictly less than `K`. -/
@[expose]
def allVarsLt (K : ℕ) (Q : SparsePoly) : Prop :=
  ∀ t ∈ Q, ∀ i ∈ t.2, i < K

/-- Constant `SparsePoly` from an `IntCoeff`. -/
@[expose]
def spConst (c : IntCoeff) : SparsePoly := [(c, [])]

/-- Constant nonnegative `SparsePoly`. -/
@[expose]
def spNat (n : ℕ) : SparsePoly := [((false, n), [])]

/-- Single variable `SparsePoly` `X_i`. -/
@[expose]
def spVar (i : ℕ) : SparsePoly := [((false, 1), [i])]

/-- Sum of two `SparsePoly`s (list concatenation). -/
@[expose]
def spAdd (p q : SparsePoly) : SparsePoly := p ++ q

/-- Negation of a `SparsePoly`. -/
@[expose]
def spNeg (p : SparsePoly) : SparsePoly := p.map fun t => (t.1.neg, t.2)

/-- Difference of two `SparsePoly`s. -/
@[expose]
def spSub (p q : SparsePoly) : SparsePoly := spAdd p (spNeg q)

/-- Product of two `SparsePoly`s. -/
@[expose]
def spMul (p q : SparsePoly) : SparsePoly :=
  p.flatMap fun t₁ => q.map fun t₂ => (t₁.1.mul t₂.1, t₁.2 ++ t₂.2)

/-- Square of a `SparsePoly`. -/
@[expose]
def spSq (p : SparsePoly) : SparsePoly := spMul p p

/-- Sum of squares of a list of `SparsePoly`s. -/
@[expose]
def spSumSq (ps : List SparsePoly) : SparsePoly := ps.flatMap spSq

/-- Rename variables in a `SparsePoly` via `f : ℕ → ℕ`. -/
@[expose]
def spMapVars (f : ℕ → ℕ) (p : SparsePoly) : SparsePoly :=
  p.map fun t => (t.1, t.2.map f)

lemma evalMonom_nil (v : ℕ → ℕ) : evalMonom [] v = 1 := rfl

lemma evalMonom_append (m₁ m₂ : List ℕ) (v : ℕ → ℕ) :
    evalMonom (m₁ ++ m₂) v = evalMonom m₁ v * evalMonom m₂ v := by
  simp [evalMonom, List.map_append, List.prod_append]

lemma evalMonom_map (f : ℕ → ℕ) (m : List ℕ) (v : ℕ → ℕ) :
    evalMonom (m.map f) v = evalMonom m (v ∘ f) := by
  simp [evalMonom, List.map_map, Function.comp_def]

lemma evalSparse_nil (v : ℕ → ℕ) : evalSparse [] v = 0 := rfl

lemma evalSparse_spConst (c : IntCoeff) (v : ℕ → ℕ) :
    evalSparse (spConst c) v = c.toInt := by
  simp [evalSparse, spConst, evalMonom]

lemma evalSparse_spNat (n : ℕ) (v : ℕ → ℕ) :
    evalSparse (spNat n) v = (n : ℤ) := by
  simp [evalSparse, spNat, IntCoeff.toInt, evalMonom]

lemma evalSparse_spVar (i : ℕ) (v : ℕ → ℕ) :
    evalSparse (spVar i) v = (v i : ℤ) := by
  simp [evalSparse, spVar, IntCoeff.toInt, evalMonom]

lemma evalSparse_spAdd (p q : SparsePoly) (v : ℕ → ℕ) :
    evalSparse (spAdd p q) v = evalSparse p v + evalSparse q v := by
  simp [evalSparse, spAdd, List.map_append, List.sum_append]

lemma evalSparse_spNeg (p : SparsePoly) (v : ℕ → ℕ) :
    evalSparse (spNeg p) v = -evalSparse p v := by
  induction p with
  | nil => simp [evalSparse, spNeg]
  | cons t ts ih =>
    simp only [spNeg, List.map_cons, evalSparse, List.sum_cons, IntCoeff.toInt_neg, neg_mul]
    simp only [evalSparse, spNeg] at ih
    rw [ih]
    ring

lemma evalSparse_spSub (p q : SparsePoly) (v : ℕ → ℕ) :
    evalSparse (spSub p q) v = evalSparse p v - evalSparse q v := by
  rw [spSub, evalSparse_spAdd, evalSparse_spNeg, sub_eq_add_neg]

lemma evalSparse_spMul (p q : SparsePoly) (v : ℕ → ℕ) :
    evalSparse (spMul p q) v = evalSparse p v * evalSparse q v := by
  induction p with
  | nil => simp [evalSparse, spMul]
  | cons t ts ih =>
    have hq : ∀ (t : IntCoeff × List ℕ) (q : SparsePoly),
        evalSparse (q.map fun t₂ => (t.1.mul t₂.1, t.2 ++ t₂.2)) v =
          (t.1.toInt * evalMonom t.2 v) * evalSparse q v := by
      intro t₀ q₀
      induction q₀ with
      | nil => simp [evalSparse]
      | cons t₂ ts₂ ihq =>
        simp only [List.map_cons, evalSparse, List.sum_cons, IntCoeff.toInt_mul, evalMonom_append]
        simp only [evalSparse] at ihq
        rw [ihq]
        ring
    change evalSparse
        (spAdd (q.map fun t₂ => (t.1.mul t₂.1, t.2 ++ t₂.2)) (spMul ts q)) v = _
    rw [evalSparse_spAdd, hq t q, ih]
    simp only [evalSparse, List.map_cons, List.sum_cons]
    ring

lemma evalSparse_spSq (p : SparsePoly) (v : ℕ → ℕ) :
    evalSparse (spSq p) v = evalSparse p v * evalSparse p v :=
  evalSparse_spMul p p v

lemma evalSparse_spSumSq_nonneg (ps : List SparsePoly) (v : ℕ → ℕ) :
    0 ≤ evalSparse (spSumSq ps) v := by
  induction ps with
  | nil => simp [spSumSq, evalSparse]
  | cons p ps ih =>
    change 0 ≤ evalSparse (spAdd (spSq p) (spSumSq ps)) v
    rw [evalSparse_spAdd, evalSparse_spSq]
    exact add_nonneg (mul_self_nonneg _) ih

lemma evalSparse_spSumSq_eq_zero (ps : List SparsePoly) (v : ℕ → ℕ) :
    evalSparse (spSumSq ps) v = 0 ↔ ∀ p ∈ ps, evalSparse p v = 0 := by
  induction ps with
  | nil => simp [spSumSq, evalSparse]
  | cons p ps ih =>
    change evalSparse (spAdd (spSq p) (spSumSq ps)) v = 0 ↔ _
    rw [evalSparse_spAdd, evalSparse_spSq, add_eq_zero_iff_of_nonneg (mul_self_nonneg _)
      (evalSparse_spSumSq_nonneg ps v), mul_self_eq_zero, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

lemma evalSparse_spMapVars (f : ℕ → ℕ) (p : SparsePoly) (v : ℕ → ℕ) :
    evalSparse (spMapVars f p) v = evalSparse p (v ∘ f) := by
  induction p with
  | nil => simp [spMapVars, evalSparse]
  | cons t ts ih =>
    simp only [spMapVars, List.map_cons, evalSparse, List.sum_cons, evalMonom_map]
    simp only [spMapVars, evalSparse] at ih
    rw [ih]

lemma evalSparse_congr {K : ℕ} {Q : SparsePoly} (hQ : allVarsLt K Q)
    {v₁ v₂ : ℕ → ℕ} (hv : ∀ i < K, v₁ i = v₂ i) :
    evalSparse Q v₁ = evalSparse Q v₂ := by
  induction Q with
  | nil => rfl
  | cons t ts ih =>
    have ht : ∀ i ∈ t.2, i < K := hQ t List.mem_cons_self
    have hts : allVarsLt K ts := fun t' ht' => hQ t' (List.mem_cons_of_mem t ht')
    simp only [evalSparse, List.map_cons, List.sum_cons]
    congr 1
    · congr 1
      simp only [evalMonom]
      congr 1
      exact List.map_congr_left fun i hi => by rw [hv i (ht i hi)]
    · exact ih hts

lemma allVarsLt_spConst (K : ℕ) (c : IntCoeff) : allVarsLt K (spConst c) := by
  intro t ht i hi
  simp only [spConst, List.mem_singleton] at ht
  subst ht
  simp at hi

lemma allVarsLt_spNat (K n : ℕ) : allVarsLt K (spNat n) :=
  allVarsLt_spConst K (false, n)

lemma allVarsLt_spVar {K i : ℕ} (hi : i < K) : allVarsLt K (spVar i) := by
  intro t ht j hj
  simp only [spVar, List.mem_singleton] at ht
  rcases ht with rfl
  simp only [List.mem_singleton] at hj
  omega

lemma allVarsLt_spAdd {K : ℕ} {p q : SparsePoly}
    (hp : allVarsLt K p) (hq : allVarsLt K q) : allVarsLt K (spAdd p q) := by
  intro t ht i hi
  rcases List.mem_append.mp ht with h | h
  · exact hp t h i hi
  · exact hq t h i hi

lemma allVarsLt_spNeg {K : ℕ} {p : SparsePoly} (hp : allVarsLt K p) :
    allVarsLt K (spNeg p) := by
  intro t ht i hi
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  exact hp t' ht' i hi

lemma allVarsLt_spSub {K : ℕ} {p q : SparsePoly}
    (hp : allVarsLt K p) (hq : allVarsLt K q) : allVarsLt K (spSub p q) :=
  allVarsLt_spAdd hp (allVarsLt_spNeg hq)

lemma allVarsLt_spMul {K : ℕ} {p q : SparsePoly}
    (hp : allVarsLt K p) (hq : allVarsLt K q) : allVarsLt K (spMul p q) := by
  intro t ht i hi
  obtain ⟨t₁, ht₁, ht₂⟩ := List.mem_flatMap.mp ht
  obtain ⟨t₂, ht₂', rfl⟩ := List.mem_map.mp ht₂
  rcases List.mem_append.mp hi with h | h
  · exact hp t₁ ht₁ i h
  · exact hq t₂ ht₂' i h

lemma allVarsLt_spSumSq {K : ℕ} {ps : List SparsePoly}
    (hps : ∀ p ∈ ps, allVarsLt K p) : allVarsLt K (spSumSq ps) := by
  intro t ht i hi
  obtain ⟨p, hp, htp⟩ := List.mem_flatMap.mp ht
  exact allVarsLt_spMul (hps p hp) (hps p hp) t htp i hi

lemma allVarsLt_spMapVars {K K' : ℕ} {f : ℕ → ℕ} {p : SparsePoly}
    (hp : allVarsLt K p) (hf : ∀ i < K, f i < K') : allVarsLt K' (spMapVars f p) := by
  intro t ht j hj
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
  exact hf i (hp t' ht' i hi)

/-! ### `Primrec` combinators for `SparsePoly` -/

private lemma primrec_intCoeff_neg : Primrec IntCoeff.neg :=
  Primrec.pair (Primrec.not.comp Primrec.fst) Primrec.snd

private lemma primrec₂_intCoeff_mul : Primrec₂ IntCoeff.mul := by
  have hxor : Primrec₂ xor := by
    have : (fun p : Bool × Bool => xor p.1 p.2) =
        fun p => cond p.1 (!p.2) p.2 := by
      funext ⟨a, b⟩; cases a <;> cases b <;> rfl
    exact Primrec.of_eq (Primrec.cond Primrec.fst (Primrec.not.comp Primrec.snd) Primrec.snd)
      (fun p => congrFun this.symm p)
  exact Primrec.pair
    (hxor.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

lemma primrec_spNat : Primrec spNat :=
  Primrec.list_cons.comp
    (Primrec.pair (Primrec.pair (Primrec.const false) Primrec.id) (Primrec.const []))
    (Primrec.const [])

lemma primrec_spVar : Primrec spVar :=
  Primrec.list_cons.comp
    (Primrec.pair (Primrec.const (false, 1))
      (Primrec.list_cons.comp Primrec.id (Primrec.const [])))
    (Primrec.const [])

lemma primrec₂_spAdd : Primrec₂ spAdd := Primrec.list_append

lemma primrec_spNeg : Primrec spNeg :=
  Primrec.list_map Primrec.id
    (Primrec.pair (primrec_intCoeff_neg.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

lemma primrec₂_spSub : Primrec₂ spSub :=
  primrec₂_spAdd.comp Primrec.fst (primrec_spNeg.comp Primrec.snd)

lemma primrec₂_spMul : Primrec₂ spMul :=
  Primrec.list_flatMap Primrec.fst
    (Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.pair
        (primrec₂_intCoeff_mul.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.list_append.comp
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))))

lemma primrec_spSq : Primrec spSq :=
  primrec₂_spMul.comp Primrec.id Primrec.id

lemma primrec_spSumSq : Primrec spSumSq :=
  Primrec.list_flatMap Primrec.id (primrec_spSq.comp Primrec.snd)

lemma primrec_spMapVars {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} {p : α → SparsePoly}
    (hf : Primrec₂ f) (hp : Primrec p) :
    Primrec fun a => spMapVars (f a) (p a) :=
  Primrec.list_map hp
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))

/-! ### Diophantine definability of `choose` and `BitSub` (Lucas mod 2) -/

/-- Bitwise inclusion `a ⊆ b`: every `1`-bit of `a` is also a `1`-bit of `b`. -/
def BitSub (a b : ℕ) : Prop :=
  ∀ i : ℕ, a.testBit i = true → b.testBit i = true

private lemma choose_eq_div_mod_pow (n k : ℕ) :
    n.choose k = ((2 ^ (n + 1) + 1) ^ n / (2 ^ (n + 1)) ^ k) % 2 ^ (n + 1) := by
  set B := 2 ^ (n + 1)
  have hB_pos : 0 < B := Nat.two_pow_pos (n + 1)
  have hchoose_lt : ∀ j, n.choose j < B := fun j =>
    lt_of_le_of_lt (Nat.choose_le_two_pow n j)
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
  have hexp : (B + 1) ^ n = ∑ j ∈ Finset.range (n + 1), n.choose j * B ^ j := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  have hlow_lt : ∀ m ≤ n + 1, (∑ j ∈ Finset.range m, n.choose j * B ^ j) < B ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 : (∑ j ∈ Finset.range m, n.choose j * B ^ j) < B ^ m := ih (by omega)
      have h2 : n.choose m + 1 ≤ B := hchoose_lt m
      calc
        (∑ j ∈ Finset.range m, n.choose j * B ^ j) + n.choose m * B ^ m
            < B ^ m + n.choose m * B ^ m := Nat.add_lt_add_right h1 _
        _ = (n.choose m + 1) * B ^ m := by ring
        _ ≤ B * B ^ m := Nat.mul_le_mul_right _ h2
        _ = B ^ m * B := by ring
  by_cases hkn : k ≤ n
  · have hsplit :
        (∑ j ∈ Finset.range (n + 1), n.choose j * B ^ j) =
          (∑ j ∈ Finset.range k, n.choose j * B ^ j) +
            n.choose k * B ^ k +
            ∑ j ∈ Finset.Ico (k + 1) (n + 1), n.choose j * B ^ j := by
      have h1 : Finset.range (n + 1) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (n + 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (n + 1)) := by
        rw [Finset.disjoint_left]; intro j hj₁ hj₂
        simp only [Finset.mem_range, Finset.mem_Ico] at hj₁ hj₂; omega
      rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
    have hdvd_hi : B ^ (k + 1) ∣ ∑ j ∈ Finset.Ico (k + 1) (n + 1), n.choose j * B ^ j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hkj : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow B hkj) _
    obtain ⟨Q, hQ⟩ := hdvd_hi
    set R := ∑ j ∈ Finset.range k, n.choose j * B ^ j
    have hR_lt : R < B ^ k := hlow_lt k (by omega)
    have htotal : (B + 1) ^ n = R + B ^ k * (n.choose k + B * Q) := by
      rw [hexp, hsplit, hQ, pow_succ]
      ring
    have hBk_pos : 0 < B ^ k := Nat.pow_pos hB_pos
    rw [htotal, Nat.add_mul_div_left _ _ hBk_pos, Nat.div_eq_of_lt hR_lt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hchoose_lt k)]
  · have hlt : n + 1 ≤ k := by omega
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    have hpow_le : B ^ (n + 1) ≤ B ^ k := Nat.pow_le_pow_right hB_pos hlt
    have hlt_tot : (B + 1) ^ n < B ^ k :=
      lt_of_lt_of_le (by rw [hexp]; exact hlow_lt (n + 1) le_rfl) hpow_le
    rw [Nat.div_eq_of_lt hlt_tot, Nat.zero_mod]

section DiophExtraction
open scoped Dioph

private lemma fin2_toNat_lt : ∀ {k : ℕ} (i : Fin2 k), i.toNat < k
  | _ + 1, .fz => Nat.zero_lt_succ _
  | _ + 1, .fs j => Nat.succ_lt_succ (fin2_toNat_lt j)

private lemma choose_dioph :
    Dioph.DiophFn (fun v : Vector3 ℕ 2 => (v &0).choose (v &1)) := by
  have hB : Dioph.DiophFn (fun v : Vector3 ℕ 2 => 2 ^ (v &0 + 1)) :=
    Dioph.pow_dioph (Dioph.const_dioph 2)
      (Dioph.add_dioph (Dioph.proj_dioph_of_nat 0) (Dioph.const_dioph 1))
  have hnum : Dioph.DiophFn (fun v : Vector3 ℕ 2 => (2 ^ (v &0 + 1) + 1) ^ (v &0)) :=
    Dioph.pow_dioph (Dioph.add_dioph hB (Dioph.const_dioph 1)) (Dioph.proj_dioph_of_nat 0)
  have hden : Dioph.DiophFn (fun v : Vector3 ℕ 2 => (2 ^ (v &0 + 1)) ^ (v &1)) :=
    Dioph.pow_dioph hB (Dioph.proj_dioph_of_nat 1)
  have hres : Dioph.DiophFn (fun v : Vector3 ℕ 2 =>
      ((2 ^ (v &0 + 1) + 1) ^ (v &0) / (2 ^ (v &0 + 1)) ^ (v &1)) % 2 ^ (v &0 + 1)) :=
    Dioph.mod_dioph (Dioph.div_dioph hnum hden) hB
  have heq : (fun v : Vector3 ℕ 2 => (v &0).choose (v &1)) =
      (fun v : Vector3 ℕ 2 =>
        ((2 ^ (v &0 + 1) + 1) ^ (v &0) / (2 ^ (v &0 + 1)) ^ (v &1)) % 2 ^ (v &0 + 1)) := by
    funext v; exact choose_eq_div_mod_pow (v &0) (v &1)
  rwa [heq]

private lemma odd_choose_iff_bitSub (a b : ℕ) : b.choose a % 2 = 1 ↔ BitSub a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · constructor
      · intro h i hi
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp at hi
        · rw [Nat.choose_eq_zero_of_lt ha] at h; omega
      · intro h
        have ha0 : a = 0 := Nat.eq_of_testBit_eq fun i => by
          cases hai : a.testBit i
          · simp
          · exact absurd (h i hai) (by simp)
        subst ha0; simp
    · have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := b) (k := a)
      change b.choose a % 2 = ((b % 2).choose (a % 2) * (b / 2).choose (a / 2)) % 2 at hluc
      have hdiv_lt : b / 2 < b := Nat.div_lt_self hb (by norm_num)
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
      rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
      · rw [hluc, ha0, hb0]; simp only [Nat.choose_zero_right, one_mul]
        rw [ih (b / 2) hdiv_lt (a / 2)]
        constructor
        · intro hsub i hi
          cases i with
          | zero => simp [Nat.testBit_zero, ha0] at hi
          | succ i =>
            rw [Nat.testBit_succ] at hi ⊢
            exact hsub i hi
        · intro hsub i hi
          have := hsub (i + 1) (by rwa [Nat.testBit_succ])
          rwa [Nat.testBit_succ] at this
      · rw [hluc, ha0, hb1]; simp only [Nat.choose_zero_right, one_mul]
        rw [ih (b / 2) hdiv_lt (a / 2)]
        constructor
        · intro hsub i hi
          cases i with
          | zero => simp [Nat.testBit_zero, hb1]
          | succ i =>
            rw [Nat.testBit_succ] at hi ⊢
            exact hsub i hi
        · intro hsub i hi
          have := hsub (i + 1) (by rwa [Nat.testBit_succ])
          rwa [Nat.testBit_succ] at this
      · rw [hluc, ha1, hb0]
        simp only [Nat.choose_zero_succ, zero_mul, Nat.zero_mod, zero_ne_one, false_iff]
        intro hsub
        have h0 := hsub 0 (by simp [Nat.testBit_zero, ha1])
        simp [Nat.testBit_zero, hb0] at h0
      · rw [hluc, ha1, hb1]; simp only [Nat.choose_self, one_mul]
        rw [ih (b / 2) hdiv_lt (a / 2)]
        constructor
        · intro hsub i hi
          cases i with
          | zero => simp [Nat.testBit_zero, hb1]
          | succ i =>
            rw [Nat.testBit_succ] at hi ⊢
            exact hsub i hi
        · intro hsub i hi
          have := hsub (i + 1) (by rwa [Nat.testBit_succ])
          rwa [Nat.testBit_succ] at this

private lemma bitSub_dioph : Dioph { v : Vector3 ℕ 2 | BitSub (v &0) (v &1) } := by
  have h1 : Dioph { v : Vector3 ℕ 2 | (v &1).choose (v &0) % 2 = 1 } :=
    Dioph.eq_dioph
      (Dioph.mod_dioph
        (Dioph.diophFn_comp2 (Dioph.proj_dioph_of_nat 1) (Dioph.proj_dioph_of_nat 0) choose_dioph)
        (Dioph.const_dioph 2))
      (Dioph.const_dioph 1)
  exact h1.ext fun v => (odd_choose_iff_bitSub (v &0) (v &1))

/-! ### Extracting fixed `SparsePoly` representations from `Dioph` -/

private lemma poly_to_sparse {γ : Type*} (p : Poly γ) :
    ∃ (vars : List γ) (Q : SparsePoly),
      allVarsLt vars.length Q ∧
      ∀ (x : γ → ℕ) (v : ℕ → ℕ),
        (∀ i : Fin vars.length, v i.val = x vars[i]) →
        evalSparse Q v = p x := by
  refine Poly.induction
    (C := fun p =>
      ∃ (vars : List γ) (Q : SparsePoly),
        allVarsLt vars.length Q ∧
        ∀ (x : γ → ℕ) (v : ℕ → ℕ),
          (∀ i : Fin vars.length, v i.val = x vars[i]) →
          evalSparse Q v = p x) ?_ ?_ ?_ ?_ p
  · intro g
    refine ⟨[g], spVar 0, allVarsLt_spVar (by simp), fun x v hv => ?_⟩
    rw [evalSparse_spVar, Poly.proj_apply]
    exact congrArg (Nat.cast : ℕ → ℤ) (hv ⟨0, by simp⟩)
  · intro z
    refine ⟨[], spConst (decide (z < 0), z.natAbs), allVarsLt_spConst 0 _, fun _ _ _ => ?_⟩
    rw [evalSparse_spConst, Poly.const_apply]
    simp only [IntCoeff.toInt, decide_eq_true_eq]
    by_cases hz : z < 0
    · simp only [hz, ↓reduceIte]
      have h := Int.ofNat_natAbs_of_nonpos (le_of_lt hz)
      linarith
    · simp only [hz, ↓reduceIte]
      exact Int.natAbs_of_nonneg (not_lt.mp hz)
  · intro f g ⟨vf, Qf, hltf, hevf⟩ ⟨vg, Qg, hltg, hevg⟩
    let Q := spSub Qf (spMapVars (· + vf.length) Qg)
    refine ⟨vf ++ vg, Q, ?_, fun x v hv => ?_⟩
    · refine allVarsLt_spSub ?_ ?_
      · intro t ht i hi
        exact lt_of_lt_of_le (hltf t ht i hi) (by simp)
      · exact allVarsLt_spMapVars hltg fun i hi => by simp; omega
    · rw [evalSparse_spSub, evalSparse_spMapVars, sub_apply]
      have hf := hevf x v fun i => by
        have h := hv ⟨i.val, by simp; omega⟩
        simpa [List.getElem_append_left i.isLt] using h
      have hg := hevg x (v ∘ (· + vf.length)) fun i => by
        have h := hv ⟨i.val + vf.length, by simp; omega⟩
        have hget : (vf ++ vg)[i.val + vf.length]'(by simp; omega) = vg[i] := by
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        simpa [Function.comp_apply, hget] using h
      rw [hf, hg]
  · intro f g ⟨vf, Qf, hltf, hevf⟩ ⟨vg, Qg, hltg, hevg⟩
    let Q := spMul Qf (spMapVars (· + vf.length) Qg)
    refine ⟨vf ++ vg, Q, ?_, fun x v hv => ?_⟩
    · refine allVarsLt_spMul ?_ ?_
      · intro t ht i hi
        exact lt_of_lt_of_le (hltf t ht i hi) (by simp)
      · exact allVarsLt_spMapVars hltg fun i hi => by simp; omega
    · rw [evalSparse_spMul, evalSparse_spMapVars, mul_apply]
      have hf := hevf x v fun i => by
        have h := hv ⟨i.val, by simp; omega⟩
        simpa [List.getElem_append_left i.isLt] using h
      have hg := hevg x (v ∘ (· + vf.length)) fun i => by
        have h := hv ⟨i.val + vf.length, by simp; omega⟩
        have hget : (vf ++ vg)[i.val + vf.length]'(by simp; omega) = vg[i] := by
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        simpa [Function.comp_apply, hget] using h
      rw [hf, hg]

private lemma dioph_to_sparse {k : ℕ} {S : Set (Vector3 ℕ k)} (hS : Dioph S) :
    ∃ (K : ℕ) (Q : SparsePoly),
      allVarsLt (k + K) Q ∧
      ∀ (u : Fin k → ℕ),
        (fun i : Fin2 k => u ⟨i.toNat, fin2_toNat_lt i⟩) ∈ S ↔
        ∃ w : Fin K → ℕ,
          evalSparse Q (fun i =>
            if h1 : i < k then u ⟨i, h1⟩
            else if h2 : i - k < K then w ⟨i - k, h2⟩ else 0) = 0 := by
  classical
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨vars, Q, hlt, hev⟩ := poly_to_sparse p
  let dummies : List β := (vars.filterMap Sum.getRight?).dedup
  let K := dummies.length
  let remap (idx : ℕ) : ℕ :=
    if h : idx < vars.length then
      match vars[idx]'h with
      | Sum.inl j => j.toNat
      | Sum.inr b => k + dummies.idxOf b
    else 0
  let Q' := spMapVars remap Q
  have hremap_lt : ∀ idx < vars.length, remap idx < k + K := by
    intro idx hidx
    simp only [remap, hidx, ↓reduceDIte]
    cases hv : vars[idx]'hidx with
    | inl j => exact lt_of_lt_of_le (fin2_toNat_lt j) (Nat.le_add_right _ _)
    | inr b =>
      have hb_mem : b ∈ dummies := by
        rw [List.mem_dedup, List.mem_filterMap]
        exact ⟨Sum.inr b, hv ▸ List.getElem_mem hidx, rfl⟩
      have hlt_idx : dummies.idxOf b < dummies.length := List.idxOf_lt_length_iff.mpr hb_mem
      dsimp only [K]
      omega
  refine ⟨K, Q', allVarsLt_spMapVars hlt hremap_lt, fun u => ?_⟩
  let uVec : Vector3 ℕ k := fun i => u ⟨i.toNat, fin2_toNat_lt i⟩
  refine (hp uVec).trans ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    let w : Fin K → ℕ := fun j => t dummies[j]
    let f : ℕ → ℕ := fun n =>
      if h1 : n < k then u ⟨n, h1⟩
      else if h2 : n - k < K then w ⟨n - k, h2⟩ else 0
    refine ⟨w, ?_⟩
    rw [evalSparse_spMapVars]
    have hmatch : ∀ i : Fin vars.length, (f ∘ remap) i.val = Sum.elim uVec t vars[i] := by
      intro i
      simp only [Function.comp_apply, remap, i.isLt, ↓reduceDIte]
      change f (match vars[i] with | Sum.inl j => j.toNat | Sum.inr b => k + dummies.idxOf b) = _
      cases hv : vars[i] with
      | inl j =>
        have hj : j.toNat < k := fin2_toNat_lt j
        simp [f, hj, uVec]
      | inr b =>
        have hb_mem : b ∈ dummies := by
          rw [List.mem_dedup, List.mem_filterMap]
          exact ⟨Sum.inr b, hv ▸ List.getElem_mem i.isLt, rfl⟩
        have hlt_idx : dummies.idxOf b < K := List.idxOf_lt_length_iff.mpr hb_mem
        have hge : ¬ (k + dummies.idxOf b < k) := by omega
        have hsub : k + dummies.idxOf b - k = dummies.idxOf b := by omega
        simp only [f, hge, ↓reduceDIte, hsub, hlt_idx, w]
        exact congrArg t (List.getElem_idxOf hlt_idx)
    rw [hev (Sum.elim uVec t) _ hmatch]
    exact ht
  · rintro ⟨w, hw⟩
    let t : β → ℕ := fun b =>
      if h : dummies.idxOf b < K then w ⟨dummies.idxOf b, h⟩ else 0
    let f : ℕ → ℕ := fun n =>
      if h1 : n < k then u ⟨n, h1⟩
      else if h2 : n - k < K then w ⟨n - k, h2⟩ else 0
    refine ⟨t, ?_⟩
    rw [evalSparse_spMapVars] at hw
    have hmatch : ∀ i : Fin vars.length, (f ∘ remap) i.val = Sum.elim uVec t vars[i] := by
      intro i
      simp only [Function.comp_apply, remap, i.isLt, ↓reduceDIte]
      change f (match vars[i] with | Sum.inl j => j.toNat | Sum.inr b => k + dummies.idxOf b) = _
      cases hv : vars[i] with
      | inl j =>
        have hj : j.toNat < k := fin2_toNat_lt j
        simp [f, hj, uVec]
      | inr b =>
        have hb_mem : b ∈ dummies := by
          rw [List.mem_dedup, List.mem_filterMap]
          exact ⟨Sum.inr b, hv ▸ List.getElem_mem i.isLt, rfl⟩
        have hlt_idx : dummies.idxOf b < K := List.idxOf_lt_length_iff.mpr hb_mem
        have hge : ¬ (k + dummies.idxOf b < k) := by omega
        have hsub : k + dummies.idxOf b - k = dummies.idxOf b := by omega
        simp only [f, hge, ↓reduceDIte, hsub, hlt_idx]
        dsimp only [Sum.elim, t]
        simp only [hlt_idx, ↓reduceDIte]
    rw [hev (Sum.elim uVec t) _ hmatch] at hw
    exact hw

private lemma pow_rel_dioph :
    Dioph { v : Vector3 ℕ 3 | (v &0) ^ (v &1) = v &2 } :=
  Dioph.eq_dioph
    (Dioph.pow_dioph (Dioph.proj_dioph_of_nat 0) (Dioph.proj_dioph_of_nat 1))
    (Dioph.proj_dioph_of_nat 2)

private lemma exists_pow_sparse :
    ∃ (K : ℕ) (Q : SparsePoly),
      allVarsLt (3 + K) Q ∧
      ∀ a b c : ℕ, a ^ b = c ↔
        ∃ w : Fin K → ℕ,
          evalSparse Q (fun i =>
            if i = 0 then a else if i = 1 then b else if i = 2 then c
            else if h : i - 3 < K then w ⟨i - 3, h⟩ else 0) = 0 := by
  obtain ⟨K, Q, hlt, hspec⟩ := dioph_to_sparse pow_rel_dioph
  refine ⟨K, Q, hlt, fun a b c => ?_⟩
  let u : Fin 3 → ℕ := ![a, b, c]
  have h := hspec u
  refine h.trans (exists_congr fun w => ?_)
  have hval : evalSparse Q (fun i =>
        if h1 : i < 3 then u ⟨i, h1⟩
        else if h2 : i - 3 < K then w ⟨i - 3, h2⟩ else 0) =
      evalSparse Q (fun i =>
        if i = 0 then a else if i = 1 then b else if i = 2 then c
        else if h2 : i - 3 < K then w ⟨i - 3, h2⟩ else 0) := by
    refine evalSparse_congr hlt fun i _ => ?_
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · simp
  rw [hval]

private lemma exists_bitSub_sparse :
    ∃ (K : ℕ) (Q : SparsePoly),
      allVarsLt (2 + K) Q ∧
      ∀ a b : ℕ, BitSub a b ↔
        ∃ w : Fin K → ℕ,
          evalSparse Q (fun i =>
            if i = 0 then a else if i = 1 then b
            else if h : i - 2 < K then w ⟨i - 2, h⟩ else 0) = 0 := by
  obtain ⟨K, Q, hlt, hspec⟩ := dioph_to_sparse bitSub_dioph
  refine ⟨K, Q, hlt, fun a b => ?_⟩
  let u : Fin 2 → ℕ := ![a, b]
  have h := hspec u
  refine h.trans (exists_congr fun w => ?_)
  have hval : evalSparse Q (fun i =>
        if h1 : i < 2 then u ⟨i, h1⟩
        else if h2 : i - 2 < K then w ⟨i - 2, h2⟩ else 0) =
      evalSparse Q (fun i =>
        if i = 0 then a else if i = 1 then b
        else if h2 : i - 2 < K then w ⟨i - 2, h2⟩ else 0) := by
    refine evalSparse_congr hlt fun i _ => ?_
    rcases i with _ | _ | i
    · rfl
    · rfl
    · simp
  rw [hval]

end DiophExtraction

/-- Number of auxiliary variables in the fixed Diophantine polynomial for `a ^ b = c`. -/
noncomputable def powDiophK : ℕ := Classical.choose exists_pow_sparse
/-- Fixed sparse Diophantine polynomial defining the exponentiation relation `a ^ b = c`. -/
noncomputable def powDiophPoly : SparsePoly :=
  Classical.choose (Classical.choose_spec exists_pow_sparse)

lemma powDioph_allVarsLt : allVarsLt (3 + powDiophK) powDiophPoly :=
  (Classical.choose_spec (Classical.choose_spec exists_pow_sparse)).1

lemma powDioph_spec (a b c : ℕ) :
    a ^ b = c ↔
      ∃ w : Fin powDiophK → ℕ,
        evalSparse powDiophPoly (fun i =>
          if i = 0 then a else if i = 1 then b else if i = 2 then c
          else if h : i - 3 < powDiophK then w ⟨i - 3, h⟩ else 0) = 0 :=
  (Classical.choose_spec (Classical.choose_spec exists_pow_sparse)).2 a b c

/-- Number of auxiliary variables in the fixed Diophantine polynomial for `BitSub a b`. -/
noncomputable def bitSubDiophK : ℕ := Classical.choose exists_bitSub_sparse
/-- Fixed sparse Diophantine polynomial defining the bitwise inclusion relation `BitSub a b`. -/
noncomputable def bitSubDiophPoly : SparsePoly :=
  Classical.choose (Classical.choose_spec exists_bitSub_sparse)

lemma bitSubDioph_allVarsLt : allVarsLt (2 + bitSubDiophK) bitSubDiophPoly :=
  (Classical.choose_spec (Classical.choose_spec exists_bitSub_sparse)).1

lemma bitSubDioph_spec (a b : ℕ) :
    BitSub a b ↔
      ∃ w : Fin bitSubDiophK → ℕ,
        evalSparse bitSubDiophPoly (fun i =>
          if i = 0 then a else if i = 1 then b
          else if h : i - 2 < bitSubDiophK then w ⟨i - 2, h⟩ else 0) = 0 :=
  (Classical.choose_spec (Classical.choose_spec exists_bitSub_sparse)).2 a b

/-! ### Binary word encoding and base-`R` digit / `BitSub` lemmas -/

/-- Injective base-4 encoding of binary words (`false ↦ 1`, `true ↦ 2`). -/
@[expose]
def encodeWord : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 2 else 1) + 4 * encodeWord l

lemma encodeWord_append (u v : List Bool) :
    encodeWord (u ++ v) = encodeWord u + 4 ^ u.length * encodeWord v := by
  induction u with
  | nil => simp [encodeWord]
  | cons b t ih =>
    simp only [List.cons_append, encodeWord, ih, List.length_cons, pow_succ]
    ring

lemma encodeWord_injective : Function.Injective encodeWord := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b t =>
      simp only [encodeWord] at hv
      cases b <;> (simp only [↓reduceIte, Bool.false_eq_true] at hv; omega)
  | cons a s ih =>
    intro v hv
    cases v with
    | nil =>
      simp only [encodeWord] at hv
      cases a <;> (simp only [↓reduceIte, Bool.false_eq_true] at hv; omega)
    | cons b t =>
      simp only [encodeWord] at hv
      have hab : a = b := by
        cases a <;> cases b
        · rfl
        · simp only [↓reduceIte, Bool.false_eq_true] at hv; exfalso; omega
        · simp only [↓reduceIte, Bool.false_eq_true] at hv; exfalso; omega
        · rfl
      subst hab
      have hst : encodeWord s = encodeWord t := by
        cases a <;> (simp only [↓reduceIte, Bool.false_eq_true] at hv; omega)
      rw [ih hst]

lemma primrec_encodeWord : Primrec encodeWord := by
  have heq : encodeWord = fun l =>
      l.reverse.foldl (fun acc b => (if b then 2 else 1) + 4 * acc) 0 := by
    funext l
    have haux : ∀ (l : List Bool) (acc : ℕ),
        l.reverse.foldl (fun a b => (if b then 2 else 1) + 4 * a) acc =
          encodeWord l + 4 ^ l.length * acc := by
      intro l
      induction l with
      | nil => intro acc; simp [encodeWord]
      | cons b t ih =>
        intro acc
        simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih, encodeWord, List.length_cons, pow_succ]
        ring
    simpa using (haux l 0).symm
  rw [heq]
  have hdig : Primrec (fun b : Bool => if b then (2 : ℕ) else 1) :=
    Primrec.of_eq (Primrec.cond Primrec.id (Primrec.const 2) (Primrec.const 1))
      fun b => by cases b <;> rfl
  have hstep : Primrec₂ (fun (_ : List Bool) (q : ℕ × Bool) =>
      (if q.2 then (2 : ℕ) else 1) + 4 * q.1) :=
    Primrec.nat_add.comp
      (hdig.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.fst.comp Primrec.snd))
  exact Primrec.list_foldl (Primrec.list_reverse (α := Bool)) (Primrec.const (0 : ℕ)) hstep

/-- Base-`R` evaluation `∑ s < L, d s * R ^ s`. -/
@[expose]
def baseSum (R : ℕ) (d : ℕ → ℕ) (L : ℕ) : ℕ :=
  ∑ s ∈ Finset.range L, d s * R ^ s

lemma baseSum_lt {R L : ℕ} {d : ℕ → ℕ} (hd : ∀ s < L, d s < R) :
    baseSum R d L < R ^ L := by
  induction L with
  | zero => simp [baseSum]
  | succ L ih =>
    simp only [baseSum, Finset.sum_range_succ, pow_succ]
    have h1 : baseSum R d L < R ^ L := ih fun s hs => hd s (Nat.lt_succ_of_lt hs)
    have h2 : d L + 1 ≤ R := hd L (Nat.lt_succ_self L)
    calc
      baseSum R d L + d L * R ^ L < R ^ L + d L * R ^ L := Nat.add_lt_add_right h1 _
      _ = (d L + 1) * R ^ L := by ring
      _ ≤ R * R ^ L := Nat.mul_le_mul_right _ h2
      _ = R ^ L * R := by ring

lemma baseSum_digit {R L : ℕ} (hR : 0 < R) {d : ℕ → ℕ} (hd : ∀ s < L, d s < R)
    {s : ℕ} (hs : s < L) :
    (baseSum R d L / R ^ s) % R = d s := by
  have hsplit :
      baseSum R d L =
        baseSum R d s + d s * R ^ s + ∑ j ∈ Finset.Ico (s + 1) L, d j * R ^ j := by
    simp only [baseSum]
    have h1 : Finset.range L = Finset.range (s + 1) ∪ Finset.Ico (s + 1) L := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Ico (s + 1) L) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
  have hdvd : R ^ (s + 1) ∣ ∑ j ∈ Finset.Ico (s + 1) L, d j * R ^ j := by
    refine Finset.dvd_sum fun j hj => ?_
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow R (Finset.mem_Ico.mp hj).1) _
  obtain ⟨Q, hQ⟩ := hdvd
  have hlow : baseSum R d s < R ^ s := baseSum_lt fun j hj => hd j (lt_trans hj hs)
  have htot : baseSum R d L = baseSum R d s + R ^ s * (d s + R * Q) := by
    rw [hsplit, hQ, pow_succ]; ring
  rw [htot, Nat.add_mul_div_left _ _ (Nat.pow_pos hR), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd s hs)]

lemma baseSum_inj {R L : ℕ} (hR : 0 < R) {d₁ d₂ : ℕ → ℕ}
    (h₁ : ∀ s < L, d₁ s < R) (h₂ : ∀ s < L, d₂ s < R)
    (heq : baseSum R d₁ L = baseSum R d₂ L) :
    ∀ s < L, d₁ s = d₂ s := fun s hs => by
  rw [← baseSum_digit hR h₁ hs, heq, baseSum_digit hR h₂ hs]

lemma geom_eq_baseSum {R L G : ℕ} (hR : 2 ≤ R) (hG : (R - 1) * G + 1 = R ^ L) :
    G = baseSum R (fun _ => 1) L := by
  have hsum : ∀ n, (R - 1) * baseSum R (fun _ => 1) n + 1 = R ^ n := by
    intro n
    induction n with
    | zero => simp [baseSum]
    | succ n ih =>
      simp only [baseSum, Finset.sum_range_succ, one_mul, mul_add]
      have hsub : (R - 1) * R ^ n + R ^ n = R ^ (n + 1) := by
        have h1 : (R - 1) * R ^ n + 1 * R ^ n = (R - 1 + 1) * R ^ n := (add_mul _ _ _).symm
        have h2 : R - 1 + 1 = R := by omega
        rw [one_mul, h2] at h1
        rw [h1, pow_succ, mul_comm]
      have ih' : (R - 1) * (∑ s ∈ Finset.range n, R ^ s) + 1 = R ^ n := by
        simpa [baseSum] using ih
      omega
  have hL := hsum L
  have hmul : (R - 1) * G = (R - 1) * baseSum R (fun _ => 1) L := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

private lemma testBit_add_mul_two_pow {a b k : ℕ} (ha : a < 2 ^ k) (i : ℕ) :
    (a + 2 ^ k * b).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hik
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hik)]
    have hdiv : (a + 2 ^ k * b) / 2 ^ i = a / 2 ^ i + 2 ^ (k - i) * b := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have h2dvd : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
    obtain ⟨m, hm⟩ := h2dvd
    rw [hdiv, hm, mul_assoc, Nat.add_mul_mod_self_left]
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hki : k ≤ i := not_lt.mp hik
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add, Nat.add_sub_of_le hki]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
      Nat.div_eq_of_lt ha, zero_add]

private lemma testBit_two_pow_sub_one (h r : ℕ) :
    (2 ^ h - 1).testBit r = decide (r < h) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hrh : r < h
  · simp only [hrh, decide_true]
    have hpow : 2 ^ h = 2 ^ r * 2 ^ (h - r) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hrh)]
    have hpos : 0 < 2 ^ (h - r) := Nat.two_pow_pos _
    have hdiv : (2 ^ h - 1) / 2 ^ r = 2 ^ (h - r) - 1 := by
      have hdecomp : 2 ^ h - 1 = (2 ^ r - 1) + 2 ^ r * (2 ^ (h - r) - 1) := by
        have h1 : 1 ≤ 2 ^ r := Nat.two_pow_pos r
        have h2 : 1 ≤ 2 ^ (h - r) := hpos
        zify [h1, h2, Nat.two_pow_pos h]
        have hp : (2 : ℤ) ^ h = (2 : ℤ) ^ r * (2 : ℤ) ^ (h - r) := by exact_mod_cast hpow
        linarith
      rw [hdecomp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r),
        Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos r) Nat.zero_lt_one), zero_add]
    rw [hdiv]
    have h2dvd : 2 ∣ 2 ^ (h - r) := dvd_pow_self 2 (by omega)
    obtain ⟨m, hm⟩ := h2dvd
    have hm_pos : 0 < m := by omega
    have : (2 ^ (h - r) - 1) % 2 = 1 := by omega
    simp [this]
  · simp only [hrh, decide_false]
    have hle : 2 ^ h ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hrh)
    have hlt : 2 ^ h - 1 < 2 ^ r :=
      lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos h) Nat.zero_lt_one) hle
    rw [Nat.div_eq_of_lt hlt]
    simp

private lemma testBit_baseSum_pow2 {B L : ℕ} (hB : 0 < B) {d : ℕ → ℕ}
    (hd : ∀ s < L, d s < 2 ^ B) (i : ℕ) :
    (baseSum (2 ^ B) d L).testBit i = if i / B < L then (d (i / B)).testBit (i % B) else false := by
  induction L generalizing i with
  | zero => simp [baseSum]
  | succ L ih =>
    have hlow : baseSum (2 ^ B) d L < 2 ^ (B * L) := by
      rw [pow_mul]
      exact baseSum_lt fun s hs => hd s (Nat.lt_succ_of_lt hs)
    have hsum : baseSum (2 ^ B) d (L + 1) = baseSum (2 ^ B) d L + 2 ^ (B * L) * d L := by
      simp only [baseSum, Finset.sum_range_succ, pow_mul, mul_comm (d L)]
    rw [hsum, testBit_add_mul_two_pow hlow i]
    by_cases hlt : i < B * L
    · have hq : i / B < L := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt)
      simp only [hlt, ↓reduceIte, Nat.lt_succ_of_lt hq]
      rw [ih (fun s hs => hd s (Nat.lt_succ_of_lt hs)) i]
      simp [hq]
    · simp only [hlt, ↓reduceIte]
      have hge : B * L ≤ i := not_lt.mp hlt
      have hq_ge : L ≤ i / B := by
        rw [Nat.le_div_iff_mul_le hB]; simpa [mul_comm] using hge
      by_cases hq_eq : i / B = L
      · have hrem : i - B * L = i % B := by
          have := Nat.div_add_mod i B
          rw [hq_eq] at this
          omega
        simp [hq_eq, hrem]
      · have hnot : ¬ (i / B < L + 1) := by omega
        have hbig : B ≤ i - B * L := by
          have h1 : L + 1 ≤ i / B := by omega
          have h2 : B * (L + 1) ≤ B * (i / B) := Nat.mul_le_mul_left B h1
          have h3 := Nat.div_add_mod i B
          have h4 : B * (L + 1) = B * L + B := by ring
          omega
        have hlt_dL : d L < 2 ^ (i - B * L) :=
          lt_of_lt_of_le (hd L (Nat.lt_succ_self L)) (Nat.pow_le_pow_right (by norm_num) hbig)
        simp only [hnot, ↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt_dL]
        simp

private lemma eq_baseSum_of_lt_pow {B L X : ℕ} (hB : 0 < B) (hX : X < (2 ^ B) ^ L) :
    X = baseSum (2 ^ B) (fun s => (X / (2 ^ B) ^ s) % 2 ^ B) L := by
  have hd : ∀ s < L, (X / (2 ^ B) ^ s) % 2 ^ B < 2 ^ B :=
    fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos B)
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_baseSum_pow2 hB hd i]
  by_cases hq : i / B < L
  · simp only [hq, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have h1 : X / (2 ^ B) ^ (i / B) % 2 ^ B / 2 ^ (i % B) % 2 = X / 2 ^ i % 2 := by
      set q := i / B
      set r := i % B
      have hr : r < B := Nat.mod_lt i hB
      have hi : B * q + r = i := Nat.div_add_mod i B
      set Y := X / (2 ^ B) ^ q
      have hY : Y = Y % 2 ^ B + 2 ^ B * (Y / 2 ^ B) := (Nat.mod_add_div Y (2 ^ B)).symm
      have hpow : 2 ^ B = 2 ^ r * 2 ^ (B - r) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hr)]
      have hdiv1 : Y / 2 ^ r = (Y % 2 ^ B) / 2 ^ r + 2 ^ (B - r) * (Y / 2 ^ B) := by
        have hY' : Y = Y % 2 ^ B + 2 ^ r * (2 ^ (B - r) * (Y / 2 ^ B)) := by
          rw [← mul_assoc, ← hpow]; exact hY
        conv_lhs => rw [hY']
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos r)]
      have h2dvd : 2 ∣ 2 ^ (B - r) := dvd_pow_self 2 (by omega)
      obtain ⟨m, hm⟩ := h2dvd
      have hmod1 : (Y / 2 ^ r) % 2 = ((Y % 2 ^ B) / 2 ^ r) % 2 := by
        rw [hdiv1, hm, mul_assoc, Nat.add_mul_mod_self_left]
      have hdiv2 : Y / 2 ^ r = X / 2 ^ i := by
        simp only [Y, Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add, hi]
      rw [← hmod1, hdiv2]
    rw [h1]
  · simp only [hq, ↓reduceIte]
    have hBL : B * L ≤ i := by
      have h1 : L ≤ i / B := not_lt.mp hq
      have h2 : B * L ≤ B * (i / B) := Nat.mul_le_mul_left B h1
      have h3 := Nat.div_add_mod i B
      omega
    have hXlt : X < 2 ^ i :=
      lt_of_lt_of_le (by rwa [← pow_mul] at hX) (Nat.pow_le_pow_right (by norm_num) hBL)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hXlt]
    simp

private lemma lt_pow_of_bitSub {X Y M : ℕ} (hsub : BitSub X Y) (hY : Y < 2 ^ M) : X < 2 ^ M := by
  by_contra hge
  have hle : 2 ^ M ≤ X := not_lt.mp hge
  have hne : X / 2 ^ M ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨(Nat.two_pow_pos M).ne', hle⟩
  obtain ⟨j, hj⟩ : ∃ j, (X / 2 ^ M).testBit j = true := by
    by_contra hall
    push Not at hall
    have h0 : X / 2 ^ M = 0 := Nat.eq_of_testBit_eq fun j => by
      cases h : (X / 2 ^ M).testBit j
      · simp
      · exact absurd h (hall j)
    exact hne h0
  have hXbit : X.testBit (M + j) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hj ⊢
    rwa [pow_add, ← Nat.div_div_eq_div_mul]
  have hYbit : Y.testBit (M + j) = true := hsub (M + j) hXbit
  have hYlt : Y < 2 ^ (M + j) :=
    lt_of_lt_of_le hY (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right M j))
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hYlt] at hYbit
  simp at hYbit

lemma bitSub_geom_iff {b₀ h L E : ℕ} (hb₀ : 1 ≤ b₀) (hh : 1 ≤ h) :
    BitSub E (baseSum (2 ^ (b₀ + h)) (fun _ => 1) L) ↔
      ∃ e : ℕ → ℕ, (∀ s < L, e s ≤ 1) ∧ E = baseSum (2 ^ (b₀ + h)) e L := by
  set B := b₀ + h
  have hB : 0 < B := by omega
  have h1lt : (1 : ℕ) < 2 ^ B := Nat.one_lt_two_pow (by omega)
  constructor
  · intro hsub
    have hGlt : baseSum (2 ^ B) (fun _ => 1) L < 2 ^ (B * L) := by
      rw [pow_mul]; exact baseSum_lt fun _ _ => h1lt
    have hElt : E < (2 ^ B) ^ L := by
      rw [← pow_mul]; exact lt_pow_of_bitSub hsub hGlt
    let e : ℕ → ℕ := fun s => (E / (2 ^ B) ^ s) % 2 ^ B
    have hEeq : E = baseSum (2 ^ B) e L := eq_baseSum_of_lt_pow hB hElt
    refine ⟨e, fun s hs => ?_, hEeq⟩
    have he_lt : e s < 2 ^ B := Nat.mod_lt _ (Nat.two_pow_pos B)
    have hbit0 : ∀ r, 1 ≤ r → (e s).testBit r = false := by
      intro r hr
      by_cases hrB : r < B
      · cases htr : (e s).testBit r with
        | false => rfl
        | true =>
          have hEbit : E.testBit (B * s + r) = true := by
            rw [hEeq, testBit_baseSum_pow2 hB (fun s' _ => Nat.mod_lt _ (Nat.two_pow_pos B))]
            have hq : (B * s + r) / B = s := by
              rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hrB, add_zero]
            have hrem : (B * s + r) % B = r := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrB]
            simp only [hq, hs, ↓reduceIte, hrem]
            exact htr
          have hGbit := hsub (B * s + r) hEbit
          rw [testBit_baseSum_pow2 hB (fun _ _ => h1lt)] at hGbit
          have hq : (B * s + r) / B = s := by
            rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hrB, add_zero]
          have hrem : (B * s + r) % B = r := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrB]
          simp only [hq, hs, ↓reduceIte, hrem] at hGbit
          have h1bit : (1 : ℕ).testBit r = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]
            simp
          rw [h1bit] at hGbit
          exact Bool.noConfusion hGbit
      · have hlt_r : e s < 2 ^ r :=
          lt_of_lt_of_le he_lt (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hrB))
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt_r]
        simp
    have hlt2 : e s < 2 := by
      by_contra hge
      have hne : e s / 2 ≠ 0 := by omega
      obtain ⟨j, hj⟩ : ∃ j, (e s / 2).testBit j = true := by
        by_contra hall; push Not at hall
        exact hne (Nat.eq_of_testBit_eq fun j => by
          cases h : (e s / 2).testBit j <;> simp_all)
      have := hbit0 (j + 1) (by omega)
      rw [Nat.testBit_succ, hj] at this
      exact Bool.noConfusion this
    omega
  · rintro ⟨e, he, rfl⟩ i hi
    have helt : ∀ s < L, e s < 2 ^ B := fun s hs => lt_of_le_of_lt (he s hs) h1lt
    rw [testBit_baseSum_pow2 hB helt] at hi
    rw [testBit_baseSum_pow2 hB (fun _ _ => h1lt)]
    split_ifs at hi with hq
    simp only [hq, ↓reduceIte]
    have h1 : e (i / B) ≤ 1 := he (i / B) hq
    have hrem0 : i % B = 0 := by
      by_contra hne
      have hlt2 : e (i / B) < 2 ^ (i % B) :=
        lt_of_le_of_lt h1 (Nat.one_lt_two_pow hne)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt2] at hi
      simp at hi
    simp [hrem0]

lemma bitSub_mask_iff {b₀ h L X : ℕ} (hb₀ : 1 ≤ b₀) (hh : 1 ≤ h)
    {e : ℕ → ℕ} (he : ∀ s < L, e s ≤ 1) :
    BitSub X ((2 ^ h - 1) * baseSum (2 ^ (b₀ + h)) e L) ↔
      ∃ x : ℕ → ℕ, (∀ s < L, x s < 2 ^ h ∧ (e s = 0 → x s = 0)) ∧
        X = baseSum (2 ^ (b₀ + h)) x L := by
  set B := b₀ + h
  have hB : 0 < B := by omega
  have hH_lt_R : 2 ^ h < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmask_eq : (2 ^ h - 1) * baseSum (2 ^ B) e L =
      baseSum (2 ^ B) (fun s => (2 ^ h - 1) * e s) L := by
    simp only [baseSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hmd : ∀ s < L, (2 ^ h - 1) * e s < 2 ^ B := fun s hs => by
    have h1 : (2 ^ h - 1) * e s ≤ 2 ^ h - 1 := by
      have := Nat.mul_le_mul_left (2 ^ h - 1) (he s hs); simpa using this
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos h) Nat.zero_lt_one)
      (le_of_lt hH_lt_R))
  rw [hmask_eq]
  constructor
  · intro hsub
    have hMlt : baseSum (2 ^ B) (fun s => (2 ^ h - 1) * e s) L < 2 ^ (B * L) := by
      rw [pow_mul]; exact baseSum_lt hmd
    have hXlt : X < (2 ^ B) ^ L := by
      rw [← pow_mul]; exact lt_pow_of_bitSub hsub hMlt
    let x : ℕ → ℕ := fun s => (X / (2 ^ B) ^ s) % 2 ^ B
    have hXeq : X = baseSum (2 ^ B) x L := eq_baseSum_of_lt_pow hB hXlt
    refine ⟨x, fun s hs => ?_, hXeq⟩
    have hx_ltB : x s < 2 ^ B := Nat.mod_lt _ (Nat.two_pow_pos B)
    have hbit_of_sub : ∀ r < B, (x s).testBit r = true → ((2 ^ h - 1) * e s).testBit r = true := by
      intro r hr htr
      have hXbit : X.testBit (B * s + r) = true := by
        rw [hXeq, testBit_baseSum_pow2 hB (fun s' _ => Nat.mod_lt _ (Nat.two_pow_pos B))]
        have hq : (B * s + r) / B = s := by
          rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hr, add_zero]
        have hrem : (B * s + r) % B = r := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        simp only [hq, hs, ↓reduceIte, hrem]
        exact htr
      have hMbit := hsub (B * s + r) hXbit
      rw [testBit_baseSum_pow2 hB hmd] at hMbit
      have hq : (B * s + r) / B = s := by
        rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hr, add_zero]
      have hrem : (B * s + r) % B = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simpa [hq, hs, hrem] using hMbit
    constructor
    · refine lt_pow_of_bitSub (Y := 2 ^ h - 1) (fun r hr => ?_)
        (Nat.sub_lt (Nat.two_pow_pos h) Nat.zero_lt_one)
      by_cases hrB : r < B
      · have hm := hbit_of_sub r hrB hr
        have hle := he s hs
        interval_cases (e s)
        · simp at hm
        · simpa using hm
      · have hlt_r : x s < 2 ^ r :=
          lt_of_lt_of_le hx_ltB (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hrB))
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt_r] at hr
        simp at hr
    · intro he0
      refine Nat.eq_of_testBit_eq fun r => ?_
      simp only [Nat.zero_testBit]
      cases hr : (x s).testBit r with
      | false => rfl
      | true =>
        by_cases hrB : r < B
        · have hm := hbit_of_sub r hrB hr
          simp [he0] at hm
        · have hlt_r : x s < 2 ^ r :=
            lt_of_lt_of_le hx_ltB (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hrB))
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt_r] at hr
          simp at hr
  · rintro ⟨x, hx, rfl⟩ i hi
    have hxB : ∀ s < L, x s < 2 ^ B := fun s hs => lt_trans (hx s hs).1 hH_lt_R
    rw [testBit_baseSum_pow2 hB hxB] at hi
    rw [testBit_baseSum_pow2 hB hmd]
    split_ifs at hi with hq
    simp only [hq, ↓reduceIte]
    have hne0 : e (i / B) ≠ 0 := by
      intro he0
      have hx0 := (hx (i / B) hq).2 he0
      simp [hx0] at hi
    have he1 : e (i / B) = 1 := by have := he (i / B) hq; omega
    have hrh : i % B < h := by
      by_contra hge
      have hlt : x (i / B) < 2 ^ (i % B) :=
        lt_of_lt_of_le (hx (i / B) hq).1 (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge))
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt] at hi
      simp at hi
    rw [he1, mul_one, testBit_two_pow_sub_one]
    simp [hrh]

theorem baseSum_eq_sum (R : ℕ) (d : ℕ → ℕ) (L : ℕ) :
    baseSum R d L = ∑ s ∈ Finset.range L, d s * R ^ s := rfl

theorem baseSum_zero (R : ℕ) (d : ℕ → ℕ) : baseSum R d 0 = 0 := by simp [baseSum]

theorem baseSum_succ (R : ℕ) (d : ℕ → ℕ) (L : ℕ) :
    baseSum R d (L + 1) = baseSum R d L + d L * R ^ L := by
  simp [baseSum, Finset.sum_range_succ]

theorem IntCoeff.toInt_false (n : ℕ) : IntCoeff.toInt (false, n) = (n : ℤ) := rfl

theorem IntCoeff.toInt_true (n : ℕ) : IntCoeff.toInt (true, n) = -(n : ℤ) := rfl

theorem evalMonom_cons (i : ℕ) (m : List ℕ) (v : ℕ → ℕ) :
    evalMonom (i :: m) v = (v i : ℤ) * evalMonom m v := rfl

theorem evalSparse_eq_sum (Q : SparsePoly) (v : ℕ → ℕ) :
    evalSparse Q v = (Q.map fun t => t.1.toInt * evalMonom t.2 v).sum := rfl

theorem evalSparse_cons (t : IntCoeff × List ℕ) (Q : SparsePoly) (v : ℕ → ℕ) :
    evalSparse (t :: Q) v = t.1.toInt * evalMonom t.2 v + evalSparse Q v := rfl

theorem spNeg_eq_map (Q : SparsePoly) : spNeg Q = Q.map fun t => (t.1.neg, t.2) := rfl

end Papers.arxiv_2509_24024
