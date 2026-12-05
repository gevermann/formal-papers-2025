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

public import Papers.arxiv_2504_11804.GeneralizedSuzuki
public import Papers.arxiv_2504_11804.LogSignature

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Basic MST3 Encryption Scheme on Generalized Suzuki 2-Groups and Sequential Recovery Attack

This module formalizes the baseline MST3 scheme over $A_{2m}(n, \theta)$ (originally from [13] and
reviewed in Gennady Khalimov and Yevgen Kotukh, *Advanced MST3 Encryption scheme based on
generalized Suzuki 2-groups*, `arXiv:2504.11804`, Section *BASIC APPROACH*, Steps 1–9), together
with its coordinate-decoupling sequential key-recovery attack of complexity $(l/2) q = m q$.

## Main definitions

* `Papers.arxiv_2504_11804.shiftMap`: the coordinate shift
  `S(a₁, ..., a_{2m}) ↦ S(0, ..., 0, a₁, ..., a_m)` of Step 4.
* `Papers.arxiv_2504_11804.BasicKeyPair`: key generation data (`β_k`, `α_k`, chaining elements
  `t_{i(k)}`, and blinded covers `γ_k`) of Steps 1–5.
* `Papers.arxiv_2504_11804.basicEncrypt`, `Papers.arxiv_2504_11804.basicDecryptKeys`,
  `Papers.arxiv_2504_11804.basicDecrypt`: encryption (Step 6) and iterative decryption
  (Steps 7–9) for messages in the abelian normal subgroup $G_{m+1}$.
* `Papers.arxiv_2504_11804.basicSequentialAttack`: sequential brute-force key-recovery attack
  using only the public covers `α_k` and ciphertext component `y₁`.

## Main results

* `Papers.arxiv_2504_11804.shiftMap_isHom_iff` and
  `Papers.arxiv_2504_11804.shiftMap_not_mul_of_two_le`: Formalization Note result showing that
  `shiftMap` is a group homomorphism if and only if $m \le 1$ ($l \le 2$), failing for every
  $m \ge 2$ over any nontrivial ring.
* `Papers.arxiv_2504_11804.basicDecrypt_correct`: exact recovery of both randomness `idx` and
  plaintext `x ∈ G_{m+1}` despite `shiftMap` not being a homomorphism for $m \ge 2$.
* `Papers.arxiv_2504_11804.basic_peeled_coord_eq`: coordinate-decoupling invariance showing that
  the $k$-th coordinate of the peeled ciphertext $y_1^{(k)}$ equals $(\alpha_k'(R_k))_k$ and is
  completely independent of $R_{k+1}, \dots, R_m$ and the message $x$.
* `Papers.arxiv_2504_11804.basicSequentialAttack_correct` and
  `Papers.arxiv_2504_11804.basicSequentialAttack_totalQueries`: correctness and exact query
  complexity $m \cdot |R| = (l/2) q$ of the sequential attack.
-/

public section

namespace Papers.arxiv_2504_11804

open GenSuzuki

section ShiftMap

variable {R : Type*} [CommRing R] {m : ℕ} {θ : R →+* R}

/-- The coordinate shift map of Step 4 (`arXiv:2504.11804`, *BASIC APPROACH*):
`f(S(a₁, ..., a_{2m})) = S(0, ..., 0, a₁, ..., a_m)`. -/
@[expose]
public def shiftMap (a : GenSuzuki R (2 * m) θ) : GenSuzuki R (2 * m) θ :=
  ⟨fun i => if hi : m ≤ i.1 then a.coords ⟨i.1 - m, by omega⟩ else 0⟩

/-- Coordinate evaluation of `shiftMap`. -/
@[simp]
public theorem shiftMap_coords (a : GenSuzuki R (2 * m) θ) (i : Fin (2 * m)) :
    (shiftMap a).coords i = if hi : m ≤ i.1 then a.coords ⟨i.1 - m, by omega⟩ else 0 := rfl

/-- `shiftMap` always lands in the lower-half abelian normal subgroup `filtrationSubgroup m`. -/
public theorem shiftMap_mem_filtration (a : GenSuzuki R (2 * m) θ) :
    shiftMap a ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m := by
  rw [mem_filtrationSubgroup_iff]
  intro j hj
  have hnm : ¬ m ≤ j.1 := by omega
  simp [shiftMap, hnm]

/-- For `m ≤ 1` ($l \le 2$), `shiftMap` is a group homomorphism. -/
public theorem shiftMap_mul_of_le_one (hm : m ≤ 1) (a b : GenSuzuki R (2 * m) θ) :
    shiftMap (a * b) = shiftMap a * shiftMap b := by
  ext i
  rw [mul_coords_of_mem_filtration_half (le_refl (2 * m))
    (shiftMap_mem_filtration a) (shiftMap_mem_filtration b)]
  by_cases hi : m ≤ i.1
  · simp only [shiftMap_coords, hi, ↓reduceDIte]
    have h0 : i.1 - m = 0 := by omega
    have hfin : (⟨i.1 - m, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := by
      ext
      exact h0
    rw [hfin, mul_coords]
    simp
  · simp [shiftMap_coords, hi]

/-- Formalization Note counterexample (`arXiv:2504.11804`, *BASIC APPROACH*, Step 4): for every
`m ≥ 2` ($l = 2m \ge 4$) and any nontrivial ring `R`, `shiftMap` is *not* a group homomorphism,
because `S(1, 0, ...) * S(1, 0, ...)` has nonzero second coordinate `θ(1) · 1 = 1` whereas
`f(S(1, 0, ...)) * f(S(1, 0, ...))` has zero `(m + 2)`-th coordinate. -/
public theorem shiftMap_not_mul_of_two_le [Nontrivial R] (hm : 2 ≤ m) :
    ∃ a b : GenSuzuki R (2 * m) θ, shiftMap (a * b) ≠ shiftMap a * shiftMap b := by
  classical
  let a : GenSuzuki R (2 * m) θ := coordEmbed ⟨0, by omega⟩ (1 : R)
  refine ⟨a, a, ?_⟩
  intro heq
  have hcoord := congrArg (fun g => g.coords ⟨m + 1, by omega⟩) heq
  rw [mul_coords_of_mem_filtration_half (le_refl (2 * m))
    (shiftMap_mem_filtration a) (shiftMap_mem_filtration a)] at hcoord
  have hm1 : m ≤ m + 1 := Nat.le_succ m
  simp only [shiftMap_coords, hm1, ↓reduceDIte] at hcoord
  have hidx : (⟨m + 1 - m, by omega⟩ : Fin (2 * m)) = ⟨1, by omega⟩ := by
    ext; dsimp only; omega
  rw [hidx] at hcoord
  have hLHS : (a * a).coords ⟨1, by omega⟩ = 1 := by
    rw [mul_coords]
    have h01 : (⟨1, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ := by
      intro h
      have hv : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    have ha1 : a.coords ⟨1, by omega⟩ = 0 := by
      simp [a, coordEmbed_coords, h01]
    rw [ha1, zero_add, zero_add, Fin.sum_univ_one]
    simp [a, coordEmbed_coords]
  have hRHS : a.coords ⟨1, by omega⟩ + a.coords ⟨1, by omega⟩ = 0 := by
    have h01 : (⟨1, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ := by
      intro h
      have hv : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    simp [a, coordEmbed_coords, h01]
  rw [hLHS, hRHS] at hcoord
  exact one_ne_zero hcoord

/-- Sharp characterization: `shiftMap` is multiplicative if and only if `m ≤ 1` (for any nontrivial
commutative ring `R`). -/
public theorem shiftMap_isHom_iff [Nontrivial R] :
    (∀ a b : GenSuzuki R (2 * m) θ, shiftMap (a * b) = shiftMap a * shiftMap b) ↔ m ≤ 1 := by
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    rcases shiftMap_not_mul_of_two_le (R := R) (θ := θ) hgt with ⟨a, b, hne⟩
    exact hne (h a b)
  · intro hm a b
    exact shiftMap_mul_of_le_one hm a b

end ShiftMap

section BasicMST3

/-- Key pair for the basic MST3 encryption scheme on $A_{2m}(R, \theta)$
(`arXiv:2504.11804`, *BASIC APPROACH*, Steps 1–5). -/
public structure BasicKeyPair (R : Type*) [CommRing R] (m : ℕ) (θ : R →+* R) where
  /-- Tame additive logarithmic signatures `β_k` for `k ∈ Fin m`, placed at coordinate `m + k`. -/
  beta : Fin m → TameAddLogSignature R
  /-- Upper-half cover coordinates `a^{(1)}_{i, j, (k)}` placed at coordinate `k`. -/
  alphaFirst : (k : Fin m) → (i : Fin (beta k).len) → Fin ((beta k).blockSize i) → R
  /-- Lower-half cover coordinates `a^{(2)}_{i, j, (k)}` placed at coordinate `m + k`. -/
  alphaSecond : (k : Fin m) → (i : Fin (beta k).len) → Fin ((beta k).blockSize i) → R
  /-- Chaining elements `t_{0(k)}, ..., t_{s(k)} ∈ A_{2m}(R, θ)`. -/
  t : (k : Fin m) → Fin ((beta k).len + 1) → GenSuzuki R (2 * m) θ
  /-- Inter-block chaining relation `t_{s(v)} = t_{0(v+1)}` (Step 3). -/
  chain : ∀ (k : ℕ) (hk : k + 1 < m),
    t ⟨k, by omega⟩ (Fin.last _) = t ⟨k + 1, hk⟩ 0

/-- Ciphertext `(y₁, y₂)` of the basic MST3 encryption scheme (Step 6). -/
@[ext]
public structure BasicCiphertext (R : Type*) [Semiring R] (m : ℕ) (θ : R →+* R) where
  /-- First ciphertext component `y₁ = α'(R) * x`. -/
  y₁ : GenSuzuki R (2 * m) θ
  /-- Second ciphertext component `y₂ = γ'(R)`. -/
  y₂ : GenSuzuki R (2 * m) θ

variable {R : Type*} [CommRing R] {m : ℕ} {θ : R →+* R}

namespace BasicKeyPair

/-- Joint randomness multi-index `R = (R₁, ..., R_m)` for a `BasicKeyPair`. -/
public abbrev KeyIndex (key : BasicKeyPair R m θ) : Type :=
  (k : Fin m) → (key.beta k).toAddCover.Index

/-- Single cover entry `(a_{i, j})_k = S(0, ..., a^{(1)} at k, ..., a^{(2)} at m + k, ..., 0)`
of Step 2. -/
@[expose]
public def alphaEntry (key : BasicKeyPair R m θ) (k : Fin m)
    (i : Fin (key.beta k).len) (j : Fin ((key.beta k).blockSize i)) :
    GenSuzuki R (2 * m) θ :=
  ⟨fun v =>
    if v.1 = k.1 then key.alphaFirst k i j
    else if v.1 = m + k.1 then key.alphaSecond k i j
    else 0⟩

/-- The public random cover `α_k` (Step 2). -/
@[expose]
public def alphaCover (key : BasicKeyPair R m θ) (k : Fin m) :
    Cover (GenSuzuki R (2 * m) θ) where
  len := (key.beta k).len
  blockSize := (key.beta k).blockSize
  entry := key.alphaEntry k

/-- Single embedded logarithmic-signature entry `(b_{i, j})_k = S(0, ..., b_{i,j} at m+k, ..., 0)`
of Step 1. -/
@[expose]
public def betaEntry (key : BasicKeyPair R m θ) (k : Fin m)
    (i : Fin (key.beta k).len) (j : Fin ((key.beta k).blockSize i)) :
    GenSuzuki R (2 * m) θ :=
  coordEmbed ⟨m + k.1, by omega⟩ ((key.beta k).entry i j)

/-- The public blinded cover `γ_k` with entries `t_{i-1}⁻¹ * f((a_{i,j})_k) * (b_{i,j})_k * t_i`
(Step 5). -/
@[expose]
public def gammaCover (key : BasicKeyPair R m θ) (k : Fin m) :
    Cover (GenSuzuki R (2 * m) θ) where
  len := (key.beta k).len
  blockSize := (key.beta k).blockSize
  entry i j :=
    (key.t k i.castSucc)⁻¹ *
      (shiftMap (key.alphaEntry k i j) * key.betaEntry k i j) *
      key.t k i.succ

/-- Suffix product `∏_{w = k₀}^{m-1} α_w'(R_w)`. -/
@[expose]
public def evalAlphaFrom (key : BasicKeyPair R m θ) (k₀ : ℕ) (idx : key.KeyIndex) :
    GenSuzuki R (2 * m) θ :=
  (((List.finRange m).drop k₀).map fun k => (key.alphaCover k).eval (idx k)).prod

/-- Full cover product `α'(R) = ∏_{w=0}^{m-1} α_w'(R_w)`. -/
@[expose]
public def evalAlphaAll (key : BasicKeyPair R m θ) (idx : key.KeyIndex) :
    GenSuzuki R (2 * m) θ :=
  key.evalAlphaFrom 0 idx

/-- Suffix product `∏_{w = k₀}^{m-1} γ_w'(R_w)`. -/
@[expose]
public def evalGammaFrom (key : BasicKeyPair R m θ) (k₀ : ℕ) (idx : key.KeyIndex) :
    GenSuzuki R (2 * m) θ :=
  (((List.finRange m).drop k₀).map fun k => (key.gammaCover k).eval (idx k)).prod

/-- Full blinded cover product `γ'(R) = ∏_{w=0}^{m-1} γ_w'(R_w)`. -/
@[expose]
public def evalGammaAll (key : BasicKeyPair R m θ) (idx : key.KeyIndex) :
    GenSuzuki R (2 * m) θ :=
  key.evalGammaFrom 0 idx

/-- Every entry of `α_k` belongs to `filtrationSubgroup k.1` (all coordinates `< k` vanish). -/
public theorem alphaEntry_mem_filtration (key : BasicKeyPair R m θ) (k : Fin m)
    (i : Fin (key.beta k).len) (j : Fin ((key.beta k).blockSize i)) :
    key.alphaEntry k i j ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) k.1 := by
  rw [mem_filtrationSubgroup_iff]
  intro v hv
  have h1 : v.1 ≠ k.1 := by omega
  have h2 : v.1 ≠ m + k.1 := by omega
  simp [alphaEntry, h1, h2]

/-- Every block evaluation `α_k'(R_k)` belongs to `filtrationSubgroup k.1`, and its `k`-th
coordinate equals `∑ᵢ a^{(1)}_{i, jᵢ, (k)}`. -/
public theorem alphaCover_eval_mem_filtration_and_coord (key : BasicKeyPair R m θ)
    (k : Fin m) (idx_k : (key.beta k).toAddCover.Index) :
    (key.alphaCover k).eval idx_k ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) k.1 ∧
    ((key.alphaCover k).eval idx_k).coords ⟨k.1, by omega⟩ =
      ∑ i : Fin (key.beta k).len, key.alphaFirst k i (idx_k i) := by
  have hlist : ∀ L : List (GenSuzuki R (2 * m) θ),
      (∀ g ∈ L, g ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) k.1) →
      L.prod ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) k.1 ∧
      L.prod.coords ⟨k.1, by omega⟩ = (L.map fun g => g.coords ⟨k.1, by omega⟩).sum := by
    intro L hL
    induction L with
    | nil => exact ⟨(filtrationSubgroup k.1).one_mem, rfl⟩
    | cons hd tl ih =>
      have hhd := hL hd (List.mem_cons_self ..)
      have htl := ih (fun g hg => hL g (List.mem_cons_of_mem hd hg))
      constructor
      · exact (filtrationSubgroup k.1).mul_mem hhd htl.1
      · have hm := (mul_coords_of_vanish_below (a := hd) (b := tl.prod) (k := k.1)
          (mem_filtrationSubgroup_iff.mp htl.1)).2 (by omega)
        rw [List.prod_cons, hm, htl.2, List.map_cons, List.sum_cons]
  have hmem : ∀ g ∈ List.ofFn (fun i => key.alphaEntry k i (idx_k i)),
      g ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) k.1 := by
    intro g hg
    rw [List.mem_ofFn] at hg
    rcases hg with ⟨i, rfl⟩
    exact key.alphaEntry_mem_filtration k i (idx_k i)
  have hres := hlist _ hmem
  refine ⟨hres.1, ?_⟩
  change (List.ofFn fun i => key.alphaEntry k i (idx_k i)).prod.coords ⟨k.1, by omega⟩ = _
  rw [hres.2, List.map_ofFn, Fin.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [alphaEntry]

/-- Every suffix `evalAlphaFrom k₀ idx` belongs to `filtrationSubgroup k₀`. -/
public theorem evalAlphaFrom_mem_filtration (key : BasicKeyPair R m θ)
    (k₀ : ℕ) (idx : key.KeyIndex) :
    key.evalAlphaFrom k₀ idx ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) k₀ := by
  unfold evalAlphaFrom
  have hsub : ∀ L : List (Fin m), (∀ k ∈ L, k₀ ≤ k.1) →
      (L.map fun k => (key.alphaCover k).eval (idx k)).prod ∈
        filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) k₀ := by
    intro L hL
    induction L with
    | nil => exact (filtrationSubgroup k₀).one_mem
    | cons hd tl ih =>
      rw [List.map_cons, List.prod_cons]
      refine (filtrationSubgroup k₀).mul_mem ?_ (ih fun k hk => hL k (List.mem_cons_of_mem hd hk))
      have hhd := mem_filtrationSubgroup_iff.mp
        (key.alphaCover_eval_mem_filtration_and_coord hd (idx hd)).1
      rw [mem_filtrationSubgroup_iff]
      intro j hj
      exact hhd j (lt_of_lt_of_le hj (hL hd (List.mem_cons_self ..)))
  refine hsub _ ?_
  intro k hk
  rw [List.mem_iff_getElem] at hk
  rcases hk with ⟨i, hi, hk_eq⟩
  have hk_val : k.1 = k₀ + i := by
    rw [← hk_eq]
    simp
  omega

/-- Coordinate-decoupling invariance (*BASIC APPROACH*, sequential key-recovery attack):
for any `k₀ < m`, message `x ∈ G_{m+1}`, and randomness `idx`, coordinate `k₀` of the peeled
ciphertext `evalAlphaFrom k₀ idx * x` depends *only* on `idx ⟨k₀, _⟩` and equals
`((alphaCover ⟨k₀, _⟩).eval (idx ⟨k₀, _⟩)).coords ⟨k₀, _⟩`, completely independent of all later
random keys `idx k` (`k > k₀`) and of the plaintext `x`. -/
public theorem basic_peeled_coord_eq (key : BasicKeyPair R m θ) {k₀ : ℕ} (hk₀ : k₀ < m)
    (x : GenSuzuki R (2 * m) θ) (hx : x ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m)
    (idx : key.KeyIndex) :
    (key.evalAlphaFrom k₀ idx * x).coords ⟨k₀, by omega⟩ =
      ((key.alphaCover ⟨k₀, hk₀⟩).eval (idx ⟨k₀, hk₀⟩)).coords ⟨k₀, by omega⟩ := by
  have hdrop : (List.finRange m).drop k₀ =
      ⟨k₀, hk₀⟩ :: (List.finRange m).drop (k₀ + 1) := by
    rw [← List.cons_getElem_drop_succ (h := by simp [hk₀])]
    simp
  have hsplit : key.evalAlphaFrom k₀ idx =
      (key.alphaCover ⟨k₀, hk₀⟩).eval (idx ⟨k₀, hk₀⟩) * key.evalAlphaFrom (k₀ + 1) idx := by
    unfold evalAlphaFrom
    rw [hdrop, List.map_cons, List.prod_cons]
  rw [hsplit, mul_assoc]
  have hrest_mem : key.evalAlphaFrom (k₀ + 1) idx * x ∈
      filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) (k₀ + 1) := by
    refine (filtrationSubgroup (k₀ + 1)).mul_mem (key.evalAlphaFrom_mem_filtration (k₀ + 1) idx) ?_
    rw [mem_filtrationSubgroup_iff]
    intro j hj
    exact mem_filtrationSubgroup_iff.mp hx j (by omega)
  have hvan : ∀ j : Fin (2 * m), j.1 < k₀ + 1 →
      (key.evalAlphaFrom (k₀ + 1) idx * x).coords j = 0 :=
    mem_filtrationSubgroup_iff.mp hrest_mem
  exact (mul_coords_of_vanish_below (k := k₀ + 1) hvan).1 ⟨k₀, by omega⟩ (by dsimp only; omega)

/-- Telescoped lower-half product identity for `D^{(k₀)} = t_{0, k₀} * y₂^{(k₀)} * t_{s, m-1}⁻¹`:
every entry in the product lies in the abelian subgroup `G_{m+1}`, and coordinate `m + k₀` equals
`((alphaCover k₀).eval (idx k₀)).coords k₀ + (beta k₀).eval (idx k₀)`. -/
public theorem basic_D_coord_eq (key : BasicKeyPair R m θ) {k₀ : ℕ} (hk₀ : k₀ < m)
    (idx : key.KeyIndex) :
    (key.t ⟨k₀, hk₀⟩ 0 * key.evalGammaFrom k₀ idx *
      (key.t ⟨m - 1, by omega⟩ (Fin.last _))⁻¹).coords ⟨m + k₀, by omega⟩ =
      ((key.alphaCover ⟨k₀, hk₀⟩).eval (idx ⟨k₀, hk₀⟩)).coords ⟨k₀, by omega⟩ +
      (key.beta ⟨k₀, hk₀⟩).toAddCover.eval (idx ⟨k₀, hk₀⟩) := by
  have htele := suffix_chained_conj_cancel (G := GenSuzuki R (2 * m) θ) hk₀
    (fun k => (key.beta k).len) key.t
    (fun k i => shiftMap (key.alphaEntry k i (idx k i)) * key.betaEntry k i (idx k i))
    key.chain
  have hbody : key.t ⟨k₀, hk₀⟩ 0 * key.evalGammaFrom k₀ idx *
      (key.t ⟨m - 1, by omega⟩ (Fin.last _))⁻¹ =
      (((List.finRange m).drop k₀).map fun k =>
        (List.ofFn fun i : Fin (key.beta k).len =>
          shiftMap (key.alphaEntry k i (idx k i)) * key.betaEntry k i (idx k i)).prod).prod :=
    htele
  rw [hbody]
  have hsum_half : ∀ L : List (GenSuzuki R (2 * m) θ),
      (∀ g ∈ L, g ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m) →
      L.prod ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m ∧
      ∀ v : Fin (2 * m), L.prod.coords v = (L.map fun g => g.coords v).sum := by
    intro L hL
    induction L with
    | nil => exact ⟨(filtrationSubgroup m).one_mem, fun _ => rfl⟩
    | cons hd tl ih =>
      have hhd := hL hd (List.mem_cons_self ..)
      have htl := ih (fun g hg => hL g (List.mem_cons_of_mem hd hg))
      refine ⟨(filtrationSubgroup m).mul_mem hhd htl.1, fun v => ?_⟩
      rw [List.prod_cons, mul_coords_of_mem_filtration_half (le_refl (2 * m)) hhd htl.1,
        htl.2 v, List.map_cons, List.sum_cons]
  have hblock_mem : ∀ k : Fin m,
      (List.ofFn fun i : Fin (key.beta k).len =>
        shiftMap (key.alphaEntry k i (idx k i)) * key.betaEntry k i (idx k i)).prod ∈
        filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m ∧
      ((List.ofFn fun i : Fin (key.beta k).len =>
        shiftMap (key.alphaEntry k i (idx k i)) * key.betaEntry k i (idx k i)).prod).coords
        ⟨m + k₀, by omega⟩ =
        if k.1 = k₀ then
          (∑ i : Fin (key.beta k).len, key.alphaFirst k i (idx k i)) +
            (key.beta k).toAddCover.eval (idx k)
        else 0 := by
    intro k
    have hentry : ∀ g ∈ List.ofFn (fun i : Fin (key.beta k).len =>
        shiftMap (key.alphaEntry k i (idx k i)) * key.betaEntry k i (idx k i)),
        g ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m := by
      intro g hg
      rw [List.mem_ofFn] at hg
      rcases hg with ⟨i, rfl⟩
      refine (filtrationSubgroup m).mul_mem (shiftMap_mem_filtration _) ?_
      rw [mem_filtrationSubgroup_iff]
      intro j hj
      have hne : j ≠ ⟨m + k.1, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      simp [betaEntry, coordEmbed_coords, hne]
    have hblk := hsum_half _ hentry
    refine ⟨hblk.1, ?_⟩
    rw [hblk.2 ⟨m + k₀, by omega⟩, List.map_ofFn, Fin.sum_ofFn]
    have hterm : ∀ i : Fin (key.beta k).len,
        (shiftMap (key.alphaEntry k i (idx k i)) * key.betaEntry k i (idx k i)).coords
          ⟨m + k₀, by omega⟩ =
        if k.1 = k₀ then key.alphaFirst k i (idx k i) + (key.beta k).entry i (idx k i)
        else 0 := by
      intro i
      have hbm : key.betaEntry k i (idx k i) ∈
          filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m := by
        rw [mem_filtrationSubgroup_iff]
        intro j hj
        have hne : j ≠ ⟨m + k.1, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
        simp [betaEntry, coordEmbed_coords, hne]
      rw [mul_coords_of_mem_filtration_half (le_refl (2 * m)) (shiftMap_mem_filtration _) hbm]
      have hm_le : m ≤ m + k₀ := Nat.le_add_right m k₀
      simp only [shiftMap_coords, hm_le, ↓reduceDIte, betaEntry, coordEmbed_coords]
      by_cases hk_eq : k.1 = k₀
      · have hfin2 : (⟨m + k₀, by omega⟩ : Fin (2 * m)) = ⟨m + k.1, by omega⟩ := by
          ext; dsimp only; omega
        simp [hk_eq, hfin2, alphaEntry]
      · have hne1 : k₀ ≠ k.1 := Ne.symm hk_eq
        have hne2 : k₀ ≠ m + k.1 := by omega
        have hne3 : (⟨m + k₀, by omega⟩ : Fin (2 * m)) ≠ ⟨m + k.1, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
        simp [hk_eq, alphaEntry, hne1, hne2, hne3]
    have hsum_eq :
        ∑ i : Fin (key.beta k).len,
          ((fun g : GenSuzuki R (2 * m) θ => g.coords ⟨m + k₀, by omega⟩) ∘
            fun i => shiftMap (key.alphaEntry k i (idx k i)) * key.betaEntry k i (idx k i)) i =
        ∑ i : Fin (key.beta k).len,
          if k.1 = k₀ then key.alphaFirst k i (idx k i) + (key.beta k).entry i (idx k i)
          else 0 := Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum_eq]
    split_ifs with hk_eq
    · rw [Finset.sum_add_distrib, AddCover.eval_eq_sum]
    · exact Finset.sum_const_zero
  have houter := hsum_half (((List.finRange m).drop k₀).map fun k =>
      (List.ofFn fun i : Fin (key.beta k).len =>
        shiftMap (key.alphaEntry k i (idx k i)) * key.betaEntry k i (idx k i)).prod)
    (fun g hg => by
      rw [List.mem_map] at hg
      rcases hg with ⟨k, _, rfl⟩
      exact (hblock_mem k).1)
  rw [houter.2 ⟨m + k₀, by omega⟩]
  have hdrop : (List.finRange m).drop k₀ = ⟨k₀, hk₀⟩ :: (List.finRange m).drop (k₀ + 1) := by
    rw [← List.cons_getElem_drop_succ (h := by simp [hk₀])]
    simp
  rw [hdrop, List.map_cons, List.map_cons, List.sum_cons]
  have htail_zero :
      (((List.finRange m).drop (k₀ + 1)).map fun k =>
        ((List.ofFn fun i : Fin (key.beta k).len =>
          shiftMap (key.alphaEntry k i (idx k i)) * key.betaEntry k i (idx k i)).prod).coords
          ⟨m + k₀, by omega⟩).sum = 0 := by
    refine List.sum_eq_zero fun v hv => ?_
    rw [List.mem_map] at hv
    rcases hv with ⟨k, hk_mem, rfl⟩
    rw [List.mem_iff_getElem] at hk_mem
    rcases hk_mem with ⟨i, hi, hk_eq⟩
    have hk_val : k.1 = k₀ + 1 + i := by
      rw [← hk_eq]
      simp
    rw [(hblock_mem k).2]
    have hne : k.1 ≠ k₀ := by omega
    simp [hne]
  rw [List.map_map]
  change ((List.ofFn fun i : Fin (key.beta ⟨k₀, hk₀⟩).len =>
      shiftMap (key.alphaEntry ⟨k₀, hk₀⟩ i (idx ⟨k₀, hk₀⟩ i)) *
        key.betaEntry ⟨k₀, hk₀⟩ i (idx ⟨k₀, hk₀⟩ i)).prod).coords ⟨m + k₀, by omega⟩ +
      (((List.finRange m).drop (k₀ + 1)).map fun k =>
        ((List.ofFn fun i : Fin (key.beta k).len =>
          shiftMap (key.alphaEntry k i (idx k i)) * key.betaEntry k i (idx k i)).prod).coords
          ⟨m + k₀, by omega⟩).sum = _
  rw [htail_zero, add_zero, (hblock_mem ⟨k₀, hk₀⟩).2]
  simp only [↓reduceIte]
  rw [(key.alphaCover_eval_mem_filtration_and_coord ⟨k₀, hk₀⟩ (idx ⟨k₀, hk₀⟩)).2]

end BasicKeyPair

/-- Basic MST3 encryption (`arXiv:2504.11804`, *BASIC APPROACH*, Step 6):
`y₁ = α'(R) * x`, `y₂ = γ'(R)`. -/
@[expose]
public def basicEncrypt (key : BasicKeyPair R m θ) (x : GenSuzuki R (2 * m) θ)
    (idx : key.KeyIndex) : BasicCiphertext R m θ :=
  ⟨key.evalAlphaAll idx * x, key.evalGammaAll idx⟩

/-- Recursive suffix key-recovery loop for basic MST3 decryption (Steps 7–9). -/
public def basicDecryptSuffix (key : BasicKeyPair R m θ) (k : ℕ)
    (y₁ y₂ : GenSuzuki R (2 * m) θ) :
    (w : Fin m) → k ≤ w.1 → (key.beta w).toAddCover.Index :=
  if hk : k < m then
    let D := key.t ⟨k, hk⟩ 0 * y₂ * (key.t ⟨m - 1, by omega⟩ (Fin.last _))⁻¹
    let DStar := D * shiftMap y₁
    let rk := (key.beta ⟨k, hk⟩).factor (DStar.coords ⟨m + k, by omega⟩)
    let y₁' := ((key.alphaCover ⟨k, hk⟩).eval rk)⁻¹ * y₁
    let y₂' := ((key.gammaCover ⟨k, hk⟩).eval rk)⁻¹ * y₂
    let rest := basicDecryptSuffix key (k + 1) y₁' y₂'
    fun w hw =>
      if hwk : w.1 = k then
        have hfin : (⟨k, hk⟩ : Fin m) = w := by ext; exact hwk.symm
        hfin ▸ rk
      else
        rest w (by omega)
  else
    fun w hw => absurd w.2 (by omega)
termination_by m - k

/-- Recover the randomness tuple `R = (R₁, ..., R_m)` from a basic MST3 ciphertext (Steps 7–9). -/
public def basicDecryptKeys (key : BasicKeyPair R m θ) (c : BasicCiphertext R m θ) :
    key.KeyIndex :=
  fun w => basicDecryptSuffix key 0 c.y₁ c.y₂ w (Nat.zero_le w.1)

/-- Full basic MST3 decryption recovering plaintext `x = α'(R)⁻¹ * y₁` (Steps 7–9). -/
public def basicDecrypt (key : BasicKeyPair R m θ) (c : BasicCiphertext R m θ) :
    GenSuzuki R (2 * m) θ :=
  (key.evalAlphaAll (basicDecryptKeys key c))⁻¹ * c.y₁

/-- Correctness of basic MST3 key recovery and decryption over characteristic 2
(`arXiv:2504.11804`, *BASIC APPROACH*, Steps 7–9): for every `BasicKeyPair`, every plaintext
`x ∈ G_{m+1}`, and every randomness `idx`, decryption recovers `idx` and `x` exactly. -/
public theorem basicDecrypt_correct [CharP R 2] (key : BasicKeyPair R m θ)
    (x : GenSuzuki R (2 * m) θ) (hx : x ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m)
    (idx : key.KeyIndex) :
    basicDecryptKeys key (basicEncrypt key x idx) = idx ∧
    basicDecrypt key (basicEncrypt key x idx) = x := by
  have hsuff : ∀ d k, d = m - k → ∀ w (hw : k ≤ w.1),
      basicDecryptSuffix key k (key.evalAlphaFrom k idx * x) (key.evalGammaFrom k idx) w hw =
        idx w := by
    intro d
    induction d with
    | zero =>
      intro k hd w hw
      omega
    | succ d ih =>
      intro k hd w hw
      have hk : k < m := by omega
      rw [basicDecryptSuffix]
      simp only [hk, ↓reduceDIte]
      have hD_mem : key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
          (key.t ⟨m - 1, by omega⟩ (Fin.last _))⁻¹ ∈
          filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m := by
        have htele := suffix_chained_conj_cancel (G := GenSuzuki R (2 * m) θ) hk
          (fun u => (key.beta u).len) key.t
          (fun u i => shiftMap (key.alphaEntry u i (idx u i)) * key.betaEntry u i (idx u i))
          key.chain
        have hbody : key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
            (key.t ⟨m - 1, by omega⟩ (Fin.last _))⁻¹ =
            (((List.finRange m).drop k).map fun u =>
              (List.ofFn fun i : Fin (key.beta u).len =>
                shiftMap (key.alphaEntry u i (idx u i)) *
                  key.betaEntry u i (idx u i)).prod).prod := htele
        rw [hbody]
        have hsub : ∀ L : List (GenSuzuki R (2 * m) θ),
            (∀ g ∈ L, g ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m) →
            L.prod ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m := by
          intro L hL
          induction L with
          | nil => exact (filtrationSubgroup m).one_mem
          | cons a b ihL =>
            exact (filtrationSubgroup m).mul_mem (hL a (List.mem_cons_self ..))
              (ihL fun g hg => hL g (List.mem_cons_of_mem a hg))
        refine hsub _ fun g hg => ?_
        rw [List.mem_map] at hg
        rcases hg with ⟨u, _, rfl⟩
        refine hsub _ fun g' hg' => ?_
        rw [List.mem_ofFn] at hg'
        rcases hg' with ⟨i, rfl⟩
        refine (filtrationSubgroup m).mul_mem (shiftMap_mem_filtration _) ?_
        rw [mem_filtrationSubgroup_iff]
        intro j hj
        have hne : j ≠ ⟨m + u.1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        simp [BasicKeyPair.betaEntry, coordEmbed_coords, hne]
      have hDStar_coord :
          ((key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
            (key.t ⟨m - 1, by omega⟩ (Fin.last _))⁻¹) *
            shiftMap (key.evalAlphaFrom k idx * x)).coords ⟨m + k, by omega⟩ =
            (key.beta ⟨k, hk⟩).toAddCover.eval (idx ⟨k, hk⟩) := by
        rw [mul_coords_of_mem_filtration_half (le_refl (2 * m)) hD_mem (shiftMap_mem_filtration _)]
        rw [key.basic_D_coord_eq hk idx]
        have hm_le : m ≤ m + k := Nat.le_add_right m k
        simp only [shiftMap_coords, hm_le, ↓reduceDIte]
        have hidx_k : (⟨m + k - m, by omega⟩ : Fin (2 * m)) = ⟨k, by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx_k, key.basic_peeled_coord_eq hk x hx idx]
        rw [add_comm (((key.alphaCover ⟨k, hk⟩).eval (idx ⟨k, hk⟩)).coords ⟨k, by omega⟩),
          add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hrk : (key.beta ⟨k, hk⟩).factor
          (((key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
            (key.t ⟨m - 1, by omega⟩ (Fin.last _))⁻¹) *
            shiftMap (key.evalAlphaFrom k idx * x)).coords ⟨m + k, by omega⟩) =
          idx ⟨k, hk⟩ := by
        rw [hDStar_coord, (key.beta ⟨k, hk⟩).factor_eval]
      change (if hwk : w.1 = k then
        (by ext; exact hwk.symm : (⟨k, hk⟩ : Fin m) = w) ▸
          (key.beta ⟨k, hk⟩).factor
            (((key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
              (key.t ⟨m - 1, by omega⟩ (Fin.last _))⁻¹) *
              shiftMap (key.evalAlphaFrom k idx * x)).coords ⟨m + k, by omega⟩)
        else
          basicDecryptSuffix key (k + 1)
            (((key.alphaCover ⟨k, hk⟩).eval ((key.beta ⟨k, hk⟩).factor
              (((key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
                (key.t ⟨m - 1, by omega⟩ (Fin.last _))⁻¹) *
                shiftMap (key.evalAlphaFrom k idx * x)).coords ⟨m + k, by omega⟩)))⁻¹ *
              (key.evalAlphaFrom k idx * x))
            (((key.gammaCover ⟨k, hk⟩).eval ((key.beta ⟨k, hk⟩).factor
              (((key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
                (key.t ⟨m - 1, by omega⟩ (Fin.last _))⁻¹) *
                shiftMap (key.evalAlphaFrom k idx * x)).coords ⟨m + k, by omega⟩)))⁻¹ *
              key.evalGammaFrom k idx) w (by omega)) = idx w
      rw [hrk]
      by_cases hwk : w.1 = k
      · simp only [hwk, ↓reduceDIte]
        have hfin : (⟨k, hk⟩ : Fin m) = w := by ext; exact hwk.symm
        subst hfin
        rfl
      · simp only [hwk, ↓reduceDIte]
        have hdrop : (List.finRange m).drop k =
            ⟨k, hk⟩ :: (List.finRange m).drop (k + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp [hk])]
          simp
        have hpeel1 : ((key.alphaCover ⟨k, hk⟩).eval (idx ⟨k, hk⟩))⁻¹ *
            (key.evalAlphaFrom k idx * x) = key.evalAlphaFrom (k + 1) idx * x := by
          unfold BasicKeyPair.evalAlphaFrom
          rw [hdrop, List.map_cons, List.prod_cons]
          group
        have hpeel2 : ((key.gammaCover ⟨k, hk⟩).eval (idx ⟨k, hk⟩))⁻¹ *
            key.evalGammaFrom k idx = key.evalGammaFrom (k + 1) idx := by
          unfold BasicKeyPair.evalGammaFrom
          rw [hdrop, List.map_cons, List.prod_cons]
          group
        rw [hpeel1, hpeel2]
        exact ih (k + 1) (by omega) w (by omega)
  have hkeys : basicDecryptKeys key (basicEncrypt key x idx) = idx := by
    funext w
    exact hsuff m 0 (Nat.sub_zero m).symm w (Nat.zero_le w.1)
  refine ⟨hkeys, ?_⟩
  unfold basicDecrypt
  rw [hkeys]
  unfold basicEncrypt
  group

/-- Message-space cardinality in the basic MST3 scheme: `|G_{m+1}| = |R|^m = q^{l/2}`
(`arXiv:2504.11804`, *BASIC APPROACH*). -/
public theorem basicMessageSpace_card [Fintype R] :
    Nat.card (filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m) = (Fintype.card R) ^ m := by
  rw [card_filtrationSubgroup (by omega)]
  have hsub : 2 * m - m = m := by omega
  rw [hsub]

/-- Sequential brute-force key-recovery attack against the basic MST3 scheme
(`arXiv:2504.11804`, *BASIC APPROACH*): using *only* the public covers `α_k` and ciphertext `y₁`,
recover `R₁, ..., R_m` one block at a time by matching the `k`-th coordinate of the peeled `y₁`. -/
public noncomputable def basicSequentialAttack [Fintype R] [DecidableEq R]
    (key : BasicKeyPair R m θ) (k : ℕ) (y₁ : GenSuzuki R (2 * m) θ) :
    (w : Fin m) → k ≤ w.1 → Option ((key.beta w).toAddCover.Index) :=
  if hk : k < m then
    let target := y₁.coords ⟨k, by omega⟩
    let cand : Option ((key.beta ⟨k, hk⟩).toAddCover.Index) :=
      (Finset.univ.filter fun j =>
        ((key.alphaCover ⟨k, hk⟩).eval j).coords ⟨k, by omega⟩ = target).toList.head?
    fun w hw =>
      if hwk : w.1 = k then
        have hfin : (⟨k, hk⟩ : Fin m) = w := by ext; exact hwk.symm
        hfin ▸ cand
      else
        match cand with
        | none => none
        | some rk =>
          basicSequentialAttack key (k + 1) (((key.alphaCover ⟨k, hk⟩).eval rk)⁻¹ * y₁)
            w (by omega)
  else
    fun w hw => absurd w.2 (by omega)
termination_by m - k

/-- Correctness of the sequential brute-force attack on the basic MST3 scheme: whenever each
public cover `α_k` has injective `k`-th coordinate, `basicSequentialAttack` recovers the exact
randomness `idx` from `y₁` alone without any private key. -/
public theorem basicSequentialAttack_correct [Fintype R] [DecidableEq R]
    (key : BasicKeyPair R m θ)
    (hinj : ∀ k : Fin m,
      Function.Injective fun j : (key.beta k).toAddCover.Index =>
        ((key.alphaCover k).eval j).coords ⟨k.1, by omega⟩)
    (x : GenSuzuki R (2 * m) θ) (hx : x ∈ filtrationSubgroup (R := R) (l := 2 * m) (θ := θ) m)
    (idx : key.KeyIndex) (w : Fin m) :
    basicSequentialAttack key 0 (basicEncrypt key x idx).y₁ w (Nat.zero_le w.1) = some (idx w) := by
  have hsuff : ∀ d k, d = m - k → ∀ w (hw : k ≤ w.1),
      basicSequentialAttack key k (key.evalAlphaFrom k idx * x) w hw = some (idx w) := by
    intro d
    induction d with
    | zero => intro k hd w hw; omega
    | succ d ih =>
      intro k hd w hw
      have hk : k < m := by omega
      rw [basicSequentialAttack]
      simp only [hk, ↓reduceDIte]
      have hfilt : (Finset.univ.filter fun j : (key.beta ⟨k, hk⟩).toAddCover.Index =>
          ((key.alphaCover ⟨k, hk⟩).eval j).coords ⟨k, by omega⟩ =
            (key.evalAlphaFrom k idx * x).coords ⟨k, by omega⟩) = {idx ⟨k, hk⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [key.basic_peeled_coord_eq hk x hx idx]
        exact (hinj ⟨k, hk⟩).eq_iff
      have hcand : (Finset.univ.filter fun j : (key.beta ⟨k, hk⟩).toAddCover.Index =>
          ((key.alphaCover ⟨k, hk⟩).eval j).coords ⟨k, by omega⟩ =
            (key.evalAlphaFrom k idx * x).coords ⟨k, by omega⟩).toList.head? =
          some (idx ⟨k, hk⟩) := by
        rw [hfilt, Finset.toList_singleton]
        rfl
      change (if hwk : w.1 = k then
        (by ext; exact hwk.symm : (⟨k, hk⟩ : Fin m) = w) ▸
          (Finset.univ.filter fun j : (key.beta ⟨k, hk⟩).toAddCover.Index =>
            ((key.alphaCover ⟨k, hk⟩).eval j).coords ⟨k, by omega⟩ =
              (key.evalAlphaFrom k idx * x).coords ⟨k, by omega⟩).toList.head?
        else
          match (Finset.univ.filter fun j : (key.beta ⟨k, hk⟩).toAddCover.Index =>
            ((key.alphaCover ⟨k, hk⟩).eval j).coords ⟨k, by omega⟩ =
              (key.evalAlphaFrom k idx * x).coords ⟨k, by omega⟩).toList.head? with
          | none => none
          | some rk =>
            basicSequentialAttack key (k + 1)
              (((key.alphaCover ⟨k, hk⟩).eval rk)⁻¹ * (key.evalAlphaFrom k idx * x))
              w (by omega)) = some (idx w)
      rw [hcand]
      by_cases hwk : w.1 = k
      · simp only [hwk, ↓reduceDIte]
        have hfin : (⟨k, hk⟩ : Fin m) = w := by ext; exact hwk.symm
        subst hfin
        rfl
      · simp only [hwk, ↓reduceDIte]
        have hdrop : (List.finRange m).drop k =
            ⟨k, hk⟩ :: (List.finRange m).drop (k + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp [hk])]
          simp
        have hpeel : ((key.alphaCover ⟨k, hk⟩).eval (idx ⟨k, hk⟩))⁻¹ *
            (key.evalAlphaFrom k idx * x) = key.evalAlphaFrom (k + 1) idx * x := by
          unfold BasicKeyPair.evalAlphaFrom
          rw [hdrop, List.map_cons, List.prod_cons]
          group
        rw [hpeel]
        exact ih (k + 1) (by omega) w (by omega)
  exact hsuff m 0 (Nat.sub_zero m).symm w (Nat.zero_le w.1)

/-- Query complexity of the sequential attack on the basic MST3 scheme (`arXiv:2504.11804`,
*BASIC APPROACH*): summing the candidate search spaces across all `m = l / 2` stages yields
exactly `m * |R| = (l / 2) * q` evaluations. -/
public theorem basicSequentialAttack_totalQueries [Fintype R] (key : BasicKeyPair R m θ) :
    (∑ k : Fin m, Fintype.card ((key.beta k).toAddCover.Index)) = m * Fintype.card R := by
  have hterm : ∀ k : Fin m, Fintype.card ((key.beta k).toAddCover.Index) = Fintype.card R := by
    intro k
    rw [AddCover.card_index, ← (key.beta k).card_eq_totalSize]
  simp [hterm]

end BasicMST3

end Papers.arxiv_2504_11804
