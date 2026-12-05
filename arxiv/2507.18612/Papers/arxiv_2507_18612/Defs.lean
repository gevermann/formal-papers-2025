module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arijit Shaw, Kuldeep S. Meel, "Approximate
   SMT Counting Beyond Discrete Domains", arXiv:2507.18612, https://arxiv.org/abs/2507.18612,
   DOI: https://doi.org/10.1109/DAC63849.2025.11133351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.BitVec
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Approximate Hybrid SMT Model Counting (`pact`)

This module defines the hybrid SMT projected model counting problem
`Count 𝒯_{↓ 𝒫}(F, S)` (Definition 1 of Shaw–Meel, `arXiv:2507.18612`, Section II.A),
the `(ε, δ)` approximation predicate, the three hash family kinds (`ℋ_xor`, `ℋ_shift`,
`ℋ_prime`), the parameter computation subroutine `GetConstants` (Algorithm 3), and the
Bertrand-guaranteed smallest prime strictly greater than `2 ^ ℓ` used by `ℋ_prime`.

## Main definitions

* `Papers.arxiv_2507_18612.ProjAssign`: assignments to finite bitvector projection variables.
* `Papers.arxiv_2507_18612.HybridFormula`: hybrid SMT formula over discrete bitvector projection
  variables and an arbitrary theory assignment space (continuous, discrete, or combined).
* `Papers.arxiv_2507_18612.HybridFormula.projectedSol`,
  `Papers.arxiv_2507_18612.HybridFormula.projectedCount`: projected solution set
  `Sol(F)_{↓ S}` and projected model count `|Sol(F)_{↓ S}|` (Definition 1).
* `Papers.arxiv_2507_18612.IsApproxCount`: multiplicative `(1 + ε)` approximation.
* `Papers.arxiv_2507_18612.HashFamilyKind`: the three hash families (`xor`, `shift`, `prime`).
* `Papers.arxiv_2507_18612.getConstants`: `GetConstants` (Algorithm 3).
* `Papers.arxiv_2507_18612.smallestPrimeGtPow`: smallest prime strictly greater than `2 ^ ℓ`.
-/

public section

namespace Papers.arxiv_2507_18612

open Finset

/-- An assignment to a finite set `S` of discrete bitvector projection variables, where variable
`v : S` has bitwidth `w v`. -/
public abbrev ProjAssign {S : Type*} (w : S → ℕ) : Type _ :=
  ∀ v : S, BitVec (w v)

/-- The total bitwidth `∑ v : S, w v` of the projection variables `S`. -/
@[expose]
public def totalBitWidth {S : Type*} [Fintype S] (w : S → ℕ) : ℕ :=
  ∑ v : S, w v

/-- Total bit-width of a constant-width bitvector profile `fun _ => k`. -/
public theorem totalBitWidth_const {S : Type*} [Fintype S] (k : ℕ) :
    totalBitWidth (fun _ : S => k) = Fintype.card S * k := by
  simp [totalBitWidth]

/-- The cardinality of the projection assignment space `ProjAssign w` equals
`2 ^ totalBitWidth w`. -/
public theorem card_projAssign {S : Type*} [Fintype S] [DecidableEq S] (w : S → ℕ) :
    Fintype.card (ProjAssign w) = 2 ^ totalBitWidth w := by
  have hbit : ∀ n : ℕ, Fintype.card (BitVec n) = 2 ^ n := fun n =>
    (Fintype.card_congr (BitVec.equivFin (m := n)).toEquiv).trans (Fintype.card_fin _)
  simp only [totalBitWidth, Fintype.card_pi, hbit, Finset.prod_pow_eq_pow_sum]

/-- A hybrid SMT formula `F` defined over a combined theory `𝒯 ∪ 𝒫`, where `𝒫 = BV` consists of
finite discrete bitvector projection variables `S` with bitwidths `w : S → ℕ`, and `Cont` is the
assignment space for the remaining theory `𝒯` (which may be continuous such as `ℝ^m`, discrete,
or a combination of theories). -/
@[ext]
public structure HybridFormula (S : Type*) (w : S → ℕ) (Cont : Type*) where
  /-- The set `Sol(F)` of all satisfying assignments `(σ, c)` of the hybrid formula `F`. -/
  sol : Set (ProjAssign w × Cont)

namespace HybridFormula

variable {S : Type*} [Fintype S] [DecidableEq S] {w : S → ℕ} {Cont : Type*}

/-- Satisfaction relation `F(σ, c)` on a projection assignment `σ` and theory assignment `c`. -/
@[expose]
public def holds (F : HybridFormula S w Cont) (σ : ProjAssign w) (c : Cont) : Prop :=
  (σ, c) ∈ F.sol

/-- The finite set `Sol(F)_{↓ S}` of solutions of `F` projected onto the discrete bitvector
variables `S`. -/
public noncomputable def projectedSol (F : HybridFormula S w Cont) : Finset (ProjAssign w) := by
  classical
  exact Finset.univ.filter fun σ => ∃ c : Cont, F.holds σ c

/-- Membership characterization for `projectedSol`: a projection assignment `σ` belongs to
`Sol(F)_{↓ S}` iff it extends to a satisfying assignment `(σ, c)` of `F`. -/
public theorem mem_projectedSol_iff (F : HybridFormula S w Cont) (σ : ProjAssign w) :
    σ ∈ F.projectedSol ↔ ∃ c : Cont, F.holds σ c := by
  classical
  simp [projectedSol]

/-- Definition 1 (`Count 𝒯_{↓ 𝒫}(F, S)`, `main.tex:371-373`): the projected model count
`|Sol(F)_{↓ S}|` of a hybrid SMT formula `F` onto discrete bitvector projection variables `S`. -/
public noncomputable def projectedCount (F : HybridFormula S w Cont) : ℕ :=
  F.projectedSol.card

/-- The cardinality of `F.projectedSol` equals `F.projectedCount`. -/
public theorem card_projectedSol (F : HybridFormula S w Cont) :
    F.projectedSol.card = F.projectedCount := by
  rfl

/-- The projected model count is at most `2 ^ totalBitWidth w`. -/
public theorem projectedCount_le_two_pow (F : HybridFormula S w Cont) :
    F.projectedCount ≤ 2 ^ totalBitWidth w := by
  rw [projectedCount, ← card_projAssign w]
  exact Finset.card_le_univ F.projectedSol

/-- Restriction of a hybrid formula `F` by a predicate `P` on the projection variables `S`
(such as a hash-based constraint `h(x) = α`). -/
public def restrictProj (F : HybridFormula S w Cont) (P : ProjAssign w → Prop) :
    HybridFormula S w Cont where
  sol := {a ∈ F.sol | P a.1}

/-- The projected solutions of `F ∧ P` are the projected solutions of `F` satisfying `P`. -/
public theorem projectedSol_restrictProj (F : HybridFormula S w Cont) (P : ProjAssign w → Prop)
    [DecidablePred P] :
    (F.restrictProj P).projectedSol = F.projectedSol.filter P := by
  classical
  ext σ
  simp only [mem_projectedSol_iff, holds, restrictProj, Set.mem_sep_iff, Finset.mem_filter]
  constructor
  · rintro ⟨c, hF, hP⟩
    exact ⟨⟨c, hF⟩, hP⟩
  · rintro ⟨⟨c, hF⟩, hP⟩
    exact ⟨c, hF, hP⟩

end HybridFormula

/-- Multiplicative `(1 + ε)`-approximation guarantee (`main.tex:360`, Theorem 1):
`c / (1 + ε) ≤ est ≤ (1 + ε) * c`. -/
@[expose]
public def IsApproxCount (c : ℕ) (ε est : ℝ) : Prop :=
  (c : ℝ) / (1 + ε) ≤ est ∧ est ≤ (1 + ε) * (c : ℝ)

/-- Semantic characterization of multiplicative `(1 + ε)`-approximation. -/
public theorem isApproxCount_iff (c : ℕ) (ε est : ℝ) :
    IsApproxCount c ε est ↔ (c : ℝ) / (1 + ε) ≤ est ∧ est ≤ (1 + ε) * (c : ℝ) :=
  Iff.rfl

/-- Every exact count satisfies `IsApproxCount` for every `ε > 0`. -/
public theorem isApproxCount_self (c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsApproxCount c ε c := by
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [Nat.cast_nonneg (α := ℝ) c]
  · nlinarith [Nat.cast_nonneg (α := ℝ) c]

/-- The three pairwise independent hash function families supported by `pact` (`main.tex:477-490`):
bitwise XOR (`ℋ_xor`), multiply-shift (`ℋ_shift`), and multiply-mod-prime (`ℋ_prime`). -/
public inductive HashFamilyKind : Type where
  /-- Bitwise XOR hash family `ℋ_xor` (`p = 2`, `ℓ = 1`). -/
  | xor
  /-- Multiply-shift hash family `ℋ_shift` (`p = 2^ℓ`). -/
  | shift
  /-- Multiply-mod-prime hash family `ℋ_prime` (`p` smallest prime `> 2^ℓ`). -/
  | prime
  deriving DecidableEq, Repr

/-- The pivot function `f(ε) = 9.84 * (1 + 1 / ε)^2` appearing in `GetConstants`
(`main.tex:287`, `main.tex:467`). -/
@[expose]
public noncomputable def pactPivot (ε : ℝ) : ℝ :=
  (984 / 100 : ℝ) * (1 + 1 / ε) ^ 2

/-- The cell-size threshold `thresh = 1 + 9.84 * (1 + ε / (1 + ε)) * (1 + 1 / ε)^2` from
`GetConstants` (Algorithm 3, `main.tex:467`). -/
@[expose]
public noncomputable def pactThresh (ε : ℝ) : ℝ :=
  1 + (1 + ε / (1 + ε)) * pactPivot ε

/-- The natural-number threshold `⌈thresh⌉` used by `SaturatingCounter`, matching the strict
real inequality `(k : ℝ) < pactThresh ε ↔ k < pactThreshNat ε`. -/
@[expose]
public noncomputable def pactThreshNat (ε : ℝ) : ℕ :=
  Nat.ceil (pactThresh ε)

/-- For `ε > 0`, `pactPivot ε` is strictly positive and at least `9.84`. -/
public theorem pactPivot_gt_nine_point_eight_four {ε : ℝ} (hε : 0 < ε) :
    (984 / 100 : ℝ) < pactPivot ε := by
  have h1 : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
  unfold pactPivot
  nlinarith

/-- For `ε > 0`, `pactThresh ε` is strictly greater than `1`. -/
public theorem one_lt_pactThresh {ε : ℝ} (hε : 0 < ε) : 1 < pactThresh ε := by
  have hp : 0 < pactPivot ε := lt_trans (by norm_num) (pactPivot_gt_nine_point_eight_four hε)
  have ht : 0 < ε / (1 + ε) := div_pos hε (by linarith)
  unfold pactThresh
  nlinarith

/-- Exact equivalence between integer strict comparison with `pactThreshNat ε` and real strict
comparison with `pactThresh ε`. -/
public theorem lt_pactThreshNat_iff (ε : ℝ) (k : ℕ) :
    k < pactThreshNat ε ↔ (k : ℝ) < pactThresh ε := by
  rw [pactThreshNat, Nat.lt_ceil]

/-- Key scaling identity relating `t = ε / (1 + ε)` and `pactPivot ε`:
`t ^ 2 * pactPivot ε = 9.84`. -/
public theorem sq_ratio_mul_pactPivot {ε : ℝ} (hε : 0 < ε) :
    (ε / (1 + ε)) ^ 2 * pactPivot ε = 984 / 100 := by
  unfold pactPivot
  have h1 : 1 + 1 / ε = (1 + ε) / ε := by field_simp; ring
  rw [h1]
  field_simp

/-- Explicit formula relating `pactThresh ε` to `pactPivot ε`. -/
public theorem pactThresh_eq_add_mul_pactPivot (ε : ℝ) :
    pactThresh ε = 1 + (1 + ε / (1 + ε)) * pactPivot ε := by
  rfl

/-- Concrete threshold at `ε = 1`: `pactThreshNat 1 = 61`. -/
public theorem pactThreshNat_one : pactThreshNat 1 = 61 := by
  rw [pactThreshNat, Nat.ceil_eq_iff (by norm_num)]
  unfold pactThresh pactPivot
  norm_num

/-- Quadratic upper bound on `pactThreshNat ε` for `ε ∈ (0, 1]`: `pactThreshNat ε ≤ 82 / ε^2`. -/
public theorem pactThreshNat_le_div_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (pactThreshNat ε : ℝ) ≤ 82 / ε ^ 2 := by
  have h0 : 0 ≤ pactThresh ε := le_trans (by norm_num) (one_lt_pactThresh hε0).le
  have hceil : (pactThreshNat ε : ℝ) < pactThresh ε + 1 := Nat.ceil_lt_add_one h0
  have ht_lt1 : ε / (1 + ε) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hinv : 1 + 1 / ε ≤ 2 / ε := by
    have h1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    calc 1 + 1 / ε ≤ 1 / ε + 1 / ε := by linarith
      _ = 2 / ε := by ring
  have hsq : (1 + 1 / ε) ^ 2 ≤ 4 / ε ^ 2 := by
    calc (1 + 1 / ε) ^ 2 ≤ (2 / ε) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      _ = 4 / ε ^ 2 := by ring
  have h2_le : (2 : ℝ) ≤ 2 / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    nlinarith
  have hth : pactThresh ε + 1 ≤ 82 / ε ^ 2 := by
    unfold pactThresh pactPivot
    have h1 : (1 + ε / (1 + ε)) * ((984 / 100 : ℝ) * (1 + 1 / ε) ^ 2) ≤
        2 * ((984 / 100 : ℝ) * (4 / ε ^ 2)) := by
      have hp : 0 ≤ (984 / 100 : ℝ) * (1 + 1 / ε) ^ 2 := by positivity
      nlinarith
    have h2 : 2 * ((984 / 100 : ℝ) * (4 / ε ^ 2)) = (7872 / 100 : ℝ) / ε ^ 2 := by ring
    have h3 : (7872 / 100 : ℝ) / ε ^ 2 ≤ 80 / ε ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_pos_of_pos hε0).le
    have hsum : (2 : ℝ) / ε ^ 2 + 80 / ε ^ 2 = 82 / ε ^ 2 := by ring
    linarith
  linarith

/-- The repetition count `iters` from `GetConstants` (Algorithm 3, `main.tex:468-472`):
`⌈17 * log₂(3 / δ)⌉` for `ℋ_xor` and `⌈23 * log₂(3 / δ)⌉` for `ℋ_shift` and `ℋ_prime`. -/
@[expose]
public noncomputable def pactIters (δ : ℝ) (fam : HashFamilyKind) : ℕ :=
  match fam with
  | .xor => Nat.ceil (17 * Real.logb 2 (3 / δ))
  | .shift | .prime => Nat.ceil (23 * Real.logb 2 (3 / δ))

/-- The initial hash-range parameter `ℓ` from `GetConstants` (Algorithm 3, `main.tex:468-472`):
`1` for `ℋ_xor` and `4` for `ℋ_shift` and `ℋ_prime`. -/
@[expose]
public def pactInitEll (fam : HashFamilyKind) : ℕ :=
  match fam with
  | .xor => 1
  | .shift | .prime => 4

/-- Algorithm 3 (`GetConstants(ε, δ, family)`, `main.tex:463-475`), returning
`(thresh, iters, ℓ)`. -/
public noncomputable def getConstants (ε δ : ℝ) (fam : HashFamilyKind) : ℝ × ℕ × ℕ :=
  (pactThresh ε, pactIters δ fam, pactInitEll fam)

/-- For `0 < δ ≤ 1`, `pactIters δ fam` is positive. -/
public theorem pactIters_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (fam : HashFamilyKind) :
    0 < pactIters δ fam := by
  have h3 : (2 : ℝ) < 3 / δ := by
    rw [lt_div_iff₀ hδ0]
    linarith
  have hlog : (1 : ℝ) < Real.logb 2 (3 / δ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) h3
  cases fam <;> simp only [pactIters, Nat.ceil_pos] <;> linarith

/-- Existence of a prime strictly greater than `2 ^ ℓ` (and at most `2 ^ (ℓ + 1)`), via
Bertrand's postulate. -/
public theorem exists_prime_gt_two_pow (ℓ : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2 ^ ℓ < p ∧ p ≤ 2 ^ (ℓ + 1) := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ ℓ) (by positivity)
  exact ⟨p, hp, hlt, by simpa [pow_succ, mul_comm] using hle⟩

/-- The smallest prime strictly greater than `2 ^ ℓ`, used by `GenerateHash` for `ℋ_prime`
(`main.tex:495`). -/
public def smallestPrimeGtPow (ℓ : ℕ) : ℕ :=
  Nat.find (exists_prime_gt_two_pow ℓ)

/-- `smallestPrimeGtPow ℓ` is prime. -/
public theorem smallestPrimeGtPow_prime (ℓ : ℕ) : (smallestPrimeGtPow ℓ).Prime :=
  (Nat.find_spec (exists_prime_gt_two_pow ℓ)).1

/-- `smallestPrimeGtPow ℓ` is strictly greater than `2 ^ ℓ`. -/
public theorem two_pow_lt_smallestPrimeGtPow (ℓ : ℕ) : 2 ^ ℓ < smallestPrimeGtPow ℓ :=
  (Nat.find_spec (exists_prime_gt_two_pow ℓ)).2.1

/-- `smallestPrimeGtPow ℓ` is at most `2 ^ (ℓ + 1)`. -/
public theorem smallestPrimeGtPow_le_two_pow_succ (ℓ : ℕ) :
    smallestPrimeGtPow ℓ ≤ 2 ^ (ℓ + 1) :=
  (Nat.find_spec (exists_prime_gt_two_pow ℓ)).2.2

/-- Minimality: any prime strictly greater than `2 ^ ℓ` is at least `smallestPrimeGtPow ℓ`. -/
public theorem smallestPrimeGtPow_le_of_prime {ℓ p : ℕ} (hp : p.Prime) (hlt : 2 ^ ℓ < p) :
    smallestPrimeGtPow ℓ ≤ p := by
  by_cases hle : p ≤ 2 ^ (ℓ + 1)
  · exact Nat.find_min' (exists_prime_gt_two_pow ℓ) ⟨hp, hlt, hle⟩
  · exact (smallestPrimeGtPow_le_two_pow_succ ℓ).trans (le_of_not_ge hle)

/-- `smallestPrimeGtPow ℓ` is nonzero. -/
public theorem smallestPrimeGtPow_ne_zero (ℓ : ℕ) : smallestPrimeGtPow ℓ ≠ 0 :=
  (smallestPrimeGtPow_prime ℓ).ne_zero

/-- Exact prime value for `ℓ = 0`: `smallestPrimeGtPow 0 = 2`. -/
public theorem smallestPrimeGtPow_zero : smallestPrimeGtPow 0 = 2 := by
  have hle : smallestPrimeGtPow 0 ≤ 2 :=
    smallestPrimeGtPow_le_of_prime Nat.prime_two (by norm_num)
  have hgt : 1 < smallestPrimeGtPow 0 := by simpa using two_pow_lt_smallestPrimeGtPow 0
  omega

/-- For `ℓ = 1`, `smallestPrimeGtPow 1 = 3`. -/
public theorem smallestPrimeGtPow_one : smallestPrimeGtPow 1 = 3 := by
  have hle : smallestPrimeGtPow 1 ≤ 3 :=
    smallestPrimeGtPow_le_of_prime Nat.prime_three (by norm_num)
  have hgt : 2 < smallestPrimeGtPow 1 := by simpa using two_pow_lt_smallestPrimeGtPow 1
  omega

/-- For `ℓ = 2`, `smallestPrimeGtPow 2 = 5`. -/
public theorem smallestPrimeGtPow_two : smallestPrimeGtPow 2 = 5 := by
  have hle : smallestPrimeGtPow 2 ≤ 5 :=
    smallestPrimeGtPow_le_of_prime (by norm_num) (by norm_num)
  have hgt : 4 < smallestPrimeGtPow 2 := by simpa using two_pow_lt_smallestPrimeGtPow 2
  omega

/-- For `ℓ = 3`, `smallestPrimeGtPow 3 = 11`. -/
public theorem smallestPrimeGtPow_three : smallestPrimeGtPow 3 = 11 := by
  have hle : smallestPrimeGtPow 3 ≤ 11 :=
    smallestPrimeGtPow_le_of_prime (by norm_num) (by norm_num)
  have hgt : 8 < smallestPrimeGtPow 3 := by simpa using two_pow_lt_smallestPrimeGtPow 3
  have hp := smallestPrimeGtPow_prime 3
  interval_cases h : smallestPrimeGtPow 3
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rfl

/-- For `ℓ = 4`, `smallestPrimeGtPow 4 = 17`. -/
public theorem smallestPrimeGtPow_four : smallestPrimeGtPow 4 = 17 := by
  have hle : smallestPrimeGtPow 4 ≤ 17 :=
    smallestPrimeGtPow_le_of_prime (by norm_num) (by norm_num)
  have hgt : 16 < smallestPrimeGtPow 4 := by simpa using two_pow_lt_smallestPrimeGtPow 4
  omega

/-- Range cardinality of a single hash function generated with parameter `ℓ` for family `fam`:
`2` for `ℋ_xor`, `2 ^ ℓ` for `ℋ_shift`, and `smallestPrimeGtPow ℓ` for `ℋ_prime`. -/
@[expose]
public def hashRangeCard (fam : HashFamilyKind) (ℓ : ℕ) : ℕ :=
  match fam with
  | .xor => 2
  | .shift => 2 ^ ℓ
  | .prime => smallestPrimeGtPow ℓ

/-- Range cardinality of a single hash function for `ℋ_xor` is `2`. -/
public theorem hashRangeCard_xor (ℓ : ℕ) : hashRangeCard .xor ℓ = 2 := by rfl

/-- Range cardinality of a single hash function for `ℋ_shift` is `2 ^ ℓ`. -/
public theorem hashRangeCard_shift (ℓ : ℕ) : hashRangeCard .shift ℓ = 2 ^ ℓ := by rfl

/-- Range cardinality of a single hash function for `ℋ_prime` is `smallestPrimeGtPow ℓ`. -/
public theorem hashRangeCard_prime (ℓ : ℕ) :
    hashRangeCard .prime ℓ = smallestPrimeGtPow ℓ := by rfl

/-- Every single-hash range size is positive. -/
public theorem hashRangeCard_pos (fam : HashFamilyKind) (ℓ : ℕ) :
    0 < hashRangeCard fam ℓ := by
  cases fam with
  | xor => simp [hashRangeCard]
  | shift => exact Nat.two_pow_pos ℓ
  | prime => exact (smallestPrimeGtPow_prime ℓ).pos

/-- The outer hash range cardinality `P = hashRangeCard fam (pactInitEll fam)`:
`2` for `ℋ_xor`, `16` for `ℋ_shift`, `17` for `ℋ_prime`. -/
@[expose]
public def outerRangeCard (fam : HashFamilyKind) : ℕ :=
  hashRangeCard fam (pactInitEll fam)

/-- Outer range cardinality equals `hashRangeCard fam (pactInitEll fam)`. -/
public theorem outerRangeCard_eq_hashRangeCard (fam : HashFamilyKind) :
    outerRangeCard fam = hashRangeCard fam (pactInitEll fam) := by rfl

/-- Explicit outer range cardinality `2` for `ℋ_xor`. -/
public theorem outerRangeCard_xor : outerRangeCard .xor = 2 := by
  simp [outerRangeCard, hashRangeCard]

/-- Explicit outer range cardinality `16` for `ℋ_shift`. -/
public theorem outerRangeCard_shift : outerRangeCard .shift = 16 := by
  simp [outerRangeCard, hashRangeCard, pactInitEll]

/-- Explicit outer range cardinality `17` for `ℋ_prime`. -/
public theorem outerRangeCard_prime : outerRangeCard .prime = 17 := by
  simp [outerRangeCard, hashRangeCard, pactInitEll, smallestPrimeGtPow_four]

/-- Outer range cardinality is at least `2` for every family. -/
public theorem two_le_outerRangeCard (fam : HashFamilyKind) : 2 ≤ outerRangeCard fam := by
  cases fam
  · rw [outerRangeCard_xor]
  · rw [outerRangeCard_shift]; decide
  · rw [outerRangeCard_prime]; decide

end Papers.arxiv_2507_18612
