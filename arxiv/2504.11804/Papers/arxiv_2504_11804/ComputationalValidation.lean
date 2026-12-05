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

public import Papers.arxiv_2504_11804.BasicScheme
public import Papers.arxiv_2504_11804.GF128
public import Papers.arxiv_2504_11804.ProposedScheme

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Computational Validation on $\mathbb{F}_{2^7}$ and $A_4(7, \mathrm{Frob})$

This module formalizes the entire *COMPUTATIONAL VALIDATION OF PROPOSED APPROACH* section of
Gennady Khalimov and Yevgen Kotukh, *Advanced MST3 Encryption scheme based on generalized Suzuki
2-groups* (`arXiv:2504.11804`, Table 1 and Steps 1–17), together with unconditional non-degenerate
intended-domain witnesses for both the proposed full-group MST3 scheme (`ProposedKeyPair`) and the
basic MST3 scheme (`BasicKeyPair`).

## Main definitions

* `Papers.arxiv_2504_11804.tableBeta₁`, `tableBeta₂`, `tableBeta₃`, `tableBeta₄`: the four
  concrete tame additive logarithmic signatures from Table 1 of types `(4, 4, 8)`, `(8, 4, 4)`,
  `(4, 8, 4)`, and `(4, 4, 8)` with their explicit upper-triangular bit-echelon inversion
  algorithms (Steps 10, 12, 14, 16).
* `Papers.arxiv_2504_11804.validationKeyPair`: an explicit non-degenerate
  `ProposedKeyPair GF128 4 (frobenius GF128 2)` built on `tableBeta₁`–`tableBeta₄` with nonzero
  full-group cover entries, non-central chaining elements, and the paper's key permutation
  `π(R₁, R₂, R₃, R₄) = (R₃, R₁, R₂, R₄)`.
* `Papers.arxiv_2504_11804.validationBasicKeyPair`: an explicit non-degenerate
  `BasicKeyPair GF128 2 (frobenius GF128 2)`.

## Main results

* `Papers.arxiv_2504_11804.table1_power_checks`: kernel verification of all Table 1 and
  Steps 9, 11, 13, 15 bit-vector-to-power-of-`α` representations in $\mathbb{F}_{2^7}$.
* `Papers.arxiv_2504_11804.validation_step5_mixedRadix`,
  `Papers.arxiv_2504_11804.validation_beta_eval_and_factor`,
  `Papers.arxiv_2504_11804.validation_y2_and_peeling`,
  `Papers.arxiv_2504_11804.validation_DStar_left_cancel`: exact verification of Steps 5–16 of
  the computational validation under standard Lean axioms (zero `native_decide`).
* `Papers.arxiv_2504_11804.validationKeyPair_nonvacuity`: joint non-vacuity witness showing
  `HasNonzeroAlphaEntries`, `HasNonCentralChain`, `HasBijectivePerm`, exact decryption of the
  paper's message `m = S(α^78, α^10, α^20, α^21)` with `R = (20, 21, 107, 108)`, and concrete
  witnesses for the Formalization Notes on lines 187 and 205 (`D^(1)` and `D^(2)` first
  coordinates).
* `Papers.arxiv_2504_11804.basicKeyPair_nonvacuity`: unconditional non-degenerate witness for
  `BasicKeyPair` on $A_4(\mathbb{F}_{2^7}, \mathrm{Frob})$.
-/

public section

namespace Papers.arxiv_2504_11804

open GenSuzuki GF128

section Table1AndValidation

/-- Helper constructing `S(a₁, a₂, a₃, a₄) ∈ GenSuzuki GF128 4 (frobenius GF128 2)`. -/
@[expose]
public def mkS4 (a₁ a₂ a₃ a₄ : GF128) : GenSuzuki GF128 4 (frobenius GF128 2) :=
  ⟨![a₁, a₂, a₃, a₄]⟩

private theorem mkS4_mul (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : GF128) :
    mkS4 a₁ a₂ a₃ a₄ * mkS4 b₁ b₂ b₃ b₄ =
      mkS4 (a₁ + b₁)
           (a₂ + a₁ ^ 2 * b₁ + b₂)
           (a₃ + a₂ ^ 2 * b₁ + a₁ ^ 4 * b₂ + b₃)
           (a₄ + a₃ ^ 2 * b₁ + a₂ ^ 4 * b₂ + a₁ ^ 8 * b₃ + b₄) := by
  have h := mul_coords_four_frobenius (mkS4 a₁ a₂ a₃ a₄) (mkS4 b₁ b₂ b₃ b₄)
  apply GenSuzuki.ext
  funext v
  fin_cases v
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem mkS4_inv (a₁ a₂ a₃ a₄ : GF128) :
    (mkS4 a₁ a₂ a₃ a₄)⁻¹ =
      let a₂' := a₂ + a₁ ^ 3
      let a₃' := a₃ + a₂ ^ 2 * a₁ + a₁ ^ 4 * a₂'
      mkS4 a₁ a₂' a₃' (a₄ + a₃ ^ 2 * a₁ + a₂ ^ 4 * a₂' + a₁ ^ 8 * a₃') := by
  have h := inv_coords_four_frobenius (mkS4 a₁ a₂ a₃ a₄)
  apply GenSuzuki.ext
  funext v
  fin_cases v
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- Verification of every bit-vector-to-power-of-`α` entry in Table 1 and Steps 9, 11, 13, 15 of
`arXiv:2504.11804` in `GF128` (`α^7 + α^3 + 1 = 0`). -/
public theorem table1_power_checks :
    ofBits 1 0 0 0 0 0 0 = alpha ^ 0 ∧
    ofBits 0 1 0 0 0 0 0 = alpha ^ 1 ∧
    ofBits 1 1 0 0 0 0 0 = alpha ^ 31 ∧
    ofBits 1 0 1 0 0 0 0 = alpha ^ 62 ∧
    ofBits 1 1 0 1 0 0 0 = alpha ^ 15 ∧
    ofBits 0 0 1 1 0 0 0 = alpha ^ 33 ∧
    ofBits 1 0 1 1 0 0 0 = alpha ^ 84 ∧
    ofBits 1 0 1 1 1 0 0 = alpha ^ 46 ∧
    ofBits 0 0 1 1 0 1 0 = alpha ^ 17 ∧
    ofBits 1 1 1 0 1 1 0 = alpha ^ 57 ∧
    ofBits 0 0 1 1 0 0 1 = alpha ^ 123 ∧
    ofBits 0 1 1 1 1 0 1 = alpha ^ 24 ∧
    ofBits 1 1 1 1 0 1 1 = alpha ^ 75 ∧
    ofBits 0 1 1 1 1 1 1 = alpha ^ 111 ∧
    ofBits 0 0 1 0 0 0 0 = alpha ^ 2 ∧
    ofBits 0 1 1 0 0 0 0 = alpha ^ 32 ∧
    ofBits 1 1 1 0 0 0 0 = alpha ^ 103 ∧
    ofBits 0 1 1 1 0 0 0 = alpha ^ 104 ∧
    ofBits 0 1 0 0 1 0 0 = alpha ^ 8 ∧
    ofBits 0 1 0 1 1 0 0 = alpha ^ 85 ∧
    ofBits 0 0 1 0 1 0 0 = alpha ^ 64 ∧
    ofBits 0 0 1 0 0 1 0 = alpha ^ 9 ∧
    ofBits 1 0 0 1 0 0 1 = alpha ^ 37 ∧
    ofBits 0 1 1 0 0 1 1 = alpha ^ 29 ∧
    ofBits 1 0 0 1 0 0 0 = alpha ^ 7 ∧
    ofBits 1 1 0 0 1 0 0 = alpha ^ 121 ∧
    ofBits 1 0 1 0 1 0 0 = alpha ^ 79 ∧
    ofBits 0 0 0 0 1 0 0 = alpha ^ 4 ∧
    ofBits 1 0 0 1 1 1 1 = alpha ^ 97 ∧
    ofBits 0 1 0 1 0 1 0 = alpha ^ 80 ∧
    ofBits 0 1 1 1 1 1 0 = alpha ^ 52 ∧
    ofBits 0 1 1 0 0 0 1 = alpha ^ 61 ∧
    ofBits 1 1 1 0 1 0 1 = alpha ^ 76 ∧
    ofBits 0 0 1 1 0 1 1 = alpha ^ 40 ∧
    ofBits 0 0 0 1 1 1 1 = alpha ^ 96 ∧
    ofBits 0 0 0 1 1 0 0 = alpha ^ 34 ∧
    ofBits 1 1 0 0 1 1 1 = alpha ^ 74 ∧
    ofBits 0 0 0 0 0 1 1 = alpha ^ 36 := by
  decide

/-- Helper packing 2 bits into `Fin 4`. -/
@[expose]
public def bits2 (c0 c1 : Bool) : Fin 4 :=
  ⟨c0.toNat + 2 * c1.toNat, by cases c0 <;> cases c1 <;> decide⟩

/-- Helper packing 3 bits into `Fin 8`. -/
@[expose]
public def bits3 (c0 c1 c2 : Bool) : Fin 8 :=
  ⟨c0.toNat + 2 * c1.toNat + 4 * c2.toNat, by cases c0 <;> cases c1 <;> cases c2 <;> decide⟩

private theorem bits2_inj {a0 a1 b0 b1 : Bool} (h : bits2 a0 a1 = bits2 b0 b1) :
    a0 = b0 ∧ a1 = b1 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> first | exact ⟨rfl, rfl⟩ | (simp [bits2] at h)

private theorem bits3_inj {a0 a1 a2 b0 b1 b2 : Bool} (h : bits3 a0 a1 a2 = bits3 b0 b1 b2) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;>
    first | exact ⟨rfl, rfl, rfl⟩ | (simp [bits3] at h)

private theorem gf128_add_cancel_right (x y : GF128) : x + y + y = x := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem gf128_echelon_reconstruct {x a0 a1 a2 : GF128}
    (h : a0 = add (add x a2) a1) : a0 + a1 + a2 = x := by
  rw [h]
  change x + a2 + a1 + a1 + a2 = x
  rw [gf128_add_cancel_right, gf128_add_cancel_right]

private theorem add_eval_three {r : Fin 3 → ℕ} (e : (i : Fin 3) → Fin (r i) → GF128)
    (idx : ∀ i : Fin 3, Fin (r i)) :
    (AddCover.mk 3 r e).eval idx = e 0 (idx 0) + e 1 (idx 1) + e 2 (idx 2) := by
  rw [AddCover.eval_eq_sum, Fin.sum_univ_three]

/-- Table 1 blocks for `β₁` of type `(4, 4, 8)`. -/
@[expose]
public def beta1Entry : (i : Fin 3) → Fin (![4, 4, 8] i) → GF128
  | ⟨0, _⟩ => ![ofBits 0 0 0 0 0 0 0, ofBits 1 0 0 0 0 0 0,
                ofBits 0 1 0 0 0 0 0, ofBits 1 1 0 0 0 0 0]
  | ⟨1, _⟩ => ![ofBits 0 1 0 0 0 0 0, ofBits 1 0 1 0 0 0 0,
                ofBits 1 1 0 1 0 0 0, ofBits 0 0 1 1 0 0 0]
  | ⟨2, _⟩ => ![ofBits 1 0 1 1 0 0 0, ofBits 1 0 1 1 1 0 0,
                ofBits 0 0 1 1 0 1 0, ofBits 1 1 1 0 1 1 0,
                ofBits 0 0 1 1 0 0 1, ofBits 0 1 1 1 1 0 1,
                ofBits 1 1 1 1 0 1 1, ofBits 0 1 1 1 1 1 1]

/-- Table 1 echelon factorization for `β₁` (matching Step 10 of `arXiv:2504.11804`). -/
@[expose]
public def beta1Factor (x : GF128) : ∀ i : Fin 3, Fin (![4, 4, 8] i) :=
  let j2 : Fin 8 := bits3 x.b4 x.b5 x.b6
  let r1 := add x (beta1Entry 2 j2)
  let j1 : Fin 4 := bits2 r1.b2 r1.b3
  let r0 := add r1 (beta1Entry 1 j1)
  let j0 : Fin 4 := bits2 r0.b0 r0.b1
  fun i => match i with
    | ⟨0, _⟩ => j0
    | ⟨1, _⟩ => j1
    | ⟨2, _⟩ => j2

/-- Generic echelon correctness for `(4, 4, 8)` upper-triangular signatures. -/
private theorem echelon448_spec
    (e : (i : Fin 3) → Fin (![4, 4, 8] i) → GF128)
    (h0 : ∀ j : Fin 4, bits2 (e 0 j).b0 (e 0 j).b1 = j ∧
      (e 0 j).b2 = false ∧ (e 0 j).b3 = false ∧ (e 0 j).b4 = false ∧
      (e 0 j).b5 = false ∧ (e 0 j).b6 = false)
    (h1 : ∀ j : Fin 4, bits2 (e 1 j).b2 (e 1 j).b3 = j ∧
      (e 1 j).b4 = false ∧ (e 1 j).b5 = false ∧ (e 1 j).b6 = false)
    (h2 : ∀ j : Fin 8, bits3 (e 2 j).b4 (e 2 j).b5 (e 2 j).b6 = j) :
    let fac : GF128 → ∀ i : Fin 3, Fin (![4, 4, 8] i) := fun x =>
      let j2 : Fin 8 := bits3 x.b4 x.b5 x.b6
      let r1 := add x (e 2 j2)
      let j1 : Fin 4 := bits2 r1.b2 r1.b3
      let r0 := add r1 (e 1 j1)
      let j0 : Fin 4 := bits2 r0.b0 r0.b1
      fun | ⟨0, _⟩ => j0 | ⟨1, _⟩ => j1 | ⟨2, _⟩ => j2
    (∀ x : GF128, (AddCover.mk 3 ![4, 4, 8] e).eval (fac x) = x) ∧
    (∀ idx : (AddCover.mk 3 ![4, 4, 8] e).Index,
      fac ((AddCover.mk 3 ![4, 4, 8] e).eval idx) = idx) := by
  intro fac
  constructor
  · intro x
    rw [add_eval_three]
    dsimp only [fac]
    set j2 : Fin 8 := bits3 x.b4 x.b5 x.b6
    set r1 : GF128 := add x (e 2 j2)
    set j1 : Fin 4 := bits2 r1.b2 r1.b3
    set r0 : GF128 := add r1 (e 1 j1)
    set j0 : Fin 4 := bits2 r0.b0 r0.b1
    have hb2 := bits3_inj (h2 j2)
    have hr1_hi : r1.b4 = false ∧ r1.b5 = false ∧ r1.b6 = false := by
      simp [r1, add, hb2.1, hb2.2.1, hb2.2.2]
    have hb1 := bits2_inj (h1 j1).1
    have hr0_hi : r0.b2 = false ∧ r0.b3 = false ∧ r0.b4 = false ∧
        r0.b5 = false ∧ r0.b6 = false := by
      simp [r0, add, hb1.1, hb1.2, hr1_hi.1, hr1_hi.2.1, hr1_hi.2.2,
        (h1 j1).2.1, (h1 j1).2.2.1, (h1 j1).2.2.2]
    have hb0 := bits2_inj (h0 j0).1
    have he0 : e 0 j0 = r0 := by
      ext
      · exact hb0.1
      · exact hb0.2
      · rw [(h0 j0).2.1, hr0_hi.1]
      · rw [(h0 j0).2.2.1, hr0_hi.2.1]
      · rw [(h0 j0).2.2.2.1, hr0_hi.2.2.1]
      · rw [(h0 j0).2.2.2.2.1, hr0_hi.2.2.2.1]
      · rw [(h0 j0).2.2.2.2.2, hr0_hi.2.2.2.2]
    exact gf128_echelon_reconstruct he0
  · intro idx
    rw [add_eval_three]
    set j0 : Fin 4 := idx 0
    set j1 : Fin 4 := idx 1
    set j2 : Fin 8 := idx 2
    set x : GF128 := e 0 j0 + e 1 j1 + e 2 j2
    have hx_hi : x.b4 = (e 2 j2).b4 ∧ x.b5 = (e 2 j2).b5 ∧ x.b6 = (e 2 j2).b6 := by
      change (add (add (e 0 j0) (e 1 j1)) (e 2 j2)).b4 = (e 2 j2).b4 ∧
        (add (add (e 0 j0) (e 1 j1)) (e 2 j2)).b5 = (e 2 j2).b5 ∧
        (add (add (e 0 j0) (e 1 j1)) (e 2 j2)).b6 = (e 2 j2).b6
      simp [add, (h0 j0).2.2.2.1, (h0 j0).2.2.2.2.1, (h0 j0).2.2.2.2.2,
        (h1 j1).2.1, (h1 j1).2.2.1, (h1 j1).2.2.2]
    have hj2 : bits3 x.b4 x.b5 x.b6 = j2 := by
      rw [hx_hi.1, hx_hi.2.1, hx_hi.2.2, h2 j2]
    have hr1 : add x (e 2 j2) = e 0 j0 + e 1 j1 := by
      change x + e 2 j2 = e 0 j0 + e 1 j1
      exact gf128_add_cancel_right _ _
    have hr1_mid : (add x (e 2 j2)).b2 = (e 1 j1).b2 ∧ (add x (e 2 j2)).b3 = (e 1 j1).b3 := by
      rw [hr1]
      change (add (e 0 j0) (e 1 j1)).b2 = (e 1 j1).b2 ∧
        (add (e 0 j0) (e 1 j1)).b3 = (e 1 j1).b3
      simp [add, (h0 j0).2.1, (h0 j0).2.2.1]
    have hj1 : bits2 (add x (e 2 j2)).b2 (add x (e 2 j2)).b3 = j1 := by
      rw [hr1_mid.1, hr1_mid.2, (h1 j1).1]
    have hr0 : add (add x (e 2 j2)) (e 1 j1) = e 0 j0 := by
      rw [hr1]
      change e 0 j0 + e 1 j1 + e 1 j1 = e 0 j0
      exact gf128_add_cancel_right _ _
    have hj0 : bits2 (add (add x (e 2 j2)) (e 1 j1)).b0
        (add (add x (e 2 j2)) (e 1 j1)).b1 = j0 := by
      rw [hr0, (h0 j0).1]
    funext i
    fin_cases i
    · dsimp only [fac]; rw [hj2, hj1]; exact hj0
    · dsimp only [fac]; rw [hj2]; exact hj1
    · dsimp only [fac]; exact hj2

/-- Generic echelon correctness for `(8, 4, 4)` upper-triangular signatures. -/
private theorem echelon844_spec
    (e : (i : Fin 3) → Fin (![8, 4, 4] i) → GF128)
    (h0 : ∀ j : Fin 8, bits3 (e 0 j).b0 (e 0 j).b1 (e 0 j).b2 = j ∧
      (e 0 j).b3 = false ∧ (e 0 j).b4 = false ∧ (e 0 j).b5 = false ∧ (e 0 j).b6 = false)
    (h1 : ∀ j : Fin 4, bits2 (e 1 j).b3 (e 1 j).b4 = j ∧
      (e 1 j).b5 = false ∧ (e 1 j).b6 = false)
    (h2 : ∀ j : Fin 4, bits2 (e 2 j).b5 (e 2 j).b6 = j) :
    let fac : GF128 → ∀ i : Fin 3, Fin (![8, 4, 4] i) := fun x =>
      let j2 : Fin 4 := bits2 x.b5 x.b6
      let r1 := add x (e 2 j2)
      let j1 : Fin 4 := bits2 r1.b3 r1.b4
      let r0 := add r1 (e 1 j1)
      let j0 : Fin 8 := bits3 r0.b0 r0.b1 r0.b2
      fun | ⟨0, _⟩ => j0 | ⟨1, _⟩ => j1 | ⟨2, _⟩ => j2
    (∀ x : GF128, (AddCover.mk 3 ![8, 4, 4] e).eval (fac x) = x) ∧
    (∀ idx : (AddCover.mk 3 ![8, 4, 4] e).Index,
      fac ((AddCover.mk 3 ![8, 4, 4] e).eval idx) = idx) := by
  intro fac
  constructor
  · intro x
    rw [add_eval_three]
    dsimp only [fac]
    set j2 : Fin 4 := bits2 x.b5 x.b6
    set r1 : GF128 := add x (e 2 j2)
    set j1 : Fin 4 := bits2 r1.b3 r1.b4
    set r0 : GF128 := add r1 (e 1 j1)
    set j0 : Fin 8 := bits3 r0.b0 r0.b1 r0.b2
    have hb2 := bits2_inj (h2 j2)
    have hr1_hi : r1.b5 = false ∧ r1.b6 = false := by
      simp [r1, add, hb2.1, hb2.2]
    have hb1 := bits2_inj (h1 j1).1
    have hr0_hi : r0.b3 = false ∧ r0.b4 = false ∧ r0.b5 = false ∧ r0.b6 = false := by
      simp [r0, add, hb1.1, hb1.2, hr1_hi.1, hr1_hi.2, (h1 j1).2.1, (h1 j1).2.2]
    have hb0 := bits3_inj (h0 j0).1
    have he0 : e 0 j0 = r0 := by
      ext
      · exact hb0.1
      · exact hb0.2.1
      · exact hb0.2.2
      · rw [(h0 j0).2.1, hr0_hi.1]
      · rw [(h0 j0).2.2.1, hr0_hi.2.1]
      · rw [(h0 j0).2.2.2.1, hr0_hi.2.2.1]
      · rw [(h0 j0).2.2.2.2, hr0_hi.2.2.2]
    exact gf128_echelon_reconstruct he0
  · intro idx
    rw [add_eval_three]
    set j0 : Fin 8 := idx 0
    set j1 : Fin 4 := idx 1
    set j2 : Fin 4 := idx 2
    set x : GF128 := e 0 j0 + e 1 j1 + e 2 j2
    have hx_hi : x.b5 = (e 2 j2).b5 ∧ x.b6 = (e 2 j2).b6 := by
      change (add (add (e 0 j0) (e 1 j1)) (e 2 j2)).b5 = (e 2 j2).b5 ∧
        (add (add (e 0 j0) (e 1 j1)) (e 2 j2)).b6 = (e 2 j2).b6
      simp [add, (h0 j0).2.2.2.1, (h0 j0).2.2.2.2, (h1 j1).2.1, (h1 j1).2.2]
    have hj2 : bits2 x.b5 x.b6 = j2 := by
      rw [hx_hi.1, hx_hi.2, h2 j2]
    have hr1 : add x (e 2 j2) = e 0 j0 + e 1 j1 := by
      change x + e 2 j2 = e 0 j0 + e 1 j1
      exact gf128_add_cancel_right _ _
    have hr1_mid : (add x (e 2 j2)).b3 = (e 1 j1).b3 ∧ (add x (e 2 j2)).b4 = (e 1 j1).b4 := by
      rw [hr1]
      change (add (e 0 j0) (e 1 j1)).b3 = (e 1 j1).b3 ∧
        (add (e 0 j0) (e 1 j1)).b4 = (e 1 j1).b4
      simp [add, (h0 j0).2.1, (h0 j0).2.2.1]
    have hj1 : bits2 (add x (e 2 j2)).b3 (add x (e 2 j2)).b4 = j1 := by
      rw [hr1_mid.1, hr1_mid.2, (h1 j1).1]
    have hr0 : add (add x (e 2 j2)) (e 1 j1) = e 0 j0 := by
      rw [hr1]
      change e 0 j0 + e 1 j1 + e 1 j1 = e 0 j0
      exact gf128_add_cancel_right _ _
    have hj0 : bits3 (add (add x (e 2 j2)) (e 1 j1)).b0
        (add (add x (e 2 j2)) (e 1 j1)).b1 (add (add x (e 2 j2)) (e 1 j1)).b2 = j0 := by
      rw [hr0, (h0 j0).1]
    funext i
    fin_cases i
    · dsimp only [fac]; rw [hj2, hj1]; exact hj0
    · dsimp only [fac]; rw [hj2]; exact hj1
    · dsimp only [fac]; exact hj2

/-- Generic echelon correctness for `(4, 8, 4)` upper-triangular signatures. -/
private theorem echelon484_spec
    (e : (i : Fin 3) → Fin (![4, 8, 4] i) → GF128)
    (h0 : ∀ j : Fin 4, bits2 (e 0 j).b0 (e 0 j).b1 = j ∧
      (e 0 j).b2 = false ∧ (e 0 j).b3 = false ∧ (e 0 j).b4 = false ∧
      (e 0 j).b5 = false ∧ (e 0 j).b6 = false)
    (h1 : ∀ j : Fin 8, bits3 (e 1 j).b2 (e 1 j).b3 (e 1 j).b4 = j ∧
      (e 1 j).b5 = false ∧ (e 1 j).b6 = false)
    (h2 : ∀ j : Fin 4, bits2 (e 2 j).b5 (e 2 j).b6 = j) :
    let fac : GF128 → ∀ i : Fin 3, Fin (![4, 8, 4] i) := fun x =>
      let j2 : Fin 4 := bits2 x.b5 x.b6
      let r1 := add x (e 2 j2)
      let j1 : Fin 8 := bits3 r1.b2 r1.b3 r1.b4
      let r0 := add r1 (e 1 j1)
      let j0 : Fin 4 := bits2 r0.b0 r0.b1
      fun | ⟨0, _⟩ => j0 | ⟨1, _⟩ => j1 | ⟨2, _⟩ => j2
    (∀ x : GF128, (AddCover.mk 3 ![4, 8, 4] e).eval (fac x) = x) ∧
    (∀ idx : (AddCover.mk 3 ![4, 8, 4] e).Index,
      fac ((AddCover.mk 3 ![4, 8, 4] e).eval idx) = idx) := by
  intro fac
  constructor
  · intro x
    rw [add_eval_three]
    dsimp only [fac]
    set j2 : Fin 4 := bits2 x.b5 x.b6
    set r1 : GF128 := add x (e 2 j2)
    set j1 : Fin 8 := bits3 r1.b2 r1.b3 r1.b4
    set r0 : GF128 := add r1 (e 1 j1)
    set j0 : Fin 4 := bits2 r0.b0 r0.b1
    have hb2 := bits2_inj (h2 j2)
    have hr1_hi : r1.b5 = false ∧ r1.b6 = false := by
      simp [r1, add, hb2.1, hb2.2]
    have hb1 := bits3_inj (h1 j1).1
    have hr0_hi : r0.b2 = false ∧ r0.b3 = false ∧ r0.b4 = false ∧
        r0.b5 = false ∧ r0.b6 = false := by
      simp [r0, add, hb1.1, hb1.2.1, hb1.2.2, hr1_hi.1, hr1_hi.2, (h1 j1).2.1, (h1 j1).2.2]
    have hb0 := bits2_inj (h0 j0).1
    have he0 : e 0 j0 = r0 := by
      ext
      · exact hb0.1
      · exact hb0.2
      · rw [(h0 j0).2.1, hr0_hi.1]
      · rw [(h0 j0).2.2.1, hr0_hi.2.1]
      · rw [(h0 j0).2.2.2.1, hr0_hi.2.2.1]
      · rw [(h0 j0).2.2.2.2.1, hr0_hi.2.2.2.1]
      · rw [(h0 j0).2.2.2.2.2, hr0_hi.2.2.2.2]
    exact gf128_echelon_reconstruct he0
  · intro idx
    rw [add_eval_three]
    set j0 : Fin 4 := idx 0
    set j1 : Fin 8 := idx 1
    set j2 : Fin 4 := idx 2
    set x : GF128 := e 0 j0 + e 1 j1 + e 2 j2
    have hx_hi : x.b5 = (e 2 j2).b5 ∧ x.b6 = (e 2 j2).b6 := by
      change (add (add (e 0 j0) (e 1 j1)) (e 2 j2)).b5 = (e 2 j2).b5 ∧
        (add (add (e 0 j0) (e 1 j1)) (e 2 j2)).b6 = (e 2 j2).b6
      simp [add, (h0 j0).2.2.2.2.1, (h0 j0).2.2.2.2.2, (h1 j1).2.1, (h1 j1).2.2]
    have hj2 : bits2 x.b5 x.b6 = j2 := by
      rw [hx_hi.1, hx_hi.2, h2 j2]
    have hr1 : add x (e 2 j2) = e 0 j0 + e 1 j1 := by
      change x + e 2 j2 = e 0 j0 + e 1 j1
      exact gf128_add_cancel_right _ _
    have hr1_mid : (add x (e 2 j2)).b2 = (e 1 j1).b2 ∧ (add x (e 2 j2)).b3 = (e 1 j1).b3 ∧
        (add x (e 2 j2)).b4 = (e 1 j1).b4 := by
      rw [hr1]
      change (add (e 0 j0) (e 1 j1)).b2 = (e 1 j1).b2 ∧
        (add (e 0 j0) (e 1 j1)).b3 = (e 1 j1).b3 ∧
        (add (e 0 j0) (e 1 j1)).b4 = (e 1 j1).b4
      simp [add, (h0 j0).2.1, (h0 j0).2.2.1, (h0 j0).2.2.2.1]
    have hj1 : bits3 (add x (e 2 j2)).b2 (add x (e 2 j2)).b3 (add x (e 2 j2)).b4 = j1 := by
      rw [hr1_mid.1, hr1_mid.2.1, hr1_mid.2.2, (h1 j1).1]
    have hr0 : add (add x (e 2 j2)) (e 1 j1) = e 0 j0 := by
      rw [hr1]
      change e 0 j0 + e 1 j1 + e 1 j1 = e 0 j0
      exact gf128_add_cancel_right _ _
    have hj0 : bits2 (add (add x (e 2 j2)) (e 1 j1)).b0
        (add (add x (e 2 j2)) (e 1 j1)).b1 = j0 := by
      rw [hr0, (h0 j0).1]
    funext i
    fin_cases i
    · dsimp only [fac]; rw [hj2, hj1]; exact hj0
    · dsimp only [fac]; rw [hj2]; exact hj1
    · dsimp only [fac]; exact hj2

private theorem beta1_spec :
    (∀ x : GF128, (AddCover.mk 3 ![4, 4, 8] beta1Entry).eval (beta1Factor x) = x) ∧
    (∀ idx : (AddCover.mk 3 ![4, 4, 8] beta1Entry).Index,
      beta1Factor ((AddCover.mk 3 ![4, 4, 8] beta1Entry).eval idx) = idx) :=
  echelon448_spec beta1Entry
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide)

/-- Concrete tame additive logarithmic signature `β₁` from Table 1 (type `(4, 4, 8)`). -/
@[expose]
public def tableBeta₁ : TameAddLogSignature GF128 where
  len := 3
  blockSize := ![4, 4, 8]
  entry := beta1Entry
  factor := beta1Factor
  eval_factor := by exact beta1_spec.1
  factor_eval := by exact beta1_spec.2

/-- Table 1 blocks for `β₂` of type `(8, 4, 4)`. -/
@[expose]
public def beta2Entry : (i : Fin 3) → Fin (![8, 4, 4] i) → GF128
  | ⟨0, _⟩ => ![ofBits 0 0 0 0 0 0 0, ofBits 1 0 0 0 0 0 0,
                ofBits 0 1 0 0 0 0 0, ofBits 1 1 0 0 0 0 0,
                ofBits 0 0 1 0 0 0 0, ofBits 1 0 1 0 0 0 0,
                ofBits 0 1 1 0 0 0 0, ofBits 1 1 1 0 0 0 0]
  | ⟨1, _⟩ => ![ofBits 1 1 0 0 0 0 0, ofBits 0 1 1 1 0 0 0,
                ofBits 0 1 0 0 1 0 0, ofBits 0 1 0 1 1 0 0]
  | ⟨2, _⟩ => ![ofBits 0 0 1 0 1 0 0, ofBits 0 0 1 0 0 1 0,
                ofBits 1 0 0 1 0 0 1, ofBits 0 1 1 0 0 1 1]

/-- Table 1 echelon factorization for `β₂` (matching Step 12 of `arXiv:2504.11804`). -/
@[expose]
public def beta2Factor (x : GF128) : ∀ i : Fin 3, Fin (![8, 4, 4] i) :=
  let j2 : Fin 4 := bits2 x.b5 x.b6
  let r1 := add x (beta2Entry 2 j2)
  let j1 : Fin 4 := bits2 r1.b3 r1.b4
  let r0 := add r1 (beta2Entry 1 j1)
  let j0 : Fin 8 := bits3 r0.b0 r0.b1 r0.b2
  fun i => match i with
    | ⟨0, _⟩ => j0
    | ⟨1, _⟩ => j1
    | ⟨2, _⟩ => j2

private theorem beta2_spec :
    (∀ x : GF128, (AddCover.mk 3 ![8, 4, 4] beta2Entry).eval (beta2Factor x) = x) ∧
    (∀ idx : (AddCover.mk 3 ![8, 4, 4] beta2Entry).Index,
      beta2Factor ((AddCover.mk 3 ![8, 4, 4] beta2Entry).eval idx) = idx) :=
  echelon844_spec beta2Entry
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide)

/-- Concrete tame additive logarithmic signature `β₂` from Table 1 (type `(8, 4, 4)`). -/
@[expose]
public def tableBeta₂ : TameAddLogSignature GF128 where
  len := 3
  blockSize := ![8, 4, 4]
  entry := beta2Entry
  factor := beta2Factor
  eval_factor := by exact beta2_spec.1
  factor_eval := by exact beta2_spec.2

/-- Table 1 blocks for `β₃` of type `(4, 8, 4)`. -/
@[expose]
public def beta3Entry : (i : Fin 3) → Fin (![4, 8, 4] i) → GF128
  | ⟨0, _⟩ => ![ofBits 0 0 0 0 0 0 0, ofBits 1 0 0 0 0 0 0,
                ofBits 0 1 0 0 0 0 0, ofBits 1 1 0 0 0 0 0]
  | ⟨1, _⟩ => ![ofBits 1 1 0 0 0 0 0, ofBits 1 0 1 0 0 0 0,
                ofBits 1 0 0 1 0 0 0, ofBits 0 0 1 1 0 0 0,
                ofBits 1 1 0 0 1 0 0, ofBits 1 0 1 0 1 0 0,
                ofBits 0 1 0 1 1 0 0, ofBits 1 0 1 1 1 0 0]
  | ⟨2, _⟩ => ![ofBits 0 0 0 0 1 0 0, ofBits 0 0 1 1 0 1 0,
                ofBits 0 1 1 1 1 0 1, ofBits 1 0 0 1 1 1 1]

/-- Table 1 echelon factorization for `β₃` (matching Step 14 of `arXiv:2504.11804`). -/
@[expose]
public def beta3Factor (x : GF128) : ∀ i : Fin 3, Fin (![4, 8, 4] i) :=
  let j2 : Fin 4 := bits2 x.b5 x.b6
  let r1 := add x (beta3Entry 2 j2)
  let j1 : Fin 8 := bits3 r1.b2 r1.b3 r1.b4
  let r0 := add r1 (beta3Entry 1 j1)
  let j0 : Fin 4 := bits2 r0.b0 r0.b1
  fun i => match i with
    | ⟨0, _⟩ => j0
    | ⟨1, _⟩ => j1
    | ⟨2, _⟩ => j2

private theorem beta3_spec :
    (∀ x : GF128, (AddCover.mk 3 ![4, 8, 4] beta3Entry).eval (beta3Factor x) = x) ∧
    (∀ idx : (AddCover.mk 3 ![4, 8, 4] beta3Entry).Index,
      beta3Factor ((AddCover.mk 3 ![4, 8, 4] beta3Entry).eval idx) = idx) :=
  echelon484_spec beta3Entry
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide)

/-- Concrete tame additive logarithmic signature `β₃` from Table 1 (type `(4, 8, 4)`). -/
@[expose]
public def tableBeta₃ : TameAddLogSignature GF128 where
  len := 3
  blockSize := ![4, 8, 4]
  entry := beta3Entry
  factor := beta3Factor
  eval_factor := by exact beta3_spec.1
  factor_eval := by exact beta3_spec.2

/-- Table 1 blocks for `β₄` of type `(4, 4, 8)`. -/
@[expose]
public def beta4Entry : (i : Fin 3) → Fin (![4, 4, 8] i) → GF128
  | ⟨0, _⟩ => ![ofBits 0 0 0 0 0 0 0, ofBits 1 0 0 0 0 0 0,
                ofBits 0 1 0 0 0 0 0, ofBits 1 1 0 0 0 0 0]
  | ⟨1, _⟩ => ![ofBits 0 0 0 0 0 0 0, ofBits 0 1 1 0 0 0 0,
                ofBits 1 1 0 1 0 0 0, ofBits 0 0 1 1 0 0 0]
  | ⟨2, _⟩ => ![ofBits 1 1 0 1 0 0 0, ofBits 1 0 1 1 1 0 0,
                ofBits 0 1 0 1 0 1 0, ofBits 0 1 1 1 1 1 0,
                ofBits 0 1 1 0 0 0 1, ofBits 1 1 1 0 1 0 1,
                ofBits 0 0 1 1 0 1 1, ofBits 0 0 0 1 1 1 1]

/-- Table 1 echelon factorization for `β₄` (matching Step 16 of `arXiv:2504.11804`). -/
@[expose]
public def beta4Factor (x : GF128) : ∀ i : Fin 3, Fin (![4, 4, 8] i) :=
  let j2 : Fin 8 := bits3 x.b4 x.b5 x.b6
  let r1 := add x (beta4Entry 2 j2)
  let j1 : Fin 4 := bits2 r1.b2 r1.b3
  let r0 := add r1 (beta4Entry 1 j1)
  let j0 : Fin 4 := bits2 r0.b0 r0.b1
  fun i => match i with
    | ⟨0, _⟩ => j0
    | ⟨1, _⟩ => j1
    | ⟨2, _⟩ => j2

private theorem beta4_spec :
    (∀ x : GF128, (AddCover.mk 3 ![4, 4, 8] beta4Entry).eval (beta4Factor x) = x) ∧
    (∀ idx : (AddCover.mk 3 ![4, 4, 8] beta4Entry).Index,
      beta4Factor ((AddCover.mk 3 ![4, 4, 8] beta4Entry).eval idx) = idx) :=
  echelon448_spec beta4Entry
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide)

/-- Concrete tame additive logarithmic signature `β₄` from Table 1 (type `(4, 4, 8)`). -/
@[expose]
public def tableBeta₄ : TameAddLogSignature GF128 where
  len := 3
  blockSize := ![4, 4, 8]
  entry := beta4Entry
  factor := beta4Factor
  eval_factor := by exact beta4_spec.1
  factor_eval := by exact beta4_spec.2

/-- Step 5 mixed-radix factorizations (`arXiv:2504.11804`, *COMPUTATIONAL VALIDATION*):
`R₁ = 20 ↔ (0, 1, 1)`, `R₂ = 21 ↔ (5, 2, 0)`, `R₃ = 107 ↔ (3, 2, 3)`, `R₄ = 108 ↔ (0, 3, 6)`. -/
public theorem validation_step5_mixedRadix :
    (let d := mixedRadixDecode ![4, 4, 8] ⟨20, by simp [Fin.prod_univ_three]⟩;
      ((d 0).1, (d 1).1, (d 2).1) = (0, 1, 1)) ∧
    (let d := mixedRadixDecode ![8, 4, 4] ⟨21, by simp [Fin.prod_univ_three]⟩;
      ((d 0).1, (d 1).1, (d 2).1) = (5, 2, 0)) ∧
    (let d := mixedRadixDecode ![4, 8, 4] ⟨107, by simp [Fin.prod_univ_three]⟩;
      ((d 0).1, (d 1).1, (d 2).1) = (3, 2, 3)) ∧
    (let d := mixedRadixDecode ![4, 4, 8] ⟨108, by simp [Fin.prod_univ_three]⟩;
      ((d 0).1, (d 1).1, (d 2).1) = (0, 3, 6)) := by
  decide

private theorem prod_three_eq (a b c : ℕ) : (∏ i : Fin 3, ![a, b, c] i) = a * b * c := by
  rw [Fin.prod_univ_three]
  rfl

/-- Steps 9–16 Table 1 signature evaluations and exact scalar factorizations:
`β₁(20) = α^34`, `β₂(21) = α^31`, `β₃(107) = α^74`, `β₄(108) = α^36`. -/
public theorem validation_beta_eval_and_factor :
    tableBeta₁.toAddCover.evalNat
      ⟨20, by change 20 < ∏ i : Fin 3, ![4, 4, 8] i; rw [prod_three_eq]; decide⟩ = alpha ^ 34 ∧
    (tableBeta₁.factorNat (alpha ^ 34)).1 = 20 ∧
    tableBeta₂.toAddCover.evalNat
      ⟨21, by change 21 < ∏ i : Fin 3, ![8, 4, 4] i; rw [prod_three_eq]; decide⟩ = alpha ^ 31 ∧
    (tableBeta₂.factorNat (alpha ^ 31)).1 = 21 ∧
    tableBeta₃.toAddCover.evalNat
      ⟨107, by change 107 < ∏ i : Fin 3, ![4, 8, 4] i; rw [prod_three_eq]; decide⟩ = alpha ^ 74 ∧
    (tableBeta₃.factorNat (alpha ^ 74)).1 = 107 ∧
    tableBeta₄.toAddCover.evalNat
      ⟨108, by change 108 < ∏ i : Fin 3, ![4, 4, 8] i; rw [prod_three_eq]; decide⟩ = alpha ^ 36 ∧
    (tableBeta₄.factorNat (alpha ^ 36)).1 = 108 := by
  decide

/-- Steps 6, 8, 11, 13, 15 exact group-product and peeling identities for `y₂` in
$A_4(\mathbb{F}_{2^7}, \mathrm{Frob})$. -/
public theorem validation_y2_and_peeling :
    let g1 := mkS4 (alpha ^ 107) (alpha ^ 112) (alpha ^ 56) (alpha ^ 115)
    let g2 := mkS4 (alpha ^ 46) (alpha ^ 120) (alpha ^ 59) (alpha ^ 8)
    let g3 := mkS4 (alpha ^ 20) (alpha ^ 43) (alpha ^ 89) (alpha ^ 57)
    let g4 := mkS4 (alpha ^ 87) (alpha ^ 118) (alpha ^ 52) (alpha ^ 74)
    let y2 := g1 * g2 * g3 * g4
    let y2_1 := g1⁻¹ * y2
    let y2_2 := g2⁻¹ * y2_1
    let y2_3 := g3⁻¹ * y2_2
    y2 = mkS4 (alpha ^ 100) (alpha ^ 51) (alpha ^ 11) (alpha ^ 52) ∧
    y2_1 = mkS4 (alpha ^ 103) (alpha ^ 36) (alpha ^ 97) (alpha ^ 113) ∧
    y2_2 = mkS4 (alpha ^ 85) (alpha ^ 29) (alpha ^ 44) (alpha ^ 77) ∧
    y2_3 = mkS4 (alpha ^ 87) (alpha ^ 118) (alpha ^ 52) (alpha ^ 74) := by
  intro g1 g2 g3 g4 y2 y2_1 y2_2 y2_3
  have hy2 : y2 = mkS4 (alpha ^ 100) (alpha ^ 51) (alpha ^ 11) (alpha ^ 52) := by
    dsimp only [y2, g1, g2, g3, g4]
    rw [mkS4_mul, mkS4_mul, mkS4_mul]
    congr 1
  have hy2_1 : y2_1 = mkS4 (alpha ^ 103) (alpha ^ 36) (alpha ^ 97) (alpha ^ 113) := by
    dsimp only [y2_1, g1]
    rw [hy2, mkS4_inv, mkS4_mul]
    congr 1
  have hy2_2 : y2_2 = mkS4 (alpha ^ 85) (alpha ^ 29) (alpha ^ 44) (alpha ^ 77) := by
    dsimp only [y2_2, g2]
    rw [hy2_1, mkS4_inv, mkS4_mul]
    congr 1
  have hy2_3 : y2_3 = mkS4 (alpha ^ 87) (alpha ^ 118) (alpha ^ 52) (alpha ^ 74) := by
    dsimp only [y2_3, g3]
    rw [hy2_2, mkS4_inv, mkS4_mul]
    congr 1
  exact ⟨hy2, hy2_1, hy2_2, hy2_3⟩

/-- Steps 9, 11, 13, 15 exact left-cancellation `D* = (y₃^{(k-1)})⁻¹ * D^{(k)}` verification in
$A_4(\mathbb{F}_{2^7}, \mathrm{Frob})$, confirming exact coordinate-by-coordinate agreement with
every printed ciphertext recovery vector in `arXiv:2504.11804`. -/
public theorem validation_DStar_left_cancel :
    let D1 := mkS4 (alpha ^ 122) (alpha ^ 110) (alpha ^ 26) (alpha ^ 2)
    let y3 := mkS4 (alpha ^ 52) (alpha ^ 14) (alpha ^ 86) (alpha ^ 2)
    let D2 := mkS4 (alpha ^ 27) (alpha ^ 6) (alpha ^ 47) (alpha ^ 65)
    let y3_1 := mkS4 (alpha ^ 27) (alpha ^ 92) (alpha ^ 72) (alpha ^ 38)
    let D3 := mkS4 (alpha ^ 113) (alpha ^ 15) (alpha ^ 92) (alpha ^ 122)
    let y3_2 := mkS4 (alpha ^ 113) (alpha ^ 15) (alpha ^ 35) (alpha ^ 105)
    let D4 := mkS4 (alpha ^ 55) (alpha ^ 78) (alpha ^ 110) (alpha ^ 121)
    let y3_3 := mkS4 (alpha ^ 55) (alpha ^ 78) (alpha ^ 110) (alpha ^ 74)
    y3⁻¹ * D1 = mkS4 (alpha ^ 34) (alpha ^ 101) (alpha ^ 35) (alpha ^ 63) ∧
    y3_1⁻¹ * D2 = mkS4 0 (alpha ^ 31) (alpha ^ 20) (alpha ^ 35) ∧
    y3_2⁻¹ * D3 = mkS4 0 0 (alpha ^ 74) (alpha ^ 0) ∧
    y3_3⁻¹ * D4 = mkS4 0 0 0 (alpha ^ 36) := by
  intro D1 y3 D2 y3_1 D3 y3_2 D4 y3_3
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [D1, y3]; rw [mkS4_inv, mkS4_mul]; congr 1
  · dsimp only [D2, y3_1]; rw [mkS4_inv, mkS4_mul]; congr 1
  · dsimp only [D3, y3_2]; rw [mkS4_inv, mkS4_mul]; congr 1
  · dsimp only [D4, y3_3]; rw [mkS4_inv, mkS4_mul]; congr 1

end Table1AndValidation

section NonVacuityWitnesses

/-- Tuple of the four Table 1 tame logarithmic signatures `β₁, β₂, β₃, β₄`. -/
@[expose]
public def validationBetaTuple : Fin 4 → TameAddLogSignature GF128
  | ⟨0, _⟩ => tableBeta₁
  | ⟨1, _⟩ => tableBeta₂
  | ⟨2, _⟩ => tableBeta₃
  | ⟨3, _⟩ => tableBeta₄

/-- Every Table 1 signature has total size 128. -/
public theorem validationBeta_totalSize (k : Fin 4) :
    (validationBetaTuple k).toAddCover.totalSize = 128 := by
  fin_cases k
  · change (∏ i : Fin 3, ![4, 4, 8] i) = 128; rw [prod_three_eq]
  · change (∏ i : Fin 3, ![8, 4, 4] i) = 128; rw [prod_three_eq]
  · change (∏ i : Fin 3, ![4, 8, 4] i) = 128; rw [prod_three_eq]
  · change (∏ i : Fin 3, ![4, 4, 8] i) = 128; rw [prod_three_eq]

/-- Helper encoding a multi-index of `validationBetaTuple k` to `Fin 128`. -/
@[expose]
public def valEncode (k : Fin 4) (idx : (validationBetaTuple k).toAddCover.Index) : Fin 128 :=
  Fin.cast (validationBeta_totalSize k) (mixedRadixEncode (validationBetaTuple k).blockSize idx)

/-- Helper decoding `Fin 128` into a multi-index of `validationBetaTuple k`. -/
@[expose]
public def valDecode (k : Fin 4) (x : Fin 128) : (validationBetaTuple k).toAddCover.Index :=
  mixedRadixDecode (validationBetaTuple k).blockSize
    (Fin.cast (validationBeta_totalSize k).symm x)

private theorem valDecode_encode (k : Fin 4) (idx : (validationBetaTuple k).toAddCover.Index) :
    valDecode k (valEncode k idx) = idx := by
  unfold valDecode valEncode
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  exact mixedRadixDecode_encode _ idx

private theorem valEncode_decode (k : Fin 4) (x : Fin 128) :
    valEncode k (valDecode k x) = x := by
  unfold valEncode valDecode
  rw [mixedRadixEncode_decode, Fin.cast_cast, Fin.cast_eq_self]

/-- The cyclic permutation `π(R₁, R₂, R₃, R₄) = (R₃, R₁, R₂, R₄)` of Steps 7 and 17 on the joint
index type of `validationBetaTuple`. -/
@[expose]
public def validationPerm
    (idx : (k : Fin 4) → (validationBetaTuple k).toAddCover.Index) :
    (k : Fin 4) → (validationBetaTuple k).toAddCover.Index
  | ⟨0, _⟩ => valDecode ⟨0, by omega⟩ (valEncode ⟨2, by omega⟩ (idx ⟨2, by omega⟩))
  | ⟨1, _⟩ => valDecode ⟨1, by omega⟩ (valEncode ⟨0, by omega⟩ (idx ⟨0, by omega⟩))
  | ⟨2, _⟩ => valDecode ⟨2, by omega⟩ (valEncode ⟨1, by omega⟩ (idx ⟨1, by omega⟩))
  | ⟨3, _⟩ => idx ⟨3, by omega⟩

/-- Inverse of `validationPerm`: `(R'₁, R'₂, R'₃, R'₄) ↦ (R'₂, R'₃, R'₁, R'₄)`. -/
@[expose]
public def validationPermInv
    (idx : (k : Fin 4) → (validationBetaTuple k).toAddCover.Index) :
    (k : Fin 4) → (validationBetaTuple k).toAddCover.Index
  | ⟨0, _⟩ => valDecode ⟨0, by omega⟩ (valEncode ⟨1, by omega⟩ (idx ⟨1, by omega⟩))
  | ⟨1, _⟩ => valDecode ⟨1, by omega⟩ (valEncode ⟨2, by omega⟩ (idx ⟨2, by omega⟩))
  | ⟨2, _⟩ => valDecode ⟨2, by omega⟩ (valEncode ⟨0, by omega⟩ (idx ⟨0, by omega⟩))
  | ⟨3, _⟩ => idx ⟨3, by omega⟩

/-- Concrete non-degenerate `ProposedKeyPair` on $A_4(\mathbb{F}_{2^7}, \mathrm{Frob})$ built on
the exact Table 1 tame logarithmic signatures `tableBeta₁`–`tableBeta₄`, nonzero full-group cover
entries, non-central chaining elements, and `validationPerm`. -/
@[expose]
public def validationKeyPair : ProposedKeyPair GF128 4 (frobenius GF128 2) where
  beta := validationBetaTuple
  alphaEntry k i j :=
    mkS4 (alpha ^ (1 + 17 * k.1 + 5 * i.1 + j.1))
         (alpha ^ (3 + 11 * k.1 + 7 * i.1 + 2 * j.1))
         (alpha ^ (5 + 13 * k.1 + 3 * i.1 + 3 * j.1))
         (alpha ^ (7 + 19 * k.1 + 2 * i.1 + 4 * j.1))
  t k i :=
    mkS4 (alpha ^ (1 + 3 * k.1 + i.1))
         (alpha ^ (2 + 6 * k.1 + 2 * i.1))
         (alpha ^ (3 + 9 * k.1 + 3 * i.1))
         (alpha ^ (4 + 12 * k.1 + 4 * i.1))
  chain k hk := by
    have hk3 : k < 3 := by omega
    have hlen : (validationBetaTuple ⟨k, by omega⟩).len = 3 := by
      interval_cases k <;> rfl
    have hlast : (Fin.last (validationBetaTuple ⟨k, by omega⟩).len).1 = 3 := by
      rw [Fin.val_last, hlen]
    have hzero : (0 : Fin ((validationBetaTuple ⟨k + 1, hk⟩).len + 1)).1 = 0 := rfl
    apply GenSuzuki.ext
    funext v
    fin_cases v
    · change alpha ^ (1 + 3 * k + (Fin.last _).1) = alpha ^ (1 + 3 * (k + 1) + (0 : Fin _).1)
      rw [hlast, hzero]; congr 1
    · change alpha ^ (2 + 6 * k + 2 * (Fin.last _).1) =
        alpha ^ (2 + 6 * (k + 1) + 2 * (0 : Fin _).1)
      rw [hlast, hzero]; congr 1
    · change alpha ^ (3 + 9 * k + 3 * (Fin.last _).1) =
        alpha ^ (3 + 9 * (k + 1) + 3 * (0 : Fin _).1)
      rw [hlast, hzero]; congr 1
    · change alpha ^ (4 + 12 * k + 4 * (Fin.last _).1) =
        alpha ^ (4 + 12 * (k + 1) + 4 * (0 : Fin _).1)
      rw [hlast, hzero]; congr 1
  perm := validationPerm

/-- The paper's randomness tuple `R = (20, 21, 107, 108)` decoded into
`validationKeyPair.KeyIndex`. -/
@[expose]
public def validationRandomness : validationKeyPair.KeyIndex
  | ⟨0, _⟩ => valDecode ⟨0, by omega⟩ ⟨20, by decide⟩
  | ⟨1, _⟩ => valDecode ⟨1, by omega⟩ ⟨21, by decide⟩
  | ⟨2, _⟩ => valDecode ⟨2, by omega⟩ ⟨107, by decide⟩
  | ⟨3, _⟩ => valDecode ⟨3, by omega⟩ ⟨108, by decide⟩

/-- The paper's plaintext `m = S(α^78, α^10, α^20, α^21)` (Step 7 and Step 17). -/
@[expose]
public def validationMessage : GenSuzuki GF128 4 (frobenius GF128 2) :=
  mkS4 (alpha ^ 78) (alpha ^ 10) (alpha ^ 20) (alpha ^ 21)

private theorem validation_tail_coord0_ne_zero :
    ((validationKeyPair.alphaCover ⟨1, by omega⟩).eval
        (validationRandomness ⟨1, by omega⟩)).coords 0 +
      ((validationKeyPair.alphaCover ⟨2, by omega⟩).eval
        (validationRandomness ⟨2, by omega⟩)).coords 0 +
      ((validationKeyPair.alphaCover ⟨3, by omega⟩).eval
        (validationRandomness ⟨3, by omega⟩)).coords 0 ≠ 0 := by
  rw [validationKeyPair.alphaCover_eval_coords_zero,
      validationKeyPair.alphaCover_eval_coords_zero,
      validationKeyPair.alphaCover_eval_coords_zero]
  decide

/-- Unconditional joint non-vacuity witness for the proposed full-group MST3 scheme on
$A_4(\mathbb{F}_{2^7}, \mathrm{Frob})$:
1. All Step 2 cover coordinates are nonzero (`HasNonzeroAlphaEntries`);
2. All Step 3 chaining elements are non-central (`HasNonCentralChain`);
3. The Step 6 permutation `π` is bijective (`HasBijectivePerm`) and maps `(20, 21, 107, 108)` to
   `(107, 20, 21, 108)`;
4. Both right-cancellation and left-cancellation decryption recover `validationRandomness` and
   `validationMessage`;
5. Concrete Formalization Notes witness showing `(D^{(1)})_0 ≠ (α_0'(R_0))_0 + β_0(R_0)` (line 187)
   and `(D^{(2)})_0 ≠ 0` (line 205). -/
public theorem validationKeyPair_nonvacuity :
    validationKeyPair.HasNonzeroAlphaEntries ∧
    validationKeyPair.HasNonCentralChain ∧
    validationKeyPair.HasBijectivePerm ∧
    (valEncode ⟨0, by omega⟩ (validationPerm validationRandomness ⟨0, by omega⟩),
     valEncode ⟨1, by omega⟩ (validationPerm validationRandomness ⟨1, by omega⟩),
     valEncode ⟨2, by omega⟩ (validationPerm validationRandomness ⟨2, by omega⟩),
     valEncode ⟨3, by omega⟩ (validationPerm validationRandomness ⟨3, by omega⟩)) =
      (⟨107, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨108, by decide⟩) ∧
    proposedDecryptRight validationKeyPair
      (proposedEncrypt validationKeyPair validationMessage validationRandomness) =
      validationMessage ∧
    proposedDecryptLeft validationKeyPair
      (proposedEncrypt validationKeyPair validationMessage validationRandomness) =
      validationMessage ∧
    (validationKeyPair.t ⟨0, by omega⟩ 0 * validationKeyPair.evalGammaAll validationRandomness *
      (validationKeyPair.t ⟨3, by omega⟩ (Fin.last _))⁻¹).coords ⟨0, by omega⟩ ≠
      ((validationKeyPair.alphaCover ⟨0, by omega⟩).eval
        (validationRandomness ⟨0, by omega⟩)).coords ⟨0, by omega⟩ +
        (validationKeyPair.beta ⟨0, by omega⟩).toAddCover.eval
          (validationRandomness ⟨0, by omega⟩) ∧
    (validationKeyPair.t ⟨1, by omega⟩ 0 * validationKeyPair.evalGammaFrom 1 validationRandomness *
      (validationKeyPair.t ⟨3, by omega⟩ (Fin.last _))⁻¹).coords ⟨0, by omega⟩ ≠ 0 := by
  have halpha_ne : ∀ e : ℕ, (alpha ^ e : GF128) ≠ 0 := by
    intro e
    have h0 : (alpha : GF128) ≠ 0 := by decide
    exact pow_ne_zero e h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k i j v
    fin_cases v <;> exact halpha_ne _
  · intro k i hmem
    rw [center_genSuzuki_four_gf128, mem_lastCoordSubgroup_iff] at hmem
    have h0 := hmem ⟨0, by omega⟩ (by decide)
    exact halpha_ne _ h0
  · refine Function.bijective_iff_has_inverse.mpr ⟨validationPermInv, ?_, ?_⟩
    · intro idx
      funext k
      fin_cases k
      · change valDecode ⟨0, by omega⟩ (valEncode ⟨1, by omega⟩
            (valDecode ⟨1, by omega⟩ (valEncode ⟨0, by omega⟩ (idx ⟨0, by omega⟩)))) =
          idx ⟨0, by omega⟩
        rw [valEncode_decode]
        exact valDecode_encode ⟨0, by omega⟩ (idx ⟨0, by omega⟩)
      · change valDecode ⟨1, by omega⟩ (valEncode ⟨2, by omega⟩
            (valDecode ⟨2, by omega⟩ (valEncode ⟨1, by omega⟩ (idx ⟨1, by omega⟩)))) =
          idx ⟨1, by omega⟩
        rw [valEncode_decode]
        exact valDecode_encode ⟨1, by omega⟩ (idx ⟨1, by omega⟩)
      · change valDecode ⟨2, by omega⟩ (valEncode ⟨0, by omega⟩
            (valDecode ⟨0, by omega⟩ (valEncode ⟨2, by omega⟩ (idx ⟨2, by omega⟩)))) =
          idx ⟨2, by omega⟩
        rw [valEncode_decode]
        exact valDecode_encode ⟨2, by omega⟩ (idx ⟨2, by omega⟩)
      · rfl
    · intro idx
      funext k
      fin_cases k
      · change valDecode ⟨0, by omega⟩ (valEncode ⟨2, by omega⟩
            (valDecode ⟨2, by omega⟩ (valEncode ⟨0, by omega⟩ (idx ⟨0, by omega⟩)))) =
          idx ⟨0, by omega⟩
        rw [valEncode_decode]
        exact valDecode_encode ⟨0, by omega⟩ (idx ⟨0, by omega⟩)
      · change valDecode ⟨1, by omega⟩ (valEncode ⟨0, by omega⟩
            (valDecode ⟨0, by omega⟩ (valEncode ⟨1, by omega⟩ (idx ⟨1, by omega⟩)))) =
          idx ⟨1, by omega⟩
        rw [valEncode_decode]
        exact valDecode_encode ⟨1, by omega⟩ (idx ⟨1, by omega⟩)
      · change valDecode ⟨2, by omega⟩ (valEncode ⟨1, by omega⟩
            (valDecode ⟨1, by omega⟩ (valEncode ⟨2, by omega⟩ (idx ⟨2, by omega⟩)))) =
          idx ⟨2, by omega⟩
        rw [valEncode_decode]
        exact valDecode_encode ⟨2, by omega⟩ (idx ⟨2, by omega⟩)
      · rfl
  · simp only [validationPerm, validationRandomness, valEncode_decode]
  · exact (proposedDecryptRight_correct validationKeyPair validationMessage validationRandomness).2
  · exact (proposedDecryptLeft_correct validationKeyPair validationMessage validationRandomness).2
  · rw [validationKeyPair.D1_first_coord_eq validationRandomness]
    rw [Fin.sum_univ_four]
    intro heq
    have hcancel := add_right_cancel heq
    have hzero :
        ((validationKeyPair.alphaCover ⟨1, by omega⟩).eval
            (validationRandomness ⟨1, by omega⟩)).coords ⟨0, by omega⟩ +
          ((validationKeyPair.alphaCover ⟨2, by omega⟩).eval
            (validationRandomness ⟨2, by omega⟩)).coords ⟨0, by omega⟩ +
          ((validationKeyPair.alphaCover ⟨3, by omega⟩).eval
            (validationRandomness ⟨3, by omega⟩)).coords ⟨0, by omega⟩ = 0 := by
      have h0 :
          ((validationKeyPair.alphaCover ⟨0, by omega⟩).eval
              (validationRandomness ⟨0, by omega⟩)).coords ⟨0, by omega⟩ +
            (((validationKeyPair.alphaCover ⟨1, by omega⟩).eval
              (validationRandomness ⟨1, by omega⟩)).coords ⟨0, by omega⟩ +
             ((validationKeyPair.alphaCover ⟨2, by omega⟩).eval
              (validationRandomness ⟨2, by omega⟩)).coords ⟨0, by omega⟩ +
             ((validationKeyPair.alphaCover ⟨3, by omega⟩).eval
              (validationRandomness ⟨3, by omega⟩)).coords ⟨0, by omega⟩) =
            ((validationKeyPair.alphaCover ⟨0, by omega⟩).eval
              (validationRandomness ⟨0, by omega⟩)).coords ⟨0, by omega⟩ + 0 := by
        rw [add_zero]
        simpa [add_assoc] using hcancel
      exact add_left_cancel h0
    exact validation_tail_coord0_ne_zero hzero
  · rw [validationKeyPair.D2_first_coord_eq (by omega) validationRandomness]
    change (validationKeyPair.evalAlphaFrom 1 validationRandomness).coords 0 ≠ 0
    rw [validationKeyPair.evalAlphaFrom_coords_zero 1 validationRandomness]
    have hdrop : (List.finRange 4).drop 1 = [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := by
      decide
    rw [hdrop]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [← add_assoc]
    exact validation_tail_coord0_ne_zero

/-- Concrete non-degenerate `BasicKeyPair` on $A_4(\mathbb{F}_{2^7}, \mathrm{Frob})$ ($m = 2$,
$l = 4$) using `tableBeta₁` and `tableBeta₂`, witnessing non-vacuity of `basicDecrypt_correct` and
`basicSequentialAttack_correct`. -/
@[expose]
public def validationBasicKeyPair : BasicKeyPair GF128 2 (frobenius GF128 2) where
  beta
    | ⟨0, _⟩ => tableBeta₁
    | ⟨1, _⟩ => tableBeta₂
  alphaFirst
    | ⟨0, _⟩ => tableBeta₁.entry
    | ⟨1, _⟩ => tableBeta₂.entry
  alphaSecond
    | ⟨0, _⟩, i, j => alpha * tableBeta₁.entry i j
    | ⟨1, _⟩, i, j => alpha * tableBeta₂.entry i j
  t k i :=
    mkS4 (alpha ^ (1 + 3 * k.1 + i.1))
         (alpha ^ (2 + 6 * k.1 + 2 * i.1))
         (alpha ^ (3 + 9 * k.1 + 3 * i.1))
         (alpha ^ (4 + 12 * k.1 + 4 * i.1))
  chain k hk := by
    have hk1 : k = 0 := by omega
    subst hk1
    dsimp only
    have hlast : (Fin.last tableBeta₁.len).1 = 3 := rfl
    have hzero : (0 : Fin (tableBeta₂.len + 1)).1 = 0 := rfl
    rw [hlast, hzero]

/-- Unconditional joint non-vacuity witness for `BasicKeyPair`, `basicDecrypt_correct`, and
`basicSequentialAttack_correct` on $A_4(\mathbb{F}_{2^7}, \mathrm{Frob})$. -/
public theorem basicKeyPair_nonvacuity :
    let x : GenSuzuki GF128 4 (frobenius GF128 2) := mkS4 0 0 (alpha ^ 20) (alpha ^ 21)
    let idx : validationBasicKeyPair.KeyIndex := fun k => match k with
      | ⟨0, _⟩ => valDecode ⟨0, by omega⟩ ⟨20, by decide⟩
      | ⟨1, _⟩ => valDecode ⟨1, by omega⟩ ⟨21, by decide⟩
    x ∈ filtrationSubgroup (R := GF128) (l := 4) (θ := frobenius GF128 2) 2 ∧
    basicDecrypt validationBasicKeyPair (basicEncrypt validationBasicKeyPair x idx) = x ∧
    (∀ w : Fin 2,
      basicSequentialAttack validationBasicKeyPair 0
        (basicEncrypt validationBasicKeyPair x idx).y₁ w (Nat.zero_le w.1) = some (idx w)) := by
  intro x idx
  have hx : x ∈ filtrationSubgroup (R := GF128) (l := 4) (θ := frobenius GF128 2) 2 := by
    rw [mem_filtrationSubgroup_iff]
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · dsimp at hj; omega
    · dsimp at hj; omega
  refine ⟨hx, (basicDecrypt_correct validationBasicKeyPair x hx idx).2, ?_⟩
  intro w
  refine basicSequentialAttack_correct validationBasicKeyPair ?_ x hx idx w
  intro k j₁ j₂ heq
  dsimp only at heq
  have h1 := (validationBasicKeyPair.alphaCover_eval_mem_filtration_and_coord k j₁).2
  have h2 := (validationBasicKeyPair.alphaCover_eval_mem_filtration_and_coord k j₂).2
  rw [h1, h2] at heq
  have heq' : (validationBasicKeyPair.beta k).toAddCover.eval j₁ =
      (validationBasicKeyPair.beta k).toAddCover.eval j₂ := by
    rw [AddCover.eval_eq_sum, AddCover.eval_eq_sum]
    fin_cases k <;> exact heq
  exact (validationBasicKeyPair.beta k).isAddLogSignature.1 heq'

end NonVacuityWitnesses

end Papers.arxiv_2504_11804
