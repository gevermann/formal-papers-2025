module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.CodeDuBase

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2510_25578.Partitions
import Papers.arxiv_2510_25578.RootTrace

/-!
# Weight Distributions and Griesmer Optimality of `C_{D_u}` (Theorem `Th1` and Corollary)

Formalizes Section 3 (`Th1`, `Tables 8–13`, and the Griesmer optimality corollary) of
`main.tex` for $\mathcal{C}_{D_u}$, importing common arithmetic and
weight-assembly helpers from `CodeDuBase`:

1. **Exact Weight Distributions, Polynomials, and Enumerators (`Th1(1)–(6)`)**: closed-form
   `Set.weightDistribution`, `Set.weightPolynomial`, `Set.weightEnumerator`, verbatim `ℝ` bridges
   (`Tables 8–13`), exact nonzero weight counts in `Th1(1)–(3),(5)` and for $4 \le e$ in
   `Th1(4),(6)`, and unconditional $\le 4$ bounds in `Th1(4),(6)` (since `(-1)^s` only swaps
   balanced fibers; at $k=1$ in `Th1(2)`, $f_3 = 0$; at $e=2$ in `Th1(4),(6)`, weights can
   collide).
2. **Griesmer Optimality Corollary (`main.tex:978–980`)**: `hammingMinDist_..._case3` and
   `griesmerBound_..._case3`, attaining `TauCeti.griesmerBound_le_card` with equality in Case `(3)`.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 4. Theorem `Th1` (`Tables 8–13`): Weight Distributions and Enumerators -/

section TheoremTh1

/-! #### Case `(1)`: $u = 0$ and $\ell \equiv 1 \pmod p$ (`Table 8`) -/

private lemma case1_sParam_le {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k) ≤ p ^ (2 * eTot ℓ k - 2) * (p - 1) := by
  have := two_mul_ell_sub_one_sParam_lt hp hp2 hℓ hℓ2 hpℓ hk hord; rw [mul_assoc]
  exact ((Nat.mul_lt_mul_of_pos_left this (Nat.pow_pos hp.pos)).le.trans
    (pow_eTot_sub_one_mul_pow_eHalf_le hp hℓ hℓ2 hk)).trans
    (Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega))

/-- Verbatim `ℝ` formulas for the four nonzero weights in `Table 8` (`Th1(1)`). -/
theorem table8_weights_real {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    ((p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * expN p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (eTot ℓ k - 1) * ((ℓ : ℝ) - 1) * (((p : ℝ) ^ eTot ℓ k - 1) / (ℓ : ℝ) ^ k) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) + (p : ℝ) ^ (eTot ℓ k - 1) *
          (Real.sqrt ((p : ℝ) ^ eTot ℓ k) -
            ((ℓ : ℝ) - 1) * ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (ℓ : ℝ) ^ k)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) -
          p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) - (p : ℝ) ^ (eTot ℓ k - 1) * ((ℓ : ℝ) - 1) *
          ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (ℓ : ℝ) ^ k) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) := by
  have hcℓ : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]
  simpa only [hcℓ] using
    table12_weights_real_aux hp hp2 hℓ hℓ2 hpℓ hk hord (case1_sParam_le hp hp2 hℓ hℓ2 hpℓ hk hord)

/-- Theorem `Th1(1)` (`Table 8`): `Set.weightDistribution` of $\mathcal{C}_{D_0}$. -/
theorem weightDistribution_tracePairCode_definingSetD1_case1 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (hmod : ℓ % p = 1) (w : ℕ) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) 0) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) 0) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        (if w = p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * expN p ℓ k) then p - 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
            p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k) then
          (p - 1) * ((ℓ - 1) * (2 * expN p ℓ k)) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) -
            p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k) then
          (p - 1) * ((ℓ ^ k - ℓ + 1) * (2 * expN p ℓ k)) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) then
          (p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k else 0) := by
  have hp : p.Prime := Fact.out
  let Q := P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
  have hQeq : Q = (P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k) := by dsimp [Q]; ac_rfl
  have hQsub : Q ⊆ PSet ℓ k := hQeq ▸ Finset.union_subset (P1Part2_union_P3Part2_subset hℓ hℓ2 hk)
    (P1Part3_union_P3Part3_subset hℓ hℓ2 hk)
  have hQcard : Q.card * expN p ℓ k = (ℓ - 1) * (2 * expN p ℓ k) := by
    rw [hQeq, card_P1234 hℓ hℓ2 hk]; ring
  have hScard : (PSet ℓ k \ Q).card * expN p ℓ k = (ℓ ^ k - ℓ + 1) * (2 * expN p ℓ k) := by
    rw [hQeq, card_sdiff_P1234 hℓ hℓ2 hk]; ring
  have hbase := weightDistribution_case0_aux (c := ℓ - 1) hp2 hℓ hℓ2 hpℓ hk hord hcard Q hQsub
    (by have := hℓ.two_le; omega) (two_mul_ell_sub_one_expN_lt hp hp2 hℓ hℓ2 hpℓ hk hord)
    (case1_sParam_le hp hp2 hℓ hℓ2 hpℓ hk hord)
    (fun _ hα γ hγ ↦ by
      rw [countCodewordZero1_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα (prod_ne_zero_of_zmod 0 hγ)]
      simp only [↓reduceIte, hmod, hγ])
    (fun _ hα γ δ hγ hδ ↦ by
      rw [countCodewordZero1_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα
        (fun h ↦ hδ (congrArg Prod.snd h))]; simp only [↓reduceIte, hmod, hγ, hδ]; rfl) w
  rwa [hQcard, hScard] at hbase

/-- Theorem `Th1(1)`: `Set.weightPolynomial` of $\mathcal{C}_{D_0}$. -/
theorem weightPolynomial_tracePairCode_definingSetD1_case1 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (hmod : ℓ % p = 1) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) 0) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) 0) → ZMod p)).weightPolynomial =
      1 + (p - 1) • Polynomial.X ^ (p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * expN p ℓ k)) +
        ((p - 1) * ((ℓ - 1) * (2 * expN p ℓ k))) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
            p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k)) +
        ((p - 1) * ((ℓ ^ k - ℓ + 1) * (2 * expN p ℓ k))) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1) -
            p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k)) +
        ((p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1)) :=
  weightPolynomial_of_four _ _ _ _ _ _ _ _ _
    (weightDistribution_tracePairCode_definingSetD1_case1 hp2 hℓ hℓ2 hpℓ hk hord hcard hmod)

/-- Theorem `Th1(1)`: `Set.weightEnumerator` of $\mathcal{C}_{D_0}$. -/
theorem weightEnumerator_tracePairCode_definingSetD1_case1 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (hmod : ℓ % p = 1) :
    let n := p ^ (2 * eTot ℓ k - 1) - 1
    let w₁ := p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * expN p ℓ k)
    let w₂ := p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
      p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k)
    let w₃ := p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k)
    let w₄ := p ^ (2 * eTot ℓ k - 2) * (p - 1)
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) 0) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) 0) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ n + (p - 1) • (MvPolynomial.X 0 ^ (n - w₁) * MvPolynomial.X 1 ^ w₁) +
        ((p - 1) * ((ℓ - 1) * (2 * expN p ℓ k))) •
          (MvPolynomial.X 0 ^ (n - w₂) * MvPolynomial.X 1 ^ w₂) +
        ((p - 1) * ((ℓ ^ k - ℓ + 1) * (2 * expN p ℓ k))) •
          (MvPolynomial.X 0 ^ (n - w₃) * MvPolynomial.X 1 ^ w₃) +
        ((p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k) •
          (MvPolynomial.X 0 ^ (n - w₄) * MvPolynomial.X 1 ^ w₄) := by
  simpa only [card_coe_definingSetD1_zero hp2 hℓ hℓ2 hpℓ hk hord hcard] using
    weightEnumerator_of_four _ _ _ _ _ _ _ _ _
      (weightDistribution_tracePairCode_definingSetD1_case1 hp2 hℓ hℓ2 hpℓ hk hord hcard hmod)

/-- Theorem `Th1(1)`: $\mathcal{C}_{D_0}$ has $4$ nonzero weights. -/
theorem card_nonzero_weights_tracePairCode_definingSetD1_case1 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (hmod : ℓ % p = 1) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1) - 1) |
        (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) 0) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) 0) → ZMod p)).weightDistribution w ≠ 0} = 4 := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  obtain ⟨he4, _⟩ := mod_eq_one_data hp hp2 hℓ hℓ2 hk hmod
  have hNpos := expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord; have hℓpow := pow_pred_le_pow hℓ hk
  exact card_nonzero_weights_case12_aux _ (c := ℓ - 1)
    (f₂ := (p - 1) * ((ℓ - 1) * (2 * expN p ℓ k)))
    (f₃ := (p - 1) * ((ℓ ^ k - ℓ + 1) * (2 * expN p ℓ k))) hp hp2 hℓ hℓ2 hpℓ hk hord he4
    (by omega) (two_mul_ell_sub_one_expN_lt hp hp2 hℓ hℓ2 hpℓ hk hord)
    (two_mul_ell_sub_one_sParam_lt hp hp2 hℓ hℓ2 hpℓ hk hord) (Or.inl ⟨rfl, hmod⟩)
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos two_pos hNpos)))
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos two_pos hNpos)))
    (weightDistribution_tracePairCode_definingSetD1_case1 hp2 hℓ hℓ2 hpℓ hk hord hcard hmod)

/-! #### Case `(2)`: $u = 0$ and $\ell \not\equiv 1 \pmod p$ (`Table 9`) -/

private lemma case2_sParam_le {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    p ^ (eTot ℓ k - 1) * ℓ * (2 * sParam p ℓ k) ≤ p ^ (2 * eTot ℓ k - 2) * (p - 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have he := two_le_eTot hℓ hℓ2 hk; have h1 := pow_eTot_sub_one_mul_pow_eHalf_le hp hℓ hℓ2 hk
  have h2 : p ^ (eTot ℓ k - 1) < p ^ (2 * eTot ℓ k - 2) :=
    Nat.pow_lt_pow_right hp.one_lt (by omega)
  have h3 : 2 * p ^ (2 * eTot ℓ k - 2) ≤ p ^ (2 * eTot ℓ k - 2) * (p - 1) :=
    (mul_comm 2 _).le.trans (Nat.mul_le_mul_left _ (by omega))
  have h4 := Nat.mul_le_mul_left (p ^ (eTot ℓ k - 1))
    (two_mul_ell_sParam_le hp hp2 hℓ hℓ2 hpℓ hk hord)
  rw [mul_add, mul_one] at h4; rw [show p ^ (eTot ℓ k - 1) * ℓ * (2 * sParam p ℓ k) =
    p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k) by ring]; omega

/-- Verbatim `ℝ` formulas for the four weights in `Table 9` (`Th1(2)`). -/
theorem table9_weights_real {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    ((p ^ (eTot ℓ k - 1) * (2 * ℓ * expN p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (eTot ℓ k - 1) * (((p : ℝ) ^ eTot ℓ k - 1) / (ℓ : ℝ) ^ (k - 1)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) + (p : ℝ) ^ (eTot ℓ k - 1) *
          (Real.sqrt ((p : ℝ) ^ eTot ℓ k) -
            (Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (ℓ : ℝ) ^ (k - 1)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) -
          p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (ℓ : ℝ) ^ (k - 1)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) := by
  have hbase := table12_weights_real_aux (c := ℓ) hp hp2 hℓ hℓ2 hpℓ hk hord
    (case2_sParam_le hp hp2 hℓ hℓ2 hpℓ hk hord)
  have hpow : (ℓ : ℝ) ^ k = (ℓ : ℝ) * (ℓ : ℝ) ^ (k - 1) := by
    exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel hk] : ℓ ^ k = ℓ * ℓ ^ (k - 1))
  have hne : (ℓ : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hneℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  rw [show p ^ (eTot ℓ k - 1) * ℓ * (2 * expN p ℓ k) = p ^ (eTot ℓ k - 1) * (2 * ℓ * expN p ℓ k)
      by ring, show p ^ (eTot ℓ k - 1) * ℓ * (2 * sParam p ℓ k) =
      p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k) by ring] at hbase
  rcases hbase with ⟨ha, hb, hc, hd⟩
  exact ⟨by rw [ha, hpow]; field_simp [hne, hneℓ], by rw [hb, hpow]; field_simp [hne, hneℓ],
    by rw [hc, hpow]; field_simp [hne, hneℓ], hd⟩

/-- Theorem `Th1(2)` (`Table 9`): `Set.weightDistribution` of $\mathcal{C}_{D_0}$. -/
theorem weightDistribution_tracePairCode_definingSetD1_case2 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (hmod : ℓ % p ≠ 1) (w : ℕ) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) 0) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) 0) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        (if w = p ^ (eTot ℓ k - 1) * (2 * ℓ * expN p ℓ k) then p - 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
            p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k) then
          (p - 1) * (2 * ℓ * expN p ℓ k) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) -
            p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k) then
          (p - 1) * ((ℓ ^ (k - 1) - 1) * (2 * ℓ * expN p ℓ k)) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) then
          (p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k else 0) := by
  have hp : p.Prime := Fact.out
  let Q := {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
  have hQeq : Q = {0, ℓ ^ k} ∪ ((P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k)) := by
    dsimp [Q]; ac_rfl
  have h0_lt : 0 < 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have hlk_lt : ℓ ^ k < 2 * ℓ ^ k := by omega
  have hQsub : Q ⊆ PSet ℓ k := hQeq ▸ Finset.union_subset (fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_PSet_iff]; rcases hi with rfl | rfl <;> assumption) (Finset.union_subset
      (P1Part2_union_P3Part2_subset hℓ hℓ2 hk) (P1Part3_union_P3Part3_subset hℓ hℓ2 hk))
  have hScard_raw : (PSet ℓ k \ Q).card = 2 * ℓ ^ k - 2 * ℓ :=
    hQeq ▸ card_sdiff_zero_lk_P1234 hℓ hℓ2 hk
  have hQcard : Q.card * expN p ℓ k = 2 * ℓ * expN p ℓ k := by
    have hsum := Finset.card_sdiff_add_card_eq_card hQsub
    rw [hScard_raw, card_PSet] at hsum; have := pow_pred_le_pow hℓ hk
    rw [show Q.card = 2 * ℓ by omega]
  have hScard : (PSet ℓ k \ Q).card * expN p ℓ k = (ℓ ^ (k - 1) - 1) * (2 * ℓ * expN p ℓ k) := by
    have hk1 : 1 ≤ ℓ ^ (k - 1) := Nat.one_le_pow _ _ hℓ.pos
    have hsub : 2 * ℓ ≤ 2 * (ℓ * ℓ ^ (k - 1)) :=
      Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hk1)
    rw [hScard_raw, (by rw [← pow_succ', Nat.sub_add_cancel hk] : ℓ ^ k = ℓ * ℓ ^ (k - 1)),
      show 2 * (ℓ * ℓ ^ (k - 1)) - 2 * ℓ =
      (ℓ ^ (k - 1) - 1) * (2 * ℓ) by zify [hk1, hsub]; ring, mul_assoc]
  have hm1 : p ^ (eTot ℓ k - 1) * ℓ * (2 * expN p ℓ k) =
      p ^ (eTot ℓ k - 1) * (2 * ℓ * expN p ℓ k) := by ring
  have hm2 : p ^ (eTot ℓ k - 1) * ℓ * (2 * sParam p ℓ k) =
      p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k) := by ring
  have hbase := weightDistribution_case0_aux (c := ℓ) hp2 hℓ hℓ2 hpℓ hk hord hcard Q hQsub
    hℓ.one_lt.le ((show ℓ * (2 * expN p ℓ k) = 2 * ℓ * expN p ℓ k by ring) ▸
      two_mul_ell_mul_expN_lt hp hp2 hℓ hℓ2 hpℓ hk hord) (case2_sParam_le hp hp2 hℓ hℓ2 hpℓ hk hord)
    (fun _ hα γ hγ ↦ by
      rw [countCodewordZero1_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα (prod_ne_zero_of_zmod 0 hγ)]
      simp only [↓reduceIte, hmod, hγ, hm1])
    (fun _ hα γ δ hγ hδ ↦ by
      rw [countCodewordZero1_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα
        (fun h ↦ hδ (congrArg Prod.snd h))]; simp only [↓reduceIte, hmod, hγ, hδ, hm2]; rfl) w
  rwa [hm1, hm2, hQcard, hScard] at hbase

/-- Theorem `Th1(2)`: `Set.weightPolynomial` of $\mathcal{C}_{D_0}$. -/
theorem weightPolynomial_tracePairCode_definingSetD1_case2 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (hmod : ℓ % p ≠ 1) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) 0) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) 0) → ZMod p)).weightPolynomial =
      1 + (p - 1) • Polynomial.X ^ (p ^ (eTot ℓ k - 1) * (2 * ℓ * expN p ℓ k)) +
        ((p - 1) * (2 * ℓ * expN p ℓ k)) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
            p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k)) +
        ((p - 1) * ((ℓ ^ (k - 1) - 1) * (2 * ℓ * expN p ℓ k))) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1) -
            p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k)) +
        ((p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1)) :=
  weightPolynomial_of_four _ _ _ _ _ _ _ _ _
    (weightDistribution_tracePairCode_definingSetD1_case2 hp2 hℓ hℓ2 hpℓ hk hord hcard hmod)

/-- Theorem `Th1(2)`: `Set.weightEnumerator` of $\mathcal{C}_{D_0}$. -/
theorem weightEnumerator_tracePairCode_definingSetD1_case2 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (hmod : ℓ % p ≠ 1) :
    let n := p ^ (2 * eTot ℓ k - 1) - 1
    let w₁ := p ^ (eTot ℓ k - 1) * (2 * ℓ * expN p ℓ k)
    let w₂ := p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
      p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k)
    let w₃ := p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k)
    let w₄ := p ^ (2 * eTot ℓ k - 2) * (p - 1)
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) 0) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) 0) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ n + (p - 1) • (MvPolynomial.X 0 ^ (n - w₁) * MvPolynomial.X 1 ^ w₁) +
        ((p - 1) * (2 * ℓ * expN p ℓ k)) • (MvPolynomial.X 0 ^ (n - w₂) * MvPolynomial.X 1 ^ w₂) +
        ((p - 1) * ((ℓ ^ (k - 1) - 1) * (2 * ℓ * expN p ℓ k))) •
          (MvPolynomial.X 0 ^ (n - w₃) * MvPolynomial.X 1 ^ w₃) +
        ((p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k) •
          (MvPolynomial.X 0 ^ (n - w₄) * MvPolynomial.X 1 ^ w₄) := by
  simpa only [card_coe_definingSetD1_zero hp2 hℓ hℓ2 hpℓ hk hord hcard] using
    weightEnumerator_of_four _ _ _ _ _ _ _ _ _
      (weightDistribution_tracePairCode_definingSetD1_case2 hp2 hℓ hℓ2 hpℓ hk hord hcard hmod)

/-- Theorem `Th1(2)`: nonzero weight count (`4` if $2 \le k$, `3` if $k = 1$). -/
theorem card_nonzero_weights_tracePairCode_definingSetD1_case2 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (hmod : ℓ % p ≠ 1) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1) - 1) |
        (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) 0) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) 0) → ZMod p)).weightDistribution w ≠ 0} =
      if 2 ≤ k then 4 else 3 := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hNpos := expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord
  have hdist :=
    weightDistribution_tracePairCode_definingSetD1_case2 hp2 hℓ hℓ2 hpℓ hk hord hcard hmod
  by_cases hk2 : 2 ≤ k
  · rw [ite_true_eq hk2]
    have hpow_lk1 : 3 ≤ ℓ ^ (k - 1) := hℓ3.trans (pow_pred_le_pow hℓ (by omega))
    have hm1 : p ^ (eTot ℓ k - 1) * ℓ * (2 * expN p ℓ k) =
        p ^ (eTot ℓ k - 1) * (2 * ℓ * expN p ℓ k) := by ring
    have hm2 : p ^ (eTot ℓ k - 1) * ℓ * (2 * sParam p ℓ k) =
        p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k) := by ring
    exact card_nonzero_weights_case12_aux _ (c := ℓ) (f₂ := (p - 1) * (2 * ℓ * expN p ℓ k))
      (f₃ := (p - 1) * ((ℓ ^ (k - 1) - 1) * (2 * ℓ * expN p ℓ k))) hp hp2 hℓ hℓ2 hpℓ hk hord
      (two_le_k_data hℓ hℓ2 hk2) hℓ.one_lt.le
      ((show ℓ * (2 * expN p ℓ k) = 2 * ℓ * expN p ℓ k by ring) ▸
        two_mul_ell_mul_expN_lt hp hp2 hℓ hℓ2 hpℓ hk hord)
      ((show ℓ * (2 * sParam p ℓ k) = 2 * ℓ * sParam p ℓ k by ring) ▸
        two_mul_ell_sParam_lt_of_two_le_k hp hp2 hℓ hℓ2 hpℓ hk2 hord)
      (Or.inr ⟨rfl, hk2⟩) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hNpos))
      (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hNpos)))
      (fun w ↦ by rw [hdist w, hm1, hm2])
  · rw [ite_false_eq hk2]
    have hk1 : k = 1 := by omega
    subst hk1
    have he := two_le_eTot hℓ hℓ2 one_pos; have hpe1 : 0 < p ^ (eTot ℓ 1 - 1) := Nat.pow_pos hp.pos
    have hpe_lt : p ^ (eTot ℓ 1 - 1) < p ^ (2 * eTot ℓ 1 - 2) :=
      Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hpow := pow_two_eTot_sub_one_eq_mul_pow (p := p) hℓ hℓ2 one_pos
    have hA := pow_two_sub_pow_pred hp hℓ hℓ2 one_pos
    have hpe_gt : p < p ^ eTot ℓ 1 :=
      lt_of_eq_of_lt (pow_one p).symm (Nat.pow_lt_pow_right hp.one_lt (by omega))
    have h2N1 : 2 * ℓ * expN p ℓ 1 = p ^ eTot ℓ 1 - 1 := by
      simpa using two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ one_pos hord
    have h2s1 : 2 * ℓ * sParam p ℓ 1 = p ^ eHalf ℓ 1 + 1 := by
      simpa using two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ one_pos hord
    have h1lt : p ^ (eTot ℓ 1 - 1) < p ^ (2 * eTot ℓ 1 - 2) * (p - 1) :=
      lt_of_lt_of_le hpe_lt (Nat.le_mul_of_pos_right _ (by omega))
    let w₁ := p ^ (eTot ℓ 1 - 1) * (2 * ℓ * expN p ℓ 1)
    let w₂ := p ^ (2 * eTot ℓ 1 - 2) * (p - 1) + p ^ (eTot ℓ 1 - 1) * p ^ eHalf ℓ 1 -
      p ^ (eTot ℓ 1 - 1) * (2 * ℓ * sParam p ℓ 1)
    let w₃ := p ^ (2 * eTot ℓ 1 - 2) * (p - 1) - p ^ (eTot ℓ 1 - 1) * (2 * ℓ * sParam p ℓ 1)
    let w₄ := p ^ (2 * eTot ℓ 1 - 2) * (p - 1)
    have hw2_eq : w₂ = w₄ - p ^ (eTot ℓ 1 - 1) := by
      dsimp [w₂, w₄]; rw [h2s1, mul_add, mul_one]; omega
    have hw4_lt : w₄ < w₁ := by
      have : p ^ (eTot ℓ 1 - 1) * (p ^ eTot ℓ 1 - 1) + p ^ (eTot ℓ 1 - 1) =
          p ^ (2 * eTot ℓ 1 - 1) := by
        rw [Nat.mul_sub, mul_one,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hp.pos)), ← hpow]
      dsimp [w₁, w₄]; rw [h2N1]; omega
    have hw1_lt : w₁ < p ^ (2 * eTot ℓ 1 - 1) := by
      dsimp [w₁]; rw [hpow, mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (by
        rw [← mul_assoc]; exact two_mul_ell_mul_expN_lt hp hp2 hℓ hℓ2 hpℓ one_pos hord) hpe1
    exact (card_nonzero_weights_of_four _ (p ^ (2 * eTot ℓ 1 - 1) - 1) w₁ w₂ w₃ w₄ (p - 1)
      ((p - 1) * (2 * ℓ * expN p ℓ 1)) 0 ((p ^ eTot ℓ 1 - 1) + (p ^ eTot ℓ 1 - p) * p ^ eTot ℓ 1)
      (fun w ↦ by rw [hdist w, show (ℓ ^ (1 - 1) - 1 : ℕ) = 0 by simp, zero_mul, mul_zero])
      ⟨Nat.mul_pos hpe1 (Nat.mul_pos (by omega) hNpos), by omega, by omega⟩
      ⟨by omega, by omega, Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hNpos)⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
      (fun h ↦ absurd h (by decide))).trans (by decide)

/-- Theorem `Th1(2)` (`2 ≤ k`): $\mathcal{C}_{D_0}$ has exactly $4$ nonzero weights. -/
theorem card_nonzero_weights_tracePairCode_definingSetD1_case2_of_two_le_k {p ℓ k : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (hmod : ℓ % p ≠ 1) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1) - 1) |
        (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) 0) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) 0) → ZMod p)).weightDistribution w ≠ 0} = 4 := by
  rw [card_nonzero_weights_tracePairCode_definingSetD1_case2 hp2 hℓ hℓ2 hpℓ (by omega) hord hcard
    hmod, ite_true_eq hk2]

/-- Theorem `Th1(2)` ($k = 1$): $\mathcal{C}_{D_0}$ has exactly $3$ nonzero weights. -/
theorem card_nonzero_weights_tracePairCode_definingSetD1_case2_of_k_eq_one {p ℓ : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ)
    (hord : orderOf (p : ZMod (2 * ℓ ^ 1)) = eTot ℓ 1) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ 1)
    (hmod : ℓ % p ≠ 1) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ 1 - 1) - 1) |
        (tracePairCode p (definingSetD1 p ℓ 1 (Fq := Fq) 0) :
          Set (↥(definingSetD1 p ℓ 1 (Fq := Fq) 0) → ZMod p)).weightDistribution w ≠ 0} = 3 := by
  rw [card_nonzero_weights_tracePairCode_definingSetD1_case2 hp2 hℓ hℓ2 hpℓ one_pos hord hcard
    hmod]; decide

/-! #### Case `(3)`: $u \neq 0$, $u^2 \not\equiv \phi(\ell^k)^2$,
$u^2 \not\equiv \ell^{2(k-1)}$ (`Table 10`) -/

/-- Theorem `Th1(3)` (`Table 10`): `Set.weightDistribution` of $\mathcal{C}_{D_u}$. -/
theorem weightDistribution_tracePairCode_definingSetD1_case3 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) (w : ℕ) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = p ^ (2 * eTot ℓ k - 1) then p - 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) then p ^ (2 * eTot ℓ k) - p else 0) := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hp : p.Prime := Fact.out
  have hA := Nat.sub_eq_of_eq_add (pow_two_sub_pow_pred hp hℓ hℓ2 hk).symm
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  have hsq : ((-1 : ZMod p) ^ sParam p ℓ k * u) ^ 2 = u ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  refine weightDistribution_of_two_weights hp2 hℓ hℓ2 hpℓ hk hord hcard u
    (p ^ (2 * eTot ℓ k - 1)) (p ^ (2 * eTot ℓ k - 2) * (p - 1)) (fun γ δ hγ hδ ↦ by
      subst hδ; rw [hammingNorm_tracePairMap_eq_card_sub, ← countCodewordZero1_def,
        card_definingSetD1_of_ord hp2 hℓ hℓ2 hpℓ hk hord hcard u, ite_false_eq hu,
        countCodewordZero1_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu
          (fun h ↦ prod_ne_zero_of_zmod 0 hγ (Prod.ext h rfl)),
        ite_true_eq hγ, ite_true_eq ⟨hu1, hu2⟩, Nat.sub_zero])
    (fun γ δ hgd hnot ↦ by
      rw [hammingNorm_tracePairMap_eq_card_sub, ← countCodewordZero1_def,
        card_definingSetD1_of_ord hp2 hℓ hℓ2 hpℓ hk hord hcard u, ite_false_eq hu]
      by_cases hγ : ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ
      · have hZ := countCodewordZero1_ne_zero_delta_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu
          γ (fun h ↦ hnot ⟨hγ, h⟩)
        dsimp only at hZ; rw [hZ, ite_true_eq hγ, ite_false_eq (fun h ↦ hu1 (by rw [← hsq, h.1])),
          ite_false_eq (fun h ↦ hu1 (by rw [← hsq, h.1, neg_sq])),
          ite_false_eq (fun h ↦ hu2 (by rw [← hsq, h.1])),
          ite_false_eq (fun h ↦ hu2 (by rw [← hsq, h.1, neg_sq])),
          ite_false_eq (fun h ↦ hu1 (by rw [← hsq, h.1])),
          ite_false_eq (fun h ↦ hu1 (by rw [← hsq, h.1, neg_sq])), hA]
      · have hZ := countCodewordZero1_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu hgd
        dsimp only at hZ; rw [hZ, ite_false_eq hγ, hA]) w

/-- Theorem `Th1(3)`: `Set.weightPolynomial` of $\mathcal{C}_{D_u}$ in Case `(3)`. -/
theorem weightPolynomial_tracePairCode_definingSetD1_case3 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightPolynomial =
      1 + (p - 1) • Polynomial.X ^ p ^ (2 * eTot ℓ k - 1) +
        (p ^ (2 * eTot ℓ k) - p) • Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1)) :=
  weightPolynomial_of_two _ _ _ _ _
    (weightDistribution_tracePairCode_definingSetD1_case3 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2)

/-- Theorem `Th1(3)`: `Set.weightEnumerator` of $\mathcal{C}_{D_u}$ in Case `(3)`. -/
theorem weightEnumerator_tracePairCode_definingSetD1_case3 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ p ^ (2 * eTot ℓ k - 1) +
        (p - 1) • MvPolynomial.X 1 ^ p ^ (2 * eTot ℓ k - 1) +
        (p ^ (2 * eTot ℓ k) - p) •
          (MvPolynomial.X 0 ^ p ^ (2 * eTot ℓ k - 2) *
            MvPolynomial.X 1 ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1))) := by
  have hp : p.Prime := Fact.out
  have hsub : p ^ (2 * eTot ℓ k - 1) - p ^ (2 * eTot ℓ k - 2) * (p - 1) =
      p ^ (2 * eTot ℓ k - 2) := by have := pow_two_sub_pow_pred hp hℓ hℓ2 hk; omega
  simpa only [card_coe_definingSetD1_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu, Nat.sub_self,
    pow_zero, one_mul, hsub] using weightEnumerator_of_two _ _ _ _ _
    (weightDistribution_tracePairCode_definingSetD1_case3 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2)

/-- Theorem `Th1(3)`: $\mathcal{C}_{D_u}$ has exactly $2$ distinct nonzero weights. -/
theorem card_nonzero_weights_tracePairCode_definingSetD1_case3 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {u : ZMod p} (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1)) |
        (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w ≠ 0} = 2 := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have he := two_le_eTot hℓ hℓ2 hk; have hpe2 : 0 < p ^ (2 * eTot ℓ k - 2) := Nat.pow_pos hp.pos
  have hlt : p ^ (2 * eTot ℓ k - 2) * (p - 1) < p ^ (2 * eTot ℓ k - 1) := by
    rw [pow_two_eTot_sub_one_eq_mul hℓ hℓ2 hk, mul_comm p]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpe2
  have hp_lt : p < p ^ (2 * eTot ℓ k) :=
    lt_of_eq_of_lt (pow_one p).symm (Nat.pow_lt_pow_right hp.one_lt (by omega))
  exact card_nonzero_weights_of_two _ _ _ _ _ _
    (weightDistribution_tracePairCode_definingSetD1_case3 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2)
    ⟨Nat.pow_pos hp.pos, le_rfl, by omega⟩ ⟨Nat.mul_pos hpe2 (by omega), hlt.le, by omega⟩ hlt.ne'

/-! #### Case `(4)`: $u \neq 0$, $u^2 \equiv \phi(\ell^k)^2$,
$u^2 \not\equiv \ell^{2(k-1)}$ (`Table 11`) -/

/-- Verbatim `ℝ` formulas for the four weights in `Table 11` (`Th1(4)`). -/
theorem table11_weights_real {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    ((p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * expN p ℓ k : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * (((p : ℝ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℝ) ^ k)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
          p ^ (eTot ℓ k - 1) * sParam p ℓ k : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) +
          (p : ℝ) ^ (eTot ℓ k - 1) * ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * sParam p ℓ k : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) +
          (p : ℝ) ^ (eTot ℓ k - 1) * ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) := by
  simpa only [one_mul, Nat.cast_one, mul_one] using
    table456_weights_real_aux hp hp2 hℓ hℓ2 hpℓ hk hord hℓ.one_lt.le

/-- Theorem `Th1(4)` (`Table 11`): exact `Set.weightDistribution` of $\mathcal{C}_{D_u}$. -/
theorem weightDistribution_tracePairCode_definingSetD1_case4 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 = (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) (w : ℕ) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * expN p ℓ k then p - 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
            p ^ (eTot ℓ k - 1) * sParam p ℓ k then (p - 1) * expN p ℓ k else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * sParam p ℓ k then
          (p - 1) * ((2 * ℓ ^ k - 1) * expN p ℓ k) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) then
          (p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k else 0) := by
  let u' : ZMod p := (-1 : ZMod p) ^ sParam p ℓ k * u
  obtain ⟨hsq, hne_neg, hu'_cases⟩ := u'_cases_of_sq_eq hp2 (sParam p ℓ k) hu hu1
  have hu'2 : u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 := fun h ↦ hu2 (hsq.symm.trans h)
  have h0_lt : 0 < 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have hlk_lt : ℓ ^ k < 2 * ℓ ^ k := by omega
  have hc0 : ∀ [CharP Fq p] (γ : Fq), (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) →
      countCodewordZero1 p ℓ k u γ 0 = p ^ (eTot ℓ k - 1) * (1 * expN p ℓ k) := fun γ hγ ↦ by
    rw [countCodewordZero1_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu
      (fun h ↦ prod_ne_zero_of_zmod 0 hγ (Prod.ext h rfl)), ite_true_eq hγ,
      ite_false_eq (fun h ↦ h.1 hu1), ite_true_eq ⟨hu1, hu2⟩, one_mul]
  rcases hu'_cases with hu'p | hu'm
  · simpa only [one_mul] using weightDistribution_case456_aux (c := 1) hp2 hℓ hℓ2 hpℓ hk hord
      hcard hu {0} (by simp [mem_PSet_iff, h0_lt]) (Finset.card_singleton 0) hℓ.one_lt.le hc0
      (fun _ hα γ δ hγ hδ ↦ by
        have hZ := countCodewordZero1_ne_zero_delta_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα
          hu γ hδ
        dsimp only at hZ; rw [show (-1 : ZMod p) ^ sParam p ℓ k * u = u' from rfl] at hZ
        rw [hZ, ite_true_eq hγ, ite_true_eq ⟨hu'p, hu'2⟩]; simp [one_mul]) w
  · have hne : u' ≠ (eTot ℓ k : ZMod p) := fun h ↦ hne_neg (h.symm.trans hu'm)
    simpa only [one_mul] using weightDistribution_case456_aux (c := 1) hp2 hℓ hℓ2 hpℓ hk hord
      hcard hu {ℓ ^ k} (by simp [mem_PSet_iff, hlk_lt]) (Finset.card_singleton _) hℓ.one_lt.le
      hc0 (fun _ hα γ δ hγ hδ ↦ by
        have hZ := countCodewordZero1_ne_zero_delta_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα
          hu γ hδ
        dsimp only at hZ; rw [show (-1 : ZMod p) ^ sParam p ℓ k * u = u' from rfl] at hZ
        rw [hZ, ite_true_eq hγ, ite_false_eq (fun h ↦ hne h.1), ite_true_eq ⟨hu'm, hu'2⟩]
        simp [one_mul]) w

/-- Theorem `Th1(4)`: exact one-variable `Set.weightPolynomial` of $\mathcal{C}_{D_u}$. -/
theorem weightPolynomial_tracePairCode_definingSetD1_case4 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 = (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightPolynomial =
      1 + (p - 1) • Polynomial.X ^ (p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * expN p ℓ k) +
        ((p - 1) * expN p ℓ k) • Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1) -
          p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k + p ^ (eTot ℓ k - 1) * sParam p ℓ k) +
        ((p - 1) * ((2 * ℓ ^ k - 1) * expN p ℓ k)) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * sParam p ℓ k) +
        ((p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1)) :=
  weightPolynomial_of_four _ _ _ _ _ _ _ _ _
    (weightDistribution_tracePairCode_definingSetD1_case4 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1
      hu2)

private lemma weightEnumerator_case456_of_dist {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) {w₁ w₂ w₃ w₄ f₁ f₂ f₃ f₄ : ℕ}
    (hdist : ∀ w : ℕ, (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) + (if w = w₂ then f₂ else 0) +
        (if w = w₃ then f₃ else 0) + (if w = w₄ then f₄ else 0)) :
    let n := p ^ (2 * eTot ℓ k - 1)
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ n + f₁ • (MvPolynomial.X 0 ^ (n - w₁) * MvPolynomial.X 1 ^ w₁) +
        f₂ • (MvPolynomial.X 0 ^ (n - w₂) * MvPolynomial.X 1 ^ w₂) +
        f₃ • (MvPolynomial.X 0 ^ (n - w₃) * MvPolynomial.X 1 ^ w₃) +
        f₄ • (MvPolynomial.X 0 ^ (n - w₄) * MvPolynomial.X 1 ^ w₄) := by
  simpa only [card_coe_definingSetD1_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu] using
    weightEnumerator_of_four _ w₁ w₂ w₃ w₄ f₁ f₂ f₃ f₄ hdist

/-- Theorem `Th1(4)`: exact homogeneous `Set.weightEnumerator` of $\mathcal{C}_{D_u}$. -/
theorem weightEnumerator_tracePairCode_definingSetD1_case4 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 = (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    let n := p ^ (2 * eTot ℓ k - 1)
    let w₁ := p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * expN p ℓ k
    let w₂ := p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
      p ^ (eTot ℓ k - 1) * sParam p ℓ k
    let w₃ := p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * sParam p ℓ k
    let w₄ := p ^ (2 * eTot ℓ k - 2) * (p - 1)
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ n + (p - 1) • (MvPolynomial.X 0 ^ (n - w₁) * MvPolynomial.X 1 ^ w₁) +
        ((p - 1) * expN p ℓ k) • (MvPolynomial.X 0 ^ (n - w₂) * MvPolynomial.X 1 ^ w₂) +
        ((p - 1) * ((2 * ℓ ^ k - 1) * expN p ℓ k)) •
          (MvPolynomial.X 0 ^ (n - w₃) * MvPolynomial.X 1 ^ w₃) +
        ((p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k) •
          (MvPolynomial.X 0 ^ (n - w₄) * MvPolynomial.X 1 ^ w₄) :=
  weightEnumerator_case456_of_dist hp2 hℓ hℓ2 hpℓ hk hord hcard hu
    (weightDistribution_tracePairCode_definingSetD1_case4 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1
      hu2)

private lemma card_nonzero_weights_le_four_of_dist {ι R : Type*} [Fintype ι] [Zero R]
    [DecidableEq R] (C : Set (ι → R)) (n w₁ w₂ w₃ w₄ f₁ f₂ f₃ f₄ : ℕ)
    (hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) + (if w = w₂ then f₂ else 0) +
        (if w = w₃ then f₃ else 0) + (if w = w₄ then f₄ else 0)) :
    #{w ∈ Finset.Icc 1 n | C.weightDistribution w ≠ 0} ≤ 4 := by
  have hsub : (Finset.Icc 1 n).filter (fun w ↦ C.weightDistribution w ≠ 0) ⊆
      ({w₁, w₂, w₃, w₄} : Finset ℕ) := by
    intro w hw'
    obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hw'
    have hw0 : w ≠ 0 := by have := (Finset.mem_Icc.mp hI).1; omega
    rw [hw w, ite_false_eq hw0, zero_add] at hne
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hn
    push Not at hn
    rcases hn with ⟨hn1, hn2, hn3, hn4⟩
    simp [hn1, hn2, hn3, hn4] at hne
  exact (Finset.card_le_card hsub).trans (by
    have h1 := Finset.card_insert_le w₁ ({w₂, w₃, w₄} : Finset ℕ)
    have h2 := Finset.card_insert_le w₂ ({w₃, w₄} : Finset ℕ)
    have h3 := Finset.card_insert_le w₃ ({w₄} : Finset ℕ)
    rw [Finset.card_singleton] at h3
    omega)

/-- Theorem `Th1(4)`: $\mathcal{C}_{D_u}$ has at most $4$ distinct nonzero weights. -/
theorem card_nonzero_weights_tracePairCode_definingSetD1_case4 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 = (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1)) |
        (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w ≠ 0} ≤ 4 :=
  card_nonzero_weights_le_four_of_dist _ _ _ _ _ _ _ _ _ _
    (weightDistribution_tracePairCode_definingSetD1_case4 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1
      hu2)

/-- Theorem `Th1(4)`: for $4 \le e$, $\mathcal{C}_{D_u}$ has $4$ distinct nonzero weights. -/
theorem card_nonzero_weights_tracePairCode_definingSetD1_case4_of_four_le_eTot {p ℓ k : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (he4 : 4 ≤ eTot ℓ k) {Fq : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p} (hu : u ≠ 0)
    (hu1 : u ^ 2 = (eTot ℓ k : ZMod p) ^ 2) (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1)) |
        (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w ≠ 0} = 4 := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hNpos := expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord
  have : 1 ≤ 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  exact card_nonzero_weights_case456_aux _ (c := 1) (f₂ := (p - 1) * expN p ℓ k)
    (f₃ := (p - 1) * ((2 * ℓ ^ k - 1) * expN p ℓ k)) hp hp2 hℓ hℓ2 hpℓ hk hord he4 le_rfl
    hℓ.one_lt.le (Or.inl rfl) (by omega) (Nat.mul_pos (by omega) hNpos)
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hNpos)) (fun w ↦ by
      simpa only [one_mul] using
        weightDistribution_tracePairCode_definingSetD1_case4 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1
          hu2 w)

/-! #### Case `(5)`: $u \neq 0$ with $u \equiv \pm \phi(\ell^k) \equiv \pm \ell^{k-1}$
(`Table 12`) -/

/-- Verbatim `ℝ` formulas for the four weights in `Table 12` (`Th1(5)`). -/
theorem table12_weights_real {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    ((p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (ℓ * expN p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * (((p : ℝ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℝ) ^ (k - 1))) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
          p ^ (eTot ℓ k - 1) * (ℓ * sParam p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) +
          (p : ℝ) ^ (eTot ℓ k - 1) *
            ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ (k - 1))) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * (ℓ * sParam p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) +
          (p : ℝ) ^ (eTot ℓ k - 1) *
            ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ (k - 1))) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) := by
  rcases table456_weights_real_aux hp hp2 hℓ hℓ2 hpℓ hk hord (le_refl ℓ) with ⟨ha, hb, hc, hd⟩
  have hpow : (ℓ : ℝ) ^ k = (ℓ : ℝ) * (ℓ : ℝ) ^ (k - 1) := by
    exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel hk] : ℓ ^ k = ℓ * ℓ ^ (k - 1))
  have hne : (ℓ : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hneℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  exact ⟨by rw [ha, hpow]; field_simp [hne, hneℓ], by rw [hb, hpow]; field_simp [hne, hneℓ],
    by rw [hc, hpow]; field_simp [hne, hneℓ], hd⟩

/-- Theorem `Th1(5)` (`Table 12`): exact `Set.weightDistribution` of $\mathcal{C}_{D_u}$. -/
theorem weightDistribution_tracePairCode_definingSetD1_case5 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0)
    (hu5 : (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
      (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)))
    (w : ℕ) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (ℓ * expN p ℓ k) then p - 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
            p ^ (eTot ℓ k - 1) * (ℓ * sParam p ℓ k) then (p - 1) * (ℓ * expN p ℓ k) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * (ℓ * sParam p ℓ k) then
          (p - 1) * ((2 * ℓ ^ (k - 1) - 1) * (ℓ * expN p ℓ k)) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) then
          (p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k else 0) := by
  obtain ⟨heq, _, _⟩ := case5_params hℓ hℓ2 hpℓ hk hu5
  have hu1 : u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 := by rcases hu5 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hu2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 := by rw [hu1, heq]
  let u' : ZMod p := (-1 : ZMod p) ^ sParam p ℓ k * u
  obtain ⟨hsq, hne_neg, hu'_cases⟩ := u'_cases_of_sq_eq hp2 (sParam p ℓ k) hu hu1
  have hu'1 : u' ^ 2 = (eTot ℓ k : ZMod p) ^ 2 := hsq.trans hu1
  have hu'2 : u' ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 := hsq.trans hu2
  have h0_lt : 0 < 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have hlk_lt : ℓ ^ k < 2 * ℓ ^ k := by omega
  have hf3_eq : (2 * ℓ ^ k - ℓ) * expN p ℓ k = (2 * ℓ ^ (k - 1) - 1) * (ℓ * expN p ℓ k) := by
    have hk1 : 1 ≤ ℓ ^ (k - 1) := Nat.one_le_pow _ _ hℓ.pos
    have hsub : ℓ ≤ 2 * (ℓ * ℓ ^ (k - 1)) := by
      rw [mul_left_comm]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos two_pos hk1)
    rw [(by rw [← pow_succ', Nat.sub_add_cancel hk] : ℓ ^ k = ℓ * ℓ ^ (k - 1)),
      show 2 * (ℓ * ℓ ^ (k - 1)) - ℓ = (2 * ℓ ^ (k - 1) - 1) * ℓ by
      zify [hk1, (by omega : 1 ≤ 2 * ℓ ^ (k - 1)), hsub]; ring, mul_assoc]
  have hc0 : ∀ [CharP Fq p] (γ : Fq), (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) →
      countCodewordZero1 p ℓ k u γ 0 = p ^ (eTot ℓ k - 1) * (ℓ * expN p ℓ k) := fun γ hγ ↦ by
    rw [countCodewordZero1_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu
      (fun h ↦ prod_ne_zero_of_zmod 0 hγ (Prod.ext h rfl)), ite_true_eq hγ,
      ite_false_eq (fun h ↦ h.1 hu1), ite_false_eq (fun h ↦ h.2 hu2), ite_true_eq hu5, mul_assoc]
  rcases hu'_cases with hu'p | hu'm
  · have hQ : ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k ⊆ PSet ℓ k := by
      rw [Finset.union_assoc]
      exact Finset.union_subset (Finset.singleton_subset_iff.mpr (mem_PSet_iff.mpr h0_lt))
        (P1Part2_union_P3Part2_subset hℓ hℓ2 hk)
    have hQc : (({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k).card = ℓ := by
      rw [Finset.union_assoc, Finset.singleton_union, Finset.card_insert_of_notMem
        (fun h ↦ ((P1Part2_union_P3Part2_iff hℓ hℓ2 hk).mp h).2.1 rfl),
        card_P1Part2_union_P3Part2 hℓ hℓ2 hk]; have := hℓ.one_lt.le; omega
    refine hf3_eq ▸ weightDistribution_case456_aux (c := ℓ) hp2 hℓ hℓ2 hpℓ hk hord hcard hu _ hQ
      hQc (le_refl ℓ) hc0 (fun _ hα γ δ hγ hδ ↦ by
        have hZ := countCodewordZero1_ne_zero_delta_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα
          hu γ hδ
        dsimp only at hZ; rw [show (-1 : ZMod p) ^ sParam p ℓ k * u = u' from rfl] at hZ
        rw [hZ, ite_true_eq hγ, ite_false_eq (fun h ↦ h.2 hu'2), ite_false_eq (fun h ↦ h.2 hu'2),
          ite_false_eq (fun h ↦ h.2 hu'1), ite_false_eq (fun h ↦ h.2 hu'1),
          ite_true_eq ⟨hu'p, heq⟩]; simp only [mul_assoc]) w
  · have hQ : ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k ⊆ PSet ℓ k := by
      rw [Finset.union_assoc]
      exact Finset.union_subset (Finset.singleton_subset_iff.mpr (mem_PSet_iff.mpr hlk_lt))
        (P1Part3_union_P3Part3_subset hℓ hℓ2 hk)
    have hQc : (({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k).card = ℓ := by
      rw [Finset.union_assoc, Finset.singleton_union, Finset.card_insert_of_notMem
        (fun h ↦ ((P1Part3_union_P3Part3_iff hℓ hℓ2 hk).mp h).2.2.1 rfl),
        card_P1Part3_union_P3Part3 hℓ hℓ2 hk]; have := hℓ.one_lt.le; omega
    have hne : u' ≠ (eTot ℓ k : ZMod p) := fun h ↦ hne_neg (h.symm.trans hu'm)
    refine hf3_eq ▸ weightDistribution_case456_aux (c := ℓ) hp2 hℓ hℓ2 hpℓ hk hord hcard hu _ hQ
      hQc (le_refl ℓ) hc0 (fun _ hα γ δ hγ hδ ↦ by
        have hZ := countCodewordZero1_ne_zero_delta_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα
          hu γ hδ
        dsimp only at hZ; rw [show (-1 : ZMod p) ^ sParam p ℓ k * u = u' from rfl] at hZ
        rw [hZ, ite_true_eq hγ, ite_false_eq (fun h ↦ h.2 hu'2), ite_false_eq (fun h ↦ h.2 hu'2),
          ite_false_eq (fun h ↦ h.2 hu'1), ite_false_eq (fun h ↦ h.2 hu'1),
          ite_false_eq (fun h ↦ hne h.1), ite_true_eq ⟨hu'm, congrArg Neg.neg heq⟩]
        simp only [mul_assoc]) w

/-- Theorem `Th1(5)`: exact one-variable `Set.weightPolynomial` of $\mathcal{C}_{D_u}$. -/
theorem weightPolynomial_tracePairCode_definingSetD1_case5 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0)
    (hu5 : (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
      (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p))) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightPolynomial =
      1 + (p - 1) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (ℓ * expN p ℓ k)) +
        ((p - 1) * (ℓ * expN p ℓ k)) • Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1) -
          p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k + p ^ (eTot ℓ k - 1) * (ℓ * sParam p ℓ k)) +
        ((p - 1) * ((2 * ℓ ^ (k - 1) - 1) * (ℓ * expN p ℓ k))) • Polynomial.X ^
          (p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * (ℓ * sParam p ℓ k)) +
        ((p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1)) :=
  weightPolynomial_of_four _ _ _ _ _ _ _ _ _
    (weightDistribution_tracePairCode_definingSetD1_case5 hp2 hℓ hℓ2 hpℓ hk hord hcard hu
      hu5)

/-- Theorem `Th1(5)`: exact homogeneous `Set.weightEnumerator` of $\mathcal{C}_{D_u}$. -/
theorem weightEnumerator_tracePairCode_definingSetD1_case5 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0)
    (hu5 : (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
      (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p))) :
    let n := p ^ (2 * eTot ℓ k - 1)
    let w₁ := p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (ℓ * expN p ℓ k)
    let w₂ := p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
      p ^ (eTot ℓ k - 1) * (ℓ * sParam p ℓ k)
    let w₃ := p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * (ℓ * sParam p ℓ k)
    let w₄ := p ^ (2 * eTot ℓ k - 2) * (p - 1)
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ n + (p - 1) • (MvPolynomial.X 0 ^ (n - w₁) * MvPolynomial.X 1 ^ w₁) +
        ((p - 1) * (ℓ * expN p ℓ k)) • (MvPolynomial.X 0 ^ (n - w₂) * MvPolynomial.X 1 ^ w₂) +
        ((p - 1) * ((2 * ℓ ^ (k - 1) - 1) * (ℓ * expN p ℓ k))) •
          (MvPolynomial.X 0 ^ (n - w₃) * MvPolynomial.X 1 ^ w₃) +
        ((p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k) •
          (MvPolynomial.X 0 ^ (n - w₄) * MvPolynomial.X 1 ^ w₄) :=
  weightEnumerator_case456_of_dist hp2 hℓ hℓ2 hpℓ hk hord hcard hu
    (weightDistribution_tracePairCode_definingSetD1_case5 hp2 hℓ hℓ2 hpℓ hk hord hcard hu
      hu5)

/-- Theorem `Th1(5)`: $\mathcal{C}_{D_u}$ always has $4$ distinct nonzero weights. -/
theorem card_nonzero_weights_tracePairCode_definingSetD1_case5 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0)
    (hu5 : (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
      (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p))) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1)) |
        (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w ≠ 0} = 4 := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨_, _, he4⟩ := case5_params hℓ hℓ2 hpℓ hk hu5
  have hNpos := expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord; have hpow1 := Nat.one_le_pow (k - 1) ℓ hℓ.pos
  exact card_nonzero_weights_case456_aux _ (c := ℓ) (f₂ := (p - 1) * (ℓ * expN p ℓ k))
    (f₃ := (p - 1) * ((2 * ℓ ^ (k - 1) - 1) * (ℓ * expN p ℓ k))) hp hp2 hℓ hℓ2 hpℓ hk hord he4
    hℓ.one_lt.le (le_refl ℓ) (Or.inr (Or.inl rfl)) (fun ⟨_, hℓ5, _, hℓ4⟩ ↦ by omega)
    (Nat.mul_pos (by omega) (Nat.mul_pos hℓ.pos hNpos))
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos hℓ.pos hNpos)))
    (weightDistribution_tracePairCode_definingSetD1_case5 hp2 hℓ hℓ2 hpℓ hk hord hcard hu
      hu5)

/-! #### Case `(6)`: $u \neq 0$, $u^2 \not\equiv \phi(\ell^k)^2$,
$u^2 \equiv \ell^{2(k-1)}$ (`Table 13`) -/

/-- Verbatim `ℝ` formulas for the four weights in `Table 13` (`Th1(6)`). -/
theorem table13_weights_real {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    ((p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * ((ℓ - 1) * expN p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 1) - (p : ℝ) ^ (eTot ℓ k - 1) * ((ℓ : ℝ) - 1) *
          (((p : ℝ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℝ) ^ k)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
          p ^ (eTot ℓ k - 1) * ((ℓ - 1) * sParam p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) +
          (p : ℝ) ^ (eTot ℓ k - 1) * ((ℓ : ℝ) - 1) *
            ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * ((ℓ - 1) * sParam p ℓ k) :
          ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) + (p : ℝ) ^ (eTot ℓ k - 1) * ((ℓ : ℝ) - 1) *
          ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) := by
  have hcℓ : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]
  simpa only [hcℓ, mul_assoc] using
    table456_weights_real_aux (c := ℓ - 1) hp hp2 hℓ hℓ2 hpℓ hk hord (Nat.sub_le ℓ 1)

/-- Theorem `Th1(6)` (`Table 13`): exact `Set.weightDistribution` of $\mathcal{C}_{D_u}$. -/
theorem weightDistribution_tracePairCode_definingSetD1_case6 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) (w : ℕ) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * ((ℓ - 1) * expN p ℓ k) then
          p - 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
            p ^ (eTot ℓ k - 1) * ((ℓ - 1) * sParam p ℓ k) then
          (p - 1) * ((ℓ - 1) * expN p ℓ k) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) +
            p ^ (eTot ℓ k - 1) * ((ℓ - 1) * sParam p ℓ k) then
          (p - 1) * ((2 * ℓ ^ k - ℓ + 1) * expN p ℓ k) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) then
          (p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k else 0) := by
  let u' : ZMod p := (-1 : ZMod p) ^ sParam p ℓ k * u
  obtain ⟨hsq, hne_neg, hu'_cases⟩ := u'_cases_of_sq_eq hp2 (sParam p ℓ k) hu hu2
  have hu'1 : u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 := fun h ↦ hu1 (hsq.symm.trans h)
  have hniv : ¬ ((u = (eTot ℓ k : ZMod p) ∧
      (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
      (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p))) := by
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact hu1 (by simp)
  have hf3_eq : 2 * ℓ ^ k - (ℓ - 1) = 2 * ℓ ^ k - ℓ + 1 := by
    have := pow_pred_le_pow hℓ hk; have := hℓ.one_lt; omega
  have hc0 : ∀ [CharP Fq p] (γ : Fq), (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) →
      countCodewordZero1 p ℓ k u γ 0 = p ^ (eTot ℓ k - 1) * ((ℓ - 1) * expN p ℓ k) := fun γ hγ ↦ by
    rw [countCodewordZero1_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu
      (fun h ↦ prod_ne_zero_of_zmod 0 hγ (Prod.ext h rfl)), ite_true_eq hγ,
      ite_false_eq (fun h ↦ h.2 hu2), ite_false_eq (fun h ↦ hu1 h.1), ite_false_eq hniv, mul_assoc]
  rcases hu'_cases with hu'p | hu'm
  · refine hf3_eq ▸ weightDistribution_case456_aux (c := ℓ - 1) hp2 hℓ hℓ2 hpℓ hk hord hcard hu
      (P1Part2 ℓ k ∪ P3Part2 ℓ k) (P1Part2_union_P3Part2_subset hℓ hℓ2 hk)
      (card_P1Part2_union_P3Part2 hℓ hℓ2 hk) (Nat.sub_le ℓ 1) hc0 (fun _ hα γ δ hγ hδ ↦ by
        have hZ := countCodewordZero1_ne_zero_delta_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα
          hu γ hδ
        dsimp only at hZ; rw [show (-1 : ZMod p) ^ sParam p ℓ k * u = u' from rfl] at hZ
        rw [hZ, ite_true_eq hγ, ite_false_eq (fun h ↦ hu'1 (by rw [h.1])),
          ite_false_eq (fun h ↦ hu'1 (by rw [h.1, neg_sq])), ite_true_eq ⟨hu'p, hu'1⟩]
        simp only [mul_assoc]) w
  · have hne : u' ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) := fun h ↦ hne_neg (h.symm.trans hu'm)
    refine hf3_eq ▸ weightDistribution_case456_aux (c := ℓ - 1) hp2 hℓ hℓ2 hpℓ hk hord hcard hu
      (P1Part3 ℓ k ∪ P3Part3 ℓ k) (P1Part3_union_P3Part3_subset hℓ hℓ2 hk)
      (card_P1Part3_union_P3Part3 hℓ hℓ2 hk) (Nat.sub_le ℓ 1) hc0 (fun _ hα γ δ hγ hδ ↦ by
        have hZ := countCodewordZero1_ne_zero_delta_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα
          hu γ hδ
        dsimp only at hZ; rw [show (-1 : ZMod p) ^ sParam p ℓ k * u = u' from rfl] at hZ
        rw [hZ, ite_true_eq hγ, ite_false_eq (fun h ↦ hu'1 (by rw [h.1])),
          ite_false_eq (fun h ↦ hu'1 (by rw [h.1, neg_sq])), ite_false_eq (fun h ↦ hne h.1),
          ite_true_eq ⟨hu'm, hu'1⟩]; simp only [mul_assoc]) w

/-- Theorem `Th1(6)`: exact one-variable `Set.weightPolynomial` of $\mathcal{C}_{D_u}$. -/
theorem weightPolynomial_tracePairCode_definingSetD1_case6 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightPolynomial =
      1 + (p - 1) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * ((ℓ - 1) * expN p ℓ k)) +
        ((p - 1) * ((ℓ - 1) * expN p ℓ k)) • Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1) -
          p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k + p ^ (eTot ℓ k - 1) * ((ℓ - 1) * sParam p ℓ k)) +
        ((p - 1) * ((2 * ℓ ^ k - ℓ + 1) * expN p ℓ k)) • Polynomial.X ^
          (p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * ((ℓ - 1) * sParam p ℓ k)) +
        ((p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k) •
          Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1)) :=
  weightPolynomial_of_four _ _ _ _ _ _ _ _ _
    (weightDistribution_tracePairCode_definingSetD1_case6 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2)

/-- Theorem `Th1(6)`: exact homogeneous `Set.weightEnumerator` of $\mathcal{C}_{D_u}$. -/
theorem weightEnumerator_tracePairCode_definingSetD1_case6 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    let n := p ^ (2 * eTot ℓ k - 1)
    let w₁ := p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * ((ℓ - 1) * expN p ℓ k)
    let w₂ := p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
      p ^ (eTot ℓ k - 1) * ((ℓ - 1) * sParam p ℓ k)
    let w₃ := p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * ((ℓ - 1) * sParam p ℓ k)
    let w₄ := p ^ (2 * eTot ℓ k - 2) * (p - 1)
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ n + (p - 1) • (MvPolynomial.X 0 ^ (n - w₁) * MvPolynomial.X 1 ^ w₁) +
        ((p - 1) * ((ℓ - 1) * expN p ℓ k)) •
          (MvPolynomial.X 0 ^ (n - w₂) * MvPolynomial.X 1 ^ w₂) +
        ((p - 1) * ((2 * ℓ ^ k - ℓ + 1) * expN p ℓ k)) •
          (MvPolynomial.X 0 ^ (n - w₃) * MvPolynomial.X 1 ^ w₃) +
        ((p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k) •
          (MvPolynomial.X 0 ^ (n - w₄) * MvPolynomial.X 1 ^ w₄) := by
  simpa only [card_coe_definingSetD1_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu] using
    weightEnumerator_of_four _ _ _ _ _ _ _ _ _
      (weightDistribution_tracePairCode_definingSetD1_case6 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2)

/-- Theorem `Th1(6)`: $\mathcal{C}_{D_u}$ has at most $4$ distinct nonzero weights. -/
theorem card_nonzero_weights_tracePairCode_definingSetD1_case6 {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1)) |
        (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w ≠ 0} ≤ 4 :=
  card_nonzero_weights_le_four_of_dist _ _ _ _ _ _ _ _ _ _
    (weightDistribution_tracePairCode_definingSetD1_case6 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1
      hu2)

/-- Theorem `Th1(6)`: for $4 \le e$, $\mathcal{C}_{D_u}$ has $4$ distinct nonzero weights. -/
theorem card_nonzero_weights_tracePairCode_definingSetD1_case6_of_four_le_eTot {p ℓ k : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (he4 : 4 ≤ eTot ℓ k) {Fq : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p} (hu : u ≠ 0)
    (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2) (hu2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1)) |
        (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w ≠ 0} = 4 := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hNpos := expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord; have hℓpow := pow_pred_le_pow hℓ hk
  have hnot : ¬ (p = 3 ∧ ℓ = 5 ∧ k = 1 ∧ ℓ - 1 = 4) := fun ⟨_, _, hk1, _⟩ ↦ by
    have he4' : eTot ℓ k = 4 := by rw [eTot_eq hℓ hk, ‹ℓ = 5›, hk1]; decide
    have h1 : (ℓ ^ (k - 1) : ℕ) = 1 := by rw [hk1]; simp
    exact hu1 (hu2.trans (congrArg (· ^ 2) (by
      rw [h1, he4', (by omega : 4 = p + 1)]; simp :
        ((ℓ ^ (k - 1) : ℕ) : ZMod p) = (eTot ℓ k : ZMod p))))
  exact card_nonzero_weights_case456_aux _ (c := ℓ - 1) (f₂ := (p - 1) * ((ℓ - 1) * expN p ℓ k))
    (f₃ := (p - 1) * ((2 * ℓ ^ k - ℓ + 1) * expN p ℓ k)) hp hp2 hℓ hℓ2 hpℓ hk hord he4 (by omega)
    (Nat.sub_le ℓ 1) (Or.inr (Or.inr rfl)) hnot (Nat.mul_pos (by omega) (Nat.mul_pos (by omega)
      hNpos)) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hNpos))
    (weightDistribution_tracePairCode_definingSetD1_case6 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2)

end TheoremTh1

/-! ### 5. Optimality Corollary (Griesmer Bound Equality in Case `(3)`) -/

section OptimalityCorollary

private lemma sum_range_pow_mul_sub_one (p n : ℕ) (hp : 1 ≤ p) :
    ∑ i ∈ Finset.range n, p ^ i * (p - 1) = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.one_le_pow n p hp; have := Nat.le_mul_of_pos_left (p ^ n) hp
    rw [Finset.sum_range_succ, ih, pow_succ', Nat.mul_sub, mul_one, mul_comm (p ^ n) p]; omega

private lemma griesmerBound_pow_mul_sub_one {p m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) :
    TauCeti.griesmerBound p m (p ^ (m - 2) * (p - 1)) = p ^ (m - 1) := by
  have hp_pos : 0 < p := by omega
  have hpow : p ^ (m - 1) = p * p ^ (m - 2) := by rw [← pow_succ']; congr 1; omega
  have hlt : p ^ (m - 2) * (p - 1) < p ^ (m - 1) := by
    rw [hpow, mul_comm p]; exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hp_pos)
  have h1 : 1 ≤ p ^ (m - 2) * (p - 1) := Nat.mul_pos (Nat.pow_pos hp_pos) (by omega)
  have hlast : (p ^ (m - 2) * (p - 1) + p ^ (m - 1) - 1) / p ^ (m - 1) = 1 :=
    Nat.div_eq_of_lt_le (by rw [one_mul]; omega) (by rw [add_mul, one_mul]; omega)
  have hsum : ∑ j ∈ Finset.range (m - 1), (p ^ (m - 2) * (p - 1) + p ^ j - 1) / p ^ j =
      ∑ i ∈ Finset.range (m - 1), p ^ i * (p - 1) := by
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (Finset.sum_range_reflect (fun i ↦ p ^ i * (p - 1)) (m - 1))
    have hj_lt : j < m - 1 := Finset.mem_range.mp hj; have hpj : 0 < p ^ j := Nat.pow_pos hp_pos
    have hs : p ^ (m - 2) * (p - 1) = p ^ j * (p ^ (m - 2 - j) * (p - 1)) := by
      rw [← mul_assoc, ← pow_add, show j + (m - 2 - j) = m - 2 by omega]
    rw [hs, show p ^ j * (p ^ (m - 2 - j) * (p - 1)) + p ^ j - 1 =
      (p ^ j - 1) + p ^ j * (p ^ (m - 2 - j) * (p - 1)) by omega,
      Nat.add_mul_div_left _ _ hpj, Nat.div_eq_of_lt (by omega), zero_add,
      show m - 1 - 1 - j = m - 2 - j by omega]
  rw [TauCeti.griesmerBound_def]; nth_rw 1 [show m = (m - 1) + 1 by omega]
  rw [Finset.sum_range_succ, hlast, hsum, sum_range_pow_mul_sub_one p (m - 1) (by omega)]
  have := Nat.one_le_pow (m - 1) p hp_pos; omega

/-- Optimality Corollary (`main.tex:978–980`): in Case `(3)`, $\mathcal{C}_{D_u}$ has minimum
Hamming distance $d = p^{2e-2}(p-1)$. -/
theorem hammingMinDist_tracePairCode_definingSetD1_case3 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist =
      p ^ (2 * eTot ℓ k - 2) * (p - 1) := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have he := two_le_eTot hℓ hℓ2 hk; set C := tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u)
  have hw := weightDistribution_tracePairCode_definingSetD1_case3 hp2 hℓ hℓ2 hpℓ hk hord hcard hu
    hu1 hu2
  have hlt : p ^ (2 * eTot ℓ k - 2) * (p - 1) < p ^ (2 * eTot ℓ k - 1) := by
    rw [pow_two_eTot_sub_one_eq_mul hℓ hℓ2 hk, mul_comm p]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hp.pos)
  have hpos : 0 < p ^ (2 * eTot ℓ k - 2) * (p - 1) := Nat.mul_pos (Nat.pow_pos hp.pos) (by omega)
  have hp_lt : p < p ^ (2 * eTot ℓ k) :=
    lt_of_eq_of_lt (pow_one p).symm (Nat.pow_lt_pow_right hp.one_lt (by omega))
  have hmem : p ^ (2 * eTot ℓ k - 2) * (p - 1) ∈ {w | 0 < w ∧ (C.toAddSubgroup :
      Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w ≠ 0} :=
    ⟨hpos, by
      change (C : Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution _ ≠ 0
      rw [hw]; simp [hpos.ne', hlt.ne]; omega⟩
  change (C.toAddSubgroup : Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist = _
  rw [Set.hammingMinDist_eq_sInf_weightDistribution (Set.toFinite _)]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun w ⟨hw0, hwne⟩ ↦ ?_)
  change (C : Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w ≠ 0 at hwne
  rw [hw, ite_false_eq hw0.ne', zero_add] at hwne; split_ifs at hwne <;> omega

/-- Optimality Corollary (`main.tex:978–980`): in Case `(3)`, $\mathcal{C}_{D_u}$ attains the
Griesmer bound `TauCeti.griesmerBound_le_card` with equality ($g_p(2e, p^{2e-2}(p-1)) = p^{2e-1} =
|D_u|$). -/
theorem griesmerBound_tracePairCode_definingSetD1_case3 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    TauCeti.griesmerBound (Fintype.card (ZMod p))
        (Module.finrank (ZMod p) (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u)))
        (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist =
      Fintype.card ↥(definingSetD1 p ℓ k (Fq := Fq) u) := by
  have hp : p.Prime := Fact.out; have he := two_le_eTot hℓ hℓ2 hk
  rw [ZMod.card, finrank_tracePairCode_definingSetD1 hp2 hℓ hℓ2 hpℓ hk hord hcard u,
    hammingMinDist_tracePairCode_definingSetD1_case3 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2,
    card_coe_definingSetD1_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu,
    griesmerBound_pow_mul_sub_one hp.two_le (by omega)]

end OptimalityCorollary

end Papers.arxiv_2510_25578
