module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Willenborg,
   "Block components of generalized quaternion group codes",
   arXiv:2501.01502 (v1), https://arxiv.org/abs/2501.01502. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01502.Defs
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Cyclotomic Reciprocal Splitting and Wedderburn Block Algebras (`arXiv:2501.01502v1`)

This module formalizes the cyclotomic reciprocal factorization of $X^n - 1$ and $X^n + 1$, the
extension fields $F_j$ and $L_i$, the Wedderburn simple/product block algebras $A_j$ and $B_i$,
and the canonical left ideals $I_j(x, y)$ and $J_i(x, y)$ from Section 1 of Nadja Willenborg,
*"Block components of generalized quaternion group codes"* (`arXiv:2501.01502v1`).

## Main declarations

- `Papers.arxiv_2501_01502.ReciprocalCyclotomicSplit`: reciprocal irreducible factorization of
  $X^n - 1$ and $X^n + 1$ into self-reciprocal factors and reciprocal pairs.
- `Papers.arxiv_2501_01502.nonempty_reciprocalCyclotomicSplit`: constructive existence of a
  cyclotomic reciprocal splitting whenever $n \ge 1$ and $(2n : F) \neq 0$.
- `Papers.arxiv_2501_01502.SplitField`, `Papers.arxiv_2501_01502.rootF`,
  `Papers.arxiv_2501_01502.rootG`, `Papers.arxiv_2501_01502.blockFieldF`,
  `Papers.arxiv_2501_01502.blockFieldL`.
- `Papers.arxiv_2501_01502.QuadNegOneField`, `Papers.arxiv_2501_01502.BlockAlgA`,
  `Papers.arxiv_2501_01502.BlockAlgB`, `Papers.arxiv_2501_01502.WedderburnAlgebra`.
- `Papers.arxiv_2501_01502.prodLeftIdeal`, `Papers.arxiv_2501_01502.matLeftIdeal`,
  `Papers.arxiv_2501_01502.leftIdealI`, `Papers.arxiv_2501_01502.leftIdealJ`.

## Source correspondence

- `CBCrypto_the_really_current_filenew.tex`:
  - Section 1 (reciprocal factorizations of $X^n - 1$ and $X^n + 1$, $F_j$, $L_i$,
    $I_j(x,y)$, $J_i(x,y)$, $A_j$, $B_i$):
    `Papers.arxiv_2501_01502.ReciprocalCyclotomicSplit`,
    `Papers.arxiv_2501_01502.blockFieldF`, `Papers.arxiv_2501_01502.blockFieldL`,
    `Papers.arxiv_2501_01502.BlockAlgA`, `Papers.arxiv_2501_01502.BlockAlgB`,
    `Papers.arxiv_2501_01502.leftIdealI`, `Papers.arxiv_2501_01502.leftIdealJ`.

## Formalization Notes

- For $1 \le i \le \mu(n)$ when $n$ is odd and $q \equiv 3 \pmod 4$, the paper defines
  $B_i = \mathbb{F}_q \oplus \mathbb{F}_q$; since $-1$ is not a square in $\mathbb{F}_q$, the
  corresponding simple component is the quadratic field $\mathbb{F}_q[y]/(y^2 + 1)$, formalized in
  `Papers.arxiv_2501_01502.BlockAlgB`.
-/

@[expose] public section

open scoped Polynomial IntermediateField

namespace Papers.arxiv_2501_01502

section Blocks

/-- A cyclotomic reciprocal factorization of $X^n - 1$ and $X^n + 1$ into monic irreducible
factors partitioned into self-reciprocal factors and reciprocal pairs:
$$X^n - 1 = \prod_{j=1}^r f_j \prod_{j=r+1}^{r+s} f_j f_j^*, \qquad
  X^n + 1 = \prod_{i=1}^t g_i \prod_{i=t+1}^{t+k} g_i g_i^*.$$ -/
structure ReciprocalCyclotomicSplit (F : Type*) [Field F] (n : ℕ) where
  /-- Number of self-reciprocal irreducible factors of $X^n - 1$. -/
  r : ℕ
  /-- Number of non-self-reciprocal irreducible pairs of $X^n - 1$. -/
  s : ℕ
  /-- Number of self-reciprocal irreducible factors of $X^n + 1$. -/
  t : ℕ
  /-- Number of non-self-reciprocal irreducible pairs of $X^n + 1$. -/
  k : ℕ
  /-- Representative monic irreducible factors $f_1, \dots, f_{r+s}$ of $X^n - 1$. -/
  f : Fin (r + s) → F[X]
  /-- Representative monic irreducible factors $g_1, \dots, g_{t+k}$ of $X^n + 1$. -/
  g : Fin (t + k) → F[X]
  /-- Lower bound $\delta(n) \le r$. -/
  delta_le_r : delta n ≤ r
  /-- Lower bound $\mu(n) \le t$. -/
  mu_le_t : mu n ≤ t
  /-- First factor $f_1(x) = x - 1$. -/
  f_zero : f ⟨0, lt_of_lt_of_le (delta_pos n) (Nat.le_add_right_of_le delta_le_r)⟩ =
    Polynomial.X - 1
  /-- Second factor $f_2(x) = x + 1$ when $n$ is even. -/
  f_one_of_even : Even n → (h1 : 1 < r + s) → f ⟨1, h1⟩ = Polynomial.X + 1
  /-- First factor $g_1(x) = x + 1$ when $n$ is odd. -/
  g_zero_of_odd : Odd n → (h0 : 0 < t + k) → g ⟨0, h0⟩ = Polynomial.X + 1
  /-- Each $f_j$ is monic. -/
  f_monic : ∀ j, (f j).Monic
  /-- Each $f_j$ is irreducible. -/
  f_irreducible : ∀ j, Irreducible (f j)
  /-- The first $r$ factors $f_1, \dots, f_r$ are self-reciprocal. -/
  f_selfReciprocal : ∀ j : Fin (r + s), (j : ℕ) < r → IsSelfReciprocal (f j)
  /-- Each $g_i$ is monic. -/
  g_monic : ∀ i, (g i).Monic
  /-- Each $g_i$ is irreducible. -/
  g_irreducible : ∀ i, Irreducible (g i)
  /-- The first $t$ factors $g_1, \dots, g_t$ are self-reciprocal. -/
  g_selfReciprocal : ∀ i : Fin (t + k), (i : ℕ) < t → IsSelfReciprocal (g i)
  /-- Reciprocal factorization of $X^n - 1$. -/
  prod_f_eq :
    (∏ j : Fin r, f ⟨j, Nat.lt_add_right s j.2⟩) *
      (∏ j : Fin s, f ⟨r + j, Nat.add_lt_add_left j.2 r⟩ *
        reciprocal (f ⟨r + j, Nat.add_lt_add_left j.2 r⟩)) =
    Polynomial.X ^ n - 1
  /-- Reciprocal factorization of $X^n + 1$. -/
  prod_g_eq :
    (∏ i : Fin t, g ⟨i, Nat.lt_add_right k i.2⟩) *
      (∏ i : Fin k, g ⟨t + i, Nat.add_lt_add_left i.2 t⟩ *
        reciprocal (g ⟨t + i, Nat.add_lt_add_left i.2 t⟩)) =
    Polynomial.X ^ n + 1

section SplitAux

variable {F : Type*} [Field F]

private lemma exists_monic_irreducible_factor {P : F[X]} (hdeg : 0 < P.natDegree) :
    ∃ p : F[X], p.Monic ∧ Irreducible p ∧ p ∣ P := by
  obtain ⟨q, hq_irr, hq_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hdeg
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_irr.ne_zero
  refine ⟨Polynomial.C q.leadingCoeff⁻¹ * q, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  · exact (associated_unit_mul_left q _
      (Polynomial.isUnit_C.mpr (inv_ne_zero hlc).isUnit)).irreducible_iff.mpr hq_irr
  · obtain ⟨r, rfl⟩ := hq_dvd
    refine ⟨Polynomial.C q.leadingCoeff * r, ?_⟩
    calc q * r = (Polynomial.C q.leadingCoeff⁻¹ * Polynomial.C q.leadingCoeff) * (q * r) := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc, Polynomial.C_1, one_mul]
      _ = (Polynomial.C q.leadingCoeff⁻¹ * q) * (Polynomial.C q.leadingCoeff * r) := by ring

private lemma eq_one_of_monic_of_natDegree_eq_zero {P : F[X]} (hmon : P.Monic)
    (h0 : P.natDegree = 0) : P = 1 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
  have hlc : P.coeff 0 = P.leadingCoeff := by rw [← h0, Polynomial.leadingCoeff]
  rw [hlc, hmon.leadingCoeff, Polynomial.C_1]

private lemma squarefree_reciprocal_factors_aux :
    ∀ (d : ℕ) (P : F[X]), P.natDegree ≤ d → P.Monic → Squarefree P →
      P.coeff 0 ≠ 0 → reciprocal P = P →
      ∃ (selfList pairList : List F[X]),
        (∀ p ∈ selfList, p.Monic ∧ Irreducible p ∧ IsSelfReciprocal p) ∧
        (∀ p ∈ pairList, p.Monic ∧ Irreducible p ∧ ¬ IsSelfReciprocal p) ∧
        selfList.prod * (pairList.map fun p => p * reciprocal p).prod = P := by
  intro d
  induction d with
  | zero =>
    intro P hdeg hmon _ _ _
    have h0 : P.natDegree = 0 := Nat.le_zero.mp hdeg
    exact ⟨[], [], by simp, by simp,
      by simp [eq_one_of_monic_of_natDegree_eq_zero hmon h0]⟩
  | succ d ih =>
    intro P hdeg hmon hsq hP0 hPrec
    by_cases h0 : P.natDegree = 0
    · exact ⟨[], [], by simp, by simp,
        by simp [eq_one_of_monic_of_natDegree_eq_zero hmon h0]⟩
    · obtain ⟨p, hp_mon, hp_irr, hp_dvd⟩ := exists_monic_irreducible_factor (Nat.pos_of_ne_zero h0)
      have hp0 : p.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd hp_dvd hP0
      have hp_deg : 0 < p.natDegree := hp_irr.natDegree_pos
      obtain ⟨Q, hPQ⟩ := hp_dvd
      have hQ_mon : Q.Monic := by
        have hm := hmon; rw [hPQ] at hm; exact hp_mon.of_mul_monic_left hm
      have hQ_sq : Squarefree Q := hsq.squarefree_of_dvd ⟨p, by rw [hPQ, mul_comm]⟩
      have hQ0 : Q.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd ⟨p, by rw [hPQ, mul_comm]⟩ hP0
      have hQ_deg : Q.natDegree ≤ d := by
        have hd := congrArg Polynomial.natDegree hPQ
        rw [Polynomial.natDegree_mul hp_mon.ne_zero hQ_mon.ne_zero] at hd
        omega
      by_cases hpself : IsSelfReciprocal p
      · have hQ_rec : reciprocal Q = Q := by
          have h1 := congrArg reciprocal hPQ
          rw [hPrec, reciprocal_mul, hpself, hPQ] at h1
          exact mul_left_cancel₀ hp_mon.ne_zero h1.symm
        obtain ⟨sL, pL, hsL, hpL, hprod⟩ := ih Q hQ_deg hQ_mon hQ_sq hQ0 hQ_rec
        refine ⟨p :: sL, pL, ?_, hpL, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hp_mon, hp_irr, hpself⟩
          · exact hsL x hx'
        · rw [List.prod_cons, mul_assoc, hprod, ← hPQ]
      · set q := reciprocal p
        have hq_mon : q.Monic := monic_reciprocal hp0
        have hq_irr : Irreducible q := irreducible_reciprocal hp_irr hp0
        have hq0 : q.coeff 0 ≠ 0 := by rw [coeff_zero_reciprocal hp_mon]; exact inv_ne_zero hp0
        have hqp : q ≠ p := hpself
        have hq_dvd_P : q ∣ P := by
          rw [← hPrec, reciprocal_dvd_reciprocal_iff hp0 hP0]
          exact ⟨Q, hPQ⟩
        have hq_dvd_Q : q ∣ Q := by
          rw [hPQ] at hq_dvd_P
          rcases hq_irr.prime.dvd_or_dvd hq_dvd_P with hqp_dvd | hqQ
          · exfalso
            rcases hp_irr.dvd_iff.mp hqp_dvd with hu | hassoc
            · exact hq_irr.not_isUnit hu
            · exact hqp (Polynomial.eq_of_monic_of_associated hp_mon hq_mon hassoc).symm
          · exact hqQ
        obtain ⟨R, hQR⟩ := hq_dvd_Q
        have hR_mon : R.Monic := by
          have hm := hQ_mon; rw [hQR] at hm; exact hq_mon.of_mul_monic_left hm
        have hR_sq : Squarefree R := hQ_sq.squarefree_of_dvd ⟨q, by rw [hQR, mul_comm]⟩
        have hR0 : R.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd ⟨q, by rw [hQR, mul_comm]⟩ hQ0
        have hR_deg : R.natDegree ≤ d := by
          have hd := congrArg Polynomial.natDegree hQR
          rw [Polynomial.natDegree_mul hq_mon.ne_zero hR_mon.ne_zero] at hd
          omega
        have hP_eq : (p * q) * R = P := by rw [mul_assoc, ← hQR, ← hPQ]
        have hpq_rec : reciprocal (p * q) = p * q := by
          rw [reciprocal_mul, reciprocal_reciprocal hp_mon hp0, mul_comm]
        have hR_rec : reciprocal R = R := by
          have h1 := congrArg reciprocal hP_eq
          rw [hPrec, reciprocal_mul, hpq_rec, ← hP_eq] at h1
          exact mul_left_cancel₀ (mul_ne_zero hp_mon.ne_zero hq_mon.ne_zero) h1
        obtain ⟨sL, pL, hsL, hpL, hprod⟩ := ih R hR_deg hR_mon hR_sq hR0 hR_rec
        refine ⟨sL, p :: pL, hsL, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hp_mon, hp_irr, hpself⟩
          · exact hpL x hx'
        · calc sL.prod * ((p :: pL).map fun p => p * reciprocal p).prod
              = (p * q) * (sL.prod * (pL.map fun p => p * reciprocal p).prod) := by
                simp only [List.map_cons, List.prod_cons, q]; ring
            _ = (p * q) * R := by rw [hprod]
            _ = P := hP_eq

private lemma irreducible_X_add_one_split : Irreducible ((Polynomial.X : F[X]) + 1) := by
  simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : F)

end SplitAux

/-- Constructive existence of a cyclotomic reciprocal splitting of $X^n - 1$ and $X^n + 1$
whenever $n \ge 1$ and $(2n : F) \neq 0$. -/
theorem nonempty_reciprocalCyclotomicSplit (F : Type*) [Field F] (n : ℕ) (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) :
    Nonempty (ReciprocalCyclotomicSplit F n) := by
  have h2n_ne : (2 : F) * (n : F) ≠ 0 := by simpa [Nat.cast_mul] using h2n
  have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul h2n_ne
  have hsep2n : Polynomial.Separable ((Polynomial.X : F[X]) ^ (2 * n) - 1) :=
    Polynomial.separable_X_pow_sub_C (1 : F) h2n one_ne_zero
  have hsq2n : Squarefree ((Polynomial.X : F[X]) ^ (2 * n) - 1) := hsep2n.squarefree
  have hprod2n : ((Polynomial.X : F[X]) ^ n - 1) * (Polynomial.X ^ n + 1) =
      Polynomial.X ^ (2 * n) - 1 := by
    rw [two_mul, pow_add]; ring
  have hprod2n' : (Polynomial.X : F[X]) ^ (2 * n) - 1 =
      (Polynomial.X ^ n + 1) * (Polynomial.X ^ n - 1) := by
    rw [← hprod2n, mul_comm]
  have hsq_sub : Squarefree ((Polynomial.X : F[X]) ^ n - 1) :=
    hsq2n.squarefree_of_dvd ⟨Polynomial.X ^ n + 1, hprod2n.symm⟩
  have hsq_add : Squarefree ((Polynomial.X : F[X]) ^ n + 1) :=
    hsq2n.squarefree_of_dvd ⟨Polynomial.X ^ n - 1, hprod2n'⟩
  have hmon_sub : ((Polynomial.X : F[X]) ^ n - 1).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hn.ne'
  have hmon_add : ((Polynomial.X : F[X]) ^ n + 1).Monic :=
    Polynomial.monic_X_pow_add_C 1 hn.ne'
  have h0_sub : ((Polynomial.X : F[X]) ^ n - 1).coeff 0 ≠ 0 := by
    rw [coeff_zero_X_pow_sub_one hn]; exact neg_ne_zero.mpr one_ne_zero
  have h0_add : ((Polynomial.X : F[X]) ^ n + 1).coeff 0 ≠ 0 := by
    rw [coeff_zero_X_pow_add_one hn]; exact one_ne_zero
  have hdvd_X_sub_1 : (Polynomial.X : F[X]) - 1 ∣ Polynomial.X ^ n - 1 := by
    rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot]; simp
  obtain ⟨Q₁, hQ₁⟩ := hdvd_X_sub_1
  have hQ₁_mon : Q₁.Monic := by
    have hm := hmon_sub
    rw [hQ₁] at hm
    exact (Polynomial.monic_X_sub_C (1 : F)).of_mul_monic_left hm
  have hQ₁_sq : Squarefree Q₁ := hsq_sub.squarefree_of_dvd ⟨Polynomial.X - 1, by rw [hQ₁, mul_comm]⟩
  have hQ₁_0 : Q₁.coeff 0 ≠ 0 :=
    coeff_zero_ne_zero_of_dvd ⟨Polynomial.X - 1, by rw [hQ₁, mul_comm]⟩ h0_sub
  have hQ₁_rec : reciprocal Q₁ = Q₁ := by
    have h1 := congrArg reciprocal hQ₁
    have hrx : reciprocal ((Polynomial.X : F[X]) - 1) = Polynomial.X - 1 := reciprocal_X_sub_one
    rw [reciprocal_mul, hrx, reciprocal_X_pow_sub_one hn, hQ₁] at h1
    exact mul_left_cancel₀ (Polynomial.monic_X_sub_C (1 : F)).ne_zero h1.symm
  have hex_f : ∃ (selfF pairF : List F[X]),
      delta n ≤ selfF.length ∧
      (∀ (h0 : 0 < selfF.length), selfF[0] = Polynomial.X - 1) ∧
      (Even n → ∀ (h1 : 1 < selfF.length), selfF[1] = Polynomial.X + 1) ∧
      (∀ p ∈ selfF, p.Monic ∧ Irreducible p ∧ IsSelfReciprocal p) ∧
      (∀ p ∈ pairF, p.Monic ∧ Irreducible p ∧ ¬ IsSelfReciprocal p) ∧
      selfF.prod * (pairF.map fun p => p * reciprocal p).prod = Polynomial.X ^ n - 1 := by
    rcases Nat.even_or_odd n with hev | hodd
    · have hdvd2 : (Polynomial.X : F[X]) + 1 ∣ Q₁ := by
        have hdvd_all : (Polynomial.X : F[X]) + 1 ∣ Polynomial.X ^ n - 1 := by
          rw [← sub_neg_eq_add, ← Polynomial.C_1, ← map_neg, Polynomial.dvd_iff_isRoot]
          simp [hev.neg_one_pow]
        rw [hQ₁] at hdvd_all
        have hcop : IsCoprime ((Polynomial.X : F[X]) + 1) (Polynomial.X - 1) := by
          refine ⟨Polynomial.C 2⁻¹, -Polynomial.C 2⁻¹, ?_⟩
          have : Polynomial.C (2 : F)⁻¹ * (Polynomial.X + 1) +
              (-Polynomial.C (2 : F)⁻¹) * (Polynomial.X - 1) =
              Polynomial.C ((2 : F)⁻¹ * 2) := by
            rw [map_mul, map_ofNat]; ring
          rw [this, inv_mul_cancel₀ h2, map_one]
        exact hcop.dvd_of_dvd_mul_left hdvd_all
      obtain ⟨Q₂, hQ₂⟩ := hdvd2
      have hQ₂_mon : Q₂.Monic := by
        have hm := hQ₁_mon; rw [hQ₂] at hm
        exact (Polynomial.monic_X_add_C (1 : F)).of_mul_monic_left hm
      have hQ₂_sq : Squarefree Q₂ :=
        hQ₁_sq.squarefree_of_dvd ⟨Polynomial.X + 1, by rw [hQ₂, mul_comm]⟩
      have hQ₂_0 : Q₂.coeff 0 ≠ 0 :=
        coeff_zero_ne_zero_of_dvd ⟨Polynomial.X + 1, by rw [hQ₂, mul_comm]⟩ hQ₁_0
      have hQ₂_rec : reciprocal Q₂ = Q₂ := by
        have h1 := congrArg reciprocal hQ₂
        have hrx : reciprocal ((Polynomial.X : F[X]) + 1) = Polynomial.X + 1 := reciprocal_X_add_one
        rw [hQ₁_rec, reciprocal_mul, hrx, hQ₂] at h1
        exact mul_left_cancel₀ (Polynomial.monic_X_add_C (1 : F)).ne_zero h1.symm
      obtain ⟨sL, pL, hsL, hpL, hprod₂⟩ :=
        squarefree_reciprocal_factors_aux Q₂.natDegree Q₂ le_rfl hQ₂_mon hQ₂_sq hQ₂_0 hQ₂_rec
      refine ⟨(Polynomial.X - 1) :: (Polynomial.X + 1) :: sL, pL, ?_, fun _ ↦ rfl, fun _ _ ↦ rfl,
        ?_, hpL, ?_⟩
      · rw [delta_of_even hev]; simp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Polynomial.monic_X_sub_C 1, Polynomial.irreducible_X_sub_C 1, reciprocal_X_sub_one⟩
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · exact ⟨Polynomial.monic_X_add_C 1, irreducible_X_add_one_split, reciprocal_X_add_one⟩
          · exact hsL p hp''
      · simp only [List.prod_cons, mul_assoc, hprod₂, ← hQ₂, ← hQ₁]
    · obtain ⟨sL, pL, hsL, hpL, hprod₁⟩ :=
        squarefree_reciprocal_factors_aux Q₁.natDegree Q₁ le_rfl hQ₁_mon hQ₁_sq hQ₁_0 hQ₁_rec
      refine ⟨(Polynomial.X - 1) :: sL, pL, ?_, fun _ ↦ rfl,
        fun hev _ ↦ (Nat.not_even_iff_odd.mpr hodd hev).elim, ?_, hpL, ?_⟩
      · rw [delta_of_odd hodd]; simp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Polynomial.monic_X_sub_C 1, Polynomial.irreducible_X_sub_C 1, reciprocal_X_sub_one⟩
        · exact hsL p hp'
      · simp only [List.prod_cons, mul_assoc, hprod₁, ← hQ₁]
  have hex_g : ∃ (selfG pairG : List F[X]),
      mu n ≤ selfG.length ∧
      (Odd n → ∀ (h0 : 0 < selfG.length), selfG[0] = Polynomial.X + 1) ∧
      (∀ p ∈ selfG, p.Monic ∧ Irreducible p ∧ IsSelfReciprocal p) ∧
      (∀ p ∈ pairG, p.Monic ∧ Irreducible p ∧ ¬ IsSelfReciprocal p) ∧
      selfG.prod * (pairG.map fun p => p * reciprocal p).prod = Polynomial.X ^ n + 1 := by
    rcases Nat.even_or_odd n with hev | hodd
    · obtain ⟨sL, pL, hsL, hpL, hprod⟩ :=
        squarefree_reciprocal_factors_aux (Polynomial.X ^ n + 1 : F[X]).natDegree
          (Polynomial.X ^ n + 1) le_rfl hmon_add hsq_add h0_add (reciprocal_X_pow_add_one hn)
      refine ⟨sL, pL, by rw [mu_of_even hev]; exact Nat.zero_le _,
        fun ho _ ↦ (Nat.not_odd_iff_even.mpr hev ho).elim, hsL, hpL, hprod⟩
    · have hdvd1 : (Polynomial.X : F[X]) + 1 ∣ Polynomial.X ^ n + 1 := by
        rw [← sub_neg_eq_add, ← Polynomial.C_1, ← map_neg, Polynomial.dvd_iff_isRoot]
        simp [hodd.neg_one_pow]
      obtain ⟨R₁, hR₁⟩ := hdvd1
      have hR₁_mon : R₁.Monic := by
        have hm := hmon_add; rw [hR₁] at hm
        exact (Polynomial.monic_X_add_C (1 : F)).of_mul_monic_left hm
      have hR₁_sq : Squarefree R₁ :=
        hsq_add.squarefree_of_dvd ⟨Polynomial.X + 1, by rw [hR₁, mul_comm]⟩
      have hR₁_0 : R₁.coeff 0 ≠ 0 :=
        coeff_zero_ne_zero_of_dvd ⟨Polynomial.X + 1, by rw [hR₁, mul_comm]⟩ h0_add
      have hR₁_rec : reciprocal R₁ = R₁ := by
        have h1 := congrArg reciprocal hR₁
        have hrx : reciprocal ((Polynomial.X : F[X]) + 1) = Polynomial.X + 1 := reciprocal_X_add_one
        rw [reciprocal_X_pow_add_one hn, reciprocal_mul, hrx, hR₁] at h1
        exact mul_left_cancel₀ (Polynomial.monic_X_add_C (1 : F)).ne_zero h1.symm
      obtain ⟨sL, pL, hsL, hpL, hprod₁⟩ :=
        squarefree_reciprocal_factors_aux R₁.natDegree R₁ le_rfl hR₁_mon hR₁_sq hR₁_0 hR₁_rec
      refine ⟨(Polynomial.X + 1) :: sL, pL, ?_, fun _ _ ↦ rfl, ?_, hpL, ?_⟩
      · rw [mu_of_odd hodd]; simp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Polynomial.monic_X_add_C 1, irreducible_X_add_one_split, reciprocal_X_add_one⟩
        · exact hsL p hp'
      · simp only [List.prod_cons, mul_assoc, hprod₁, ← hR₁]
  obtain ⟨selfF, pairF, hdelta_le, hf0_eq, hf1_eq, hselfF, hpairF, hprodF⟩ := hex_f
  obtain ⟨selfG, pairG, hmu_le, hg0_eq, hselfG, hpairG, hprodG⟩ := hex_g
  let r := selfF.length
  let s := pairF.length
  let t := selfG.length
  let k := pairG.length
  let f : Fin (r + s) → F[X] := fun j ↦
    if hj : (j : ℕ) < r then selfF[j]'(hj) else pairF[(j : ℕ) - r]'(by omega)
  let g : Fin (t + k) → F[X] := fun i ↦
    if hi : (i : ℕ) < t then selfG[i]'(hi) else pairG[(i : ℕ) - t]'(by omega)
  refine ⟨{
    r := r, s := s, t := t, k := k, f := f, g := g,
    delta_le_r := hdelta_le, mu_le_t := hmu_le,
    f_zero := by
      have h0 : (0 : ℕ) < r := lt_of_lt_of_le (delta_pos n) hdelta_le
      simp only [f, dite_eq_left h0]
      exact hf0_eq h0
    f_one_of_even := fun hev h1 ↦ by
      have h1r : 1 < r := by
        have hd := hdelta_le; rw [delta_of_even hev] at hd; exact hd
      simp only [f, dite_eq_left h1r]
      exact hf1_eq hev h1r
    g_zero_of_odd := fun hodd h0 ↦ by
      have h0t : 0 < t := by
        have hm := hmu_le; rw [mu_of_odd hodd] at hm; exact hm
      simp only [g, dite_eq_left h0t]
      exact hg0_eq hodd h0t
    f_monic := fun j ↦ by
      dsimp only [f]; split_ifs with hj
      · exact (hselfF _ (List.getElem_mem hj)).1
      · exact (hpairF _ (List.getElem_mem _)).1
    f_irreducible := fun j ↦ by
      dsimp only [f]; split_ifs with hj
      · exact (hselfF _ (List.getElem_mem hj)).2.1
      · exact (hpairF _ (List.getElem_mem _)).2.1
    f_selfReciprocal := fun j hj ↦ by
      dsimp only [f]; rw [dite_eq_left hj]
      exact (hselfF _ (List.getElem_mem hj)).2.2
    g_monic := fun i ↦ by
      dsimp only [g]; split_ifs with hi
      · exact (hselfG _ (List.getElem_mem hi)).1
      · exact (hpairG _ (List.getElem_mem _)).1
    g_irreducible := fun i ↦ by
      dsimp only [g]; split_ifs with hi
      · exact (hselfG _ (List.getElem_mem hi)).2.1
      · exact (hpairG _ (List.getElem_mem _)).2.1
    g_selfReciprocal := fun i hi ↦ by
      dsimp only [g]; rw [dite_eq_left hi]
      exact (hselfG _ (List.getElem_mem hi)).2.2
    prod_f_eq := by
      have h1 : (∏ j : Fin r, f ⟨j, Nat.lt_add_right s j.2⟩) = selfF.prod := by
        rw [← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp [r]) fun i hi1 hi2 ↦ ?_
        simp [f]
      have h2 : (∏ j : Fin s, f ⟨r + j, Nat.add_lt_add_left j.2 r⟩ *
          reciprocal (f ⟨r + j, Nat.add_lt_add_left j.2 r⟩)) =
          (pairF.map fun p => p * reciprocal p).prod := by
        rw [← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp [s]) fun i hi1 hi2 ↦ ?_
        simp [f]
      rw [h1, h2, hprodF]
    prod_g_eq := by
      have h1 : (∏ i : Fin t, g ⟨i, Nat.lt_add_right k i.2⟩) = selfG.prod := by
        rw [← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp [t]) fun i hi1 hi2 ↦ ?_
        simp [g]
      have h2 : (∏ i : Fin k, g ⟨t + i, Nat.add_lt_add_left i.2 t⟩ *
          reciprocal (g ⟨t + i, Nat.add_lt_add_left i.2 t⟩)) =
          (pairG.map fun p => p * reciprocal p).prod := by
        rw [← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp [k]) fun i hi1 hi2 ↦ ?_
        simp [g]
      rw [h1, h2, hprodG]
  }⟩

/-- Splitting field of $X^{2n} - 1$ over $F$, containing all roots $\alpha_j$ and $\beta_i$. -/
abbrev SplitField (F : Type*) [Field F] (n : ℕ) : Type _ :=
  ((Polynomial.X : F[X]) ^ (2 * n) - 1).SplittingField

section SplitProps

variable {F : Type*} [Field F]

/-- Every representative factor $f_j$ divides $X^n - 1$. -/
theorem ReciprocalCyclotomicSplit.f_dvd_X_pow_sub_one {n : ℕ}
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    S.f j ∣ Polynomial.X ^ n - 1 := by
  rw [← S.prod_f_eq]
  by_cases hj : (j : ℕ) < S.r
  · apply dvd_mul_of_dvd_left
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨j, hj⟩ : Fin S.r))
  · apply dvd_mul_of_dvd_right
    have hj' : (j : ℕ) - S.r < S.s := by omega
    have hmem := Finset.dvd_prod_of_mem
      (fun u : Fin S.s => S.f ⟨S.r + u, Nat.add_lt_add_left u.2 S.r⟩ *
        reciprocal (S.f ⟨S.r + u, Nat.add_lt_add_left u.2 S.r⟩))
      (Finset.mem_univ (⟨(j : ℕ) - S.r, hj'⟩ : Fin S.s))
    have hidx : (⟨S.r + ((j : ℕ) - S.r), Nat.add_lt_add_left hj' S.r⟩ : Fin (S.r + S.s)) = j := by
      ext; dsimp; omega
    rw [hidx] at hmem
    exact dvd_trans (dvd_mul_right _ _) hmem

/-- Every representative factor $g_i$ divides $X^n + 1$. -/
theorem ReciprocalCyclotomicSplit.g_dvd_X_pow_add_one {n : ℕ}
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    S.g i ∣ Polynomial.X ^ n + 1 := by
  rw [← S.prod_g_eq]
  by_cases hi : (i : ℕ) < S.t
  · apply dvd_mul_of_dvd_left
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨i, hi⟩ : Fin S.t))
  · apply dvd_mul_of_dvd_right
    have hi' : (i : ℕ) - S.t < S.k := by omega
    have hmem := Finset.dvd_prod_of_mem
      (fun u : Fin S.k => S.g ⟨S.t + u, Nat.add_lt_add_left u.2 S.t⟩ *
        reciprocal (S.g ⟨S.t + u, Nat.add_lt_add_left u.2 S.t⟩))
      (Finset.mem_univ (⟨(i : ℕ) - S.t, hi'⟩ : Fin S.k))
    have hidx : (⟨S.t + ((i : ℕ) - S.t), Nat.add_lt_add_left hi' S.t⟩ : Fin (S.t + S.k)) = i := by
      ext; dsimp; omega
    rw [hidx] at hmem
    exact dvd_trans (dvd_mul_right _ _) hmem

/-- Every representative factor $f_j$ divides $X^{2n} - 1$. -/
theorem ReciprocalCyclotomicSplit.f_dvd_X_pow_two_mul_sub_one {n : ℕ}
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    S.f j ∣ Polynomial.X ^ (2 * n) - 1 := by
  have hprod : ((Polynomial.X : F[X]) ^ n - 1) * (Polynomial.X ^ n + 1) =
      Polynomial.X ^ (2 * n) - 1 := by rw [two_mul, pow_add]; ring
  rw [← hprod]
  exact dvd_mul_of_dvd_left (S.f_dvd_X_pow_sub_one j) _

/-- Every representative factor $g_i$ divides $X^{2n} - 1$. -/
theorem ReciprocalCyclotomicSplit.g_dvd_X_pow_two_mul_sub_one {n : ℕ}
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    S.g i ∣ Polynomial.X ^ (2 * n) - 1 := by
  have hprod : ((Polynomial.X : F[X]) ^ n - 1) * (Polynomial.X ^ n + 1) =
      Polynomial.X ^ (2 * n) - 1 := by rw [two_mul, pow_add]; ring
  rw [← hprod]
  exact dvd_mul_of_dvd_right (S.g_dvd_X_pow_add_one i) _

/-- Every factor $f_j$ has a root in the splitting field of $X^{2n} - 1$. -/
theorem ReciprocalCyclotomicSplit.exists_root_f {n : ℕ} (hn : 0 < n)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    ∃ α : SplitField F n, Polynomial.aeval α (S.f j) = 0 := by
  have hsplits : Polynomial.Splits ((S.f j).map (algebraMap F (SplitField F n))) :=
    (Polynomial.SplittingField.splits _).of_dvd
      (Polynomial.map_ne_zero (X_pow_sub_one_ne_zero (by omega)))
      (Polynomial.map_dvd _ (S.f_dvd_X_pow_two_mul_sub_one j))
  have hdeg : (S.f j).natDegree ≠ 0 := (S.f_irreducible j).natDegree_pos.ne'
  obtain ⟨α, hα⟩ := hsplits.exists_eval_eq_zero (by
    rw [Polynomial.degree_map]
    exact (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)).ne')
  exact ⟨α, by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hα⟩

/-- Every factor $g_i$ has a root in the splitting field of $X^{2n} - 1$. -/
theorem ReciprocalCyclotomicSplit.exists_root_g {n : ℕ} (hn : 0 < n)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    ∃ β : SplitField F n, Polynomial.aeval β (S.g i) = 0 := by
  have hsplits : Polynomial.Splits ((S.g i).map (algebraMap F (SplitField F n))) :=
    (Polynomial.SplittingField.splits _).of_dvd
      (Polynomial.map_ne_zero (X_pow_sub_one_ne_zero (by omega)))
      (Polynomial.map_dvd _ (S.g_dvd_X_pow_two_mul_sub_one i))
  have hdeg : (S.g i).natDegree ≠ 0 := (S.g_irreducible i).natDegree_pos.ne'
  obtain ⟨β, hβ⟩ := hsplits.exists_eval_eq_zero (by
    rw [Polynomial.degree_map]
    exact (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)).ne')
  exact ⟨β, by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hβ⟩

/-- Chosen root $\alpha_j$ of $f_j$ in `SplitField F n`. -/
noncomputable def rootF {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    SplitField F n :=
  if hn : 0 < n then Classical.choose (S.exists_root_f hn j) else 1

/-- Chosen root $\beta_i$ of $g_i$ in `SplitField F n`. -/
noncomputable def rootG {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    SplitField F n :=
  if hn : 0 < n then Classical.choose (S.exists_root_g hn i) else 1

@[simp]
theorem aeval_rootF {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) :
    Polynomial.aeval (rootF S j) (S.f j) = 0 := by
  rw [rootF, dite_eq_left hn]
  exact Classical.choose_spec (S.exists_root_f hn j)

@[simp]
theorem aeval_rootG {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) :
    Polynomial.aeval (rootG S i) (S.g i) = 0 := by
  rw [rootG, dite_eq_left hn]
  exact Classical.choose_spec (S.exists_root_g hn i)

/-- The extension field $F_j$ associated to the $j$-th factor of $X^n - 1$:
$F$ for $j < \delta(n)$, $F(\alpha_j + \alpha_j^{-1})$ for $\delta(n) \le j < r$, and
$F(\alpha_j)$ for $r \le j < r + s$. -/
noncomputable def blockFieldF {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) : IntermediateField F (SplitField F n) :=
  if (j : ℕ) < delta n then ⊥
  else if (j : ℕ) < S.r then F⟮rootF S j + (rootF S j)⁻¹⟯
  else F⟮rootF S j⟯

/-- The extension field $L_i$ associated to the $i$-th factor of $X^n + 1$:
$F$ for $i < \mu(n)$, $F(\beta_i + \beta_i^{-1})$ for $\mu(n) \le i < t$, and
$F(\beta_i)$ for $t \le i < t + k$. -/
noncomputable def blockFieldL {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) : IntermediateField F (SplitField F n) :=
  if (i : ℕ) < mu n then ⊥
  else if (i : ℕ) < S.t then F⟮rootG S i + (rootG S i)⁻¹⟯
  else F⟮rootG S i⟯

end SplitProps

/-- Quadratic extension ring $F[y]/(y^2 + 1)$, which is a field when $-1$ is not a square in $F$. -/
abbrev QuadNegOneField (F : Type*) [Field F] : Type _ :=
  AdjoinRoot ((Polynomial.X : F[X]) ^ 2 + 1)

/-- When $-1$ is not a square in $F$, the polynomial $X^2 + 1 \in F[X]$ is irreducible. -/
theorem irreducible_X_sq_add_one_of_not_isSquare {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) :
    Irreducible ((Polynomial.X : F[X]) ^ 2 + 1) := by
  have hdeg : ((Polynomial.X : F[X]) ^ 2 + 1).natDegree = 2 := by simp
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) fun x hx ↦ ?_
  rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hx
  exact hnsq ⟨x, by rw [← sq]; linear_combination -hx⟩

/-- Auxiliary case type family for `BlockAlgA`. -/
def blockAlgACase (F : Type*) [Field F] {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) : Bool → Type _
  | true => F × F
  | false => Matrix (Fin 2) (Fin 2) (blockFieldF S j)

/-- Auxiliary case type family for `BlockAlgB`. -/
def blockAlgBCase (F : Type*) [Field F] {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) : Bool → Bool → Type _
  | true, true => F × F
  | true, false => QuadNegOneField F
  | false, _ => Matrix (Fin 2) (Fin 2) (blockFieldL S i)

end Blocks

section BlockAlg

variable {F : Type*} [Field F]

/-- Ring structure on `blockAlgACase F S j b`. -/
noncomputable instance instRingBlockAlgACase {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (b : Bool) : Ring (blockAlgACase F S j b) := by
  cases b <;> dsimp only [blockAlgACase] <;> infer_instance

/-- $F$-algebra structure on `blockAlgACase F S j b`. -/
noncomputable instance instAlgebraBlockAlgACase {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (b : Bool) : Algebra F (blockAlgACase F S j b) := by
  cases b <;> dsimp only [blockAlgACase] <;> infer_instance

/-- The Wedderburn simple or product component $A_j$ for $1 \le j \le r + s$:
$F \times F$ for $j < \delta(n)$ and $\mathrm{Mat}_2(F_j)$ for $j \ge \delta(n)$. -/
abbrev BlockAlgA {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) : Type _ :=
  blockAlgACase F S j (decide ((j : ℕ) < delta n))

/-- Ring structure on `blockAlgBCase F S i b₁ b₂`. -/
noncomputable instance instRingBlockAlgBCase {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (b₁ b₂ : Bool) : Ring (blockAlgBCase F S i b₁ b₂) := by
  cases b₁ <;> cases b₂ <;> dsimp only [blockAlgBCase] <;> infer_instance

/-- $F$-algebra structure on `blockAlgBCase F S i b₁ b₂`. -/
noncomputable instance instAlgebraBlockAlgBCase {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (b₁ b₂ : Bool) : Algebra F (blockAlgBCase F S i b₁ b₂) := by
  cases b₁ <;> cases b₂ <;> dsimp only [blockAlgBCase] <;> infer_instance

/-- The Wedderburn simple or product component $B_i$ for $1 \le i \le t + k$:
$F \times F$ for $i < \mu(n)$ when $-1$ is a square in $F$,
$F[y]/(y^2 + 1)$ for $i < \mu(n)$ when $-1$ is not a square in $F$,
and $\mathrm{Mat}_2(L_i)$ for $i \ge \mu(n)$. -/
noncomputable abbrev BlockAlgB {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) : Type _ :=
  blockAlgBCase F S i (decide ((i : ℕ) < mu n))
    (@decide (IsSquare (-1 : F)) (Classical.propDecidable _))

/-- Canonical $F$-algebra isomorphism $A_j \simeq_a[F] F \times F$ for $j < \delta(n)$. -/
def blockAlgAEquivProd {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s))
    (hj : (j : ℕ) < delta n) : BlockAlgA S j ≃ₐ[F] F × F := by
  have hb : decide ((j : ℕ) < delta n) = true := decide_eq_true hj
  revert hb
  change ∀ hb : decide ((j : ℕ) < delta n) = true,
    blockAlgACase F S j (decide ((j : ℕ) < delta n)) ≃ₐ[F] F × F
  generalize decide ((j : ℕ) < delta n) = b
  rintro rfl
  exact (AlgEquiv.refl : (F × F) ≃ₐ[F] (F × F))

/-- Canonical $F$-algebra isomorphism $A_j \simeq_a[F] \mathrm{Mat}_2(F_j)$ for
$j \ge \delta(n)$. -/
noncomputable def blockAlgAEquivMat {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : ¬ (j : ℕ) < delta n) :
    BlockAlgA S j ≃ₐ[F] Matrix (Fin 2) (Fin 2) (blockFieldF S j) := by
  have hb : decide ((j : ℕ) < delta n) = false := decide_eq_false hj
  revert hb
  change ∀ hb : decide ((j : ℕ) < delta n) = false,
    blockAlgACase F S j (decide ((j : ℕ) < delta n)) ≃ₐ[F] Matrix (Fin 2) (Fin 2) (blockFieldF S j)
  generalize decide ((j : ℕ) < delta n) = b
  rintro rfl
  exact (AlgEquiv.refl :
    Matrix (Fin 2) (Fin 2) (blockFieldF S j) ≃ₐ[F] Matrix (Fin 2) (Fin 2) (blockFieldF S j))

/-- Canonical $F$-algebra isomorphism $B_i \simeq_a[F] F \times F$ for $i < \mu(n)$ when
$-1$ is a square in $F$. -/
noncomputable def blockAlgBEquivProd {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : IsSquare (-1 : F)) :
    BlockAlgB S i ≃ₐ[F] F × F := by
  have hb₁ : decide ((i : ℕ) < mu n) = true := decide_eq_true hi
  have hb₂ : @decide (IsSquare (-1 : F)) (Classical.propDecidable _) = true :=
    @decide_eq_true (IsSquare (-1 : F)) (Classical.propDecidable _) hq
  revert hb₁ hb₂
  change ∀ (hb₁ : decide ((i : ℕ) < mu n) = true)
    (hb₂ : @decide (IsSquare (-1 : F)) (Classical.propDecidable _) = true),
    blockAlgBCase F S i (decide ((i : ℕ) < mu n))
      (@decide (IsSquare (-1 : F)) (Classical.propDecidable _)) ≃ₐ[F] F × F
  generalize decide ((i : ℕ) < mu n) = b₁
  generalize @decide (IsSquare (-1 : F)) (Classical.propDecidable _) = b₂
  rintro rfl rfl
  exact (AlgEquiv.refl : (F × F) ≃ₐ[F] (F × F))

/-- Canonical $F$-algebra isomorphism $B_i \simeq_a[F] F[y]/(y^2 + 1)$ for $i < \mu(n)$ when
$-1$ is not a square in $F$. -/
noncomputable def blockAlgBEquivQuad {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : ¬ IsSquare (-1 : F)) :
    BlockAlgB S i ≃ₐ[F] QuadNegOneField F := by
  have hb₁ : decide ((i : ℕ) < mu n) = true := decide_eq_true hi
  have hb₂ : @decide (IsSquare (-1 : F)) (Classical.propDecidable _) = false :=
    @decide_eq_false (IsSquare (-1 : F)) (Classical.propDecidable _) hq
  revert hb₁ hb₂
  change ∀ (hb₁ : decide ((i : ℕ) < mu n) = true)
    (hb₂ : @decide (IsSquare (-1 : F)) (Classical.propDecidable _) = false),
    blockAlgBCase F S i (decide ((i : ℕ) < mu n))
      (@decide (IsSquare (-1 : F)) (Classical.propDecidable _)) ≃ₐ[F] QuadNegOneField F
  generalize decide ((i : ℕ) < mu n) = b₁
  generalize @decide (IsSquare (-1 : F)) (Classical.propDecidable _) = b₂
  rintro rfl rfl
  exact (AlgEquiv.refl : QuadNegOneField F ≃ₐ[F] QuadNegOneField F)

/-- Canonical $F$-algebra isomorphism $B_i \simeq_a[F] \mathrm{Mat}_2(L_i)$ for $i \ge \mu(n)$. -/
noncomputable def blockAlgBEquivMat {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : ¬ (i : ℕ) < mu n) :
    BlockAlgB S i ≃ₐ[F] Matrix (Fin 2) (Fin 2) (blockFieldL S i) := by
  have hb₁ : decide ((i : ℕ) < mu n) = false := decide_eq_false hi
  revert hb₁
  change ∀ hb₁ : decide ((i : ℕ) < mu n) = false,
    blockAlgBCase F S i (decide ((i : ℕ) < mu n))
      (@decide (IsSquare (-1 : F)) (Classical.propDecidable _)) ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) (blockFieldL S i)
  generalize decide ((i : ℕ) < mu n) = b₁
  generalize @decide (IsSquare (-1 : F)) (Classical.propDecidable _) = b₂
  rintro rfl
  cases b₂ <;> exact (AlgEquiv.refl :
    Matrix (Fin 2) (Fin 2) (blockFieldL S i) ≃ₐ[F] Matrix (Fin 2) (Fin 2) (blockFieldL S i))

/-- The target Wedderburn decomposition algebra
$\left(\bigoplus_{j=1}^{r+s} A_j\right) \oplus \left(\bigoplus_{i=1}^{t+k} B_i\right)$. -/
noncomputable abbrev WedderburnAlgebra {n : ℕ} (S : ReciprocalCyclotomicSplit F n) : Type _ :=
  ((j : Fin (S.r + S.s)) → BlockAlgA S j) × ((i : Fin (S.t + S.k)) → BlockAlgB S i)

/-- The left ideal of $F \times F$ generated by $(x, y)$, i.e. $\{(a x, b y) : a, b \in F\}$. -/
def prodLeftIdeal (x y : F) : Ideal (F × F) :=
  Ideal.span ({(x, y)} : Set (F × F))

/-- The left ideal of $\mathrm{Mat}_2(K)$ generated by
$\begin{pmatrix} y & -x \\ 0 & 0 \end{pmatrix}$, equal to
$\left\{\begin{pmatrix} a y & -a x \\ b y & -b x \end{pmatrix} : a, b \in K\right\}$. -/
def matLeftIdeal {K : Type*} [Field K] (x y : K) : Ideal (Matrix (Fin 2) (Fin 2) K) :=
  Ideal.span ({Matrix.of fun r c => if r = 0 then (if c = 0 then y else -x) else 0} :
    Set (Matrix (Fin 2) (Fin 2) K))

theorem mem_prodLeftIdeal_iff {x y : F} {p : F × F} :
    p ∈ prodLeftIdeal x y ↔ ∃ a b : F, p = (a * x, b * y) := by
  rw [prodLeftIdeal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, b, by ext <;> simp [mul_comm]⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨(a, b), by ext <;> simp [mul_comm]⟩

theorem mem_matLeftIdeal_iff {K : Type*} [Field K] {x y : K} {M : Matrix (Fin 2) (Fin 2) K} :
    M ∈ matLeftIdeal x y ↔
      ∃ a b : K, M = Matrix.of fun r c =>
        if r = 0 then (if c = 0 then a * y else -a * x)
        else (if c = 0 then b * y else -b * x) := by
  change M ∈ Submodule.span (Matrix (Fin 2) (Fin 2) K)
    ({Matrix.of fun r c => if r = 0 then (if c = 0 then y else -x) else 0} :
      Set (Matrix (Fin 2) (Fin 2) K)) ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨N, rfl⟩
    refine ⟨N 0 0, N 1 0, ?_⟩
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, neg_mul]
  · rintro ⟨a, b, rfl⟩
    refine ⟨Matrix.of fun r c => if c = 0 then (if r = 0 then a else b) else 0, ?_⟩
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, neg_mul]

/-- Canonical $F$-algebra isomorphism $L \simeq_a[F] F$ when $L = \bot$. -/
noncomputable def intermediateFieldBotEquiv {E : Type*} [Field E] [Algebra F E]
    (L : IntermediateField F E) (hL : L = ⊥) : L ≃ₐ[F] F where
  toFun x := Classical.choose (IntermediateField.mem_bot.mp (hL.le x.2))
  invFun c := ⟨algebraMap F E c, hL.symm.le (IntermediateField.algebraMap_mem ⊥ c)⟩
  left_inv x := Subtype.ext (Classical.choose_spec (IntermediateField.mem_bot.mp (hL.le x.2)))
  right_inv c := (algebraMap F E).injective
    (Classical.choose_spec (IntermediateField.mem_bot.mp
      (hL.le (⟨algebraMap F E c, hL.symm.le (IntermediateField.algebraMap_mem ⊥ c)⟩ : L).2)))
  map_mul' x y := (algebraMap F E).injective (by
    have hx := Classical.choose_spec (IntermediateField.mem_bot.mp (hL.le x.2))
    have hy := Classical.choose_spec (IntermediateField.mem_bot.mp (hL.le y.2))
    have hxy := Classical.choose_spec (IntermediateField.mem_bot.mp (hL.le (x * y).2))
    exact hxy.trans ((congrArg₂ (· * ·) hx.symm hy.symm).trans (map_mul (algebraMap F E) _ _).symm))
  map_add' x y := (algebraMap F E).injective (by
    have hx := Classical.choose_spec (IntermediateField.mem_bot.mp (hL.le x.2))
    have hy := Classical.choose_spec (IntermediateField.mem_bot.mp (hL.le y.2))
    have hxy := Classical.choose_spec (IntermediateField.mem_bot.mp (hL.le (x + y).2))
    exact hxy.trans ((congrArg₂ (· + ·) hx.symm hy.symm).trans (map_add (algebraMap F E) _ _).symm))
  commutes' c := (algebraMap F E).injective
    (Classical.choose_spec (IntermediateField.mem_bot.mp (hL.le (algebraMap F L c).2)))

/-- `intermediateFieldBotEquiv` sends `algebraMap F L c` to `c`. -/
theorem intermediateFieldBotEquiv_algebraMap {E : Type*} [Field E] [Algebra F E]
    (L : IntermediateField F E) (hL : L = ⊥) (c : F) :
    intermediateFieldBotEquiv L hL (algebraMap F L c) = c :=
  (intermediateFieldBotEquiv L hL).commutes c

/-- Canonical left ideal $I_j(x, y) \subseteq A_j$ for $x, y \in F_j$. -/
noncomputable def leftIdealI {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (x y : blockFieldF S j) : Ideal (BlockAlgA S j) :=
  if hj : (j : ℕ) < delta n then
    let eF : blockFieldF S j ≃ₐ[F] F :=
      intermediateFieldBotEquiv (blockFieldF S j) (by rw [blockFieldF, ite_eq_left hj])
    (prodLeftIdeal (eF x) (eF y)).comap (blockAlgAEquivProd S j hj).toRingHom
  else
    (matLeftIdeal x y).comap (blockAlgAEquivMat S j hj).toRingHom

/-- Canonical left ideal $J_i(x, y) \subseteq B_i$ for $x, y \in L_i$. -/
noncomputable def leftIdealJ {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (x y : blockFieldL S i) : Ideal (BlockAlgB S i) :=
  if hi : (i : ℕ) < mu n then
    let eF : blockFieldL S i ≃ₐ[F] F :=
      intermediateFieldBotEquiv (blockFieldL S i) (by rw [blockFieldL, ite_eq_left hi])
    @dite _ (IsSquare (-1 : F)) (Classical.propDecidable _)
      (fun hq ↦ (prodLeftIdeal (eF x) (eF y)).comap (blockAlgBEquivProd S i hi hq).toRingHom)
      (fun hq ↦
        let gen : QuadNegOneField F := algebraMap F (QuadNegOneField F) (eF x) +
          algebraMap F (QuadNegOneField F) (eF y) *
            AdjoinRoot.root ((Polynomial.X : F[X]) ^ 2 + 1)
        (Ideal.span (Set.singleton gen)).comap (blockAlgBEquivQuad S i hi hq).toRingHom)
  else
    (matLeftIdeal x y).comap (blockAlgBEquivMat S i hi).toRingHom

/-- For $j < \delta(n)$, the extension field $F_j$ equals the base field $\bot$. -/
theorem blockFieldF_of_lt_delta {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n) :
    blockFieldF S j = ⊥ := by
  rw [blockFieldF, ite_eq_left hj]

/-- For $\delta(n) \le j < r$, $F_j = F(\alpha_j + \alpha_j^{-1})$. -/
theorem blockFieldF_of_lt_r {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj1 : ¬ (j : ℕ) < delta n) (hj2 : (j : ℕ) < S.r) :
    blockFieldF S j = F⟮rootF S j + (rootF S j)⁻¹⟯ := by
  rw [blockFieldF, ite_eq_right hj1, ite_eq_left hj2]

/-- For $r \le j < r + s$, $F_j = F(\alpha_j)$. -/
theorem blockFieldF_of_r_le {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : S.r ≤ (j : ℕ)) :
    blockFieldF S j = F⟮rootF S j⟯ := by
  have hj1 : ¬ (j : ℕ) < delta n := by
    have := S.delta_le_r; omega
  have hj2 : ¬ (j : ℕ) < S.r := not_lt.mpr hj
  rw [blockFieldF, ite_eq_right hj1, ite_eq_right hj2]

/-- For $i < \mu(n)$, the extension field $L_i$ equals the base field $\bot$. -/
theorem blockFieldL_of_lt_mu {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) :
    blockFieldL S i = ⊥ := by
  rw [blockFieldL, ite_eq_left hi]

/-- For $\mu(n) \le i < t$, $L_i = F(\beta_i + \beta_i^{-1})$. -/
theorem blockFieldL_of_lt_t {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi1 : ¬ (i : ℕ) < mu n) (hi2 : (i : ℕ) < S.t) :
    blockFieldL S i = F⟮rootG S i + (rootG S i)⁻¹⟯ := by
  rw [blockFieldL, ite_eq_right hi1, ite_eq_left hi2]

/-- For $t \le i < t + k$, $L_i = F(\beta_i)$. -/
theorem blockFieldL_of_t_le {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : S.t ≤ (i : ℕ)) :
    blockFieldL S i = F⟮rootG S i⟯ := by
  have hi1 : ¬ (i : ℕ) < mu n := by
    have := S.mu_le_t; omega
  have hi2 : ¬ (i : ℕ) < S.t := not_lt.mpr hi
  rw [blockFieldL, ite_eq_right hi1, ite_eq_right hi2]

/-- Matrix branch formula for $I_j(x, y)$ when $j \ge \delta(n)$. -/
theorem leftIdealI_of_not_lt_delta {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : ¬ (j : ℕ) < delta n) (x y : blockFieldF S j) :
    leftIdealI S j x y = (matLeftIdeal x y).comap (blockAlgAEquivMat S j hj).toRingHom := by
  rw [leftIdealI, dite_eq_right hj]

/-- Product branch formula for $I_j(a, b)$ when $j < \delta(n)$. -/
theorem leftIdealI_of_lt_delta_prod {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n) (a b : F) :
    leftIdealI S j (algebraMap F (blockFieldF S j) a) (algebraMap F (blockFieldF S j) b) =
      (prodLeftIdeal a b).comap (blockAlgAEquivProd S j hj).toRingHom := by
  rw [leftIdealI, dite_eq_left hj]
  dsimp only
  rw [intermediateFieldBotEquiv_algebraMap, intermediateFieldBotEquiv_algebraMap]

/-- Matrix branch formula for $J_i(x, y)$ when $i \ge \mu(n)$. -/
theorem leftIdealJ_of_not_lt_mu {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : ¬ (i : ℕ) < mu n) (x y : blockFieldL S i) :
    leftIdealJ S i x y = (matLeftIdeal x y).comap (blockAlgBEquivMat S i hi).toRingHom := by
  rw [leftIdealJ, dite_eq_right hi]

/-- Split product branch formula for $J_i(a, b)$ when $i < \mu(n)$ and $-1$ is a square in $F$. -/
theorem leftIdealJ_of_lt_mu_of_isSquare {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : IsSquare (-1 : F)) (a b : F) :
    leftIdealJ S i (algebraMap F (blockFieldL S i) a) (algebraMap F (blockFieldL S i) b) =
      (prodLeftIdeal a b).comap (blockAlgBEquivProd S i hi hq).toRingHom := by
  rw [leftIdealJ, dite_eq_left hi, dite_eq_left hq,
    intermediateFieldBotEquiv_algebraMap, intermediateFieldBotEquiv_algebraMap]

/-- Inert quadratic branch formula for $J_i(a, b)$ when $i < \mu(n)$ and $-1$ is not a square
in $F$. -/
theorem leftIdealJ_of_lt_mu_of_not_isSquare {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : ¬ IsSquare (-1 : F)) (a b : F) :
    leftIdealJ S i (algebraMap F (blockFieldL S i) a) (algebraMap F (blockFieldL S i) b) =
      (Ideal.span (Set.singleton (algebraMap F (QuadNegOneField F) a +
        algebraMap F (QuadNegOneField F) b *
          AdjoinRoot.root ((Polynomial.X : F[X]) ^ 2 + 1)))).comap
        (blockAlgBEquivQuad S i hi hq).toRingHom := by
  rw [leftIdealJ, dite_eq_left hi, dite_eq_right hq,
    intermediateFieldBotEquiv_algebraMap, intermediateFieldBotEquiv_algebraMap]

end BlockAlg

end Papers.arxiv_2501_01502
