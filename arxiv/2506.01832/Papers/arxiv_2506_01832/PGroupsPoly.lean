module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-degree polynomial representation of finite `p`-group products

This module proves `lem_p_group_word_polynomial` (`lem:p-group-word-polynomial`, Section 4):
every length-`n` word product over a finite `p`-group of order `p ^ k` is computed by a `k`-tuple
of multivariate polynomials over `ZMod p` of constant total degree `pGroupPolyDeg p k`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Private algebraic helpers for `lem:p-group-word-polynomial` -/

/-- Explicit degree multiplier `pGroupPolyDeg p k` for products over a group of order `p ^ k`. -/
@[expose] def pGroupPolyDeg (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => pGroupPolyDeg p k * ((2 * k + 1) * (p - 1) ^ 2 * p ^ k + 1)

/-- `pGroupPolyDeg p k` is always strictly positive. -/
theorem pGroupPolyDeg_pos (p k : ℕ) : 0 < pGroupPolyDeg p k := by
  induction k with
  | zero => simp [pGroupPolyDeg]
  | succ k ih =>
    unfold pGroupPolyDeg
    exact Nat.mul_pos ih (Nat.succ_pos _)

private theorem totalDegree_sub_le {σ R : Type*} [CommRing R]
    (f g : MvPolynomial σ R) :
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  rw [sub_eq_add_neg]
  have hneg : (-g).totalDegree ≤ g.totalDegree := by
    have : -g = MvPolynomial.C (-1 : R) * g := by simp
    rw [this]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_add f (-g)).trans (max_le_max_left _ hneg)

private theorem totalDegree_finset_sum_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem totalDegree_finset_prod_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem eval_aeval_comp_poly {σ τ R : Type*} [CommSemiring R]
    (x : τ → R) (g : σ → MvPolynomial τ R) (f : MvPolynomial σ R) :
    MvPolynomial.eval x (MvPolynomial.aeval g f) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private theorem coeff_finset_sum_poly {ι R : Type*} [Semiring R]
    (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- Any function `(Fin M → ZMod p) → ZMod p` is represented by an `MvPolynomial` of total degree
at most `M * (p - 1)` via Lagrange interpolation using Fermat's Little Theorem. -/
private theorem exists_lagrange_mvPoly {p M : ℕ} [Fact p.Prime]
    (F : (Fin M → ZMod p) → ZMod p) :
    ∃ P : MvPolynomial (Fin M) (ZMod p),
      P.totalDegree ≤ M * (p - 1) ∧
      ∀ y : Fin M → ZMod p, MvPolynomial.eval y P = F y := by
  classical
  have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  let ind (j : Fin M) (c : ZMod p) : MvPolynomial (Fin M) (ZMod p) :=
    1 - (MvPolynomial.X j - MvPolynomial.C c) ^ (p - 1)
  have hind_eval : ∀ (y : Fin M → ZMod p) (j : Fin M) (c : ZMod p),
      MvPolynomial.eval y (ind j c) = if y j = c then 1 else 0 := by
    intro y j c
    simp only [ind, map_sub, map_one, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
    by_cases h : y j = c
    · rw [h, sub_self, zero_pow hp1, sub_zero]
      simp
    · have hne : y j - c ≠ 0 := sub_ne_zero.mpr h
      rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
      simp [h]
  have hind_deg : ∀ j c, (ind j c).totalDegree ≤ p - 1 := by
    intro j c
    refine (totalDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have h1 : (MvPolynomial.X j - MvPolynomial.C c : MvPolynomial (Fin M) (ZMod p)).totalDegree ≤
        1 :=
      (totalDegree_sub_le _ _).trans (by simp [MvPolynomial.totalDegree_X])
    simpa using Nat.mul_le_mul_left (p - 1) h1
  let P : MvPolynomial (Fin M) (ZMod p) :=
    ∑ a : Fin M → ZMod p, MvPolynomial.C (F a) * ∏ j : Fin M, ind j (a j)
  refine ⟨P, ?_, ?_⟩
  · refine totalDegree_finset_sum_le _ _ (M * (p - 1)) fun a _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (totalDegree_finset_prod_le _ _).trans ?_
    calc ∑ j : Fin M, (ind j (a j)).totalDegree
        ≤ ∑ _j : Fin M, (p - 1) := Finset.sum_le_sum fun j _ => hind_deg j (a j)
      _ = M * (p - 1) := by simp
  · intro y
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_prod]
    rw [Finset.sum_eq_single y]
    · have h1 : ∏ j : Fin M, MvPolynomial.eval y (ind j (y j)) = 1 :=
        Finset.prod_eq_one fun j _ => by simp [hind_eval]
      rw [h1, mul_one]
    · intro a _ hay
      have hex : ∃ j : Fin M, y j ≠ a j := by
        by_contra hall; push Not at hall; exact hay (funext fun j => (hall j).symm)
      rcases hex with ⟨j, hj⟩
      have h0 : ∏ i : Fin M, MvPolynomial.eval y (ind i (a i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hind_eval, hj])
      rw [h0, mul_zero]
    · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Composition degree bound: substituting polynomials of total degree `≤ D` into a polynomial of
total degree `≤ d` yields a polynomial of total degree `≤ d * D`. -/
private theorem totalDegree_aeval_le {R : Type*} [CommSemiring R] {m M d D : ℕ}
    (P : MvPolynomial (Fin M) R) (hP : P.totalDegree ≤ d)
    (Q : Fin M → MvPolynomial (Fin m) R) (hQ : ∀ j, (Q j).totalDegree ≤ D) :
    (MvPolynomial.aeval Q P).totalDegree ≤ d * D := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine totalDegree_finset_sum_le _ _ (d * D) fun s hs => ?_
  rw [MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le _ _).trans ?_
  have h1 : (∑ j : Fin M, (Q j ^ s j).totalDegree) ≤ (s.sum fun _ e => e) * D := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (s j) (hQ j))
  exact h1.trans (Nat.mul_le_mul_right D ((MvPolynomial.le_totalDegree hs).trans hP))

/-- Lucas's theorem for `p ^ t`: `(S.choose (p ^ t) : ZMod p) = ((S / p ^ t) % p : ZMod p)` for
every prime `p` and `S, t : ℕ`, proved via Frobenius in `(ZMod p)[X]`. -/
private theorem choose_pow_prime_zmod {p : ℕ} [Fact p.Prime] (S t : ℕ) :
    (S.choose (p ^ t) : ZMod p) = (((S / p ^ t) % p : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
  let q : ℕ := S / p ^ (t + 1)
  let d : ℕ := (S / p ^ t) % p
  let r : ℕ := S % p ^ t
  have hr_lt : r < p ^ t := Nat.mod_lt S hpt_pos
  have hS_decomp : S = q * p ^ (t + 1) + d * p ^ t + r := by
    have h1 : S = p ^ t * (S / p ^ t) + r := (Nat.div_add_mod S (p ^ t)).symm
    have h2 : S / p ^ t = p * q + d := by
      have := (Nat.div_add_mod (S / p ^ t) p).symm
      rw [Nat.div_div_eq_div_mul, ← pow_succ] at this
      exact this
    rw [h1, h2, mul_add, pow_succ]
    ring
  -- Work in `(ZMod p)[X]` using `(1 + X)^(p^t) = 1 + X^(p^t)`.
  have hpoly :
      ((1 + Polynomial.X : Polynomial (ZMod p)) ^ S) =
      (1 + Polynomial.X ^ (p ^ (t + 1))) ^ q *
      (1 + Polynomial.X ^ (p ^ t)) ^ d *
      (1 + Polynomial.X) ^ r := by
    rw [hS_decomp, pow_add, pow_add, pow_mul', pow_mul']
    have hfrob : ∀ m : ℕ, (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ m) =
        1 + Polynomial.X ^ (p ^ m) := by
      intro m
      rw [add_pow_char_pow, one_pow]
    rw [hfrob (t + 1), hfrob t]
  have hlhs : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ S).coeff (p ^ t) =
      (S.choose (p ^ t) : ZMod p) := by
    rw [add_comm, Polynomial.coeff_X_add_one_pow]
  rw [← hlhs, hpoly]
  -- Expand coefficients of the product of three polynomials at degree `p ^ t`.
  let A : Polynomial (ZMod p) := (1 + Polynomial.X ^ (p ^ (t + 1))) ^ q
  let B : Polynomial (ZMod p) := (1 + Polynomial.X ^ (p ^ t)) ^ d
  let C : Polynomial (ZMod p) := (1 + Polynomial.X) ^ r
  have hA0 : A.coeff 0 = 1 := by
    simp [A, Polynomial.coeff_zero_eq_eval_zero, zero_pow (pow_pos hp.pos (t + 1)).ne']
  have hA_low : ∀ j : ℕ, 0 < j → j ≤ p ^ t → A.coeff j = 0 := by
    intro j hj0 hjle
    have hlt : j < p ^ (t + 1) := by
      calc j ≤ p ^ t := hjle
        _ < p ^ t * p := lt_mul_of_one_lt_right hpt_pos hp.one_lt
        _ = p ^ (t + 1) := (pow_succ p t).symm
    have hA_expand : A = ∑ i ∈ Finset.range (q + 1),
        Polynomial.C (q.choose i : ZMod p) * Polynomial.X ^ (p ^ (t + 1) * i) := by
      dsimp only [A]
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, ← pow_mul, ← Polynomial.C_eq_natCast, mul_comm]
    rw [hA_expand, coeff_finset_sum_poly]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with heq
    · exfalso
      cases i with
      | zero => simp at heq; omega
      | succ i' =>
        have : p ^ (t + 1) ≤ p ^ (t + 1) * (i' + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
    · ring
  have hB_eq : B = ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (d.choose i : ZMod p) * Polynomial.X ^ (p ^ t * i) := by
    dsimp only [B]
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, ← pow_mul, ← Polynomial.C_eq_natCast, mul_comm]
  have hB_low : ∀ j : ℕ, j < p ^ t → B.coeff j = if j = 0 then 1 else 0 := by
    intro j hj
    rw [hB_eq, coeff_finset_sum_poly]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : 0 ≠ p ^ t * i := (Nat.mul_pos hpt_pos (Nat.pos_of_ne_zero hi0)).ne
        simp [hne]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    · simp only [hj0, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with heq
      · exfalso
        cases i with
        | zero => simp only [mul_zero] at heq; exact hj0 heq
        | succ i' =>
          have : p ^ t ≤ p ^ t * (i' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          omega
      · ring
  have hB_pt : B.coeff (p ^ t) = (d : ZMod p) := by
    rw [hB_eq, coeff_finset_sum_poly]
    by_cases hd0 : d = 0
    · rw [hd0]
      simp only [Nat.cast_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : p ^ t ≠ 0 := hpt_pos.ne'
      simp only [mul_zero, hne, ↓reduceIte]
    · have h1mem : 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 1]
      · simp [Nat.choose_one_right]
      · intro i _ hi1
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with heq
        · exfalso
          have : p ^ t * 1 = p ^ t * i := by simpa using heq
          exact hi1 (Nat.eq_of_mul_eq_mul_left hpt_pos this).symm
        · ring
      · intro h; exact absurd h1mem h
  have hC0 : C.coeff 0 = 1 := by
    simp [C, Polynomial.coeff_zero_eq_eval_zero]
  have hC_deg : ∀ j : ℕ, r < j → C.coeff j = 0 := by
    intro j hj
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc C.natDegree ≤ r * (1 + Polynomial.X : Polynomial (ZMod p)).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ r * 1 := by
          gcongr
          rw [add_comm]
          exact (Polynomial.natDegree_X_add_C (1 : ZMod p)).le
      _ < j := by omega
  -- Compute `(A * B * C).coeff (p ^ t)`.
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (p ^ t, 0)]
  · rw [hC0, mul_one, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (0, p ^ t)]
    · rw [hA0, one_mul, hB_pt]
    · intro x hx hne
      rcases x with ⟨a, b⟩
      rw [Finset.mem_antidiagonal] at hx
      have ha0 : a ≠ 0 := by
        intro h; subst h; simp only [zero_add] at hx; exact hne (by ext <;> simp [hx])
      rw [hA_low a (Nat.pos_of_ne_zero ha0) (by omega), zero_mul]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add _)) h
  · intro x hx hne
    rcases x with ⟨u, v⟩
    rw [Finset.mem_antidiagonal] at hx
    by_cases hv : r < v
    · rw [hC_deg v hv, mul_zero]
    · push Not at hv
      have hu_lt : u < p ^ t := by
        by_contra hge
        have hu_eq : u = p ^ t := by omega
        have hv_eq : v = 0 := by omega
        exact hne (by ext <;> simp [hu_eq, hv_eq])
      -- Show `(A * B).coeff u = 0` when `0 < u < p ^ t` and `(v = p^t - u > r)` when `u = 0`!
      by_cases hu0 : u = 0
      · exfalso; omega
      · have hABu : (A * B).coeff u = 0 := by
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun y hy => ?_
          rcases y with ⟨a, b⟩
          rw [Finset.mem_antidiagonal] at hy
          by_cases ha0 : a = 0
          · subst ha0
            have hb_ne : b ≠ 0 := by omega
            have hb_lt : b < p ^ t := by omega
            rw [hB_low b hb_lt]
            simp only [hb_ne, ↓reduceIte, mul_zero]
          · rw [hA_low a (Nat.pos_of_ne_zero ha0) (by omega), zero_mul]
        rw [hABu, zero_mul]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero _)) h

/-- For `{0, 1}`-valued elements `y : Fin N → ZMod p`, the `m`-th elementary symmetric sum equals
`((∑ i, (y i).val).choose m : ZMod p)`. -/
private theorem elemSymm_eval_zero_one {p N : ℕ} [Fact p.Prime] (m : ℕ)
    (y : Fin N → ZMod p) (hy : ∀ i, y i = 0 ∨ y i = 1) :
    (∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), ∏ i ∈ T, y i) =
      (((∑ i : Fin N, (y i).val).choose m : ℕ) : ZMod p) := by
  classical
  let ones : Finset (Fin N) := Finset.univ.filter fun i => y i = 1
  have hsum_val : (∑ i : Fin N, (y i).val) = ones.card := by
    have h1 : ∀ i : Fin N, (y i).val = if y i = 1 then 1 else 0 := by
      intro i
      rcases hy i with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp [ZMod.val_one]
    simp only [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ones]
  rw [hsum_val]
  have hprod : ∀ T : Finset (Fin N),
      (∏ i ∈ T, y i) = if T ⊆ ones then (1 : ZMod p) else 0 := by
    intro T
    by_cases hsub : T ⊆ ones
    · simp only [hsub, ↓reduceIte]
      refine Finset.prod_eq_one fun i hi => ?_
      exact (Finset.mem_filter.mp (hsub hi)).2
    · simp only [hsub, ↓reduceIte]
      rw [Finset.not_subset] at hsub
      rcases hsub with ⟨i, hiT, hi_not⟩
      have hne1 : y i ≠ 1 := by simpa [ones] using hi_not
      have h0 : y i = 0 := (hy i).resolve_right hne1
      exact Finset.prod_eq_zero hiT h0
  simp only [hprod]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt :
      (Finset.powersetCard m (Finset.univ : Finset (Fin N))).filter (fun T => T ⊆ ones) =
      Finset.powersetCard m ones := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, and_comm]
  rw [hfilt, Finset.card_powersetCard]

/-- Conjugation identity in any group `G`: moving powers `a ^ (e i)` to the right turns
`∏ (h i * a ^ (e i))` into `(∏ a ^ (S i) * h i * (a ^ (S i))⁻¹) * a ^ (∑ e i)`. -/
private theorem list_prod_conjugation_trick {G : Type*} [Group G] (a : G) :
    ∀ (n : ℕ) (h : Fin n → G) (e : Fin n → ℕ),
      ((List.finRange n).map fun i => h i * a ^ (e i)).prod =
        ((List.finRange n).map fun i =>
          a ^ (∑ j : Fin n with j.1 < i.1, e j) * h i *
            (a ^ (∑ j : Fin n with j.1 < i.1, e j))⁻¹).prod *
        a ^ (∑ j : Fin n, e j) := by
  intro n
  induction n with
  | zero =>
    intro h e
    simp
  | succ n ih =>
    intro h e
    rw [List.finRange_succ_last, List.map_append, List.prod_append,
      List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.map_map]
    -- Apply IH to the prefix `Fin.castSucc`
    have hprefix := ih (fun i => h i.castSucc) (fun i => e i.castSucc)
    have hlhs_pref :
        (List.map ((fun i : Fin (n + 1) => h i * a ^ e i) ∘ Fin.castSucc) (List.finRange n)).prod =
        ((List.finRange n).map fun i => h i.castSucc * a ^ e i.castSucc).prod := rfl
    rw [hlhs_pref, hprefix]
    have hsum_cast : ∀ i : Fin n,
        (∑ j : Fin (n + 1) with j.1 < i.castSucc.1, e j) =
        ∑ j : Fin n with j.1 < i.1, e j.castSucc := by
      intro i
      refine Finset.sum_bij (fun j hj => ⟨j.1, by
        have hlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
        omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j hj
        refine ⟨j.castSucc, ?_, rfl⟩
        simpa [Finset.mem_filter] using (Finset.mem_filter.mp hj).2
      · intro j _
        rfl
    have hsum_last :
        (∑ j : Fin (n + 1) with j.1 < (Fin.last n).1, e j) =
        ∑ j : Fin n, e j.castSucc := by
      refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j _
        refine ⟨j.castSucc, ?_, rfl⟩
        simp [Finset.mem_filter, j.2]
      · intro _ _; rfl
    have hrhs_pref :
        (List.map ((fun i : Fin (n + 1) =>
          a ^ (∑ j : Fin (n + 1) with j.1 < i.1, e j) * h i *
            (a ^ (∑ j : Fin (n + 1) with j.1 < i.1, e j))⁻¹) ∘ Fin.castSucc)
          (List.finRange n)).prod =
        ((List.finRange n).map fun i : Fin n =>
          a ^ (∑ j : Fin n with j.1 < i.1, e j.castSucc) * h i.castSucc *
            (a ^ (∑ j : Fin n with j.1 < i.1, e j.castSucc))⁻¹).prod := by
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, hsum_cast i]
    rw [hrhs_pref, hsum_last, Fin.sum_univ_castSucc, pow_add]
    group

/-- Any finite group of order `p ^ (k + 1)` (`p` prime) admits a normal subgroup `H` of order
`p ^ k` and an element `a ∉ H` such that `(t, h) ↦ h * a ^ t.val` is a bijection
`ZMod p × H ≃ G`, with `a ^ p ∈ H` and `a ^ (p ^ (k + 1)) = 1`. -/
private theorem pGroup_coset_decomp {p k : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = p ^ (k + 1)) :
    ∃ (H : Subgroup G) (_ : H.Normal) (_ : Fintype H) (a : G),
      Fintype.card H = p ^ k ∧
      a ^ p ∈ H ∧
      a ^ (p ^ (k + 1)) = 1 ∧
      Function.Bijective (fun th : ZMod p × H => (th.2 : G) * a ^ th.1.val) := by
  classical
  have hp : p.Prime := Fact.out
  have hdvd : p ^ k ∣ Nat.card G := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact pow_dvd_pow p (Nat.le_succ k)
  obtain ⟨H, hHcard_nat⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
  have hHcard : Fintype.card H = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact hHcard_nat
  have hHindex : H.index = p := by
    have hmul := H.index_mul_card
    rw [hHcard_nat, Nat.card_eq_fintype_card, hcard, pow_succ'] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) hmul
  have hminFac : (Nat.card G).minFac = p := by
    rw [Nat.card_eq_fintype_card, hcard]
    have hne1 : p ^ (k + 1) ≠ 1 := by
      have : 2 ≤ p ^ (k + 1) := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (Nat.succ_pos k)
      omega
    have hpr : (p ^ (k + 1)).minFac.Prime := Nat.minFac_prime hne1
    have hdvd_p : (p ^ (k + 1)).minFac ∣ p := hpr.dvd_of_dvd_pow (Nat.minFac_dvd _)
    exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hpr.ne_one
  have hHnorm : H.Normal := H.normal_of_index_eq_minFac_card (hHindex.trans hminFac.symm)
  -- Pick `a ∉ H`.
  have hex_a : ∃ a : G, a ∉ H := by
    by_contra hall; push Not at hall
    have htop : H = ⊤ := by ext g; simp [hall g]
    have h1 : H.index = 1 := by rw [htop]; exact Subgroup.index_top
    have := hp.two_le; omega
  obtain ⟨a, ha_not⟩ := hex_a
  -- In the quotient `G ⧸ H` of prime order `p`, `(a : G ⧸ H) ^ p = 1`, so `a ^ p ∈ H`.
  have hqcard : Nat.card (G ⧸ H) = p := by
    rw [← Subgroup.index_eq_card]; exact hHindex
  have ha_p : a ^ p ∈ H := by
    have hq : (QuotientGroup.mk a : G ⧸ H) ^ p = 1 := by
      have : Fintype (G ⧸ H) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hqcard
      rw [← hqcard]
      exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow] at hq
    exact QuotientGroup.eq_one_iff _ |>.mp hq
  have ha_ord : a ^ (p ^ (k + 1)) = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  -- Prove `f (t, h) = h * a ^ t.val` is injective, hence bijective by cardinality!
  let f : ZMod p × H → G := fun th => (th.2 : G) * a ^ th.1.val
  have hinj : Function.Injective f := by
    intro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
    have hqeq : (QuotientGroup.mk a : G ⧸ H) ^ t₁.val =
        (QuotientGroup.mk a : G ⧸ H) ^ t₂.val := by
      have h1 : (QuotientGroup.mk ((h₁ : G) * a ^ t₁.val) : G ⧸ H) =
          QuotientGroup.mk ((h₂ : G) * a ^ t₂.val) :=
        congrArg (QuotientGroup.mk : G → G ⧸ H) heq
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).mpr h₁.2, (QuotientGroup.eq_one_iff _).mpr h₂.2,
        one_mul, one_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow] at h1
      exact h1
    have hne_q : (QuotientGroup.mk a : G ⧸ H) ≠ 1 := by
      intro h1; exact ha_not ((QuotientGroup.eq_one_iff _).mp h1)
    have hord_q : orderOf (QuotientGroup.mk a : G ⧸ H) = p := by
      have hdvd_ord : orderOf (QuotientGroup.mk a : G ⧸ H) ∣ p := by
        rw [← hqcard]; exact orderOf_dvd_natCard _
      rcases hp.eq_one_or_self_of_dvd _ hdvd_ord with h1 | hp'
      · exact absurd (orderOf_eq_one_iff.mp h1) hne_q
      · exact hp'
    have ht_eq : t₁ = t₂ := by
      have hmod0 : t₁.val ≡ t₂.val [MOD orderOf (QuotientGroup.mk a : G ⧸ H)] :=
        pow_eq_pow_iff_modEq.mp hqeq
      have hmod : t₁.val ≡ t₂.val [MOD p] := by rwa [hord_q] at hmod0
      have hval : t₁.val = t₂.val := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt t₁.val_lt, Nat.mod_eq_of_lt t₂.val_lt] at hmod
        exact hmod
      exact ZMod.val_injective p hval
    subst ht_eq
    have hh : (h₁ : G) = (h₂ : G) := mul_right_cancel heq
    exact Prod.ext rfl (Subtype.ext hh)
  have hcard_prod : Fintype.card (ZMod p × H) = Fintype.card G := by
    rw [Fintype.card_prod, ZMod.card, hHcard, hcard, pow_succ']
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_prod⟩
  exact ⟨H, hHnorm, inferInstance, a, hHcard, ha_p, ha_ord, hbij⟩

/-! ### Lemma `lem:p-group-word-polynomial` (Section 4) -/

/-- **Generalized word-polynomial lemma for finite `p`-groups**: for any finite group `G` of order
`p ^ k` (`p` prime), there exists a bijection `e : G ≃ (Fin k → ZMod p)` with `e 1 = 0` such that
for ANY `m, n, D : ℕ` and ANY `n` tuples of degree-`≤ D` polynomials
`P : Fin n → Fin k → MvPolynomial (Fin m) (ZMod p)`, their group product is computed by a
`k`-tuple of polynomials `Q` over `ZMod p` of total degree at most `pGroupPolyDeg p k * D`. -/
theorem lem_p_group_word_polynomial_general {p : ℕ} [Fact p.Prime] :
    ∀ (k : ℕ) (G : Type*) [Group G] [Fintype G], Fintype.card G = p ^ k →
      ∃ e : G ≃ (Fin k → ZMod p),
        e 1 = 0 ∧
        ∀ (m n D : ℕ) (P : Fin n → Fin k → MvPolynomial (Fin m) (ZMod p)),
          (∀ i r, (P i r).totalDegree ≤ D) →
          ∃ Q : Fin k → MvPolynomial (Fin m) (ZMod p),
            (∀ r, (Q r).totalDegree ≤ pGroupPolyDeg p k * D) ∧
            ∀ x : Fin m → ZMod p,
              e ((List.finRange n).map (fun i =>
                e.symm (fun r => MvPolynomial.eval x (P i r))) |>.prod) =
              fun r => MvPolynomial.eval x (Q r) := by
  intro k
  induction k with
  | zero =>
    intro G _ _ hcard
    have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by rw [hcard]; simp)
    let e : G ≃ (Fin 0 → ZMod p) :=
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun f => funext fun i => i.elim0 }
    refine ⟨e, funext fun i => i.elim0, fun m n D P _ => ?_⟩
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | succ k ih =>
    intro G _ _ hcard
    classical
    have hp : p.Prime := Fact.out
    obtain ⟨H, hHnorm, _, a, hHcard, ha_p, ha_ord, hbij⟩ := pGroup_coset_decomp (p := p) hcard
    obtain ⟨eH, heH1, hIH⟩ := ih H hHcard
    let eProd : ZMod p × H ≃ G := Equiv.ofBijective _ hbij
    let eCoord : (ZMod p × H) ≃ (Fin (k + 1) → ZMod p) :=
      { toFun := fun th => Fin.cons th.1 (eH th.2)
        invFun := fun v => (v 0, eH.symm (Fin.tail v))
        left_inv := fun ⟨t, h⟩ => by simp [Fin.tail_cons]
        right_inv := fun v => by simp [Fin.cons_self_tail] }
    let e : G ≃ (Fin (k + 1) → ZMod p) := eProd.symm.trans eCoord
    have he_symm : ∀ v : Fin (k + 1) → ZMod p,
        e.symm v = (eH.symm (Fin.tail v) : G) * a ^ (v 0).val := fun _ => rfl
    have he1 : e 1 = 0 := by
      apply e.symm.injective
      rw [Equiv.symm_apply_apply, he_symm]
      have htail0 : Fin.tail (0 : Fin (k + 1) → ZMod p) = 0 := funext fun _ => rfl
      rw [htail0, ← heH1, Equiv.symm_apply_apply]
      simp
    refine ⟨e, he1, fun m n D P hPdeg => ?_⟩
    -- Build base-`p` digit polynomials `d_t(S_i)` for partial sums `S_i = ∑_{j < i} (E_j x).val`.
    let E : Fin n → MvPolynomial (Fin m) (ZMod p) := fun i => P i 0
    -- For each `c ∈ {1, ..., p - 1}`, Lagrange polynomial for `u ↦ if c ≤ u.val then 1 else 0`.
    have hex_ge : ∀ c : Fin (p - 1), ∃ L : MvPolynomial (Fin 1) (ZMod p),
        L.totalDegree ≤ p - 1 ∧
        ∀ u : ZMod p, MvPolynomial.eval (fun _ : Fin 1 => u) L =
          if c.1 + 1 ≤ u.val then 1 else 0 := by
      intro c
      obtain ⟨L, hLdeg, hLeval⟩ := exists_lagrange_mvPoly (p := p) (M := 1)
        (fun v : Fin 1 → ZMod p => if c.1 + 1 ≤ (v 0).val then (1 : ZMod p) else 0)
      refine ⟨L, by simpa using hLdeg, fun u => hLeval (fun _ => u)⟩
    choose Lge hLge_deg hLge_eval using hex_ge
    let Ybit (i : Fin n) (c : Fin (p - 1)) : MvPolynomial (Fin m) (ZMod p) :=
      MvPolynomial.aeval (fun _ : Fin 1 => E i) (Lge c)
    have hYbit_deg : ∀ i c, (Ybit i c).totalDegree ≤ (p - 1) * D := fun i c =>
      totalDegree_aeval_le (Lge c) (hLge_deg c) (fun _ => E i) (fun _ => hPdeg i 0)
    have hYbit_eval : ∀ x i c,
        MvPolynomial.eval x (Ybit i c) =
          if c.1 + 1 ≤ (MvPolynomial.eval x (E i)).val then (1 : ZMod p) else 0 := by
      intro x i c
      simp only [Ybit, eval_aeval_comp_poly]
      exact hLge_eval c (MvPolynomial.eval x (E i))
    have hYbit_sum : ∀ x i,
        (∑ c : Fin (p - 1), (MvPolynomial.eval x (Ybit i c)).val) =
          (MvPolynomial.eval x (E i)).val := by
      intro x i
      set v := (MvPolynomial.eval x (E i)).val
      have hv_lt : v < p := (MvPolynomial.eval x (E i)).val_lt
      have hterm : ∀ c : Fin (p - 1),
          (MvPolynomial.eval x (Ybit i c)).val = if c.1 < v then 1 else 0 := by
        intro c
        rw [hYbit_eval]
        change (if c.1 + 1 ≤ v then (1 : ZMod p) else 0).val = if c.1 < v then 1 else 0
        by_cases h : c.1 + 1 ≤ v
        · have h' : c.1 < v := by omega
          simp only [h, h', ↓reduceIte, ZMod.val_one]
        · have h' : ¬ c.1 < v := by omega
          simp only [h, h', ↓reduceIte, ZMod.val_zero]
      simp only [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard_lt : (Finset.univ.filter fun c : Fin (p - 1) => c.1 < v).card = v := by
        conv_rhs => rw [← Finset.card_fin v]
        refine Finset.card_bij (fun c hc => (⟨c.1, (Finset.mem_filter.mp hc).2⟩ : Fin v))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq)) ?_
        · intro j _
          refine ⟨⟨j.1, by omega⟩, ?_, rfl⟩
          simp [Finset.mem_filter, j.2]
      simpa using hcard_lt
    -- Given any subset `I : Finset (Fin n)` and `t : Fin (k + 1)`, define the elementary symmetric
    -- polynomial of degree `p ^ t` on `{Ybit j c | j ∈ I, c : Fin (p - 1)}`.
    let digitPoly (I : Finset (Fin n)) (t : Fin (k + 1)) : MvPolynomial (Fin m) (ZMod p) :=
      ∑ T ∈ Finset.powersetCard (p ^ t.1) (I ×ˢ (Finset.univ : Finset (Fin (p - 1)))),
        ∏ jc ∈ T, Ybit jc.1 jc.2
    have hdigit_deg : ∀ I t, (digitPoly I t).totalDegree ≤ p ^ k * ((p - 1) * D) := by
      intro I t
      refine totalDegree_finset_sum_le _ _ (p ^ k * ((p - 1) * D)) fun T hT => ?_
      have hTcard : T.card = p ^ t.1 := (Finset.mem_powersetCard.mp hT).2
      refine (totalDegree_finset_prod_le _ _).trans ?_
      calc ∑ jc ∈ T, (Ybit jc.1 jc.2).totalDegree
          ≤ ∑ _jc ∈ T, ((p - 1) * D) := Finset.sum_le_sum fun jc _ => hYbit_deg jc.1 jc.2
        _ = p ^ t.1 * ((p - 1) * D) := by simp [hTcard]
        _ ≤ p ^ k * ((p - 1) * D) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp t.2))
    have hdigit_eval : ∀ I t x,
        MvPolynomial.eval x (digitPoly I t) =
          ((((∑ j ∈ I, (MvPolynomial.eval x (E j)).val) / p ^ t.1) % p : ℕ) : ZMod p) := by
      intro I t x
      let Sfin : Finset (Fin n × Fin (p - 1)) := I ×ˢ Finset.univ
      let eS : Fin Sfin.card ≃ Sfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Sfin)).symm
      let yv : Fin Sfin.card → ZMod p := fun u => MvPolynomial.eval x (Ybit (eS u).1.1 (eS u).1.2)
      have hyv01 : ∀ u, yv u = 0 ∨ yv u = 1 := by
        intro u
        dsimp [yv]
        rw [hYbit_eval]
        split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hsum_yv : (∑ u : Fin Sfin.card, (yv u).val) =
          ∑ j ∈ I, (MvPolynomial.eval x (E j)).val := by
        calc ∑ u : Fin Sfin.card, (yv u).val
            = ∑ jc ∈ Sfin, (MvPolynomial.eval x (Ybit jc.1 jc.2)).val := by
                rw [← Finset.sum_coe_sort Sfin]
                exact Fintype.sum_equiv eS _ _ fun _ => rfl
          _ = ∑ j ∈ I, ∑ c : Fin (p - 1), (MvPolynomial.eval x (Ybit j c)).val := by
                rw [Finset.sum_product]
          _ = ∑ j ∈ I, (MvPolynomial.eval x (E j)).val :=
                Finset.sum_congr rfl fun j _ => hYbit_sum x j
      have hsymm :
          MvPolynomial.eval x (digitPoly I t) =
          ∑ T ∈ Finset.powersetCard (p ^ t.1) (Finset.univ : Finset (Fin Sfin.card)),
            ∏ u ∈ T, yv u := by
        simp only [digitPoly, map_sum, map_prod]
        symm
        refine Finset.sum_bij (fun T _ => T.image fun u => (eS u).1) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_powersetCard] at hT ⊢
          refine ⟨?_, ?_⟩
          · intro jc hjc
            rcases Finset.mem_image.mp hjc with ⟨u, _, rfl⟩
            exact (eS u).2
          · rw [Finset.card_image_of_injective _ (fun u₁ u₂ h =>
              eS.injective (Subtype.ext h)), hT.2]
        · intro T₁ _ T₂ _ heq
          ext u
          constructor
          · intro hu
            have hmem : (eS u).1 ∈ T₂.image (fun v => (eS v).1) :=
              heq ▸ Finset.mem_image_of_mem _ hu
            rcases Finset.mem_image.mp hmem with ⟨v, hv, huv⟩
            have : v = u := eS.injective (Subtype.ext huv)
            exact this ▸ hv
          · intro hu
            have hmem : (eS u).1 ∈ T₁.image (fun v => (eS v).1) :=
              heq.symm ▸ Finset.mem_image_of_mem _ hu
            rcases Finset.mem_image.mp hmem with ⟨v, hv, huv⟩
            have : v = u := eS.injective (Subtype.ext huv)
            exact this ▸ hv
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          let T' : Finset (Fin Sfin.card) :=
            T.attach.image fun jc => eS.symm ⟨jc.1, hT.1 jc.2⟩
          refine ⟨T', ?_, ?_⟩
          · rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_image_of_injective]
            · simp [hT.2]
            · intro a₁ a₂ heq
              have := congrArg (fun u => (eS u).1) heq
              simp only [Equiv.apply_symm_apply] at this
              exact Subtype.ext this
          · ext jc
            simp only [T', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨_, ⟨jc', hjc', rfl⟩, h⟩
              simp only [Equiv.apply_symm_apply] at h
              rw [← h]; exact hjc'
            · intro hjc
              exact ⟨eS.symm ⟨jc, hT.1 hjc⟩, ⟨jc, hjc, rfl⟩, by simp⟩
        · intro T _
          rw [Finset.prod_image (fun u₁ _ u₂ _ h => eS.injective (Subtype.ext h))]
      rw [hsymm, elemSymm_eval_zero_one (p ^ t.1) yv hyv01, hsum_yv, choose_pow_prime_zmod]
    -- Reconstruct `a ^ S` from the base-`p` digits `d : Fin (k + 1) → ZMod p`:
    -- `a ^ S = a ^ (∑ t : Fin (k + 1), d t * p ^ t)` since `a ^ (p ^ (k + 1)) = 1`.
    let powOfDigits (d : Fin (k + 1) → ZMod p) : G :=
      a ^ (∑ t : Fin (k + 1), (d t).val * p ^ t.1)
    have hpow_digits : ∀ S : ℕ,
        a ^ S = powOfDigits (fun t : Fin (k + 1) => (((S / p ^ t.1) % p : ℕ) : ZMod p)) := by
      intro S
      have hmod_eq : S ≡ ∑ t : Fin (k + 1),
          (((((S / p ^ t.1) % p : ℕ) : ZMod p)).val * p ^ t.1) [MOD p ^ (k + 1)] := by
        have hval : ∀ t : Fin (k + 1),
            ((((S / p ^ t.1) % p : ℕ) : ZMod p)).val = (S / p ^ t.1) % p := by
          intro t
          exact ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)
        simp only [hval]
        -- Standard base-`p` expansion: `∑_{t < m} ((S / p^t) % p) * p^t = S % p^m`.
        have hbase : ∀ m : ℕ, (∑ t : Fin m, ((S / p ^ t.1) % p) * p ^ t.1) = S % p ^ m := by
          intro m
          induction m with
          | zero => simp [Nat.mod_one]
          | succ m ihm =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ihm]
            have h1 := Nat.div_add_mod (S / p ^ m) p
            have h2 := Nat.div_add_mod S (p ^ m)
            have h3 := Nat.div_add_mod S (p ^ (m + 1))
            have hdiv : (S / p ^ m) / p = S / p ^ (m + 1) := by
              rw [Nat.div_div_eq_div_mul, ← pow_succ]
            rw [hdiv] at h1
            have hmul : p ^ m * (p * (S / p ^ (m + 1)) + (S / p ^ m) % p) + S % p ^ m = S := by
              rw [h1]; exact h2
            have hp1 : p ^ (m + 1) = p * p ^ m := pow_succ' p m
            have hmul' : p ^ (m + 1) * (S / p ^ (m + 1)) +
                (S % p ^ m + S / p ^ m % p * p ^ m) = S := by
              have hleft : p ^ (m + 1) * (S / p ^ (m + 1)) = p * p ^ m * (S / p ^ (m + 1)) :=
                congrArg (· * (S / p ^ (m + 1))) hp1
              rw [hleft]
              calc p * p ^ m * (S / p ^ (m + 1)) + (S % p ^ m + S / p ^ m % p * p ^ m)
                  = p ^ m * (p * (S / p ^ (m + 1)) + S / p ^ m % p) + S % p ^ m := by ring
                _ = S := hmul
            omega
        rw [hbase (k + 1)]
        exact (Nat.mod_modEq S (p ^ (k + 1))).symm
      dsimp [powOfDigits]
      have hpow_mod : ∀ N : ℕ, a ^ N = a ^ (N % p ^ (k + 1)) := by
        intro N
        conv_lhs => rw [← Nat.div_add_mod N (p ^ (k + 1))]
        rw [pow_add, pow_mul, ha_ord, one_pow, one_mul]
      rw [hpow_mod S, hmod_eq, ← hpow_mod]
    -- Lagrange interpolation for conjugation by `powOfDigits d` and the tail element in `H`.
    let conjMap (w : Fin ((k + 1) + k) → ZMod p) : Fin k → ZMod p :=
      let d : Fin (k + 1) → ZMod p := fun t => w (Fin.castAdd k t)
      let u : Fin k → ZMod p := fun r => w (Fin.natAdd (k + 1) r)
      eH ⟨powOfDigits d * (eH.symm u : G) * (powOfDigits d)⁻¹,
        hHnorm.conj_mem _ (eH.symm u).2 _⟩
    have hex_conj : ∀ r : Fin k, ∃ L : MvPolynomial (Fin ((k + 1) + k)) (ZMod p),
        L.totalDegree ≤ (2 * k + 1) * (p - 1) ∧
        ∀ w, MvPolynomial.eval w L = conjMap w r := by
      intro r
      obtain ⟨L, hdeg, hev⟩ := exists_lagrange_mvPoly (p := p) (M := (k + 1) + k)
        (fun w => conjMap w r)
      refine ⟨L, ?_, hev⟩
      simpa [two_mul, add_assoc, add_comm, add_left_comm] using hdeg
    choose Lconj hLconj_deg hLconj_eval using hex_conj
    -- Tail element: for `d : Fin (k + 1) → ZMod p`, `a ^ (∑_{t=1}^k d_t p^t) ∈ H` since `a^p ∈ H`.
    have htail_mem : ∀ d : Fin (k + 1) → ZMod p,
        a ^ (∑ t : Fin k, (d t.succ).val * p ^ t.succ.1) ∈ H := by
      intro d
      have hdvd_p : p ∣ ∑ t : Fin k, (d t.succ).val * p ^ t.succ.1 := by
        refine Finset.dvd_sum fun t _ => ?_
        rw [Fin.val_succ, pow_succ']
        exact dvd_mul_of_dvd_right (dvd_mul_right p _) _
      rcases hdvd_p with ⟨q, hq⟩
      rw [hq, pow_mul]
      exact Subgroup.pow_mem H ha_p q
    let tailMap (d : Fin (k + 1) → ZMod p) : Fin k → ZMod p :=
      eH ⟨a ^ (∑ t : Fin k, (d t.succ).val * p ^ t.succ.1), htail_mem d⟩
    have hex_tail : ∀ r : Fin k, ∃ L : MvPolynomial (Fin (k + 1)) (ZMod p),
        L.totalDegree ≤ (k + 1) * (p - 1) ∧
        ∀ d, MvPolynomial.eval d L = tailMap d r := by
      intro r
      exact exists_lagrange_mvPoly (p := p) (M := k + 1) (fun d => tailMap d r)
    choose Ltail hLtail_deg hLtail_eval using hex_tail
    -- Build the `n + 1` tuples of polynomials in `H` (the `n` conjugated factors plus `h_tail`).
    let D' : ℕ := ((2 * k + 1) * (p - 1) ^ 2 * p ^ k + 1) * D
    let prefSet (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j => j.1 < i.1
    let P_H : Fin (n + 1) → Fin k → MvPolynomial (Fin m) (ZMod p) :=
      Fin.snoc
        (fun i : Fin n => fun r : Fin k =>
          MvPolynomial.aeval
            (Fin.append (fun t => digitPoly (prefSet i) t) (fun r' => P i r'.succ))
            (Lconj r))
        (fun r : Fin k =>
          MvPolynomial.aeval (fun t => digitPoly Finset.univ t) (Ltail r))
    have hP_H_deg : ∀ (i : Fin (n + 1)) (r : Fin k), (P_H i r).totalDegree ≤ D' := by
      intro i r
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hsub_bound : p ^ k * ((p - 1) * D) ≤ p ^ k * (p - 1) * D := by
        rw [mul_assoc]
      have hD_le : D ≤ p ^ k * (p - 1) * D := by
        calc D = 1 * D := (one_mul D).symm
          _ ≤ (p ^ k * (p - 1)) * D := Nat.mul_le_mul_right D (Nat.mul_pos hpk1 hp1)
      refine Fin.lastCases ?_ ?_ i
      · simp only [P_H, Fin.snoc_last]
        refine (totalDegree_aeval_le (Ltail r) (hLtail_deg r) _ (fun t =>
          (hdigit_deg Finset.univ t).trans hsub_bound)).trans ?_
        have h1 : (k + 1) * (p - 1) * (p ^ k * (p - 1) * D) ≤ D' := by
          dsimp [D']
          have hkl : k + 1 ≤ 2 * k + 1 := by omega
          calc (k + 1) * (p - 1) * (p ^ k * (p - 1) * D)
              ≤ (2 * k + 1) * (p - 1) * (p ^ k * (p - 1) * D) := by gcongr
            _ = ((2 * k + 1) * (p - 1) ^ 2 * p ^ k) * D := by ring
            _ ≤ ((2 * k + 1) * (p - 1) ^ 2 * p ^ k + 1) * D := by gcongr; omega
        exact h1
      · intro i'
        simp only [P_H, Fin.snoc_castSucc]
        refine (totalDegree_aeval_le (D := p ^ k * (p - 1) * D)
            (Lconj r) (hLconj_deg r) _ (fun w => ?_)).trans ?_
        · refine Fin.addCases ?_ ?_ w
          · intro t
            simp only [Fin.append_left]
            exact (hdigit_deg (prefSet i') t).trans hsub_bound
          · intro r'
            simp only [Fin.append_right]
            exact (hPdeg i' r'.succ).trans hD_le
        · dsimp [D']
          have heq : (2 * k + 1) * (p - 1) * (p ^ k * (p - 1) * D) =
              ((2 * k + 1) * (p - 1) ^ 2 * p ^ k) * D := by ring
          rw [heq]
          exact Nat.mul_le_mul_right D (Nat.le_succ _)
    -- Apply induction hypothesis to `H` on `P_H`!
    obtain ⟨Q_H, hQH_deg, hQH_eval⟩ := hIH m (n + 1) D' P_H hP_H_deg
    -- The `0`-th coordinate of the product is `∑ i, E i` (degree `≤ D`).
    let Q0 : MvPolynomial (Fin m) (ZMod p) := ∑ i : Fin n, E i
    let Q : Fin (k + 1) → MvPolynomial (Fin m) (ZMod p) := Fin.cons Q0 Q_H
    refine ⟨Q, ?_, ?_⟩
    · intro r
      refine Fin.cases ?_ ?_ r
      · simp only [Q, Fin.cons_zero, Q0]
        refine totalDegree_finset_sum_le _ _ (pGroupPolyDeg p (k + 1) * D) fun i _ => ?_
        exact (hPdeg i 0).trans (Nat.le_mul_of_pos_left D (pGroupPolyDeg_pos p (k + 1)))
      · intro r'
        simp only [Q, Fin.cons_succ]
        exact (hQH_deg r').trans (by simp [pGroupPolyDeg, D', mul_assoc])
    · intro x
      -- Verify the group product identity at `x`!
      let eVal : Fin n → ℕ := fun i => (MvPolynomial.eval x (E i)).val
      let hVal : Fin n → H := fun i => eH.symm (fun r => MvPolynomial.eval x (P i r.succ))
      have hfactor : ∀ i : Fin n,
          e.symm (fun r => MvPolynomial.eval x (P i r)) = (hVal i : G) * a ^ eVal i := by
        intro i
        rw [he_symm]
        rfl
      have hprod_eq :
          ((List.finRange n).map fun i =>
            e.symm (fun r => MvPolynomial.eval x (P i r))).prod =
          ((List.finRange n).map fun i => (hVal i : G) * a ^ eVal i).prod :=
        congrArg List.prod (List.map_congr_left fun i _ => hfactor i)
      rw [hprod_eq, list_prod_conjugation_trick a n (fun i => (hVal i : G)) eVal]
      -- Decompose `a ^ (∑ eVal)` as `tailH * a ^ d0.val`.
      let S_all : ℕ := ∑ j : Fin n, eVal j
      let dAll : Fin (k + 1) → ZMod p := fun t => (((S_all / p ^ t.1) % p : ℕ) : ZMod p)
      have ha_all : a ^ S_all =
          (a ^ (∑ t : Fin k, (dAll t.succ).val * p ^ t.succ.1)) * a ^ (dAll 0).val := by
        rw [hpow_digits S_all]
        dsimp [powOfDigits]
        rw [Fin.sum_univ_succ, add_comm, pow_add]
        simp [dAll]
      rw [ha_all, ← mul_assoc]
      -- Identify `dAll 0` with `MvPolynomial.eval x Q0`.
      have hd0_eq : dAll 0 = MvPolynomial.eval x Q0 := by
        simp only [dAll, Fin.val_zero, pow_zero, Nat.div_one, Q0, map_sum]
        rw [ZMod.natCast_mod]
        simp only [S_all, eVal, Nat.cast_sum, ZMod.natCast_zmod_val]
      -- Identify the `H`-product with `(List.finRange (n + 1)).map (P_H)`.
      have hH_step :
          ((List.finRange n).map fun i =>
            a ^ (∑ j : Fin n with j.1 < i.1, eVal j) * (hVal i : G) *
              (a ^ (∑ j : Fin n with j.1 < i.1, eVal j))⁻¹).prod *
            a ^ (∑ t : Fin k, (dAll t.succ).val * p ^ t.succ.1) =
          (((List.finRange (n + 1)).map fun i =>
            eH.symm (fun r => MvPolynomial.eval x (P_H i r))).prod : H) := by
        rw [List.finRange_succ_last, List.map_append, List.prod_append,
          Subgroup.coe_mul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, List.map_map]
        congr 1
        · have hcoe : ∀ l : List H, (l.prod : G) = (l.map (fun h : H => (h : G))).prod := by
            intro l
            simp
          rw [hcoe, List.map_map]
          congr 1
          refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp_apply, P_H, Fin.snoc_castSucc]
          have hvec : (fun r : Fin k => MvPolynomial.eval x (MvPolynomial.aeval
              (Fin.append (fun t => digitPoly (prefSet i) t) (fun r' => P i r'.succ))
              (Lconj r))) =
            conjMap (Fin.append
              (fun t => MvPolynomial.eval x (digitPoly (prefSet i) t))
              (fun r' => MvPolynomial.eval x (P i r'.succ))) := by
            funext r
            rw [eval_aeval_comp_poly]
            rw [show (fun i_1 => MvPolynomial.eval x
                (Fin.append (fun t => digitPoly (prefSet i) t) (fun r' => P i r'.succ) i_1)) =
              Fin.append
                (fun t => MvPolynomial.eval x (digitPoly (prefSet i) t))
                (fun r' => MvPolynomial.eval x (P i r'.succ)) from
              funext fun w => Fin.addCases (fun t => by simp) (fun r' => by simp) w]
            exact hLconj_eval r _
          rw [hvec]
          dsimp [conjMap]
          rw [Equiv.symm_apply_apply]
          simp only [Fin.append_left, Fin.append_right]
          have hpow_i : powOfDigits (fun t => MvPolynomial.eval x (digitPoly (prefSet i) t)) =
              a ^ (∑ j : Fin n with j.1 < i.1, eVal j) := by
            rw [hpow_digits]
            congr 1; funext t
            exact hdigit_eval (prefSet i) t x
          rw [hpow_i]
        · simp only [P_H, Fin.snoc_last]
          have hvec : (fun r : Fin k => MvPolynomial.eval x
              (MvPolynomial.aeval (fun t => digitPoly Finset.univ t) (Ltail r))) =
              tailMap dAll := by
            funext r
            rw [eval_aeval_comp_poly]
            rw [show (fun t => MvPolynomial.eval x (digitPoly Finset.univ t)) = dAll from
              funext fun t => hdigit_eval Finset.univ t x]
            exact hLtail_eval r dAll
          rw [hvec]
          dsimp [tailMap]
          rw [Equiv.symm_apply_apply]
      rw [hH_step]
      -- Apply `e` to `(H_prod : G) * a ^ (dAll 0).val`.
      let hProd : H := ((List.finRange (n + 1)).map fun i =>
        eH.symm (fun r => MvPolynomial.eval x (P_H i r))).prod
      have he_apply : e ((hProd : G) * a ^ (dAll 0).val) = Fin.cons (dAll 0) (eH hProd) := by
        change eCoord (eProd.symm (eProd (dAll 0, hProd))) = Fin.cons (dAll 0) (eH hProd)
        rw [Equiv.symm_apply_apply]
        rfl
      rw [he_apply, hd0_eq, hQH_eval x]
      funext r
      refine Fin.cases ?_ ?_ r <;> simp [Q]

/-- **Lemma `lem:p-group-word-polynomial`** (Section 4): for any finite group `G` of order `p ^ k`
(`p` prime), there is a bijection `e : G ≃ (Fin k → ZMod p)` such that for any `n : ℕ` and any
`g₀, g₁ : Fin n → G`, the Boolean group product `∏_{i=0}^{n-1} (if x_i then g₁ i else g₀ i)` is
computed by a `k`-tuple of polynomials over `ZMod p` of total degree at most `pGroupPolyDeg p k`
(a constant depending only on `p` and `k`, independent of `n`). -/
theorem lem_p_group_word_polynomial {p k : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = p ^ k) :
    ∃ e : G ≃ (Fin k → ZMod p),
      ∀ (n : ℕ) (g₀ g₁ : Fin n → G),
        ∃ f : Fin k → MvPolynomial (Fin n) (ZMod p),
          (∀ r, (f r).totalDegree ≤ pGroupPolyDeg p k) ∧
          ∀ x : BitString n,
            e ((List.finRange n).map (fun i => if x i then g₁ i else g₀ i) |>.prod) =
              fun r => MvPolynomial.eval (fun i => if x i then (1 : ZMod p) else 0) (f r) := by
  obtain ⟨e, _, hgen⟩ := lem_p_group_word_polynomial_general (p := p) k G hcard
  refine ⟨e, fun n g₀ g₁ => ?_⟩
  let P : Fin n → Fin k → MvPolynomial (Fin n) (ZMod p) := fun i r =>
    MvPolynomial.C (e (g₀ i) r) + MvPolynomial.C (e (g₁ i) r - e (g₀ i) r) * MvPolynomial.X i
  have hPdeg : ∀ i r, (P i r).totalDegree ≤ 1 := by
    intro i r
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  obtain ⟨Q, hQdeg, hQeval⟩ := hgen n n 1 P hPdeg
  refine ⟨Q, fun r => by simpa using hQdeg r, fun x => ?_⟩
  have hfact : ∀ i : Fin n,
      e.symm (fun r => MvPolynomial.eval (fun j => if x j then (1 : ZMod p) else 0) (P i r)) =
      if x i then g₁ i else g₀ i := by
    intro i
    apply e.injective
    rw [Equiv.apply_symm_apply]
    funext r
    simp only [P, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    cases hx : x i <;> simp
  have hlist :
      ((List.finRange n).map fun i => if x i then g₁ i else g₀ i) =
      ((List.finRange n).map fun i =>
        e.symm (fun r => MvPolynomial.eval (fun j => if x j then (1 : ZMod p) else 0) (P i r))) :=
    List.map_congr_left fun i _ => (hfact i).symm
  rw [hlist]
  exact hQeval (fun i => if x i then (1 : ZMod p) else 0)


end Papers.arxiv_2506_01832
