module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolae Mihalache, Francois Vigneron,
   "Factorization of the quadratic Misiurewicz-Thurston polynomials", arXiv:2506.17662,
   https://arxiv.org/abs/2506.17662. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import PaperLib.Dynamics.Complex.QuadraticArithmetic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors

import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Hyperbolic Centers and Gleason Polynomials

This module formalizes Section 1.1 ("Hyperbolic centers") of Nicolae Mihalache and François
Vigneron, *Factorization of the quadratic Misiurewicz-Thurston polynomials* (`arXiv:2506.17662`):

- Simplicity of roots (`Polynomial.Separable`) of the recursive Mandelbrot polynomials
  $p_n(z)$ (`Complex.mandelbrotPoly`) for all $n \ge 1$, proved via mod-$2$ formal derivatives.
- Divisibility $p_k \mid p_n$ whenever $k \mid n$ ($n \ge 1$).
- The finite sets $\mathrm{Hyp}(n)$ (`hyperbolicCenters`) of hyperbolic centers of exact order
  $n \ge 1$, their dynamical characterization as parameters $c \in \mathbb{C}$ whose critical
  point $0$ has minimal period $n$ under $f_c(z) = z^2 + c$, and explicit examples
  $\mathrm{Hyp}(1) = \{0\}$ and $\mathrm{Hyp}(2) = \{-1\}$.
- The reduced (Gleason) polynomials $h_n(z) = \prod_{r \in \mathrm{Hyp}(n)} (z - r)$
  (`gleasonPoly`) and their integer coefficient lifts (`exists_gleasonPolyInt`).
- Douady–Hubbard's complete factorization $p_n(z) = \prod_{k \mid n} h_k(z)$ and the
  Möbius-inversion cardinality formula
  $\lvert \mathrm{Hyp}(n) \rvert = \sum_{k \mid n} \mu(n / k) 2^{k - 1}$
  (`mandelbrotPoly_eq_prod_gleasonPoly`, `card_hyperbolicCenters`).
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2506_17662

/-! ### Basic properties and root simplicity of `Complex.mandelbrotPoly` -/

private lemma dvd_of_separable_of_forall_root {P Q : ℂ[X]} (hP : P.Separable)
    (hroots : ∀ z : ℂ, P.eval z = 0 → Q.eval z = 0) : P ∣ Q := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hsplit : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hP
  have hprod_eq : (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
      ∏ a ∈ P.roots.toFinset, (Polynomial.X - Polynomial.C a) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]
  have hcop : ∀ a ∈ P.roots.toFinset, ∀ b ∈ P.roots.toFinset, a ≠ b →
      IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
    intro a _ b _ hab
    refine ⟨Polynomial.C ((b - a)⁻¹), Polynomial.C ((a - b)⁻¹), ?_⟩
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h1 : (b - a)⁻¹ + (a - b)⁻¹ = 0 := by
      rw [show b - a = -(a - b) by ring, inv_neg, neg_add_cancel]
    have h2 : -((b - a)⁻¹ * a + (a - b)⁻¹ * b) = 1 := by
      have hsub : -((b - a)⁻¹ * a + (a - b)⁻¹ * b) = (a - b)⁻¹ * (a - b) := by
        rw [show b - a = -(a - b) by ring, inv_neg]
        ring
      exact hsub.trans (inv_mul_cancel₀ hne)
    calc
      Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a) +
          Polynomial.C ((a - b)⁻¹) * (Polynomial.X - Polynomial.C b)
          = Polynomial.C ((b - a)⁻¹ + (a - b)⁻¹) * Polynomial.X +
              Polynomial.C (-((b - a)⁻¹ * a + (a - b)⁻¹ * b)) := by
            simp only [map_add, map_neg, map_mul]
            ring
      _ = 1 := by rw [h1, h2, map_zero, zero_mul, zero_add, map_one]
  have hdvd_prod : (∏ a ∈ P.roots.toFinset, (Polynomial.X - Polynomial.C a)) ∣ Q := by
    refine Finset.prod_dvd_of_coprime hcop fun a ha => ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot] at ha
    exact Polynomial.dvd_iff_isRoot.mpr (hroots a ha)
  rw [hsplit, hprod_eq]
  have hu : IsUnit (Polynomial.C P.leadingCoeff) :=
    isUnit_C.mpr (Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr hP0))
  exact hu.mul_left_dvd.mpr hdvd_prod

/-- For every $n \ge 1$, `Complex.mandelbrotPoly n` is monic. -/
theorem monic_mandelbrotPoly {n : ℕ} (hn : 1 ≤ n) : (Complex.mandelbrotPoly n).Monic := by
  rw [← Polynomial.map_mandelbrotPolyInt_complex]
  exact (Polynomial.monic_mandelbrotPolyInt hn).map _

/-- For every $n \ge 1$, `Complex.mandelbrotPoly n` is nonzero. -/
theorem mandelbrotPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : Complex.mandelbrotPoly n ≠ 0 :=
  (monic_mandelbrotPoly hn).ne_zero

/-- For every $n \ge 1$, `Complex.mandelbrotPoly n` has degree $2^{n - 1}$. -/
theorem natDegree_mandelbrotPoly {n : ℕ} (hn : 1 ≤ n) :
    (Complex.mandelbrotPoly n).natDegree = 2 ^ (n - 1) := by
  rw [← Polynomial.map_mandelbrotPolyInt_complex,
    (Polynomial.monic_mandelbrotPolyInt hn).natDegree_map,
    Polynomial.natDegree_mandelbrotPolyInt hn]

/-- Evaluating `Complex.mandelbrotPoly n` at $c \in \mathbb{C}$ vanishes iff $f_c^{[n]}(0) = 0$. -/
theorem eval_mandelbrotPoly_eq_zero_iff (n : ℕ) (c : ℂ) :
    (Complex.mandelbrotPoly n).eval c = 0 ↔ (Complex.quadraticMap c)^[n] 0 = 0 := by
  rw [Complex.eval_mandelbrotPoly]

private lemma derivative_map_zmod_two_mandelbrotPolyInt {n : ℕ} (hn : 1 ≤ n) :
    ((Polynomial.mandelbrotPolyInt n).map (Int.castRingHom (ZMod 2))).derivative = 1 := by
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  rw [add_comm]
  induction m with
  | zero =>
    rw [zero_add, Polynomial.mandelbrotPolyInt_one, Polynomial.map_X, Polynomial.derivative_X]
  | succ m ih =>
    rw [Nat.add_succ, Polynomial.mandelbrotPolyInt_succ, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.derivative_add, Polynomial.derivative_pow,
      Polynomial.derivative_X, ih (by omega), mul_one]
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp [htwo]

/-- For every $n \ge 1$, `Complex.mandelbrotPoly n` has simple roots (`Polynomial.Separable`). -/
theorem separable_mandelbrotPoly {n : ℕ} (hn : 1 ≤ n) :
    (Complex.mandelbrotPoly n).Separable := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod2 : ((Polynomial.mandelbrotPolyInt n).map (Int.castRingHom (ZMod 2))).Separable := by
    rw [Polynomial.Separable, derivative_map_zmod_two_mandelbrotPolyInt hn]
    exact ⟨0, 1, by ring⟩
  have hndvd : ¬ ((2 : ℕ) : ℤ) ∣ (Polynomial.mandelbrotPolyInt n).discr :=
    ((Polynomial.monic_mandelbrotPolyInt hn).separable_map_zmod_iff_not_dvd_discr 2).mp hmod2
  have hdiscr : (Polynomial.mandelbrotPolyInt n).discr ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  have hsepQ : ((Polynomial.mandelbrotPolyInt n).map (Int.castRingHom ℚ)).Separable :=
    ((Polynomial.monic_mandelbrotPolyInt hn).discr_ne_zero_iff_separable_map ℚ).mp hdiscr
  have hmapC : (Polynomial.mandelbrotPolyInt n).map (Int.castRingHom ℂ) =
      ((Polynomial.mandelbrotPolyInt n).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]
    rfl
  rw [← Polynomial.map_mandelbrotPolyInt_complex, hmapC]
  exact hsepQ.map

/-- For every $n \ge 1$, the root multiset of `Complex.mandelbrotPoly n` has no duplicates. -/
theorem nodup_roots_mandelbrotPoly {n : ℕ} (hn : 1 ≤ n) :
    (Complex.mandelbrotPoly n).roots.Nodup :=
  Polynomial.nodup_roots (separable_mandelbrotPoly hn)

/-- For every $n \ge 1$, `Complex.mandelbrotPoly n` has $2^{n - 1}$ roots in $\mathbb{C}$. -/
theorem card_roots_mandelbrotPoly {n : ℕ} (hn : 1 ≤ n) :
    (Complex.mandelbrotPoly n).roots.card = 2 ^ (n - 1) := by
  have hdeg := (IsAlgClosed.splits (Complex.mandelbrotPoly n)).natDegree_eq_card_roots
  exact hdeg.symm.trans (natDegree_mandelbrotPoly hn)

/-- Whenever $k \mid n$ with $n \ge 1$, `Complex.mandelbrotPoly k` divides
`Complex.mandelbrotPoly n` in $\mathbb{C}[X]$. -/
theorem mandelbrotPoly_dvd_of_dvd {k n : ℕ} (hn : 1 ≤ n) (hkn : k ∣ n) :
    Complex.mandelbrotPoly k ∣ Complex.mandelbrotPoly n := by
  have hk : 1 ≤ k := Nat.pos_of_dvd_of_pos hkn hn
  rcases hkn with ⟨m, rfl⟩
  refine dvd_of_separable_of_forall_root (separable_mandelbrotPoly hk) fun z hz => ?_
  rw [eval_mandelbrotPoly_eq_zero_iff] at hz ⊢
  have hmul : ∀ j : ℕ, (Complex.quadraticMap z)^[k * j] 0 = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, hz, ih]
  exact hmul m

/-- Whenever $k \mid n$ with $n \ge 1$, `Polynomial.mandelbrotPolyInt k` divides
`Polynomial.mandelbrotPolyInt n` in $\mathbb{Z}[X]$. -/
theorem mandelbrotPolyInt_dvd_of_dvd {k n : ℕ} (hn : 1 ≤ n) (hkn : k ∣ n) :
    Polynomial.mandelbrotPolyInt k ∣ Polynomial.mandelbrotPolyInt n := by
  have hk : 1 ≤ k := Nat.pos_of_dvd_of_pos hkn hn
  have hm := Polynomial.monic_mandelbrotPolyInt hk
  have hdvdC : (Polynomial.mandelbrotPolyInt k).map (Int.castRingHom ℂ) ∣
      (Polynomial.mandelbrotPolyInt n).map (Int.castRingHom ℂ) := by
    simpa only [Polynomial.map_mandelbrotPolyInt_complex] using mandelbrotPoly_dvd_of_dvd hn hkn
  refine ⟨Polynomial.mandelbrotPolyInt n /ₘ Polynomial.mandelbrotPolyInt k, ?_⟩
  have hrem0 : Polynomial.mandelbrotPolyInt n %ₘ Polynomial.mandelbrotPolyInt k = 0 := by
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [Polynomial.map_modByMonic _ hm, Polynomial.map_zero]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hm.map _)).mpr hdvdC
  have hdiv := Polynomial.modByMonic_add_div
    (Polynomial.mandelbrotPolyInt n) (Polynomial.mandelbrotPolyInt k)
  rw [hrem0, zero_add] at hdiv
  exact hdiv.symm

/-! ### Hyperbolic centers `Hyp(n)` and Gleason polynomials `h_n` -/

/-- The finite set $\mathrm{Hyp}(n) \subset \mathbb{C}$ of hyperbolic centers of order $n \ge 1$,
consisting of roots of $p_n$ that do not vanish at $p_k$ for any strict divisor
$k \in \mathrm{Div}(n)^*$ (and $\emptyset$ for $n = 0$). -/
@[expose] noncomputable def hyperbolicCenters (n : ℕ) : Finset ℂ :=
  if n = 0 then ∅
  else {z ∈ (Complex.mandelbrotPoly n).roots.toFinset |
    ∀ k ∈ n.properDivisors, (Complex.mandelbrotPoly k).eval z ≠ 0}

/-- At $n = 0$, `hyperbolicCenters 0` is empty. -/
@[simp] theorem hyperbolicCenters_zero : hyperbolicCenters 0 = ∅ := by
  simp [hyperbolicCenters]

/-- Membership characterization for `hyperbolicCenters n`. -/
@[simp] theorem mem_hyperbolicCenters_iff {n : ℕ} {z : ℂ} :
    z ∈ hyperbolicCenters n ↔
      1 ≤ n ∧ (Complex.mandelbrotPoly n).eval z = 0 ∧
        ∀ k ∈ n.properDivisors, (Complex.mandelbrotPoly k).eval z ≠ 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    simp only [hyperbolicCenters, hn0, ↓reduceIte, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (mandelbrotPoly_ne_zero hn1), Polynomial.IsRoot, hn1, true_and]

/-- Dynamical characterization of `hyperbolicCenters n` for $n \ge 1$: $c \in \mathrm{Hyp}(n)$ iff
$0$ has minimal period $n$ under $f_c(z) = z^2 + c$. -/
theorem mem_hyperbolicCenters_iff_minimalPeriod {n : ℕ} (hn : 1 ≤ n) {c : ℂ} :
    c ∈ hyperbolicCenters n ↔ Function.minimalPeriod (Complex.quadraticMap c) 0 = n := by
  rw [mem_hyperbolicCenters_iff, eval_mandelbrotPoly_eq_zero_iff]
  constructor
  · rintro ⟨_, hper, hmin⟩
    have hpos : 0 < Function.minimalPeriod (Complex.quadraticMap c) 0 :=
      Function.minimalPeriod_pos_of_mem_periodicPts (by exact ⟨n, by omega, hper⟩)
    have hdvd : Function.minimalPeriod (Complex.quadraticMap c) 0 ∣ n :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
    refine Nat.dvd_antisymm hdvd ?_
    by_contra hnot
    have hprop : Function.minimalPeriod (Complex.quadraticMap c) 0 ∈ n.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨hdvd, Nat.lt_of_le_of_ne (Nat.le_of_dvd hn hdvd)
        (fun heq => hnot (heq ▸ dvd_rfl))⟩
    exact hmin _ hprop ((eval_mandelbrotPoly_eq_zero_iff _ c).mpr
      (Function.isPeriodicPt_minimalPeriod _ _))
  · intro hmp
    refine ⟨hn, ?_, ?_⟩
    · rw [← hmp]
      exact Function.isPeriodicPt_minimalPeriod (Complex.quadraticMap c) 0
    · intro k hk hev
      rw [eval_mandelbrotPoly_eq_zero_iff] at hev
      obtain ⟨_, hlt⟩ := Nat.mem_properDivisors.mp hk
      have hkpos : 0 < k := Nat.pos_of_mem_properDivisors hk
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hev
      rw [hmp] at hdvd
      exact Nat.not_le_of_lt hlt (Nat.le_of_dvd hkpos hdvd)

/-- Hyperbolic centers of distinct orders are disjoint. -/
theorem hyperbolicCenters_disjoint {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (hyperbolicCenters m) (hyperbolicCenters n) := by
  rw [Finset.disjoint_left]
  intro c hcm hcn
  have hm : 1 ≤ m := (mem_hyperbolicCenters_iff.mp hcm).1
  have hn : 1 ≤ n := (mem_hyperbolicCenters_iff.mp hcn).1
  have h1 := (mem_hyperbolicCenters_iff_minimalPeriod hm).mp hcm
  have h2 := (mem_hyperbolicCenters_iff_minimalPeriod hn).mp hcn
  exact hmn (h1.symm.trans h2)

/-- Explicit example: $\mathrm{Hyp}(1) = \{0\}$. -/
theorem hyperbolicCenters_one : hyperbolicCenters 1 = {0} := by
  ext z
  simp

/-- Explicit example: $\mathrm{Hyp}(2) = \{-1\}$. -/
theorem hyperbolicCenters_two : hyperbolicCenters 2 = {-1} := by
  ext z
  rw [mem_hyperbolicCenters_iff, Finset.mem_singleton]
  have hdiv2 : (2 : ℕ).properDivisors = {1} := by decide
  rw [hdiv2, Complex.mandelbrotPoly_two]
  simp only [Nat.one_le_ofNat, true_and, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Finset.mem_singleton, forall_eq, Complex.mandelbrotPoly_one]
  constructor
  · rintro ⟨hz, hz0⟩
    have hfac : z * (z + 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hfac with rfl | h1
    · exact absurd rfl hz0
    · linear_combination h1
  · rintro rfl
    norm_num

/-- Gleason's reduced polynomial
$h_n(z) := \prod_{r \in \mathrm{Hyp}(n)} (z - r) \in \mathbb{C}[X]$. -/
@[expose] noncomputable def gleasonPoly (n : ℕ) : ℂ[X] :=
  ∏ r ∈ hyperbolicCenters n, (Polynomial.X - Polynomial.C r)

/-- Definitional unfolding of `gleasonPoly`. -/
theorem gleasonPoly_def (n : ℕ) :
    gleasonPoly n = ∏ r ∈ hyperbolicCenters n, (Polynomial.X - Polynomial.C r) := rfl

/-- Every Gleason polynomial `gleasonPoly n` is monic. -/
theorem monic_gleasonPoly (n : ℕ) : (gleasonPoly n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r

/-- Every Gleason polynomial `gleasonPoly n` is nonzero. -/
theorem gleasonPoly_ne_zero (n : ℕ) : gleasonPoly n ≠ 0 :=
  (monic_gleasonPoly n).ne_zero

/-- The degree of `gleasonPoly n` equals `(hyperbolicCenters n).card`. -/
theorem natDegree_gleasonPoly (n : ℕ) :
    (gleasonPoly n).natDegree = (hyperbolicCenters n).card := by
  rw [gleasonPoly_def, Polynomial.natDegree_prod _ _ (fun r _ => Polynomial.X_sub_C_ne_zero r)]
  simp

/-- Every Gleason polynomial `gleasonPoly n` has simple roots. -/
theorem separable_gleasonPoly (n : ℕ) : (gleasonPoly n).Separable := by
  rw [gleasonPoly_def]
  exact Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => h

/-- A complex number $z \in \mathbb{C}$ is a root of `gleasonPoly n` iff
$z \in \mathrm{Hyp}(n)$. -/
@[simp] theorem eval_gleasonPoly_eq_zero_iff {n : ℕ} {z : ℂ} :
    (gleasonPoly n).eval z = 0 ↔ z ∈ hyperbolicCenters n := by
  rw [gleasonPoly_def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-!
### Theorem 1 (`thm:countingHyp`): Complete factorization of `p_n` and cardinality of `Hyp(n)`
-/

/-- **Theorem 1 (`thm:countingHyp`, `eq:HypFactor`)**: For every $n \ge 1$, the Mandelbrot
polynomial $p_n$ factors completely into Gleason polynomials over the divisors of $n$:
$$p_n(z) = \prod_{k \mid n} h_k(z).$$ -/
theorem mandelbrotPoly_eq_prod_gleasonPoly {n : ℕ} (hn : 1 ≤ n) :
    Complex.mandelbrotPoly n = ∏ k ∈ n.divisors, gleasonPoly k := by
  have hRHS_monic : (∏ k ∈ n.divisors, gleasonPoly k).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => monic_gleasonPoly k
  have hRHS_sep : (∏ k ∈ n.divisors, gleasonPoly k).Separable := by
    simp only [gleasonPoly_def]
    have hdisj : (n.divisors : Set ℕ).PairwiseDisjoint hyperbolicCenters :=
      fun _ _ _ _ hne => hyperbolicCenters_disjoint hne
    rw [← Finset.prod_biUnion hdisj]
    exact Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => h
  have hdvd1 : Complex.mandelbrotPoly n ∣ ∏ k ∈ n.divisors, gleasonPoly k := by
    refine dvd_of_separable_of_forall_root (separable_mandelbrotPoly hn) fun c hc => ?_
    rw [eval_mandelbrotPoly_eq_zero_iff] at hc
    set m : ℕ := Function.minimalPeriod (Complex.quadraticMap c) 0
    have hm_pos : 0 < m :=
      Function.minimalPeriod_pos_of_mem_periodicPts (by exact ⟨n, by omega, hc⟩)
    have hm_dvd : m ∣ n := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hc
    have hm_mem : m ∈ n.divisors := Nat.mem_divisors.mpr ⟨hm_dvd, by omega⟩
    have hc_hyp : c ∈ hyperbolicCenters m :=
      (mem_hyperbolicCenters_iff_minimalPeriod hm_pos).mpr rfl
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hm_mem (eval_gleasonPoly_eq_zero_iff.mpr hc_hyp)
  have hdvd2 : (∏ k ∈ n.divisors, gleasonPoly k) ∣ Complex.mandelbrotPoly n := by
    refine dvd_of_separable_of_forall_root hRHS_sep fun c hc => ?_
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hc
    obtain ⟨k, hk_div, hk_root⟩ := hc
    rw [eval_gleasonPoly_eq_zero_iff] at hk_root
    have hk_dvd : k ∣ n := (Nat.mem_divisors.mp hk_div).1
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (mandelbrotPoly_dvd_of_dvd hn hk_dvd)
      (mem_hyperbolicCenters_iff.mp hk_root).2.1
  exact Polynomial.eq_of_monic_of_associated (monic_mandelbrotPoly hn) hRHS_monic
    (associated_of_dvd_dvd hdvd1 hdvd2)

/-- **Theorem 1 (`thm:countingHyp`, `eq:HypCount`)**: For every $n \ge 1$, the number of
hyperbolic centers of exact order $n$ is given by Möbius inversion:
$$\lvert \mathrm{Hyp}(n) \rvert = \sum_{k \mid n} \mu(n / k) 2^{k - 1}.$$ -/
theorem card_hyperbolicCenters {n : ℕ} (hn : 1 ≤ n) :
    ((hyperbolicCenters n).card : ℤ) =
      ∑ k ∈ n.divisors, (ArithmeticFunction.moebius (n / k) : ℤ) * 2 ^ (k - 1) := by
  have hsum : ∀ m > 0,
      ∑ k ∈ m.divisors, ((hyperbolicCenters k).card : ℤ) = (2 : ℤ) ^ (m - 1) := by
    intro m hm0
    have hdeg := congr_arg Polynomial.natDegree (mandelbrotPoly_eq_prod_gleasonPoly hm0)
    rw [natDegree_mandelbrotPoly hm0,
      Polynomial.natDegree_prod _ _ (fun k _ => gleasonPoly_ne_zero k)] at hdeg
    simp only [natDegree_gleasonPoly] at hdeg
    exact_mod_cast hdeg.symm
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq).mp hsum n (by omega)
  rw [← hinv]
  exact Nat.sum_divisorsAntidiagonal' (fun d k =>
    (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (k - 1))

/-- Every Gleason polynomial `gleasonPoly n` has integer coefficients (it is the image of a monic
polynomial in $\mathbb{Z}[X]$). -/
theorem exists_gleasonPolyInt (n : ℕ) :
    ∃ H : ℤ[X], H.Monic ∧ H.map (Int.castRingHom ℂ) = gleasonPoly n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨1, Polynomial.monic_one, ?_⟩
      simp [gleasonPoly_def]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      choose H hH_mon hH_map using fun k (hk : k < n) => ih k hk
      let P : ℤ[X] := ∏ k ∈ n.properDivisors.attach, H k.1 (Nat.mem_properDivisors.mp k.2).2
      have hP_mon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ => hH_mon k.1 _
      have hP_map : P.map (Int.castRingHom ℂ) = ∏ k ∈ n.properDivisors, gleasonPoly k := by
        simp only [P, Polynomial.map_prod]
        have hcongr : ∀ k ∈ n.properDivisors.attach,
            (H k.1 (Nat.mem_properDivisors.mp k.2).2).map (Int.castRingHom ℂ) =
              gleasonPoly k.1 := fun k _ => hH_map k.1 _
        rw [Finset.prod_congr rfl hcongr,
          Finset.prod_attach n.properDivisors (fun k => gleasonPoly k)]
      have hfac := mandelbrotPoly_eq_prod_gleasonPoly hn1
      rw [← Nat.cons_self_properDivisors hn0, Finset.prod_cons, mul_comm] at hfac
      have hdvdC : P.map (Int.castRingHom ℂ) ∣
          (Polynomial.mandelbrotPolyInt n).map (Int.castRingHom ℂ) := by
        rw [hP_map, Polynomial.map_mandelbrotPolyInt_complex, hfac]
        exact dvd_mul_right _ _
      have hrem0 : Polynomial.mandelbrotPolyInt n %ₘ P = 0 := by
        apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
        rw [Polynomial.map_modByMonic _ hP_mon, Polynomial.map_zero]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd (hP_mon.map _)).mpr hdvdC
      have hdiv := Polynomial.modByMonic_add_div (Polynomial.mandelbrotPolyInt n) P
      rw [hrem0, zero_add] at hdiv
      refine ⟨Polynomial.mandelbrotPolyInt n /ₘ P, ?_, ?_⟩
      · have hm := Polynomial.monic_mandelbrotPolyInt hn1
        rw [← hdiv, Polynomial.Monic, Polynomial.leadingCoeff_mul, hP_mon.leadingCoeff,
          one_mul] at hm
        exact hm
      · apply mul_left_cancel₀ (hP_map ▸ (hP_mon.map (Int.castRingHom ℂ)).ne_zero)
        rw [← hP_map, ← Polynomial.map_mul, hdiv, Polynomial.map_mandelbrotPolyInt_complex,
          hfac, hP_map]

end Papers.arxiv_2506_17662
