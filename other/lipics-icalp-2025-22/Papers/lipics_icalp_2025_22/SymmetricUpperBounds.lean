module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amik Raj Behera, Nutan Limaye, Varun
   Ramanathan, and Srikanth Srinivasan, "New Bounds for the Ideal Proof System in Positive
   Characteristic", lipics-icalp-2025-22, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2025.22.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2025_22.Defs
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric IPS Upper Bound (Theorem 10)

Formalizes Theorem 10 of Behera, Limaye, Ramanathan, and Srinivasan (LIPIcs ICALP 2025) over every
field `F` with `|F| > n` (arbitrary characteristic).

## Main results

* `theorem_10_symmetric_ips_upper_bound`: for `|F| > n`, every unsatisfiable system of `m`
  multilinear symmetric polynomials has an explicit depth-4 (`productDepth ≤ 1`) `SPFormula`
  `IPS_{LIN}` refutation of size `O(m n² + n⁴)`.
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial
open Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic
open scoped Polynomial

/-! ### Theorem 10: Constant-Depth `IPS_{LIN}` Upper Bound for Symmetric Systems (`|F| > n`) -/

/-- Binomial inversion identity over `ℤ` (hence every ring):
`∑_{d=w}^n (-1)^(d - w) * C(d, w) * C(u, d) = if u = w then 1 else 0` for `u, w ≤ n`. -/
private theorem sum_neg_one_choose_mul_choose {R : Type*} [CommRing R] {n u w : ℕ}
    (hu : u ≤ n) (hw : w ≤ n) :
    (∑ d ∈ Icc w n, (-1 : R) ^ (d - w) * (Nat.choose d w : R) * (Nat.choose u d : R)) =
      if u = w then 1 else 0 := by
  by_cases hwu : w ≤ u
  · have htrunc : (∑ d ∈ Icc w n, (-1 : R) ^ (d -
    w) * (Nat.choose d w : R) * (Nat.choose u d : R)) =
        ∑ d ∈ Icc w u, (-1 : R) ^ (d - w) * (Nat.choose d w : R) * (Nat.choose u d : R) := by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hu)]
      intro d hd hnot
      have hdu : u < d := by
        have := Finset.mem_Icc.1 hd
        by_contra hle; exact hnot (Finset.mem_Icc.2 ⟨this.1, not_lt.1 hle⟩)
      simp [Nat.choose_eq_zero_of_lt hdu]
    rw [htrunc]
    -- Reindex `t = d - w ∈ range (u - w + 1)` and apply `C(u, d) * C(d, w) = C(u, w) * C(u - w,
    -- t)`.
    have hreidx : (∑ d ∈ Icc w u, (-1 : R) ^ (d -
      w) * (Nat.choose d w : R) * (Nat.choose u d : R)) =
        (Nat.choose u w : R) * ∑ t ∈ range (u - w +
          1), (-1 : R) ^ t * (Nat.choose (u - w) t : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun d _ => d - w) ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_range]; have := Finset.mem_Icc.1 hd; omega
      · intro d₁ hd₁ d₂ hd₂ hEq
        have h1 := (Finset.mem_Icc.1 hd₁).1
        have h2 := (Finset.mem_Icc.1 hd₂).1
        omega
      · intro t ht; rw [Finset.mem_range] at ht
        exact ⟨w + t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro d hd
        have h1 := (Finset.mem_Icc.1 hd).1
        have h2 := (Finset.mem_Icc.1 hd).2
        have hmul_c : u.choose d * d.choose w = u.choose w * (u - w).choose (d - w) :=
          Nat.choose_mul (n := u) h1
        have hcast : (u.choose d : R) * (d.choose w : R) =
            (u.choose w : R) * ((u - w).choose (d - w) : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, hmul_c]
        calc (-1 : R) ^ (d - w) * (d.choose w : R) * (u.choose d : R)
            = (-1 : R) ^ (d - w) * ((u.choose d : R) * (d.choose w : R)) := by ring
          _ = (-1 : R) ^ (d - w) * ((u.choose w : R) * ((u - w).choose (d - w) : R)) := by
            rw [hcast]
          _ = (u.choose w : R) * ((-1 : R) ^ (d - w) * ((u - w).choose (d - w) : R)) := by ring
    rw [hreidx]
    have hbinom : (∑ t ∈ range (u - w + 1), (-1 : R) ^ t * (Nat.choose (u - w) t : R)) =
        ((-1 : R) + 1) ^ (u - w) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hbinom, neg_add_cancel]
    by_cases hEq : u = w
    · subst hEq; simp
    · have hpos : u - w ≠ 0 := by omega
      simp [hEq, zero_pow hpos]
  · have hne : u ≠ w := by omega
    simp only [hne, ↓reduceIte]
    exact Finset.sum_eq_zero fun d hd => by
      have h1 := (Finset.mem_Icc.1 hd).1
      simp [Nat.choose_eq_zero_of_lt (by omega : u < d)]

/-- **Theorem 10 (`paper.md:188`, with `|F| > n`)**: for every field `F` with `n + 1` distinct
elements `γ : Fin (n + 1) → F` (of arbitrary characteristic!) and any family `f₁, …, fₘ` of
multilinear symmetric polynomials with no common Boolean solution, there is an explicit depth-4
(`≤ 8`, product-depth `≤ 1`) `SPFormula` `IPS_{LIN}` refutation of size
`O(m n² + n⁴)` (`≤ O(m² n⁵ log n)`). -/
theorem theorem_10_symmetric_ips_upper_bound {F : Type*} [Field F] {n m : ℕ}
    (γ : Fin (n + 1) → F) (hγ : Function.Injective γ)
    (f : Fin m → MvPolynomial (Fin n) F)
    (hml : ∀ a : Fin m, IsMultilinear (f a))
    (hsym : ∀ a : Fin m, (f a).IsSymmetric)
    (hno : HasNoBoolSolution f) :
    ∃ Φ : SPFormula F (n + m + n),
      IsIPSLinRefutation f Φ.polynomial ∧
      Φ.productDepth ≤ 1 ∧
      Φ.depth ≤ 4 ∧
      Φ.nodeCount ≤ m * (n + 1) * (3 * n + 2) + n * (n + 1) ^ 2 * (6 * n + 2) + 1 := by
  classical
  -- Step 1: Write each `f a` as a linear combination of `e₀, …, eₙ` and evaluate by Hamming weight.
  choose cf hcf using fun a => multilinear_symmetric_eq_sum_esymm (hml a) (hsym a)
  let valAt (a : Fin m) (w : Fin (n + 1)) : F :=
    ∑ d : Fin (n + 1), cf a d * (Nat.choose w.1 d.1 : F)
  have heval_f : ∀ (a : Fin m) (x : Fin n → Bool),
      MvPolynomial.eval (bitPoint x) (f a) =
        valAt a ⟨weight x, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩ := by
    intro a x
    rw [hcf a, map_sum]
    refine Finset.sum_congr rfl fun d _ => by rw [map_mul, eval_C, eval_bitPoint_esymm]
  -- For every weight `w ≤ n`, pick an axiom index `pick w : Fin m` with `valAt (pick w) w ≠ 0`.
  have hpick_ex : ∀ w : Fin (n + 1), ∃ a : Fin m, valAt a w ≠ 0 := by
    intro w
    let xw : Fin n → Bool := fun i => decide (i.1 < w.1)
    have hwx : weight xw = w.1 := by
      refine (Finset.card_bij (s := univ.filter (fun i : Fin n => xw i = true))
        (t := (univ : Finset (Fin w.1)))
        (fun i hi => ⟨i.1, of_decide_eq_true (Finset.mem_filter.1 hi).2⟩)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.2 ⟨mem_univ _, decide_eq_true j.2⟩,
          rfl⟩)).trans
        (by simp)
    obtain ⟨a, ha⟩ := hno xw
    refine ⟨a, ?_⟩
    rw [heval_f a xw] at ha
    have hweq : (⟨weight xw, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩ : Fin (n +
      1)) = w :=
      Fin.ext hwx
    rwa [hweq] at ha
  let pick (w : Fin (n + 1)) : Fin m := Classical.choose (hpick_ex w)
  have hpick_nz : ∀ w : Fin (n + 1), valAt (pick w) w ≠ 0 :=
    fun w => Classical.choose_spec (hpick_ex w)
  -- Step 2: Build the weight-indicator polynomials `I_w` and multipliers `A_a`.
  let I_poly (w : Fin (n + 1)) : MvPolynomial (Fin n) F :=
    ∑ d ∈ Icc w.1 n, MvPolynomial.C ((-1 : F) ^ (d - w.1) * (Nat.choose d w.1 : F)) *
      esymm (Fin n) F d
  have heval_I : ∀ (w : Fin (n + 1)) (x : Fin n → Bool),
      MvPolynomial.eval (bitPoint x) (I_poly w) = if weight x = w.1 then 1 else 0 := by
    intro w x
    simp only [I_poly, map_sum, map_mul, eval_C, eval_bitPoint_esymm]
    have hwx : weight x ≤ n := (Finset.card_le_univ _).trans (by simp)
    exact sum_neg_one_choose_mul_choose hwx (Nat.lt_succ_iff.1 w.2)
  let A_poly (a : Fin m) : MvPolynomial (Fin n) F :=
    ∑ w : Fin (n + 1), if pick w = a then MvPolynomial.C (valAt a w)⁻¹ * I_poly w else 0
  have hAf_bool : ∀ x : Fin n → Bool,
      MvPolynomial.eval (bitPoint x) (∑ a : Fin m, A_poly a * f a) = 1 := by
    intro x
    let wx : Fin (n + 1) := ⟨weight x, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
    simp only [map_sum, map_mul, A_poly, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ w : Fin (n + 1),
        (∑ a : Fin m, (if pick w =
          a then (valAt a w)⁻¹ * MvPolynomial.eval (bitPoint x) (I_poly w) else 0) *
          MvPolynomial.eval (bitPoint x) (f a)) =
        if weight x = w.1 then 1 else 0 := fun w => by
      rw [Finset.sum_eq_single (pick w) (fun a _ hne => by simp [hne.symm])
        (fun h => absurd (mem_univ _) h)]
      simp only [↓reduceIte, heval_I w x, heval_f (pick w) x]
      split_ifs with hEq
      · have hweq : wx = w := Fin.ext hEq
        rw [mul_one, show (⟨weight x, _⟩ : Fin (n + 1)) = w from hweq, inv_mul_cancel₀ (hpick_nz w)]
      · simp
    have hterm : ∀ w : Fin (n + 1),
        (∑ a : Fin m, MvPolynomial.eval (bitPoint x)
          (if pick w = a then MvPolynomial.C (valAt a w)⁻¹ * I_poly w else 0) *
          MvPolynomial.eval (bitPoint x) (f a)) =
        if weight x = w.1 then 1 else 0 := fun w => by
      convert hinner w using 2 with a
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun w _ => hterm w]
    rw [Finset.sum_eq_single wx (fun w _ hne => by simp [show weight x ≠ w.1 from fun h =>
      hne (Fin.ext h.symm)]) (fun h => absurd (mem_univ _) h)]
    simp [wx]
  -- Step 3: Expand `e_d` via Ben-Or (Theorem 12) so both `A_a` and `f_a` are linear combinations
  -- of `P_p(x) = ∏_{k=0}^{n-1} (1 + γ_p x_k)`.
  choose bCoeff hbCoeff using fun d : Fin (n + 1) =>
    theorem_12_benOr_identity γ hγ d.1
  let P_ben (p : Fin (n + 1)) : MvPolynomial (Fin n) F :=
    ∏ k : Fin n, (1 + MvPolynomial.C (γ p) * X k)
  let wCoeff (a : Fin m) (q : Fin (n + 1)) : F :=
    ∑ d : Fin (n + 1), cf a d * bCoeff d q
  have hf_ben : ∀ a : Fin m, f a = ∑ q : Fin (n + 1), MvPolynomial.C (wCoeff a q) * P_ben q := by
    intro a
    rw [hcf a]
    simp_rw [fun d : Fin (n + 1) => hbCoeff d, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [wCoeff, P_ben, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  let uCoeff (a : Fin m) (p : Fin (n + 1)) : F :=
    ∑ w : Fin (n + 1), if pick w = a then
      (valAt a w)⁻¹ * ∑ d : Fin (n + 1),
        if w.1 ≤ d.1 then ((-1 : F) ^ (d.1 - w.1) * (Nat.choose d.1 w.1 : F)) * bCoeff d p else 0
    else 0
  have hA_ben : ∀ a : Fin m, A_poly a =
    ∑ p : Fin (n + 1), MvPolynomial.C (uCoeff a p) * P_ben p := by
    intro a
    simp only [A_poly, uCoeff, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hp
    · have hIcc : I_poly w =
          ∑ d : Fin (n + 1), if w.1 ≤ d.1 then
            MvPolynomial.C ((-1 : F) ^ (d.1 - w.1) * (Nat.choose d.1 w.1 : F)) * esymm (Fin n) F d.1
          else 0 := by
        simp only [I_poly]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun d hd => ⟨d,
          Nat.lt_succ_of_le (Finset.mem_Icc.1 hd).2⟩) ?_ ?_ ?_ ?_
        · intro d hd; exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_Icc.1 hd).1⟩
        · intro d₁ _ d₂ _ h; exact congrArg Fin.val h
        · intro d hd; exact ⟨d.1, Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hd).2,
          Nat.lt_succ_iff.1 d.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hIcc, Finset.mul_sum]
      simp only [map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hwd
      · rw [hbCoeff d, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by simp only [P_ben, map_mul]; ring
      · simp
    · simp
  -- Step 4: Telescoping multilinearization of `P_ben p * P_ben q`!
  let L_lin (p q : Fin (n + 1)) (k : Fin n) : MvPolynomial (Fin n) F :=
    1 + MvPolynomial.C (γ p + γ q + γ p * γ q) * X k
  let Q_quad (p q : Fin (n + 1)) (k : Fin n) : MvPolynomial (Fin n) F :=
    (1 + MvPolynomial.C (γ p) * X k) * (1 + MvPolynomial.C (γ q) * X k)
  have hQ_sub_L : ∀ p q k, Q_quad p q k - L_lin p q k =
    MvPolynomial.C (γ p * γ q) * boolAxiom k := by
    intro p q k
    simp only [Q_quad, L_lin, boolAxiom, map_add, map_mul]
    ring
  have hprod_tele : ∀ p q : Fin (n + 1),
      P_ben p * P_ben q - (∏ k : Fin n, L_lin p q k) =
        ∑ j : Fin n,
          (MvPolynomial.C (γ p * γ q) *
            (∏ k : Fin n with k.1 < j.1, L_lin p q k) *
            (∏ k : Fin n with j.1 < k.1, Q_quad p q k)) * boolAxiom j := by
    intro p q
    have hPQ : P_ben p * P_ben q = ∏ k : Fin n, Q_quad p q k := by
      simp only [P_ben, Q_quad, Finset.prod_mul_distrib]
    rw [hPQ]
    -- General telescoping for `∏_{k < n} b_k - ∏_{k < n} a_k`!
    let stepP (t : ℕ) : MvPolynomial (Fin n) F :=
      (∏ k : Fin n with k.1 < t, L_lin p q k) * (∏ k : Fin n with t ≤ k.1, Q_quad p q k)
    have hstep0 : stepP 0 = ∏ k : Fin n, Q_quad p q k := by
      simp [stepP]
    have hstepn : stepP n = ∏ k : Fin n, L_lin p q k := by
      have h2 : (Finset.univ.filter fun k : Fin n => n ≤ k.1) = ∅ := by
        ext k; simp only [Finset.mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := k.2; omega
      simp [stepP, h2]
    have hdiff : ∀ j : Fin n, stepP j.1 - stepP (j.1 + 1) =
        (MvPolynomial.C (γ p * γ q) *
          (∏ k : Fin n with k.1 < j.1, L_lin p q k) *
          (∏ k : Fin n with j.1 < k.1, Q_quad p q k)) * boolAxiom j := fun j => by
      have hlt : (Finset.univ.filter fun k : Fin n => k.1 < j.1 + 1) =
          insert j (Finset.univ.filter fun k : Fin n => k.1 < j.1) := by
        ext k; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases hEq : k = j
          · left; exact hEq
          · right; have : k.1 ≠ j.1 := fun hc => hEq (Fin.ext hc); omega
        · rintro (rfl | h) <;> omega
      have hge : (Finset.univ.filter fun k : Fin n => j.1 ≤ k.1) =
          insert j (Finset.univ.filter fun k : Fin n => j.1 < k.1) := by
        ext k; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases hEq : k = j
          · left; exact hEq
          · right; have : k.1 ≠ j.1 := fun hc => hEq (Fin.ext hc); omega
        · rintro (rfl | h) <;> omega
      have hgt : (Finset.univ.filter fun k : Fin n => j.1 + 1 ≤ k.1) =
          Finset.univ.filter fun k : Fin n => j.1 < k.1 := by
        ext k; simp only [Finset.mem_filter, mem_univ, true_and]; omega
      have hnj1 : j ∉ Finset.univ.filter (fun k : Fin n => k.1 < j.1) := by simp
      have hnj2 : j ∉ Finset.univ.filter (fun k : Fin n => j.1 < k.1) := by simp
      simp only [stepP, hlt, hge, hgt, Finset.prod_insert hnj1, Finset.prod_insert hnj2]
      have h := hQ_sub_L p q j
      linear_combination (∏ k : Fin n with k.1 < j.1, L_lin p q k) *
        (∏ k : Fin n with j.1 < k.1, Q_quad p q k) * h
    rw [← hstep0, ← hstepn, ← Finset.sum_range_sub' stepP n,
      ← Fin.sum_univ_eq_sum_range (fun j => stepP j - stepP (j + 1))]
    exact Finset.sum_congr rfl fun j _ => hdiff j
  -- Combine over `(p, q)` with scalar weights `cPQ p q = ∑ a, uCoeff a p * wCoeff a q`.
  let cPQ (p q : Fin (n + 1)) : F := ∑ a : Fin m, uCoeff a p * wCoeff a q
  let B_poly (j : Fin n) : MvPolynomial (Fin n) F :=
    - ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        MvPolynomial.C (cPQ p q * (γ p * γ q)) *
          (∏ k : Fin n with k.1 < j.1, L_lin p q k) *
          (∏ k : Fin n with j.1 < k.1, Q_quad p q k)
  -- The multilinear remainder `M_poly = ∑_{p,q} cPQ p q * ∏_k L_lin p q k` equals `1`!
  let M_poly : MvPolynomial (Fin n) F :=
    ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), MvPolynomial.C (cPQ p q) * ∏ k : Fin n, L_lin p q k
  have hsum_ident : (∑ a : Fin m, A_poly a * f a) + ∑ j : Fin n, B_poly j * boolAxiom j =
    M_poly := by
    have hAf_expand : ∑ a : Fin m, A_poly a * f a =
        ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), MvPolynomial.C (cPQ p q) * (P_ben p * P_ben q) := by
      simp_rw [hA_ben, hf_ben, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [cPQ, map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hAf_expand]
    have hB_expand : ∑ j : Fin n, B_poly j * boolAxiom j =
        - ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), MvPolynomial.C (cPQ p q) *
            (P_ben p * P_ben q - ∏ k : Fin n, L_lin p q k) := by
      simp_rw [hprod_tele, Finset.mul_sum, B_poly, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.sum_congr rfl fun j _ => by simp only [map_mul]; ring
    rw [hB_expand]
    simp only [M_poly, mul_sub, Finset.sum_sub_distrib]
    ring
  have hM_ml : IsMultilinear M_poly := by
    intro v
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun p _ => ?_)
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun q _ => ?_)
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add]
    have hle : (∏ k : Fin n, L_lin p q k).degreeOf v ≤ ∑ k : Fin n, (L_lin p q k).degreeOf v := by
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ihs =>
        rw [Finset.prod_cons, Finset.sum_cons]
        exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add_left ihs _)
    refine hle.trans ?_
    have hterm : ∀ k : Fin n, (L_lin p q k).degreeOf v ≤ if k = v then 1 else 0 := fun k => by
      refine (degreeOf_add_le _ _ _).trans (max_le (by rw [← C_1, degreeOf_C]; omega) ?_)
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_C, zero_add, degreeOf_X]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.symm h2
      · omega
      · exact le_rfl
    calc ∑ k : Fin n, (L_lin p q k).degreeOf v
        ≤ ∑ k : Fin n, (if k = v then 1 else 0) := Finset.sum_le_sum fun k _ => hterm k
      _ = 1 := by simp
  have hM_eq_one : M_poly = 1 := by
    refine eq_of_isMultilinear_of_eval_bitPoint_eq hM_ml
      (fun i => by rw [← C_1, degreeOf_C]; omega) fun x => ?_
    rw [← hsum_ident, map_add, hAf_bool x, map_sum, map_one]
    have h0 : ∑ j : Fin n, MvPolynomial.eval (bitPoint x) (B_poly j * boolAxiom j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [map_mul, eval_boolAxiom, mul_zero]
    rw [h0, add_zero]
  have hcert : (∑ a : Fin m, A_poly a * f a) + ∑ j : Fin n, B_poly j * boolAxiom j = 1 :=
    hsum_ident.trans hM_eq_one
  -- Step 5: Construct the single depth-3 (ΣΠΣ, `productDepth ≤ 1`) `SPFormula` for the refutation!
  let N := n + m + n
  let affF (c : F) (k : Fin n) : SPFormula F N :=
    SPFormula.affineInput (fun _ : Fin 1 => xVar n m k) (fun _ => c) (fun _ => 1) 0
  have haff_poly : ∀ c k, (affF c k).polynomial = 1 + MvPolynomial.C c * X (xVar n m k) :=
    fun c k => by
    simp [affF, SPFormula.polynomial_affineInput, add_comm]
  have haff_pd : ∀ c k, (affF c k).productDepth = 0 :=
    fun _ _ => SPFormula.productDepth_affineInput _ _ _ _
  have haff_depth : ∀ c k, (affF c k).depth ≤ 2 := fun _ _ => by
    simp only [affF, SPFormula.affineInput, SPFormula.add, Formula.depth_gate]
    exact Nat.succ_le_succ (Finset.sup_le fun t _ => by
      fin_cases t
      · simp [Formula.depth_input]
      · simp [SPFormula.const, Formula.depth_gate])
  have haff_nodes : ∀ c k, (affF c k).nodeCount = 3 :=
    fun _ _ => SPFormula.nodeCount_affineInput _ _ _ _
  -- Each `y`-term for `(a, p) : Fin m × Fin (n + 1)`: product of `n` affine forms and `yVar a`.
  let yTermF (a : Fin m) (p : Fin (n + 1)) : SPFormula F N :=
    SPFormula.mul (m := n + 1) (Fin.lastCases (Formula.input (yVar n m a)) fun k => affF (γ p) k)
  -- Each `z`-term for `(j, p, q) : Fin n × Fin (n + 1) × Fin (n + 1)`:
  -- product of `L_lin p q k` (`k < j`), `(1 + γ_p x_k)` & `(1 + γ_q x_k)` (`k > j`), and `zVar j`.
  let zTermF (j : Fin n) (p q : Fin (n + 1)) : SPFormula F N :=
    SPFormula.mul (m := n + n + 1)
      (Fin.lastCases (Formula.input (zVar n m j))
        (Fin.addCases
          (fun k => if k.1 < j.1 then affF (γ p + γ q + γ p * γ q) k
                    else if j.1 < k.1 then affF (γ p) k
                    else SPFormula.const 1)
          (fun k => if j.1 < k.1 then affF (γ q) k else SPFormula.const 1)))
  have hyTerm_poly : ∀ a p, (yTermF a p).polynomial =
      rename (xVar n m) (P_ben p) * X (yVar n m a) := fun a p => by
    rw [SPFormula.polynomial_mul, Fin.prod_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, SPFormula.polynomial_input, haff_poly,
      P_ben, map_prod, map_add, map_one, map_mul, rename_C, rename_X]
  have hzTerm_poly : ∀ j p q, (zTermF j p q).polynomial =
      rename (xVar n m) ((∏ k : Fin n with k.1 < j.1, L_lin p q k) *
        (∏ k : Fin n with j.1 < k.1, Q_quad p q k)) * X (zVar n m j) := fun j p q => by
    rw [SPFormula.polynomial_mul, Fin.prod_univ_castSucc, Fin.prod_univ_add]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.addCases_left, Fin.addCases_right,
      SPFormula.polynomial_input]
    congr 1
    have h1 : (∏ k : Fin n,
        (if k.1 < j.1 then affF (γ p + γ q + γ p * γ q) k
         else if j.1 < k.1 then affF (γ p) k
         else SPFormula.const 1).polynomial) =
        (∏ k : Fin n with k.1 < j.1, rename (xVar n m) (L_lin p q k)) *
        (∏ k : Fin n with j.1 < k.1, (1 + MvPolynomial.C (γ p) * X (xVar n m k))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p :=
        fun k : Fin n => k.1 < j.1)]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => by
          have hk' := (Finset.mem_filter.1 hk).2
          simp [hk', haff_poly, L_lin]
      · have hge : (Finset.univ.filter fun k : Fin n => ¬ k.1 < j.1) =
            insert j (Finset.univ.filter fun k : Fin n => j.1 < k.1) := by
          ext k; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; by_cases hEq : k = j
            · left; exact hEq
            · right; exact lt_of_le_of_ne (not_lt.1 h) (fun h' => hEq (Fin.ext h'.symm))
          · rintro (rfl | h) <;> omega
        rw [hge, Finset.prod_insert (by simp)]
        simp only [lt_irrefl, ↓reduceIte, SPFormula.polynomial_const, map_one, one_mul]
        refine Finset.prod_congr rfl fun k hk => by
          have h := (Finset.mem_filter.1 hk).2
          have h1 : ¬ k.1 < j.1 := by omega
          simp [h1, h, haff_poly]
    have h2 : (∏ k : Fin n,
        (if j.1 < k.1 then affF (γ q) k else SPFormula.const 1).polynomial) =
        ∏ k : Fin n with j.1 < k.1, (1 + MvPolynomial.C (γ q) * X (xVar n m k)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p :=
        fun k : Fin n => j.1 < k.1)]
      have hrest : (∏ k : Fin n with ¬ j.1 < k.1,
          (if j.1 < k.1 then affF (γ q) k else SPFormula.const 1).polynomial) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hk' := (Finset.mem_filter.1 hk).2
          simp [hk', SPFormula.polynomial_const]
      rw [hrest, mul_one]
      exact Finset.prod_congr rfl fun k hk => by
        have hk' := (Finset.mem_filter.1 hk).2
        simp [hk', haff_poly]
    rw [h1, h2, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [map_mul, map_prod, Q_quad, map_add, map_one, rename_C, rename_X]
  -- Combine all `m * (n + 1)` `y`-terms and `n * (n + 1)^2` `z`-terms into one top-level `add`!
  let M1 := m * (n + 1)
  let M2 := n * ((n + 1) * (n + 1))
  let e1 := finProdFinEquiv (m := m) (n := n + 1)
  let e2 : Fin n × (Fin (n + 1) × Fin (n + 1)) ≃ Fin M2 :=
    (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv (m := n + 1) (n := n + 1))).trans
      (finProdFinEquiv (m := n) (n := (n + 1) * (n + 1)))
  let Φ : SPFormula F N :=
    SPFormula.add (m := M1 + M2)
      (Fin.addCases
        (fun t => let ap := e1.symm t; uCoeff ap.1 ap.2)
        (fun t => let jpq := e2.symm t; -(cPQ jpq.2.1 jpq.2.2 * (γ jpq.2.1 * γ jpq.2.2))))
      (Fin.addCases
        (fun t => let ap := e1.symm t; yTermF ap.1 ap.2)
        (fun t => let jpq := e2.symm t; zTermF jpq.1 jpq.2.1 jpq.2.2))
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · -- Verify `IsIPSLinRefutation f Φ.polynomial`.
    have hΦ_poly : Φ.polynomial =
        (∑ a : Fin m, rename (xVar n m) (A_poly a) * X (yVar n m a)) +
        ∑ j : Fin n, rename (xVar n m) (B_poly j) * X (zVar n m j) := by
      rw [SPFormula.polynomial_add, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      congr 1
      · rw [Fintype.sum_equiv e1.symm _
          (fun ap : Fin m × Fin (n +
            1) => MvPolynomial.C (uCoeff ap.1 ap.2) * (yTermF ap.1 ap.2).polynomial)
          (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [hyTerm_poly, ← mul_assoc, ← Finset.sum_mul, hA_ben a, map_sum, map_mul, rename_C]
      · rw [Fintype.sum_equiv e2.symm _
          (fun jpq : Fin n × (Fin (n + 1) × Fin (n + 1)) =>
            MvPolynomial.C (-(cPQ jpq.2.1 jpq.2.2 * (γ jpq.2.1 * γ jpq.2.2))) *
              (zTermF jpq.1 jpq.2.1 jpq.2.2).polynomial)
          (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type]
        simp_rw [hzTerm_poly, map_neg, ← mul_assoc, ← Finset.sum_mul]
        congr 1
        simp only [B_poly, map_neg, map_sum, map_mul, rename_C, mul_assoc, neg_mul]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_neg_distrib]
    rw [hΦ_poly]
    exact isIPSLinRefutation_of_sum_eq_one A_poly B_poly hcert
  · -- `Φ.productDepth ≤ 1`.
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun t _ => ?_
    cases t using Fin.addCases with
    | left t1 =>
      rw [Fin.addCases_left, SPFormula.productDepth_mul]
      refine Nat.succ_le_succ (Finset.sup_le fun k _ => ?_)
      cases k using Fin.lastCases with
      | last => simp [SPFormula.productDepth_input]
      | cast i => simp [haff_pd]
    | right t2 =>
      rw [Fin.addCases_right, SPFormula.productDepth_mul]
      refine Nat.succ_le_succ (Finset.sup_le fun k _ => ?_)
      cases k using Fin.lastCases with
      | last => simp [SPFormula.productDepth_input]
      | cast k' =>
        simp only [Fin.lastCases_castSucc]
        cases k' using Fin.addCases with
        | left i =>
          simp only [Fin.addCases_left]
          split_ifs <;> simp [haff_pd, SPFormula.productDepth_const]
        | right i =>
          simp only [Fin.addCases_right]
          split_ifs <;> simp [haff_pd, SPFormula.productDepth_const]
  · -- `Φ.depth ≤ 4`.
    simp only [Φ, SPFormula.add, Formula.depth_gate]
    refine Nat.succ_le_succ (Finset.sup_le fun t _ => ?_)
    cases t using Fin.addCases with
    | left t1 =>
      simp only [Fin.addCases_left, yTermF, SPFormula.mul, Formula.depth_gate]
      refine Nat.succ_le_succ (Finset.sup_le fun k _ => ?_)
      cases k using Fin.lastCases with
      | last => simp [Formula.depth_input]
      | cast i => simp only [Fin.lastCases_castSucc]; exact haff_depth _ _
    | right t2 =>
      simp only [Fin.addCases_right, zTermF, SPFormula.mul, Formula.depth_gate]
      refine Nat.succ_le_succ (Finset.sup_le fun k _ => ?_)
      cases k using Fin.lastCases with
      | last => simp [Formula.depth_input]
      | cast k' =>
        simp only [Fin.lastCases_castSucc]
        cases k' using Fin.addCases with
        | left i =>
          simp only [Fin.addCases_left]
          split_ifs
          · exact haff_depth _ _
          · exact haff_depth _ _
          · simp [SPFormula.const, Formula.depth_gate]
        | right i =>
          simp only [Fin.addCases_right]
          split_ifs
          · exact haff_depth _ _
          · simp [SPFormula.const, Formula.depth_gate]
  · -- `Φ.nodeCount ≤ m * (n + 1) * (3 * n + 2) + n * (n + 1)^2 * (6 * n + 2) + 1`.
    simp only [Φ, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right]
    have hyN : ∀ a p, (yTermF a p).nodeCount ≤ 3 * n + 2 := fun a p => by
      simp only [yTermF, SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_castSucc,
        Fin.lastCases_last, Fin.lastCases_castSucc, Formula.nodeCount_input, haff_nodes]
      simp; omega
    have hzN : ∀ j p q, (zTermF j p q).nodeCount ≤ 6 * n + 2 := fun j p q => by
      simp only [zTermF, SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_castSucc,
        Fin.lastCases_last, Fin.lastCases_castSucc, Formula.nodeCount_input, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right]
      have h1 : ∑ k : Fin n, (if k.1 < j.1 then affF (γ p + γ q + γ p * γ q) k
          else if j.1 < k.1 then affF (γ p) k else SPFormula.const 1).nodeCount ≤ 3 * n := by
        calc _ ≤ ∑ _k : Fin n, 3 := Finset.sum_le_sum fun k _ => by
              split_ifs <;> simp [haff_nodes]
          _ = 3 * n := by simp [mul_comm]
      have h2 : ∑ k : Fin n, (if j.1 < k.1 then affF (γ q) k else SPFormula.const 1).nodeCount ≤
        3 * n := by
        calc _ ≤ ∑ _k : Fin n, 3 := Finset.sum_le_sum fun k _ => by
              split_ifs <;> simp [haff_nodes]
          _ = 3 * n := by simp [mul_comm]
      omega
    have hsum1 : ∑ t : Fin M1, (yTermF (e1.symm t).1 (e1.symm t).2).nodeCount ≤
        m * (n + 1) * (3 * n + 2) := by
      calc _ ≤ ∑ _t : Fin M1, (3 * n + 2) := Finset.sum_le_sum fun _ _ => hyN _ _
        _ = m * (n + 1) * (3 * n + 2) := by simp [M1]
    have hsum2 : ∑ t : Fin M2, (zTermF (e2.symm t).1 (e2.symm t).2.1 (e2.symm t).2.2).nodeCount ≤
        n * (n + 1) ^ 2 * (6 * n + 2) := by
      calc _ ≤ ∑ _t : Fin M2, (6 * n + 2) := Finset.sum_le_sum fun _ _ => hzN _ _ _
        _ = n * (n + 1) ^ 2 * (6 * n + 2) := by simp [M2, sq, mul_assoc]
    omega

end Papers.lipics_icalp_2025_22
