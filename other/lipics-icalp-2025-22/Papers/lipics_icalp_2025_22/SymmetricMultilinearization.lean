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
# Constant-Depth Multilinearization of Products of Elementary Symmetric Polynomials (Lemma 11)

Formalizes Lemma 11 of Behera, Limaye, Ramanathan, and Srinivasan (LIPIcs ICALP 2025) over every
field `F` with `|F| > n` (arbitrary characteristic).

## Main results

* `lemma_11_prod_esymm_multilinearization`: for every field `F` with `n + 1` distinct elements and
  any sequence `α : Fin ℓ → Fin (n + 1)`, explicit depth-6 (`productDepth ≤ 2`) `SPFormula`s
  `B₁, …, Bₙ` of size `O(n³ ℓ²)` satisfy `∏ᵢ e_{αᵢ} = ml[∏ᵢ e_{αᵢ}] + ∑ⱼ Bⱼ (xⱼ² - xⱼ)`.
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial
open Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic
open scoped Polynomial

/-! ### Lemma 11: Constant-Depth Multilinearization of Products of `e_{αᵢ}` -/

/-- Helper polynomial `C_{k, s, a}(x_k, …, x_{n-1})`, the `t^a`-coefficient of
`(1 + t)^s ∏_{u=k}^{n-1} (1 + t x_u)`. -/
private noncomputable def suffixGenPoly {F : Type*} [CommSemiring F] (n k s a : ℕ) :
    MvPolynomial (Fin n) F :=
  ((1 + Polynomial.X : (MvPolynomial (Fin n) F)[X]) ^ s *
    ∏ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u => k ≤ u.1),
      (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X)).coeff a

/-- Prefix elementary symmetric polynomial `e_d(x_0, …, x_{k-1})` in `MvPolynomial (Fin n) F`. -/
private noncomputable def prefixEsymm {F : Type*} [CommSemiring F] (n k d : ℕ) :
    MvPolynomial (Fin n) F :=
  ∑ t ∈ powersetCard d ((Finset.univ : Finset (Fin n)).filter (fun u => u.1 < k)), ∏ u ∈ t, X u

/-- Pascal-type recurrence for `suffixGenPoly`:
`C_{k, s, a} = C_{k+1, s, a} + X k * C_{k+1, s, a - 1}` (with `C_{k+1, s, -1} = 0`). -/
private theorem suffixGenPoly_step {F : Type*} [CommRing F] {n : ℕ} (k : Fin n) (s a : ℕ) :
    suffixGenPoly (F := F) n k.1 s a =
      suffixGenPoly n (k.1 + 1) s a +
        (if a = 0 then 0 else X k * suffixGenPoly n (k.1 + 1) s (a - 1)) := by
  classical
  have hfilt : ((Finset.univ : Finset (Fin n)).filter (fun u => k.1 ≤ u.1)) =
      insert k ((Finset.univ : Finset (Fin n)).filter (fun u => k.1 + 1 ≤ u.1)) := by
    ext u; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hle
      by_cases hEq : u.1 = k.1
      · left; exact Fin.ext hEq
      · right; omega
    · rintro (rfl | hlt) <;> omega
  have hnot : k ∉ (Finset.univ : Finset (Fin n)).filter (fun u => k.1 + 1 ≤ u.1) := by
    simp
  simp only [suffixGenPoly, hfilt, Finset.prod_insert hnot]
  set Q : (MvPolynomial (Fin n) F)[X] :=
    (1 + Polynomial.X) ^ s *
      ∏ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u => k.1 + 1 ≤ u.1),
        (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X)
  have hmul : (1 + Polynomial.X) ^ s *
      ((1 + Polynomial.C (X k : MvPolynomial (Fin n) F) * Polynomial.X) *
        ∏ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u => k.1 + 1 ≤ u.1),
          (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X)) =
      Q + Polynomial.C (X k : MvPolynomial (Fin n) F) * (Q * Polynomial.X) := by
    simp only [Q]; ring
  rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  cases a with
  | zero => simp
  | succ a' => simp [Polynomial.coeff_mul_X]

/-- Adding the two parts of `suffixGenPoly_step` increments `s` by `1`:
`C_{k+1, s, a} + (if a = 0 then 0 else C_{k+1, s, a - 1}) = C_{k+1, s + 1, a}`. -/
private theorem suffixGenPoly_add_shift {F : Type*} [CommRing F] {n : ℕ} (k s a : ℕ) :
    suffixGenPoly (F := F) n k s a +
      (if a = 0 then 0 else suffixGenPoly n k s (a - 1)) =
      suffixGenPoly n k (s + 1) a := by
  set Q : (MvPolynomial (Fin n) F)[X] :=
    (1 + Polynomial.X) ^ s *
      ∏ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u => k ≤ u.1),
        (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X)
  have hEq : (1 + Polynomial.X) ^ (s + 1) *
      ∏ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u => k ≤ u.1),
        (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X) =
      Q + Q * Polynomial.X := by
    simp only [Q, pow_succ]; ring
  change Q.coeff a + (if a = 0 then 0 else Q.coeff (a - 1)) =
    ((1 + Polynomial.X) ^ (s + 1) *
      ∏ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u => k ≤ u.1),
        (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X)).coeff a
  rw [hEq, Polynomial.coeff_add]
  cases a with
  | zero => simp
  | succ a' => simp [Polynomial.coeff_mul_X]

private theorem prod_fin_getElem {α β : Type*} [CommMonoid β] (L : List α) (g : α → β) :
    (∏ i : Fin L.length, g L[i]) = (L.map g).prod := by
  rw [← List.prod_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (fun i h1 h2 => by simp)

/-- Telescoping multilinearization of `∏_{i < ℓ} (A_i + B_i * x)` in a single variable `x`. -/
private theorem prod_linear_sub_ml {R : Type*} [CommRing R] {ℓ : ℕ} (A B : Fin ℓ → R) (x : R) :
    (∏ i : Fin ℓ, (A i + B i * x)) -
      ((∏ i : Fin ℓ, A i) + ((∏ i : Fin ℓ, (A i + B i)) - ∏ i : Fin ℓ, A i) * x) =
    (x ^ 2 - x) * ∑ r : Fin ℓ,
      ((∏ i : Fin ℓ with i.1 < r.1, (A i + B i)) - (∏ i : Fin ℓ with i.1 < r.1, A i)) *
        B r * (∏ i : Fin ℓ with r.1 < i.1, (A i + B i * x)) := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    -- Split off the last factor `Fin.last m`.
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      Fin.sum_univ_castSucc]
    set P := ∏ i : Fin m, (A i.castSucc + B i.castSucc * x)
    set U := ∏ i : Fin m, A i.castSucc
    set V := ∏ i : Fin m, (A i.castSucc + B i.castSucc)
    have hstep := ih (fun i => A i.castSucc) (fun i => B i.castSucc)
    have hlast : (Finset.univ.filter fun i : Fin (m + 1) => i.1 < (Fin.last m).1) =
        Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
      ext i; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine Fin.lastCases (by simp) (fun j => by simp [Fin.val_castSucc]) i
    have hlast_gt : (Finset.univ.filter fun i : Fin (m + 1) => (Fin.last m).1 < i.1) = ∅ := by
      ext i; simp only [Finset.mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := i.2; simp; omega
    have hcast_lt : ∀ r : Fin m,
        (Finset.univ.filter fun i : Fin (m + 1) => i.1 < r.castSucc.1) =
        (Finset.univ.filter fun i : Fin m => i.1 < r.1).map ⟨Fin.castSucc,
          Fin.castSucc_injective m⟩ := by
      intro r; ext i
      simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine Fin.lastCases (by simp) (fun j => by simp [Fin.val_castSucc]) i
    have hcast_gt : ∀ r : Fin m,
        (Finset.univ.filter fun i : Fin (m + 1) => r.castSucc.1 < i.1) =
        insert (Fin.last m)
          ((Finset.univ.filter fun i : Fin m => r.1 < i.1).map
            ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
      intro r; ext i
      simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine Fin.lastCases (by simp [r.2]) (fun j => by
        simp [Fin.val_castSucc, Fin.castSucc_ne_last]) i
    have hsum_cast : (∑ r : Fin m,
        ((∏ i : Fin (m + 1) with i.1 < r.castSucc.1, (A i + B i)) -
          ∏ i : Fin (m + 1) with i.1 < r.castSucc.1, A i) *
        B r.castSucc * (∏ i : Fin (m + 1) with r.castSucc.1 < i.1, (A i + B i * x))) =
        (∑ r : Fin m,
          ((∏ i : Fin m with i.1 < r.1, (A i.castSucc + B i.castSucc)) -
            ∏ i : Fin m with i.1 < r.1, A i.castSucc) *
          B r.castSucc * (∏ i : Fin m with r.1 < i.1, (A i.castSucc + B i.castSucc * x))) *
        (A (Fin.last m) + B (Fin.last m) * x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hcast_lt r, hcast_gt r, Finset.prod_map, Finset.prod_map, Finset.prod_insert (by
        simp [Fin.castSucc_ne_last]), Finset.prod_map]
      simp only [Function.Embedding.coeFn_mk]
      ring
    rw [hlast, hlast_gt, Finset.prod_map, Finset.prod_map, Finset.prod_empty, mul_one, hsum_cast]
    simp only [Function.Embedding.coeFn_mk]
    have halg : P * (A (Fin.last m) + B (Fin.last m) * x) -
        (U * A (Fin.last m) + (V * (A (Fin.last m) + B (Fin.last m)) - U * A (Fin.last m)) * x) =
        (P - (U + (V - U) * x)) * (A (Fin.last m) + B (Fin.last m) * x) +
        (x ^ 2 - x) * ((V - U) * B (Fin.last m)) := by ring
    rw [halg, hstep]
    ring

/-- **Lemma 11 (`paper.md:231-237`, with `|F| > n`)**: for every field `F` with `n + 1` distinct
elements `γ : Fin (n + 1) → F`, any `ℓ : ℕ`, and any sequence `α : Fin ℓ → Fin (n + 1)`, there
exist depth-6 (`productDepth ≤ 2`) `SPFormula`s `B : Fin n → SPFormula F n` of size
`O(n³ ℓ²)` (hence `poly(n)` for `ℓ = O(log n)`) such that
`∏ᵢ e_{αᵢ}(x) = ml[∏ᵢ e_{αᵢ}(x)] + ∑ⱼ Bⱼ(x) (xⱼ² - xⱼ)`. -/
theorem lemma_11_prod_esymm_multilinearization {F : Type*} [Field F] {n ℓ : ℕ}
    (γ : Fin (n + 1) → F) (hγ : Function.Injective γ) (α : Fin ℓ → Fin (n + 1)) :
    ∃ B : Fin n → SPFormula F n,
      (∏ i : Fin ℓ, esymm (Fin n) F (α i).1) =
        ml (∏ i : Fin ℓ, esymm (Fin n) F (α i).1) +
          ∑ j : Fin n, (B j).polynomial * boolAxiom j ∧
      (∀ j : Fin n, (B j).productDepth ≤ 2) ∧
      (∀ j : Fin n, (B j).depth ≤ 6) ∧
      (∀ j : Fin n, (B j).nodeCount ≤
        2 * (n + 1) * (ℓ + 1) ^ 2 * ((n + 1) * (3 * n + 1) + 2) + 8) := by
  classical
  -- Step 1: Define the intermediate polynomials `P_k` for `0 ≤ k ≤ n`.
  -- `H_{k, s} = ∑_{d=s}^k (-1)^(d - s) * C(d, s) * prefixEsymm n k d`.
  let H_poly (k s : ℕ) : MvPolynomial (Fin n) F :=
    ∑ d ∈ Icc s k, MvPolynomial.C (((-1 : F) ^ (d - s)) * (Nat.choose d s : F)) *
      prefixEsymm n k d
  let P_poly (k : ℕ) : MvPolynomial (Fin n) F :=
    ∑ s ∈ range (k + 1), H_poly k s * ∏ i : Fin ℓ, suffixGenPoly n k s (α i).1
  -- `P_0 = ∏ i, esymm (Fin n) F (α i).1`.
  have hP0 : P_poly 0 = ∏ i : Fin ℓ, esymm (Fin n) F (α i).1 := by
    simp only [P_poly, H_poly, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      Finset.Icc_self, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, map_one,
      one_mul]
    have hpre0 : prefixEsymm (F := F) n 0 0 = 1 := by
      simp [prefixEsymm]
    rw [hpre0, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [suffixGenPoly, pow_zero, one_mul]
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun u => 0 ≤ u.1) = Finset.univ := by
      ext u; simp
    rw [hfilt]
    -- Coefficient of `T^(α i)` in `∏ u, (1 + X u * T)` is `esymm (Fin n) F (α i)`.
    have hQ : (∏ u : Fin n, (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X)) =
        ∑ t ∈ (univ : Finset (Fin n)).powerset,
          Polynomial.C (∏ u ∈ t, (X u : MvPolynomial (Fin n) F)) * Polynomial.X ^ t.card := by
      have hcomm : (∏ u : Fin n, (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X)) =
          ∏ u : Fin n, (Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X + 1) :=
        Finset.prod_congr rfl fun _ _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
    rw [hQ, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ t ∈ (univ : Finset (Fin n)).powerset,
        (Polynomial.C (∏ u ∈ t,
          (X u : MvPolynomial (Fin n) F)) * Polynomial.X ^ t.card).coeff (α i).1 =
          if t.card = (α i).1 then ∏ u ∈ t, X u else 0 := fun t _ => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : t.card = (α i).1
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt2 : ((univ : Finset (Fin n)).powerset).filter (fun t => t.card = (α i).1) =
        powersetCard (α i).1 univ := by
      ext t; simp [Finset.mem_powersetCard]
    rw [hfilt2, esymm_eq_sum_monomial]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [← Finset.prod_subset (Finset.subset_univ t)]
    · refine Finset.prod_congr rfl fun u hu => ?_
      have : (∑ v ∈ t, Finsupp.single v 1) u = 1 := by
        simp [finsupp_sum_apply, Finsupp.single_apply, hu]
      rw [this, pow_one]
    · intro u _ hu
      have : (∑ v ∈ t, Finsupp.single v 1) u = 0 := by
        simp [finsupp_sum_apply, Finsupp.single_apply, hu]
      rw [this, pow_zero]
  -- `P_n` is multilinear (since `suffixGenPoly n n s a` is a constant!).
  have hPn_ml : IsMultilinear (P_poly n) := by
    have hpre_ml : ∀ k d, IsMultilinear (prefixEsymm (F := F) n k d) := fun k d u => by
      have hprod_le : ∀ t : Finset (Fin n),
          (∏ v ∈ t, (X v : MvPolynomial (Fin n) F)).degreeOf u ≤
            ∑ v ∈ t, (X v : MvPolynomial (Fin n) F).degreeOf u := fun t => by
        induction t using Finset.cons_induction with
        | empty => simp
        | cons a s ha ihs =>
          rw [Finset.prod_cons, Finset.sum_cons]
          exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add_left ihs _)
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t _ => ?_)
      refine (hprod_le t).trans ?_
      simp_rw [degreeOf_X]
      by_cases hu : u ∈ t <;> simp [hu]
    have hsuf_n : ∀ s a, ∃ c : F, suffixGenPoly (F := F) n n s a = MvPolynomial.C c := fun s a => by
      have hempty : (Finset.univ : Finset (Fin n)).filter (fun u => n ≤ u.1) = ∅ := by
        ext u; simp only [Finset.mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := u.2; omega
      simp only [suffixGenPoly, hempty, Finset.prod_empty, mul_one]
      refine ⟨((1 + Polynomial.X : F[X]) ^ s).coeff a, ?_⟩
      have hmap : (1 + Polynomial.X : (MvPolynomial (Fin n) F)[X]) ^ s =
          Polynomial.map MvPolynomial.C ((1 + Polynomial.X : F[X]) ^ s) := by
        simp [Polynomial.map_pow, Polynomial.map_add]
      rw [hmap, Polynomial.coeff_map]
    intro u
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s _ => ?_)
    refine (degreeOf_mul_le _ _ _).trans ?_
    have hH_ml : (H_poly n s).degreeOf u ≤ 1 := by
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d _ => ?_)
      exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact hpre_ml n d u)
    have hprod_C : (∏ i : Fin ℓ, suffixGenPoly (F := F) n n s (α i).1).degreeOf u = 0 := by
      have hex : ∀ i : Fin ℓ, (suffixGenPoly (F := F) n n s (α i).1).degreeOf u = 0 := fun i => by
        obtain ⟨c, hc⟩ := hsuf_n s (α i).1
        rw [hc, degreeOf_C]
      have hle : (∏ i : Fin ℓ, suffixGenPoly (F := F) n n s (α i).1).degreeOf u ≤
          ∑ i : Fin ℓ, (suffixGenPoly (F := F) n n s (α i).1).degreeOf u := by
        induction (Finset.univ : Finset (Fin ℓ)) using Finset.cons_induction with
        | empty => simp
        | cons a t ha iht =>
          rw [Finset.prod_cons, Finset.sum_cons]
          exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add_left iht _)
      simp_rw [hex, Finset.sum_const_zero] at hle
      omega
    omega
  -- Step 2: Pascal recurrence for `H_poly (k + 1) s`.
  have hpre_step : ∀ (k : Fin n) (d : ℕ),
      prefixEsymm (F := F) n (k.1 + 1) d =
        prefixEsymm n k.1 d + (if d = 0 then 0 else X k * prefixEsymm n k.1 (d - 1)) :=
          fun k d => by
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun u => u.1 < k.1 + 1) =
        insert k ((Finset.univ : Finset (Fin n)).filter (fun u => u.1 < k.1)) := by
      ext u; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        by_cases hEq : u.1 = k.1
        · left; exact Fin.ext hEq
        · right; omega
      · rintro (rfl | hlt) <;> omega
    have hnot : k ∉ (Finset.univ : Finset (Fin n)).filter (fun u => u.1 < k.1) := by simp
    simp only [prefixEsymm, hfilt]
    cases d with
    | zero => simp
    | succ d' =>
      rw [Finset.powersetCard_succ_insert hnot, Finset.sum_union]
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        congr 1
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun t ht => ?_
          have hkt : k ∉ t := fun hk => hnot ((Finset.mem_powersetCard.1 ht).1 hk)
          rw [Finset.prod_insert hkt]
        · intro t₁ ht₁ t₂ ht₂ hEq
          have h1 : k ∉ t₁ := fun hk => hnot ((Finset.mem_powersetCard.1 ht₁).1 hk)
          have h2 : k ∉ t₂ := fun hk => hnot ((Finset.mem_powersetCard.1 ht₂).1 hk)
          have := congrArg (fun S => S.erase k) hEq
          rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 ht2
        exact hnot ((Finset.mem_powersetCard.1 ht1).1 (Finset.mem_insert_self k u))
  have hpre_gt : ∀ k d, k < d → prefixEsymm (F := F) n k d = 0 := fun k d hkd => by
    have hcard : ((Finset.univ : Finset (Fin n)).filter (fun u => u.1 < k)).card ≤ k := by
      calc ((Finset.univ : Finset (Fin n)).filter (fun u => u.1 < k)).card
          ≤ (range k).card := by
            refine Finset.card_le_card_of_injOn Fin.val (fun u hu => Finset.mem_range.2
              (Finset.mem_filter.1 hu).2) (fun _ _ _ _ h => Fin.ext h)
        _ = k := Finset.card_range k
    have hempty : powersetCard d ((Finset.univ : Finset (Fin n)).filter (fun u => u.1 < k)) = ∅ :=
      Finset.powersetCard_eq_empty.2 (by omega)
    simp [prefixEsymm, hempty]
  have hH_step : ∀ (k : Fin n) (s : ℕ), s ≤ k.1 + 1 →
      H_poly (k.1 + 1) s =
        (if s ≤ k.1 then (1 - X k) * H_poly k.1 s else 0) +
        (if s = 0 then 0 else X k * H_poly k.1 (s - 1)) := fun k s hs => by
    -- Expand `H_poly (k + 1) s` using `hpre_step` and Pascal's identity `C(d, s) = C(d-1, s) +
    -- C(d-1, s-1)`.
    conv_lhs => simp only [H_poly]
    simp_rw [hpre_step k, mul_add, Finset.sum_add_distrib]
    have hpart1 : (∑ d ∈ Icc s (k.1 + 1),
        MvPolynomial.C ((-1 : F) ^ (d - s) * (Nat.choose d s : F)) * prefixEsymm n k.1 d) =
        if s ≤ k.1 then H_poly k.1 s else 0 := by
      by_cases hsk : s ≤ k.1
      · simp only [hsk, ↓reduceIte]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_Icc.2 ⟨hs, le_rfl⟩)]
        have hlast0 : prefixEsymm (F := F) n k.1 (k.1 + 1) = 0 := hpre_gt k.1 (k.1 + 1) (by omega)
        rw [hlast0, mul_zero, add_zero]
        congr 1
        ext d; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      · simp only [hsk, ↓reduceIte]
        have hs_eq : s = k.1 + 1 := by omega
        subst hs_eq
        simp [hpre_gt k.1 (k.1 + 1) (by omega)]
    have hpart2 : (∑ d ∈ Icc s (k.1 + 1),
        MvPolynomial.C ((-1 : F) ^ (d - s) * (Nat.choose d s : F)) *
          if d = 0 then 0 else X k * prefixEsymm n k.1 (d - 1)) =
        (if s ≤ k.1 then - X k * H_poly k.1 s else 0) +
        (if s = 0 then 0 else X k * H_poly k.1 (s - 1)) := by
      -- Reindex `d' = d - 1` for `d ≥ 1`.
      have hreidx : (∑ d ∈ Icc s (k.1 + 1),
          MvPolynomial.C ((-1 : F) ^ (d - s) * (Nat.choose d s : F)) *
            if d = 0 then 0 else X k * prefixEsymm n k.1 (d - 1)) =
          X k * ∑ d' ∈ Icc (s - 1) k.1,
            (if s = 0 ∧ d' + 1 = 0 then 0
             else MvPolynomial.C ((-1 : F) ^ (d' + 1 - s) * (Nat.choose (d' + 1) s : F)) *
               prefixEsymm n k.1 d') := by
        rw [Finset.mul_sum]
        cases s with
        | zero =>
          simp only [Nat.zero_sub, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le _⟩)]
          simp only [↓reduceIte, mul_zero, zero_add]
          refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
          · intro d hd
            have ⟨hne, hI⟩ := Finset.mem_erase.1 hd
            have := Finset.mem_Icc.1 hI
            exact Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩
          · intro d₁ hd₁ d₂ hd₂ hEq
            have h1 := (Finset.mem_erase.1 hd₁).1
            have h2 := (Finset.mem_erase.1 hd₂).1
            omega
          · intro d' hd'
            have := Finset.mem_Icc.1 hd'
            refine ⟨d' + 1, Finset.mem_erase.2 ⟨Nat.succ_ne_zero _, Finset.mem_Icc.2 ⟨Nat.zero_le _,
              by omega⟩⟩, by omega⟩
          · intro d hd
            have hne := (Finset.mem_erase.1 hd).1
            simp only [hne, ↓reduceIte, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hne)]
            ring
        | succ s' =>
          simp only [Nat.succ_ne_zero, false_and, ↓reduceIte, Nat.add_sub_cancel]
          refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
          · intro d hd
            have := Finset.mem_Icc.1 hd
            exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
          · intro d₁ hd₁ d₂ hd₂ hEq
            have h1 := (Finset.mem_Icc.1 hd₁).1
            have h2 := (Finset.mem_Icc.1 hd₂).1
            omega
          · intro d' hd'
            have := Finset.mem_Icc.1 hd'
            refine ⟨d' + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
          · intro d hd
            have h1 := (Finset.mem_Icc.1 hd).1
            have hne : d ≠ 0 := by omega
            simp only [hne, ↓reduceIte, Nat.sub_add_cancel (by omega : 1 ≤ d)]
            ring
      rw [hreidx]
      cases s with
      | zero =>
        simp only [Nat.zero_le, ↓reduceIte, Nat.zero_sub, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, H_poly, Nat.sub_zero,
          neg_mul]
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [pow_succ, mul_neg, mul_one, map_neg, neg_mul]
      | succ s' =>
        simp only [Nat.succ_ne_zero, false_and, ↓reduceIte, Nat.add_sub_cancel, H_poly]
        -- Use Pascal's identity: `C(d' + 1, s' + 1) = C(d', s') + C(d', s' + 1)`.
        have hpascal : ∀ d' ∈ Icc s' k.1,
            MvPolynomial.C ((-1 : F) ^ (d' + 1 - (s' + 1)) * (Nat.choose (d' + 1) (s' + 1) : F)) *
              prefixEsymm n k.1 d' =
            MvPolynomial.C ((-1 : F) ^ (d' - s') * (Nat.choose d' s' : F)) * prefixEsymm n k.1 d' -
              if s' + 1 ≤ d' then
                MvPolynomial.C ((-1 : F) ^ (d' - (s' + 1)) * (Nat.choose d' (s' + 1) : F)) *
                  prefixEsymm n k.1 d'
              else 0 := fun d' hd' => by
          have hd'ge : s' ≤ d' := (Finset.mem_Icc.1 hd').1
          rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
          by_cases hgt : s' + 1 ≤ d'
          · simp only [hgt, ↓reduceIte]
            have hpow : (-1 : F) ^ (d' - s') = - ((-1 : F) ^ (d' - (s' + 1))) := by
              have : d' - s' = (d' - (s' + 1)) + 1 := by omega
              rw [this, pow_succ]; ring
            rw [mul_add, map_add, add_mul, sub_eq_add_neg]
            congr 1
            rw [hpow, neg_mul, map_neg, neg_mul]
          · simp only [hgt, ↓reduceIte, sub_zero]
            have hEq : d' = s' := by omega
            rw [hEq, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s')]
            simp
        rw [Finset.sum_congr rfl hpascal, Finset.sum_sub_distrib, mul_sub]
        have hsub2 : X k * ∑ d' ∈ Icc s' k.1,
            (if s' + 1 ≤ d' then
              MvPolynomial.C ((-1 : F) ^ (d' - (s' + 1)) * (Nat.choose d' (s' + 1) : F)) *
                prefixEsymm n k.1 d'
             else 0) =
            if s' + 1 ≤ k.1 then
              X k * ∑ d ∈ Icc (s' + 1) k.1,
                MvPolynomial.C ((-1 : F) ^ (d - (s' + 1)) * (Nat.choose d (s' + 1) : F)) *
                  prefixEsymm n k.1 d
            else 0 := by
          by_cases hle : s' + 1 ≤ k.1
          · simp only [hle, ↓reduceIte]
            rw [← Finset.sum_filter]
            congr 2
            ext d; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          · simp only [hle, ↓reduceIte]
            have h0 : ∑ d' ∈ Icc s' k.1,
                (if s' + 1 ≤ d' then
                  MvPolynomial.C ((-1 : F) ^ (d' - (s' + 1)) * (Nat.choose d' (s' + 1) : F)) *
                    prefixEsymm n k.1 d'
                 else 0) = 0 := Finset.sum_eq_zero fun d' hd' => by
              have := (Finset.mem_Icc.1 hd').2
              have hnot : ¬ s' + 1 ≤ d' := by omega
              simp [hnot]
            rw [h0, mul_zero]
        rw [hsub2]
        by_cases hle : s' + 1 ≤ k.1
        · simp [hle]; ring
        · simp [hle]
    rw [hpart1, hpart2]
    by_cases hsk : s ≤ k.1 <;> by_cases hs0 : s = 0 <;>
      simp only [hsk, hs0, Nat.zero_le, ↓reduceIte] <;> ring
  -- Step 3: Deduce `P_k - P_{k+1} = B_k * boolAxiom k` using `prod_linear_sub_ml`!
  let A_k (k : Fin n) (s : ℕ) (i : Fin ℓ) : MvPolynomial (Fin n) F :=
    suffixGenPoly n (k.1 + 1) s (α i).1
  let B_k (k : Fin n) (s : ℕ) (i : Fin ℓ) : MvPolynomial (Fin n) F :=
    if (α i).1 = 0 then 0 else suffixGenPoly n (k.1 + 1) s ((α i).1 - 1)
  let B_poly (k : Fin n) : MvPolynomial (Fin n) F :=
    ∑ s ∈ range (k.1 + 1), H_poly k.1 s *
      ∑ r : Fin ℓ,
        ((∏ i : Fin ℓ with i.1 < r.1, (A_k k s i + B_k k s i)) -
          ∏ i : Fin ℓ with i.1 < r.1, A_k k s i) *
        B_k k s r * (∏ i : Fin ℓ with r.1 < i.1, (A_k k s i + B_k k s i * X k))
  have hP_step : ∀ k : Fin n,
      P_poly k.1 - P_poly (k.1 + 1) = B_poly k * boolAxiom k := fun k => by
    -- Compute `P_{k+1}` via `hH_step` and `suffixGenPoly_add_shift`.
    have hPnext : P_poly (k.1 + 1) =
        ∑ s ∈ range (k.1 + 1), H_poly k.1 s *
          ((∏ i : Fin ℓ, A_k k s i) +
            ((∏ i : Fin ℓ, (A_k k s i + B_k k s i)) - ∏ i : Fin ℓ, A_k k s i) * X k) := by
      simp only [P_poly]
      have hterm : ∀ s ∈ range (k.1 + 2),
          H_poly (k.1 + 1) s * ∏ i : Fin ℓ, suffixGenPoly n (k.1 + 1) s (α i).1 =
          (if s ≤ k.1 then (1 - X k) * H_poly k.1 s *
            ∏ i : Fin ℓ, suffixGenPoly n (k.1 + 1) s (α i).1 else 0) +
          (if s = 0 then 0 else X k * H_poly k.1 (s - 1) *
            ∏ i : Fin ℓ, suffixGenPoly n (k.1 + 1) s (α i).1) := fun s hs => by
        rw [hH_step k s (by have := Finset.mem_range.1 hs; omega), add_mul]
        congr 1 <;> split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have h1 : (∑ s ∈ range (k.1 + 2),
          if s ≤ k.1 then (1 - X k) * H_poly k.1 s *
            ∏ i : Fin ℓ, suffixGenPoly n (k.1 + 1) s (α i).1 else 0) =
          ∑ s ∈ range (k.1 + 1), (1 - X k) * H_poly k.1 s * ∏ i : Fin ℓ, A_k k s i := by
        rw [Finset.sum_range_succ]
        have hnot : ¬ k.1 + 1 ≤ k.1 := by omega
        simp only [hnot, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun s hs => by
          have hsl : s ≤ k.1 := by have := Finset.mem_range.1 hs; omega
          simp [hsl, A_k]
      have h2 : (∑ s ∈ range (k.1 + 2),
          if s = 0 then 0 else X k * H_poly k.1 (s - 1) *
            ∏ i : Fin ℓ, suffixGenPoly n (k.1 + 1) s (α i).1) =
          ∑ s ∈ range (k.1 + 1), X k * H_poly k.1 s * ∏ i : Fin ℓ, (A_k k s i + B_k k s i) := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        congr 1
        refine Finset.prod_congr rfl fun i _ => (suffixGenPoly_add_shift (k.1 + 1) s (α i).1).symm
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hPnext]
    simp only [P_poly, B_poly, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hprod_eq : (∏ i : Fin ℓ, suffixGenPoly (F := F) n k.1 s (α i).1) =
        ∏ i : Fin ℓ, (A_k k s i + B_k k s i * X k) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [suffixGenPoly_step k s (α i).1]
      simp only [A_k, B_k]
      split_ifs <;> ring
    rw [hprod_eq, ← mul_sub, prod_linear_sub_ml (A_k k s) (B_k k s) (X k)]
    simp only [boolAxiom]; ring
  -- Telescoping sum over `k = 0, …, n - 1`: `P_0 - P_n = ∑ k, B_poly k * boolAxiom k`.
  have htele_P : P_poly 0 - P_poly n = ∑ k : Fin n, B_poly k * boolAxiom k := by
    have hsum : ∑ k : Fin n, B_poly k * boolAxiom k =
        ∑ j ∈ range n, (P_poly j - P_poly (j + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => P_poly j - P_poly (j + 1))]
      exact Finset.sum_congr rfl fun k _ => (hP_step k).symm
    rw [hsum]
    exact (Finset.sum_range_sub' P_poly n).symm
  -- Identify `P_n = ml (P_0)`.
  have hPn_eq_ml : P_poly n = ml (∏ i : Fin ℓ, esymm (Fin n) F (α i).1) := by
    refine eq_ml_of_isMultilinear hPn_ml fun a => ?_
    have hdiff := congrArg (MvPolynomial.eval (bitPoint a)) htele_P
    rw [hP0, map_sub] at hdiff
    conv at hdiff => rhs; rw [map_sum]
    have h0 : ∑ k : Fin n, MvPolynomial.eval (bitPoint a) (B_poly k * boolAxiom k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [map_mul, eval_boolAxiom, mul_zero]
    rw [h0, sub_eq_zero] at hdiff
    exact hdiff.symm
  -- Step 4: Construct Ben-Or ΣΠΣ formulas (`productDepth ≤ 1`, `depth ≤ 4`) for `H_poly`, `A_k`,
  -- `B_k`, `A_k + B_k`, `A_k + B_k * X k`!
  -- General Ben-Or interpolation formula for ANY coefficient `coeff a [(1 + T)^s * ∏_{u ∈ S} (1 +
  -- X_u T)]` with `s + |S| ≤ n`!
  have hbenOr_gen : ∀ (S : Finset (Fin n)) (s a : ℕ), s + S.card ≤ n →
      ∃ Ψ : SPFormula F n,
        Ψ.polynomial = ((1 + Polynomial.X : (MvPolynomial (Fin n) F)[X]) ^ s *
          ∏ u ∈ S, (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X)).coeff a ∧
        Ψ.productDepth ≤ 1 ∧ Ψ.depth ≤ 4 ∧
        Ψ.nodeCount ≤ (n + 1) * (3 * n + 1) + 1 := by
    intro S s a hdeg_le
    let Q : (MvPolynomial (Fin n) F)[X] :=
      (1 + Polynomial.X) ^ s * ∏ u ∈ S, (1 +
        Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X)
    have hQdeg : Q.natDegree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h1 : ((1 + Polynomial.X : (MvPolynomial (Fin n) F)[X]) ^ s).natDegree ≤ s :=
        (Polynomial.natDegree_pow_le).trans (by
          have : (1 + Polynomial.X : (MvPolynomial (Fin n) F)[X]).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
          nlinarith)
      have h2 : (∏ u ∈ S, (1 +
        Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X)).natDegree ≤ S.card := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        calc ∑ u ∈ S, (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X).natDegree
            ≤ ∑ _u ∈ S, 1 :=
              Finset.sum_le_sum
                (f := fun u => (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) *
                  Polynomial.X).natDegree)
                fun u _ =>
                  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
                    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
          _ = S.card := by simp
      have hle : Q.natDegree ≤ s + S.card :=
        (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)
      omega
    have hlag := Lagrange.coeff_eq_sum_coeff_basis_smul_eval
      (K := F) (R := MvPolynomial (Fin n) F) (s := univ) (v := γ) hγ.injOn hQdeg a
    let Slist := S.toList
    have hSlen : Slist.length = S.card := Finset.length_toList S
    let coeffVal (i : Fin (n + 1)) : F :=
      (Lagrange.basis univ γ i).coeff a * (1 + γ i) ^ s
    let prodF (i : Fin (n + 1)) : SPFormula F n :=
      SPFormula.mul fun t : Fin Slist.length =>
        SPFormula.affineInput (fun _ : Fin 1 => Slist[t]) (fun _ => γ i) (fun _ => 1) 0
    let Ψ : SPFormula F n := SPFormula.add coeffVal prodF
    refine ⟨Ψ, ?_, ?_, ?_, ?_⟩
    · rw [hlag]
      simp only [Ψ, prodF, coeffVal, SPFormula.polynomial_add, SPFormula.polynomial_mul,
        SPFormula.polynomial_affineInput, map_one, Algebra.smul_def, algebraMap_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_C]
      have hprod_list : (∏ t : Fin Slist.length, (MvPolynomial.C (γ i) * X Slist[t] + 1)) =
          ∏ u ∈ S, (1 + X u * MvPolynomial.C (γ i)) := by
        rw [prod_fin_getElem Slist (fun u => MvPolynomial.C (γ i) * X u + 1),
          ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
        exact Finset.prod_congr rfl fun u _ => by ring
      rw [hprod_list, map_mul, map_pow, map_add, map_one]
      ring
    · simp only [Ψ, prodF, SPFormula.productDepth_add, SPFormula.productDepth_mul,
        SPFormula.productDepth_affineInput]
      refine Finset.sup_le fun i _ => ?_
      exact Nat.succ_le_succ (Finset.sup_le fun _ _ => le_rfl)
    · have haff : ∀ i (t : Fin Slist.length),
          (SPFormula.affineInput (fun _ : Fin 1 => Slist[t]) (fun _ => γ i) (fun _ => 1) 0).depth ≤
            2 := fun i t => by
        simp only [SPFormula.affineInput, SPFormula.add, Formula.depth_gate]
        exact Nat.succ_le_succ (Finset.sup_le fun j _ => by
          fin_cases j
          · simp [Formula.depth_input]
          · simp [SPFormula.const, Formula.depth_gate])
      have hprod : ∀ i, (prodF i).depth ≤ 3 := fun i => by
        simp only [prodF, SPFormula.mul, Formula.depth_gate]
        exact Nat.succ_le_succ (Finset.sup_le fun t _ => haff i t)
      simp only [Ψ, SPFormula.add, Formula.depth_gate]
      exact Nat.succ_le_succ (Finset.sup_le fun i _ => hprod i)
    · simp only [Ψ, prodF, SPFormula.add, SPFormula.mul, Formula.nodeCount_gate,
        SPFormula.nodeCount_affineInput, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, hSlen]
      have hSle : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
      change (n + 1) * (S.card * 3 + 1) + 1 ≤ (n + 1) * (3 * n + 1) + 1
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
  -- Also build a single Ben-Or ΣΠΣ formula for ANY linear combination `∑ d ∈ Icc s k, c_d *
  -- prefixEsymm n k d`!
  have hbenOr_H : ∀ (k : Fin n) (s : ℕ),
      ∃ Ψ : SPFormula F n,
        Ψ.polynomial = H_poly k.1 s ∧
        Ψ.productDepth ≤ 1 ∧ Ψ.depth ≤ 4 ∧
        Ψ.nodeCount ≤ (n + 1) * (3 * n + 1) + 1 := by
    intro k s
    let S : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun u => u.1 < k.1)
    let Q : (MvPolynomial (Fin n) F)[X] :=
      ∏ u ∈ S, (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X)
    have hQdeg : Q.natDegree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have hle : Q.natDegree ≤ S.card := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        calc ∑ u ∈ S, (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X).natDegree
            ≤ ∑ _u ∈ S, 1 :=
              Finset.sum_le_sum
                (f := fun u => (1 + Polynomial.C (X u : MvPolynomial (Fin n) F) *
                  Polynomial.X).natDegree)
                fun u _ =>
                  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
                    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
          _ = S.card := by simp
      have hSle : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
      omega
    have hQcoeff : ∀ d, Q.coeff d = prefixEsymm n k.1 d := fun d => by
      have hQ : Q = ∑ t ∈ S.powerset,
          Polynomial.C (∏ u ∈ t, (X u : MvPolynomial (Fin n) F)) * Polynomial.X ^ t.card := by
        have hcomm : Q = ∏ u ∈ S,
            (Polynomial.C (X u : MvPolynomial (Fin n) F) * Polynomial.X + 1) :=
          Finset.prod_congr rfl fun _ _ => add_comm _ _
        rw [hcomm, Finset.prod_add]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
      rw [hQ, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      have hterm : ∀ t ∈ S.powerset,
          (Polynomial.C (∏ u ∈ t, (X u : MvPolynomial (Fin n) F)) * Polynomial.X ^ t.card).coeff d =
            if t.card = d then ∏ u ∈ t, X u else 0 := fun t _ => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h : t.card = d
        · simp [h]
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : S.powerset.filter (fun t => t.card = d) = powersetCard d S := by
        ext t; simp [Finset.mem_powersetCard]
      rw [hfilt]; rfl
    let Slist := S.toList
    have hSlen : Slist.length = S.card := Finset.length_toList S
    let cVal (i : Fin (n + 1)) : F :=
      ∑ d ∈ Icc s k.1, ((-1 : F) ^ (d - s) * (Nat.choose d s : F)) *
        (Lagrange.basis univ γ i).coeff d
    let prodF (i : Fin (n + 1)) : SPFormula F n :=
      SPFormula.mul fun t : Fin Slist.length =>
        SPFormula.affineInput (fun _ : Fin 1 => Slist[t]) (fun _ => γ i) (fun _ => 1) 0
    let Ψ : SPFormula F n := SPFormula.add cVal prodF
    refine ⟨Ψ, ?_, ?_, ?_, ?_⟩
    · simp only [Ψ, prodF, cVal, SPFormula.polynomial_add, SPFormula.polynomial_mul,
        SPFormula.polynomial_affineInput, map_one, map_sum, map_mul, Finset.sum_mul, H_poly]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← hQcoeff d, Lagrange.coeff_eq_sum_coeff_basis_smul_eval
        (K := F) (R := MvPolynomial (Fin n) F) (s := univ) (v := γ) hγ.injOn hQdeg d,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Algebra.smul_def, algebraMap_eq]
      have hprod_list : (∏ t : Fin Slist.length, (MvPolynomial.C (γ i) * X Slist[t] + 1)) =
          ∏ u ∈ S, (1 + X u * MvPolynomial.C (γ i)) := by
        rw [prod_fin_getElem Slist (fun u => MvPolynomial.C (γ i) * X u + 1),
          ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
        exact Finset.prod_congr rfl fun u _ => by ring
      rw [hprod_list]; ring
    · simp only [Ψ, prodF, SPFormula.productDepth_add, SPFormula.productDepth_mul,
        SPFormula.productDepth_affineInput]
      refine Finset.sup_le fun i _ => ?_
      exact Nat.succ_le_succ (Finset.sup_le fun _ _ => le_rfl)
    · have haff : ∀ i (t : Fin Slist.length),
          (SPFormula.affineInput (fun _ : Fin 1 => Slist[t]) (fun _ => γ i) (fun _ => 1) 0).depth ≤
            2 := fun i t => by
        simp only [SPFormula.affineInput, SPFormula.add, Formula.depth_gate]
        exact Nat.succ_le_succ (Finset.sup_le fun j _ => by
          fin_cases j
          · simp [Formula.depth_input]
          · simp [SPFormula.const, Formula.depth_gate])
      have hprod : ∀ i, (prodF i).depth ≤ 3 := fun i => by
        simp only [prodF, SPFormula.mul, Formula.depth_gate]
        exact Nat.succ_le_succ (Finset.sup_le fun t _ => haff i t)
      simp only [Ψ, SPFormula.add, Formula.depth_gate]
      exact Nat.succ_le_succ (Finset.sup_le fun i _ => hprod i)
    · simp only [Ψ, prodF, SPFormula.add, SPFormula.mul, Formula.nodeCount_gate,
        SPFormula.nodeCount_affineInput, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, hSlen]
      have hSle : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
      change (n + 1) * (S.card * 3 + 1) + 1 ≤ (n + 1) * (3 * n + 1) + 1
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
  -- Assemble `B_formula k` for each `k : Fin n` using `hbenOr_H` and `hbenOr_gen`!
  have hbuild_k : ∀ k : Fin n, ∃ Φ : SPFormula F n,
      Φ.polynomial = B_poly k ∧ Φ.productDepth ≤ 2 ∧ Φ.depth ≤ 6 ∧
      Φ.nodeCount ≤ 2 * (n + 1) * (ℓ + 1) ^ 2 * ((n + 1) * (3 * n + 1) + 2) + 8 := by
    intro k
    have hcard_ge : ∀ t ≤ n, ((Finset.univ : Finset (Fin n)).filter (fun u => t ≤ u.1)).card =
      n - t := by
      intro t ht
      refine (Finset.card_bij (s := (Finset.univ : Finset (Fin n)).filter (fun u => t ≤ u.1))
        (t := (Finset.univ : Finset (Fin (n - t))))
        (fun u hu => ⟨u.1 - t, by have := (Finset.mem_filter.1 hu).2; have := u.2; omega⟩)
        (fun _ _ => mem_univ _)
        (fun u₁ hu₁ u₂ hu₂ h => Fin.ext (by
          have h1 := (Finset.mem_filter.1 hu₁).2
          have h2 := (Finset.mem_filter.1 hu₂).2
          have hv : u₁.1 - t = u₂.1 - t := congrArg Fin.val h
          omega))
        (fun j _ => ⟨⟨t + j.1, by have := j.2; omega⟩,
          Finset.mem_filter.2 ⟨mem_univ _, Nat.le_add_right t j.1⟩,
          by ext; simp⟩)).trans (by simp)
    -- Extract the Ben-Or formulas for every `(s : Fin (k.1 + 1))` and `i : Fin ℓ`.
    let Hf (s : Fin (k.1 + 1)) : SPFormula F n := Classical.choose (hbenOr_H k s.1)
    have hHf : ∀ s, (Hf s).polynomial = H_poly k.1 s.1 ∧ (Hf s).productDepth ≤ 1 ∧
        (Hf s).depth ≤ 4 ∧ (Hf s).nodeCount ≤ (n + 1) * (3 * n + 1) + 1 :=
      fun s => Classical.choose_spec (hbenOr_H k s.1)
    let Af (s : Fin (k.1 + 1)) (i : Fin ℓ) : SPFormula F n :=
      Classical.choose (hbenOr_gen ((Finset.univ : Finset (Fin n)).filter (fun u => k.1 + 1 ≤ u.1))
        s.1 (α i).1 (by have := s.2; have := k.2; rw [hcard_ge (k.1 + 1) k.2]; omega))
    have hAf : ∀ s i, (Af s i).polynomial = A_k k s.1 i ∧ (Af s i).productDepth ≤ 1 ∧
        (Af s i).depth ≤ 4 ∧ (Af s i).nodeCount ≤ (n + 1) * (3 * n + 1) + 1 := fun s i =>
      Classical.choose_spec (hbenOr_gen _ s.1 (α i).1
        (by have := s.2; have := k.2; rw [hcard_ge (k.1 + 1) k.2]; omega))
    let ABf (s : Fin (k.1 + 1)) (i : Fin ℓ) : SPFormula F n :=
      Classical.choose (hbenOr_gen ((Finset.univ : Finset (Fin n)).filter (fun u => k.1 + 1 ≤ u.1))
        (s.1 + 1) (α i).1 (by have := s.2; have := k.2; rw [hcard_ge (k.1 + 1) k.2]; omega))
    have hABf : ∀ s i, (ABf s i).polynomial = A_k k s.1 i + B_k k s.1 i ∧
      (ABf s i).productDepth ≤ 1 ∧
        (ABf s i).depth ≤ 4 ∧ (ABf s i).nodeCount ≤ (n + 1) * (3 * n + 1) + 1 := fun s i => by
      have h := Classical.choose_spec (hbenOr_gen
        ((Finset.univ : Finset (Fin n)).filter (fun u => k.1 + 1 ≤ u.1))
        (s.1 + 1) (α i).1 (by have := s.2; have := k.2; rw [hcard_ge (k.1 + 1) k.2]; omega))
      refine ⟨h.1.trans (suffixGenPoly_add_shift (k.1 + 1) s.1 (α i).1).symm, h.2⟩
    let Bf (s : Fin (k.1 + 1)) (i : Fin ℓ) : SPFormula F n :=
      if (α i).1 = 0 then SPFormula.zero
      else Classical.choose (hbenOr_gen
        ((Finset.univ : Finset (Fin n)).filter (fun u => k.1 + 1 ≤ u.1))
        s.1 ((α i).1 - 1) (by have := s.2; have := k.2; rw [hcard_ge (k.1 + 1) k.2]; omega))
    have hBf : ∀ s i, (Bf s i).polynomial = B_k k s.1 i ∧ (Bf s i).productDepth ≤ 1 ∧
        (Bf s i).depth ≤ 4 ∧ (Bf s i).nodeCount ≤ (n + 1) * (3 * n + 1) + 1 := fun s i => by
      simp only [Bf, B_k]
      split_ifs with h0
      · simp [SPFormula.zero, Formula.depth_gate]
      · exact Classical.choose_spec (hbenOr_gen _ s.1 ((α i).1 - 1)
          (by have := s.2; have := k.2; rw [hcard_ge (k.1 + 1) k.2]; omega))
    let Ckf (s : Fin (k.1 + 1)) (i : Fin ℓ) : SPFormula F n :=
      Classical.choose (hbenOr_gen ((Finset.univ : Finset (Fin n)).filter (fun u => k.1 ≤ u.1))
        s.1 (α i).1 (by have := s.2; have := k.2; rw [hcard_ge k.1 (by omega)]; omega))
    have hCkf : ∀ s i, (Ckf s i).polynomial = A_k k s.1 i + B_k k s.1 i * X k ∧
        (Ckf s i).productDepth ≤ 1 ∧ (Ckf s i).depth ≤ 4 ∧
        (Ckf s i).nodeCount ≤ (n + 1) * (3 * n + 1) + 1 := fun s i => by
      have h := Classical.choose_spec (hbenOr_gen
        ((Finset.univ : Finset (Fin n)).filter (fun u => k.1 ≤ u.1))
        s.1 (α i).1 (by have := s.2; have := k.2; rw [hcard_ge k.1 (by omega)]; omega))
      refine ⟨h.1.trans ?_, h.2⟩
      change suffixGenPoly (F := F) n k.1 s.1 (α i).1 = _
      rw [suffixGenPoly_step k s.1 (α i).1]
      simp only [A_k, B_k]; split_ifs <;> ring
    -- Build the two `Π`-terms for each `(s, r)` pair (`productDepth ≤ 2`, `depth ≤ 5`).
    let termPos (s : Fin (k.1 + 1)) (r : Fin ℓ) : SPFormula F n :=
      SPFormula.mul (m := ℓ + 1) (Fin.lastCases (Hf s) fun i =>
        if i.1 < r.1 then ABf s i
        else if i = r then Bf s i
        else Ckf s i)
    let termNeg (s : Fin (k.1 + 1)) (r : Fin ℓ) : SPFormula F n :=
      SPFormula.mul (m := ℓ + 1) (Fin.lastCases (Hf s) fun i =>
        if i.1 < r.1 then Af s i
        else if i = r then Bf s i
        else Ckf s i)
    have hterm_diff : ∀ s r,
        (termPos s r).polynomial - (termNeg s r).polynomial =
          H_poly k.1 s.1 * (((∏ i : Fin ℓ with i.1 < r.1, (A_k k s.1 i + B_k k s.1 i)) -
            ∏ i : Fin ℓ with i.1 < r.1, A_k k s.1 i) *
            B_k k s.1 r * (∏ i : Fin ℓ with r.1 < i.1, (A_k k s.1 i + B_k k s.1 i * X k))) := by
      intro s r
      have hsplit_prod : ∀ (g : Fin ℓ → MvPolynomial (Fin n) F),
          (∏ i : Fin ℓ, g i) =
            (∏ i : Fin ℓ with i.1 < r.1, g i) * g r * (∏ i : Fin ℓ with r.1 < i.1, g i) :=
              fun g => by
        rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p :=
          fun i : Fin ℓ => i.1 < r.1)]
        have hge : (Finset.univ.filter fun i : Fin ℓ => ¬ i.1 < r.1) =
            insert r (Finset.univ.filter fun i : Fin ℓ => r.1 < i.1) := by
          ext i; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; by_cases hEq : i = r
            · left; exact hEq
            · right; exact lt_of_le_of_ne (not_lt.1 h) (fun h' => hEq (Fin.ext h'.symm))
          · rintro (rfl | hlt) <;> omega
        rw [hge, Finset.prod_insert (by simp), mul_assoc]
      simp only [termPos, termNeg, SPFormula.polynomial_mul, Fin.prod_univ_castSucc,
        Fin.lastCases_last, Fin.lastCases_castSucc, (hHf s).1]
      rw [hsplit_prod, hsplit_prod]
      have hlt_pos : (∏ i : Fin ℓ with i.1 < r.1,
          (if i.1 < r.1 then ABf s i else if i = r then Bf s i else Ckf s i).polynomial) =
          ∏ i : Fin ℓ with i.1 < r.1, (A_k k s.1 i + B_k k s.1 i) :=
        Finset.prod_congr rfl fun i hi => by
          have h := (Finset.mem_filter.1 hi).2
          simp only [h, ↓reduceIte, (hABf s i).1]
      have hlt_neg : (∏ i : Fin ℓ with i.1 < r.1,
          (if i.1 < r.1 then Af s i else if i = r then Bf s i else Ckf s i).polynomial) =
          ∏ i : Fin ℓ with i.1 < r.1, A_k k s.1 i :=
        Finset.prod_congr rfl fun i hi => by
          have h := (Finset.mem_filter.1 hi).2
          simp only [h, ↓reduceIte, (hAf s i).1]
      have hgt_pos : (∏ i : Fin ℓ with r.1 < i.1,
          (if i.1 < r.1 then ABf s i else if i = r then Bf s i else Ckf s i).polynomial) =
          ∏ i : Fin ℓ with r.1 < i.1, (A_k k s.1 i + B_k k s.1 i * X k) :=
        Finset.prod_congr rfl fun i hi => by
          have h := (Finset.mem_filter.1 hi).2
          have h1 : ¬ i.1 < r.1 := by omega
          have h2 : i ≠ r := fun hEq => by subst hEq; omega
          simp only [h1, h2, ↓reduceIte, (hCkf s i).1]
      have hgt_neg : (∏ i : Fin ℓ with r.1 < i.1,
          (if i.1 < r.1 then Af s i else if i = r then Bf s i else Ckf s i).polynomial) =
          ∏ i : Fin ℓ with r.1 < i.1, (A_k k s.1 i + B_k k s.1 i * X k) :=
        Finset.prod_congr rfl fun i hi => by
          have h := (Finset.mem_filter.1 hi).2
          have h1 : ¬ i.1 < r.1 := by omega
          have h2 : i ≠ r := fun hEq => by subst hEq; omega
          simp only [h1, h2, ↓reduceIte, (hCkf s i).1]
      rw [hlt_pos, hlt_neg, hgt_pos, hgt_neg]
      simp only [lt_irrefl, ↓reduceIte, (hBf s r).1]
      ring
    -- Top-level sum over `Fin ((k.1 + 1) * ℓ) ⊕ Fin ((k.1 + 1) * ℓ)` (`Fin (2 * ((k.1 + 1) * ℓ))`).
    let idxEquiv := finProdFinEquiv (m := k.1 + 1) (n := ℓ)
    let M := (k.1 + 1) * ℓ
    let Φ : SPFormula F n :=
      SPFormula.add (m := M + M)
        (Fin.addCases (fun _ => (1 : F)) (fun _ => (-1 : F)))
        (Fin.addCases
          (fun p => termPos (idxEquiv.symm p).1 (idxEquiv.symm p).2)
          (fun p => termNeg (idxEquiv.symm p).1 (idxEquiv.symm p).2))
    refine ⟨Φ, ?_, ?_, ?_, ?_⟩
    · rw [SPFormula.polynomial_add, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, map_one, one_mul, map_neg, neg_mul,
        Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      rw [Fintype.sum_equiv idxEquiv.symm _
        (fun pair : Fin (k.1 + 1) × Fin ℓ =>
          (termPos pair.1 pair.2).polynomial - (termNeg pair.1 pair.2).polynomial) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [hterm_diff, ← Finset.mul_sum]
      dsimp only [B_poly]
      exact Fin.sum_univ_eq_sum_range (fun s => H_poly k.1 s *
        ∑ r : Fin ℓ,
          ((∏ i : Fin ℓ with i.1 < r.1, (A_k k s i + B_k k s i)) -
            ∏ i : Fin ℓ with i.1 < r.1, A_k k s i) *
          B_k k s r * (∏ i : Fin ℓ with r.1 < i.1, (A_k k s i + B_k k s i * X k))) (k.1 + 1)
    · rw [SPFormula.productDepth_add]
      refine Finset.sup_le fun t _ => ?_
      cases t using Fin.addCases with
      | left p =>
        rw [Fin.addCases_left, SPFormula.productDepth_mul]
        refine Nat.succ_le_succ (Finset.sup_le fun i _ => ?_)
        cases i using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact (hHf _).2.1
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          split_ifs; exacts [(hABf _ _).2.1, (hBf _ _).2.1, (hCkf _ _).2.1]
      | right p =>
        rw [Fin.addCases_right, SPFormula.productDepth_mul]
        refine Nat.succ_le_succ (Finset.sup_le fun i _ => ?_)
        cases i using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact (hHf _).2.1
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          split_ifs; exacts [(hAf _ _).2.1, (hBf _ _).2.1, (hCkf _ _).2.1]
    · simp only [Φ, SPFormula.add, Formula.depth_gate]
      refine Nat.succ_le_succ (Finset.sup_le fun t _ => ?_)
      cases t using Fin.addCases with
      | left p =>
        simp only [Fin.addCases_left, termPos, SPFormula.mul, Formula.depth_gate]
        refine Nat.succ_le_succ (Finset.sup_le fun i _ => ?_)
        cases i using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact (hHf _).2.2.1
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          split_ifs; exacts [(hABf _ _).2.2.1, (hBf _ _).2.2.1, (hCkf _ _).2.2.1]
      | right p =>
        simp only [Fin.addCases_right, termNeg, SPFormula.mul, Formula.depth_gate]
        refine Nat.succ_le_succ (Finset.sup_le fun i _ => ?_)
        cases i using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact (hHf _).2.2.1
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          split_ifs; exacts [(hAf _ _).2.2.1, (hBf _ _).2.2.1, (hCkf _ _).2.2.1]
    · simp only [Φ, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right]
      have htp : ∀ s r, (termPos s r).nodeCount ≤ (ℓ + 1) * ((n + 1) * (3 * n + 1) + 1) + 1 :=
        fun s r => by
        simp only [termPos, SPFormula.mul, Formula.nodeCount_gate]
        calc _ ≤ ∑ _i : Fin (ℓ + 1), ((n + 1) * (3 * n + 1) + 1) + 1 := by
              refine Nat.add_le_add_right (Finset.sum_le_sum fun i _ => ?_) 1
              cases i using Fin.lastCases with
              | last => simp only [Fin.lastCases_last]; exact (hHf _).2.2.2
              | cast j =>
                simp only [Fin.lastCases_castSucc]
                split_ifs; exacts [(hABf _ _).2.2.2, (hBf _ _).2.2.2, (hCkf _ _).2.2.2]
          _ = (ℓ + 1) * ((n + 1) * (3 * n + 1) + 1) + 1 := by simp
      have htn : ∀ s r, (termNeg s r).nodeCount ≤ (ℓ + 1) * ((n + 1) * (3 * n + 1) + 1) + 1 :=
        fun s r => by
        simp only [termNeg, SPFormula.mul, Formula.nodeCount_gate]
        calc _ ≤ ∑ _i : Fin (ℓ + 1), ((n + 1) * (3 * n + 1) + 1) + 1 := by
              refine Nat.add_le_add_right (Finset.sum_le_sum fun i _ => ?_) 1
              cases i using Fin.lastCases with
              | last => simp only [Fin.lastCases_last]; exact (hHf _).2.2.2
              | cast j =>
                simp only [Fin.lastCases_castSucc]
                split_ifs; exacts [(hAf _ _).2.2.2, (hBf _ _).2.2.2, (hCkf _ _).2.2.2]
          _ = (ℓ + 1) * ((n + 1) * (3 * n + 1) + 1) + 1 := by simp
      have hMle : M ≤ (n + 1) * (ℓ + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ ℓ)
      set C0 := (n + 1) * (3 * n + 1) + 1
      have h1 : ∑ p : Fin M, (termPos (idxEquiv.symm p).1 (idxEquiv.symm p).2).nodeCount ≤
          M * ((ℓ + 1) * C0 + 1) := by
        calc _ ≤ ∑ _p : Fin M, ((ℓ + 1) * C0 + 1) := Finset.sum_le_sum fun _ _ => htp _ _
          _ = M * ((ℓ + 1) * C0 + 1) := by simp
      have h2 : ∑ p : Fin M, (termNeg (idxEquiv.symm p).1 (idxEquiv.symm p).2).nodeCount ≤
          M * ((ℓ + 1) * C0 + 1) := by
        calc _ ≤ ∑ _p : Fin M, ((ℓ + 1) * C0 + 1) := Finset.sum_le_sum fun _ _ => htn _ _
          _ = M * ((ℓ + 1) * C0 + 1) := by simp
      have h3 : (ℓ + 1) * C0 + 1 ≤ (ℓ + 1) * (C0 + 1) := by nlinarith
      have hM3 : M * ((ℓ + 1) * C0 + 1) ≤ M * ((ℓ + 1) * (C0 + 1)) := Nat.mul_le_mul_left M h3
      have h4 : M * ((ℓ + 1) * (C0 + 1)) ≤ (n + 1) * (ℓ + 1) ^ 2 * (C0 + 1) := by
        calc M * ((ℓ + 1) * (C0 + 1)) ≤ ((n + 1) * (ℓ + 1)) * ((ℓ + 1) * (C0 + 1)) :=
              Nat.mul_le_mul_right _ hMle
          _ = (n + 1) * (ℓ + 1) ^ 2 * (C0 + 1) := by ring
      have h5 : C0 + 1 = (n + 1) * (3 * n + 1) + 2 := by omega
      rw [h5] at hM3 h4
      have h2eq : 2 * (n + 1) * (ℓ + 1) ^ 2 * ((n + 1) * (3 * n + 1) + 2) =
          2 * ((n + 1) * (ℓ + 1) ^ 2 * ((n + 1) * (3 * n + 1) + 2)) := by ring
      omega
  choose B hBpoly hBpd hBdepth hBnodes using hbuild_k
  refine ⟨B, ?_, hBpd, hBdepth, hBnodes⟩
  have hsum_eq : ∑ j : Fin n, (B j).polynomial * boolAxiom j = P_poly 0 - P_poly n := by
    rw [htele_P]
    exact Finset.sum_congr rfl fun j _ => by rw [hBpoly j]
  rw [hsum_eq, hP0, ← hPn_eq_ml]
  ring


end Papers.lipics_icalp_2025_22
