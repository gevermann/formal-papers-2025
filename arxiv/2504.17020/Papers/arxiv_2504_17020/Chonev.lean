module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17020.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chonev's Trick for Rewriting Multivariate Rational Polynomials

This module formalizes Lemma 1 (`lem:chonev`, `main.tex:434–477`, Chonev's trick from
Chonev [RP 2019, Remark 1]) of `arXiv:2504.17020`:

Every polynomial `f ∈ ℚ[x₁, …, xₘ]` can be rewritten as
`f = N * (c / d + ∑ i : Fin T, (a i / b i) * Q i)` where `c : ℤ`, `d, N : ℕ_{>0}`,
`a i, b i : ℕ_{>0}`, `|c| / d + ∑ a i / b i ≤ 1`, each `Q i` is a product of at most `deg(f)`
factors from `{x_r, 1 - x_r}`, `T ≤ |supp(f)| * deg(f)`, and the binary bit-lengths of
`N, |c|, d, a i, b i` are `O(‖f‖)` (specifically `≤ 4 * polyRepSize f`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial

/-! ### Chonev Literals and Telescoping Identity -/

/-- Evaluate a Chonev literal `(i, b)` as `X i` when `b = true` and `1 - X i` when `b = false`. -/
noncomputable def chonevLitEval {m : ℕ} : Fin m × Bool → MvPolynomial (Fin m) ℚ
  | (i, true) => X i
  | (i, false) => 1 - X i

/-- Product of a list of Chonev literals from `⋃_{i=1}^m {x_i, 1 - x_i}`. -/
noncomputable def chonevProd {m : ℕ} (l : List (Fin m × Bool)) : MvPolynomial (Fin m) ℚ :=
  (l.map chonevLitEval).prod

@[simp] theorem chonevProd_nil {m : ℕ} : chonevProd ([] : List (Fin m × Bool)) = 1 := by
  simp [chonevProd]

@[simp] theorem chonevProd_cons {m : ℕ} (a : Fin m × Bool) (l : List (Fin m × Bool)) :
    chonevProd (a :: l) = chonevLitEval a * chonevProd l := by
  simp [chonevProd]

/-- Chonev's telescoping list of positive literal products for a variable list `[z₁, …, z_k]`:
`[(1 - z₁) z₂ ⋯ z_k, (1 - z₂) z₃ ⋯ z_k, …, (1 - z_k)]` (`main.tex:446–448`). -/
def chonevNegTerms {m : ℕ} : List (Fin m) → List (List (Fin m × Bool))
  | [] => []
  | x :: rest => ((x, false) :: rest.map (fun y => (y, true))) :: chonevNegTerms rest

theorem length_chonevNegTerms {m : ℕ} (xs : List (Fin m)) :
    (chonevNegTerms xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [chonevNegTerms, ih]

theorem mem_chonevNegTerms_length_le {m : ℕ} {xs : List (Fin m)} {l : List (Fin m × Bool)}
    (hl : l ∈ chonevNegTerms xs) : l.length ≤ xs.length := by
  induction xs generalizing l with
  | nil => simp [chonevNegTerms] at hl
  | cons x rest ih =>
    simp only [chonevNegTerms, List.mem_cons] at hl
    rcases hl with rfl | hl
    · simp
    · exact Nat.le_succ_of_le (ih hl)

/-- Chonev's telescoping identity: `∑ Q ∈ chonevNegTerms xs, chonevProd Q = 1 - ∏ x ∈ xs, X x`. -/
theorem sum_chonevNegTerms {m : ℕ} (xs : List (Fin m)) :
    ((chonevNegTerms xs).map chonevProd).sum = 1 - (xs.map (X (R := ℚ))).prod := by
  induction xs with
  | nil => simp [chonevNegTerms]
  | cons x rest ih =>
    have hpos : chonevProd (rest.map (fun y => (y, true))) = (rest.map (X (R := ℚ))).prod := by
      simp [chonevProd, List.map_map, Function.comp_def, chonevLitEval]
    simp only [chonevNegTerms, List.map_cons, List.sum_cons, List.prod_cons, chonevProd_cons,
      chonevLitEval, hpos, ih]
    ring

/-- Flatten a monomial exponent vector `α : Fin m →₀ ℕ` into a list of variable indices with
multiplicities, of length `α.sum (fun _ k => k)`. -/
def monomialVars {m : ℕ} (α : Fin m →₀ ℕ) : List (Fin m) :=
  (List.finRange m).flatMap fun i => List.replicate (α i) i

theorem length_monomialVars {m : ℕ} (α : Fin m →₀ ℕ) :
    (monomialVars α).length = α.sum (fun _ k => k) := by
  have hsum : α.sum (fun _ k => k) = ∑ i : Fin m, α i := by
    rw [Finsupp.sum_fintype]
    intro _; rfl
  rw [hsum, monomialVars, List.length_flatMap]
  simp only [List.length_replicate]
  rw [← Fin.sum_univ_def]

theorem prod_X_monomialVars {m : ℕ} (α : Fin m →₀ ℕ) :
    ((monomialVars α).map (X (R := ℚ))).prod = MvPolynomial.monomial α 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [monomialVars, List.map_flatMap, List.flatMap_def, List.prod_flatten]
  have hmap : ((List.finRange m).map fun i => (List.replicate (α i) i).map (X (R := ℚ))).map
      List.prod = (List.finRange m).map fun i => (X i : MvPolynomial (Fin m) ℚ) ^ (α i) := by
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp
  rw [hmap, ← Fin.prod_univ_def]

theorem length_monomialVars_le_totalDegree {m : ℕ} {f : MvPolynomial (Fin m) ℚ}
    {α : Fin m →₀ ℕ} (hα : α ∈ f.support) :
    (monomialVars α).length ≤ f.totalDegree := by
  rw [length_monomialVars]
  exact Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hα

/-! ### List, Finset, and Bitsize Helpers -/

private theorem finset_sum_eq_toList_map_sum {α β : Type*} [AddCommMonoid β] (s : Finset α)
    (g : α → β) : ∑ x ∈ s, g x = (s.toList.map g).sum := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

private theorem finset_prod_eq_toList_map_prod {α β : Type*} [CommMonoid β] (s : Finset α)
    (g : α → β) : ∏ x ∈ s, g x = (s.toList.map g).prod := by
  rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList s, Multiset.map_coe, Multiset.prod_coe]

private theorem sum_fin_get {α β : Type*} [AddCommMonoid β] (L : List α) (g : α → β) :
    ∑ i : Fin L.length, g (L.get i) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have h := Fin.sum_univ_succ (f := fun i : Fin (xs.length + 1) => g ((x :: xs).get i))
    simpa [ih] using h

private theorem list_sum_map_const_rat {α : Type*} (L : List α) (c : ℚ) :
    (L.map fun _ => c).sum = (L.length : ℚ) * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private theorem list_mul_sum_mvPoly {α : Type*} {m : ℕ} (L : List α) (c : MvPolynomial (Fin m) ℚ)
    (g : α → MvPolynomial (Fin m) ℚ) :
    (L.map fun x => c * g x).sum = c * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem list_prod_le_list_prod {α : Type*} (L : List α) (g h : α → ℕ)
    (hgh : ∀ x ∈ L, g x ≤ h x) : (L.map g).prod ≤ (L.map h).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (hgh x List.mem_cons_self)
      (ih fun y hy => hgh y (List.mem_cons_of_mem x hy))

private theorem monomialVars_length_pos_of_ne_zero {m : ℕ} {α : Fin m →₀ ℕ} (hα0 : α ≠ 0) :
    1 ≤ (monomialVars α).length := by
  rw [length_monomialVars]
  by_contra hlt
  push Not at hlt
  apply hα0
  ext i
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  have hi : α i ≤ ∑ j : Fin m, α j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hsum : ∑ j : Fin m, α j = 0 := by
    have : α.sum (fun _ k => k) = 0 := by omega
    rwa [← Finsupp.sum_fintype α (fun _ k => k) (fun _ => rfl)]
  omega

private theorem support_card_le_card_mul_deg_add_one {m : ℕ} (f : MvPolynomial (Fin m) ℚ) :
    f.support.card ≤ f.support.card * f.totalDegree + 1 := by
  by_cases hd : f.totalDegree = 0
  · have hsub : f.support ⊆ {0} := by
      intro α hα
      rw [Finset.mem_singleton]
      by_contra hα0
      have hpos := monomialVars_length_pos_of_ne_zero hα0
      have hle := length_monomialVars_le_totalDegree hα
      omega
    have hcard : f.support.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  · have hpos : 1 ≤ f.totalDegree := Nat.one_le_iff_ne_zero.mpr hd
    nlinarith

private theorem nat_lt_two_pow_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

private theorem prod_den_le_pow {m : ℕ} (f : MvPolynomial (Fin m) ℚ) :
    ∏ α ∈ f.support, (f.coeff α).den ≤ (2 ^ (Nat.log 2 (maxCoeff f) + 1)) ^ f.support.card := by
  refine Finset.prod_le_pow_card f.support _ _ fun α hα => ?_
  exact le_of_lt ((den_le_maxCoeff hα).trans_lt (Nat.lt_pow_succ_log_self (by decide) _))

private theorem list_sum_map_le_const {α : Type*} (L : List α) (g : α → ℕ) (B : ℕ)
    (hB : ∀ x ∈ L, g x ≤ B) : (L.map g).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have hx := hB x List.mem_cons_self
    have hxs := ih fun y hy => hB y (List.mem_cons_of_mem x hy)
    omega

private theorem list_sum_map_rat_le {α : Type*} (L : List α) (g h : α → ℚ)
    (hgh : ∀ x ∈ L, g x ≤ h x) : (L.map g).sum ≤ (L.map h).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hgh x List.mem_cons_self)
      (ih fun y hy => hgh y (List.mem_cons_of_mem x hy))

private theorem abs_list_sum_le {α : Type*} (L : List α) (g : α → ℚ) :
    |(L.map g).sum| ≤ (L.map fun x => |g x|).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private theorem rat_abs_le_num_natAbs (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  have hden : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.pos
  have hnum : |(q.num : ℚ)| = (q.num.natAbs : ℚ) := by
    have h1 : (q.num.natAbs : ℚ) = ((q.num.natAbs : ℤ) : ℚ) := by simp
    rw [h1, Int.natCast_natAbs, Int.cast_abs]
  calc |q| = |(q.num : ℚ) / (q.den : ℚ)| := by rw [Rat.num_div_den]
    _ = |(q.num : ℚ)| / |(q.den : ℚ)| := abs_div _ _
    _ = (q.num.natAbs : ℚ) / (q.den : ℚ) := by rw [hnum, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ (q.num.natAbs : ℚ) := div_le_self (Nat.cast_nonneg _) hden

private theorem rat_mul_den_eq_num (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  calc q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [Rat.num_div_den]
    _ = (q.num : ℚ) := div_mul_cancel₀ _ hd

private theorem rat_mul_den_eq_int {α : Type*} (L : List α) (g : α → ℚ) :
    ∃ z : ℤ, (L.map g).sum * ((L.map fun x => (g x).den).prod : ℚ) = (z : ℚ) := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(g x).num * ((xs.map fun y => (g y).den).prod : ℤ) + z * ((g x).den : ℤ), ?_⟩
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]
    calc (g x + (xs.map g).sum) * (((g x).den : ℚ) * ((xs.map fun y => (g y).den).prod : ℚ))
        = (g x * ((g x).den : ℚ)) * ((xs.map fun y => (g y).den).prod : ℚ) +
            ((xs.map g).sum * ((xs.map fun y => (g y).den).prod : ℚ)) * ((g x).den : ℚ) := by ring
      _ = ((g x).num : ℚ) * ((xs.map fun y => (g y).den).prod : ℚ) +
            (z : ℚ) * ((g x).den : ℚ) := by rw [rat_mul_den_eq_num, hz]

private theorem log_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) : Nat.log 2 n ≤ k := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlt : n < 2 ^ (k + 1) := h.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
    have hlog := (Nat.log_lt_iff_lt_pow (by decide) hn).mpr hlt
    omega

/-! ### Main Theorem: Lemma 1 (`lem:chonev`) -/

/-- **Lemma 1 (`lem:chonev`, `main.tex:434–477`, Chonev's trick [Chonev 2019, Remark 1])**:
Every multivariate polynomial `f ∈ ℚ[x₁, …, xₘ]` admits a convex-bounded Chonev representation
`f = N * (c / d + ∑ i : Fin T, (a i / b i) * Q i)` with `T ≤ |supp(f)| * deg(f)`, each `Q i` a
product of at most `deg(f)` literals from `{x_r, 1 - x_r}`, `|c| / d + ∑ a i / b i ≤ 1`, and
`log₂ N, log₂ |c|, log₂ d, log₂ (a i), log₂ (b i) ≤ 4 * polyRepSize f` (`O(‖f‖)`). -/
theorem chonev_trick {m : ℕ} (f : MvPolynomial (Fin m) ℚ) :
    ∃ (T : ℕ) (c : ℤ) (d N : ℕ) (a b : Fin T → ℕ) (Q : Fin T → List (Fin m × Bool)),
      0 < d ∧ 0 < N ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (|(c : ℚ)| / (d : ℚ) + ∑ i : Fin T, (a i : ℚ) / (b i : ℚ) ≤ 1) ∧
      f = C (N : ℚ) * (C ((c : ℚ) / (d : ℚ)) +
        ∑ i : Fin T, C ((a i : ℚ) / (b i : ℚ)) * chonevProd (Q i)) ∧
      (∀ i, (Q i).length ≤ f.totalDegree) ∧
      T ≤ f.support.card * f.totalDegree ∧
      Nat.log 2 N ≤ 4 * polyRepSize f ∧
      Nat.log 2 c.natAbs ≤ 4 * polyRepSize f ∧
      Nat.log 2 d ≤ 4 * polyRepSize f ∧
      (∀ i, Nat.log 2 (a i) ≤ 4 * polyRepSize f) ∧
      (∀ i, Nat.log 2 (b i) ≤ 4 * polyRepSize f) := by
  classical
  let suppList : List (Fin m →₀ ℕ) := f.support.toList
  have hsupp_len : suppList.length = f.support.card := Finset.length_toList f.support
  let monoTerms : (Fin m →₀ ℕ) → List (ℚ × List (Fin m × Bool)) := fun α =>
    let q := f.coeff α
    if α = 0 then []
    else if 0 < q then [(q, (monomialVars α).map fun y => (y, true))]
    else (chonevNegTerms (monomialVars α)).map fun l => (-q, l)
  let monoConst : (Fin m →₀ ℕ) → ℚ := fun α =>
    let q := f.coeff α
    if α = 0 then q else if 0 < q then 0 else q
  -- Step 1: Per-monomial Chonev identity.
  have hmono_eq : ∀ α ∈ f.support,
      C (monoConst α) + ((monoTerms α).map fun p => C p.1 * chonevProd p.2).sum =
        MvPolynomial.monomial α (f.coeff α) := by
    intro α _
    by_cases hα0 : α = 0
    · subst hα0
      simp [monoConst, monoTerms, MvPolynomial.monomial_zero']
    · by_cases hpos : 0 < f.coeff α
      · simp only [monoConst, monoTerms, hα0, ite_false, hpos, ite_true, map_zero, zero_add,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hprod : chonevProd ((monomialVars α).map fun y => (y, true)) =
            MvPolynomial.monomial α 1 := by
          rw [← prod_X_monomialVars]
          simp [chonevProd, List.map_map, Function.comp_def, chonevLitEval]
        rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
      · simp only [monoConst, monoTerms, hα0, ite_false, hpos, List.map_map, Function.comp_def]
        rw [list_mul_sum_mvPoly, sum_chonevNegTerms, prod_X_monomialVars, mul_sub, mul_one,
          map_neg, neg_mul, MvPolynomial.C_mul_monomial, mul_one]
        ring
  -- Step 2: Aggregate terms and constant sum.
  let terms : List (ℚ × List (Fin m × Bool)) := suppList.flatMap monoTerms
  let constSum : ℚ := (suppList.map monoConst).sum
  have hf_decomp : f = C constSum + (terms.map fun p => C p.1 * chonevProd p.2).sum := by
    have h1 : f = (suppList.map fun α => MvPolynomial.monomial α (f.coeff α)).sum := by
      conv_lhs => rw [f.as_sum]
      exact finset_sum_eq_toList_map_sum f.support _
    have h2 : (suppList.map fun α => MvPolynomial.monomial α (f.coeff α)).sum =
        (suppList.map fun α =>
          C (monoConst α) + ((monoTerms α).map fun p => C p.1 * chonevProd p.2).sum).sum := by
      congr 1
      refine List.map_congr_left fun α hα => (hmono_eq α (Finset.mem_toList.mp hα)).symm
    have hsplit : ∀ L : List (Fin m →₀ ℕ),
        (L.map fun α =>
          C (monoConst α) + ((monoTerms α).map fun p => C p.1 * chonevProd p.2).sum).sum =
        C (L.map monoConst).sum +
          ((L.flatMap monoTerms).map fun p => C p.1 * chonevProd p.2).sum := by
      intro L
      induction L with
      | nil => simp
      | cons α L ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append, map_add, ih]
        ring
    rw [h1, h2, hsplit]
  -- Step 3: Term count, positivity, coefficient bounds, and literal-product length.
  have hmonoTerms_len : ∀ α ∈ f.support, (monoTerms α).length ≤ f.totalDegree := by
    intro α hα
    by_cases hα0 : α = 0
    · simp [monoTerms, hα0]
    · have hlen_pos := monomialVars_length_pos_of_ne_zero hα0
      have hdeg := length_monomialVars_le_totalDegree hα
      by_cases hpos : 0 < f.coeff α
      · simp only [monoTerms, hα0, ite_false, hpos, ite_true, List.length_singleton]
        omega
      · simp only [monoTerms, hα0, ite_false, hpos, List.length_map, length_chonevNegTerms]
        exact hdeg
  have hterms_len : terms.length ≤ f.support.card * f.totalDegree := by
    rw [← hsupp_len, List.length_flatMap]
    exact list_sum_map_le_const suppList (fun α => (monoTerms α).length) f.totalDegree
      fun α hα => hmonoTerms_len α (Finset.mem_toList.mp hα)
  have hterms_prop : ∀ p ∈ terms, 0 < p.1 ∧ p.2.length ≤ f.totalDegree ∧
      p.1.num.natAbs ≤ maxCoeff f ∧ p.1.den ≤ maxCoeff f := by
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨α, hα_list, hp_mem⟩ := hp
    have hα : α ∈ f.support := Finset.mem_toList.mp hα_list
    have hq_ne : f.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
    have hdeg := length_monomialVars_le_totalDegree hα
    have hnum := num_natAbs_le_maxCoeff f α
    have hden := den_le_maxCoeff hα
    by_cases hα0 : α = 0
    · simp [monoTerms, hα0] at hp_mem
    · by_cases hpos : 0 < f.coeff α
      · simp only [monoTerms, hα0, ite_false, hpos, ite_true, List.mem_singleton] at hp_mem
        subst hp_mem
        exact ⟨hpos, by simpa using hdeg, hnum, hden⟩
      · simp only [monoTerms, hα0, ite_false, hpos, List.mem_map] at hp_mem
        obtain ⟨l, hl, rfl⟩ := hp_mem
        have hneg : 0 < -f.coeff α := by
          have : f.coeff α < 0 := lt_of_le_of_ne (not_lt.mp hpos) hq_ne
          linarith
        refine ⟨hneg, (mem_chonevNegTerms_length_le hl).trans hdeg, ?_, ?_⟩
        · simpa [Rat.neg_num] using hnum
        · simpa [Rat.neg_den] using hden
  -- Step 4: Common denominator for `constSum` and scaling factor `N`.
  let D_const : ℕ := (suppList.map fun α => (monoConst α).den).prod
  have hD_pos : 0 < D_const := by
    refine List.prod_pos fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨α, _, rfl⟩ := hx
    exact (monoConst α).pos
  have hD_le : D_const ≤ ∏ α ∈ f.support, (f.coeff α).den := by
    rw [finset_prod_eq_toList_map_prod]
    refine list_prod_le_list_prod suppList (fun α => (monoConst α).den)
      (fun α => (f.coeff α).den) fun α _ => ?_
    dsimp only [monoConst]
    split_ifs
    · exact le_rfl
    · exact (f.coeff α).pos
    · exact le_rfl
  obtain ⟨c, hc_eq⟩ := rat_mul_den_eq_int suppList monoConst
  let N : ℕ := 1 + ∑ α ∈ f.support, (f.totalDegree + 1) * (f.coeff α).num.natAbs
  have hN_pos : 0 < N := by dsimp only [N]; omega
  -- Bound `|constSum| + ∑ p ∈ terms, p.1 ≤ N`.
  have hconst_le : |constSum| ≤ ∑ α ∈ f.support, ((f.coeff α).num.natAbs : ℚ) := by
    rw [finset_sum_eq_toList_map_sum]
    refine (abs_list_sum_le suppList monoConst).trans ?_
    refine list_sum_map_rat_le suppList (fun α => |monoConst α|)
      (fun α => ((f.coeff α).num.natAbs : ℚ)) fun α _ => ?_
    dsimp only [monoConst]
    split_ifs
    · exact rat_abs_le_num_natAbs _
    · simp
    · exact rat_abs_le_num_natAbs _
  have hterms_sum_le : (terms.map Prod.fst).sum ≤
      ∑ α ∈ f.support, ((f.totalDegree : ℚ) * ((f.coeff α).num.natAbs : ℚ)) := by
    rw [finset_sum_eq_toList_map_sum]
    have hflat : (terms.map Prod.fst).sum =
        (suppList.map fun α => ((monoTerms α).map Prod.fst).sum).sum := by
      dsimp only [terms]
      clear hconst_le hc_eq hD_le hD_pos hterms_prop hterms_len hf_decomp
      induction suppList with
      | nil => simp
      | cons α L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    rw [hflat]
    refine list_sum_map_rat_le suppList _ _ fun α hα_list => ?_
    have hα : α ∈ f.support := Finset.mem_toList.mp hα_list
    have hdeg := length_monomialVars_le_totalDegree hα
    by_cases hα0 : α = 0
    · simp only [monoTerms, hα0, ite_true, List.map_nil, List.sum_nil]
      positivity
    · by_cases hpos : 0 < f.coeff α
      · simp only [monoTerms, hα0, ite_false, hpos, ite_true, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        have hpos_m := monomialVars_length_pos_of_ne_zero hα0
        have hlen1 : 1 ≤ f.totalDegree := hpos_m.trans hdeg
        have h1 : (1 : ℚ) ≤ (f.totalDegree : ℚ) := by exact_mod_cast hlen1
        calc f.coeff α ≤ |f.coeff α| := le_abs_self _
          _ ≤ ((f.coeff α).num.natAbs : ℚ) := rat_abs_le_num_natAbs _
          _ = 1 * ((f.coeff α).num.natAbs : ℚ) := (one_mul _).symm
          _ ≤ (f.totalDegree : ℚ) * ((f.coeff α).num.natAbs : ℚ) :=
              mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      · simp only [monoTerms, hα0, ite_false, hpos, List.map_map, Function.comp_def]
        rw [list_sum_map_const_rat, length_chonevNegTerms]
        have hdegQ : ((monomialVars α).length : ℚ) ≤ (f.totalDegree : ℚ) := by
          exact_mod_cast hdeg
        have hneg_le : -f.coeff α ≤ ((f.coeff α).num.natAbs : ℚ) :=
          (neg_le_abs _).trans (rat_abs_le_num_natAbs _)
        have hneg_nn : 0 ≤ -f.coeff α := by linarith
        exact mul_le_mul hdegQ hneg_le hneg_nn (Nat.cast_nonneg _)
  have htotal_le : |constSum| + (terms.map Prod.fst).sum ≤ (N : ℚ) := by
    have hNcast : (N : ℚ) = 1 + ∑ α ∈ f.support,
        (((f.totalDegree : ℚ) + 1) * ((f.coeff α).num.natAbs : ℚ)) := by
      simp [N]
    rw [hNcast]
    have hadd := add_le_add hconst_le hterms_sum_le
    rw [← Finset.sum_add_distrib] at hadd
    have hsum_eq : ∑ α ∈ f.support,
        (((f.coeff α).num.natAbs : ℚ) +
          (f.totalDegree : ℚ) * ((f.coeff α).num.natAbs : ℚ)) =
        ∑ α ∈ f.support, (((f.totalDegree : ℚ) + 1) * ((f.coeff α).num.natAbs : ℚ)) :=
      Finset.sum_congr rfl fun α _ => by ring
    linarith
  -- Step 5: Construct final `T, c, d, N, a, b, Q`.
  let T := terms.length
  let d := N * D_const
  let a : Fin T → ℕ := fun i => (terms.get i).1.num.natAbs
  let b : Fin T → ℕ := fun i => N * (terms.get i).1.den
  let Q : Fin T → List (Fin m × Bool) := fun i => (terms.get i).2
  have hd_pos : 0 < d := Nat.mul_pos hN_pos hD_pos
  have ha_pos : ∀ i : Fin T, 0 < a i := fun i => by
    have hp := (hterms_prop (terms.get i) (List.get_mem terms i)).1
    have hne : (terms.get i).1.num ≠ 0 := Rat.num_ne_zero.mpr (ne_of_gt hp)
    exact Int.natAbs_pos.mpr hne
  have hb_pos : ∀ i : Fin T, 0 < b i := fun i => Nat.mul_pos hN_pos (terms.get i).1.pos
  have hconst_div : ((c : ℚ) / (d : ℚ)) = constSum / (N : ℚ) := by
    have hDne : (D_const : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
    have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)
    have hc' : (c : ℚ) = constSum * (D_const : ℚ) := hc_eq.symm
    simp only [d, Nat.cast_mul, hc']
    field_simp
  have hterm_div : ∀ i : Fin T, ((a i : ℚ) / (b i : ℚ)) = (terms.get i).1 / (N : ℚ) := by
    intro i
    have hp := (hterms_prop (terms.get i) (List.get_mem terms i)).1
    have hnum_pos : 0 ≤ (terms.get i).1.num := Rat.num_nonneg.mpr (le_of_lt hp)
    have ha_eq : (a i : ℚ) = ((terms.get i).1.num : ℚ) := by
      have h1 : ((terms.get i).1.num.natAbs : ℤ) = (terms.get i).1.num :=
        Int.natAbs_of_nonneg hnum_pos
      have h2 : (a i : ℚ) = (((terms.get i).1.num.natAbs : ℤ) : ℚ) := by simp [a]
      rw [h2, h1]
    have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)
    have hden_ne : ((terms.get i).1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (terms.get i).1.den_nz
    calc (a i : ℚ) / (b i : ℚ)
        = ((terms.get i).1.num : ℚ) / ((N : ℚ) * ((terms.get i).1.den : ℚ)) := by
            simp only [b, Nat.cast_mul, ha_eq]
      _ = (((terms.get i).1.num : ℚ) / ((terms.get i).1.den : ℚ)) / (N : ℚ) := by field_simp
      _ = (terms.get i).1 / (N : ℚ) := by rw [Rat.num_div_den]
  have hsum_terms_eq : ∑ i : Fin T, (terms.get i).1 = (terms.map Prod.fst).sum :=
    sum_fin_get terms Prod.fst
  have hconv : |(c : ℚ)| / (d : ℚ) + ∑ i : Fin T, (a i : ℚ) / (b i : ℚ) ≤ 1 := by
    have hNposQ : (0 : ℚ) < (N : ℚ) := by positivity
    have hdposQ : (0 : ℚ) < (d : ℚ) := by positivity
    have habs_c : |(c : ℚ)| / (d : ℚ) = |constSum| / (N : ℚ) := by
      rw [← abs_of_pos hdposQ, ← abs_div, hconst_div, abs_div, abs_of_pos hNposQ]
    rw [habs_c]
    simp_rw [hterm_div]
    rw [← Finset.sum_div, hsum_terms_eq, ← add_div, div_le_one hNposQ]
    exact htotal_le
  have hf_eq : f = C (N : ℚ) * (C ((c : ℚ) / (d : ℚ)) +
      ∑ i : Fin T, C ((a i : ℚ) / (b i : ℚ)) * chonevProd (Q i)) := by
    have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)
    have hpoly_sum : ∑ i : Fin T, C ((terms.get i).1) * chonevProd (Q i) =
        (terms.map fun p => C p.1 * chonevProd p.2).sum :=
      sum_fin_get terms fun p => C p.1 * chonevProd p.2
    rw [hf_decomp, hconst_div]
    simp_rw [hterm_div]
    rw [mul_add, Finset.mul_sum, ← map_mul, mul_div_cancel₀ _ hNne]
    congr 1
    rw [← hpoly_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hNne]
  -- Step 6: Bitsize bounds (`≤ 4 * polyRepSize f`).
  have hS_le : f.support.card ≤ f.support.card * f.totalDegree + 1 :=
    support_card_le_card_mul_deg_add_one f
  set K := f.support.card * f.totalDegree + 1
  set L := Nat.log 2 (maxCoeff f) + 2
  have hrep : polyRepSize f = K * L := rfl
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have hL2 : 2 ≤ L := Nat.le_add_left 2 _
  have hLdef : L = Nat.log 2 (maxCoeff f) + 2 := rfl
  have hN_lt : N < 2 ^ (3 * polyRepSize f) := by
    have hN_le : N ≤ 1 + f.support.card * ((f.totalDegree + 1) * maxCoeff f) := by
      dsimp only [N]
      have hsum : ∑ α ∈ f.support, (f.totalDegree + 1) * (f.coeff α).num.natAbs ≤
          ∑ _α ∈ f.support, (f.totalDegree + 1) * maxCoeff f :=
        Finset.sum_le_sum fun α _ => Nat.mul_le_mul_left _ (num_natAbs_le_maxCoeff f α)
      simp only [Finset.sum_const, smul_eq_mul] at hsum
      omega
    have hSD : f.support.card * (f.totalDegree + 1) ≤ 2 * K := by
      have : f.support.card * (f.totalDegree + 1) =
          f.support.card * f.totalDegree + f.support.card := by ring
      omega
    have hM_lt : maxCoeff f + 1 ≤ 2 ^ (Nat.log 2 (maxCoeff f) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (maxCoeff f)
    have hK_lt : K < 2 ^ K := nat_lt_two_pow_self K
    have hN_bound : N < 2 ^ (K + (Nat.log 2 (maxCoeff f) + 1) + 2) := by
      calc N ≤ 1 + f.support.card * (f.totalDegree + 1) * maxCoeff f := by
            simpa [Nat.mul_assoc] using hN_le
        _ ≤ 1 + 2 * K * maxCoeff f := by
            have := Nat.mul_le_mul_right (maxCoeff f) hSD
            omega
        _ ≤ 2 * K * (maxCoeff f + 1) := by nlinarith
        _ < 2 * 2 ^ K * 2 ^ (Nat.log 2 (maxCoeff f) + 1) := by
            have h1 : 2 * K < 2 * 2 ^ K := by omega
            have h2 : 0 < 2 ^ (Nat.log 2 (maxCoeff f) + 1) := by positivity
            calc 2 * K * (maxCoeff f + 1)
                ≤ 2 * K * 2 ^ (Nat.log 2 (maxCoeff f) + 1) := Nat.mul_le_mul_left _ hM_lt
              _ < 2 * 2 ^ K * 2 ^ (Nat.log 2 (maxCoeff f) + 1) :=
                  Nat.mul_lt_mul_of_pos_right h1 h2
        _ ≤ 2 ^ (K + (Nat.log 2 (maxCoeff f) + 1) + 2) := by
            have : 2 * 2 ^ K * 2 ^ (Nat.log 2 (maxCoeff f) + 1) =
                2 ^ (K + (Nat.log 2 (maxCoeff f) + 1) + 1) := by
              rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]; ring
            rw [this]
            exact Nat.pow_le_pow_right (by decide) (by omega)
    have hexp : K + (Nat.log 2 (maxCoeff f) + 1) + 2 ≤ 3 * polyRepSize f := by
      rw [hrep]
      nlinarith
    exact hN_bound.trans_le (Nat.pow_le_pow_right (by decide) hexp)
  have hD_le_pow : D_const ≤ 2 ^ (polyRepSize f) := by
    calc D_const ≤ ∏ α ∈ f.support, (f.coeff α).den := hD_le
      _ ≤ (2 ^ (Nat.log 2 (maxCoeff f) + 1)) ^ f.support.card := prod_den_le_pow f
      _ = 2 ^ ((Nat.log 2 (maxCoeff f) + 1) * f.support.card) := (Nat.pow_mul _ _ _).symm
      _ ≤ 2 ^ (polyRepSize f) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          rw [hrep]
          nlinarith
  have hd_lt : d < 2 ^ (4 * polyRepSize f) := by
    calc d = N * D_const := rfl
      _ < 2 ^ (3 * polyRepSize f) * 2 ^ (polyRepSize f) :=
          Nat.mul_lt_mul_of_lt_of_le' hN_lt hD_le_pow (by positivity)
      _ = 2 ^ (4 * polyRepSize f) := by rw [← Nat.pow_add]; ring_nf
  have hc_le_d : c.natAbs ≤ d := by
    have h1 : |(c : ℚ)| / (d : ℚ) ≤ 1 := by
      have hsum_nn : 0 ≤ ∑ i : Fin T, (a i : ℚ) / (b i : ℚ) :=
        Finset.sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    have hdposQ : (0 : ℚ) < (d : ℚ) := by positivity
    have h2 : |(c : ℚ)| ≤ (d : ℚ) := (div_le_one hdposQ).mp h1
    have h3 : (c.natAbs : ℚ) ≤ (d : ℚ) := by
      have : (c.natAbs : ℚ) = |(c : ℚ)| := by
        have h4 : (c.natAbs : ℚ) = ((c.natAbs : ℤ) : ℚ) := by simp
        rw [h4, Int.natCast_natAbs, Int.cast_abs]
      rwa [this]
    exact_mod_cast h3
  have ha_le : ∀ i : Fin T, Nat.log 2 (a i) ≤ 4 * polyRepSize f := fun i => by
    have hle := (hterms_prop (terms.get i) (List.get_mem terms i)).2.2.1
    have h1 : Nat.log 2 (a i) ≤ Nat.log 2 (maxCoeff f) := Nat.log_mono_right hle
    have h2 : Nat.log 2 (maxCoeff f) ≤ polyRepSize f := by rw [hrep]; nlinarith
    omega
  have hb_le : ∀ i : Fin T, Nat.log 2 (b i) ≤ 4 * polyRepSize f := fun i => by
    have hden_le := (hterms_prop (terms.get i) (List.get_mem terms i)).2.2.2
    have hden_lt : (terms.get i).1.den ≤ 2 ^ (polyRepSize f) := by
      calc (terms.get i).1.den ≤ maxCoeff f := hden_le
        _ ≤ 2 ^ (Nat.log 2 (maxCoeff f) + 1) :=
            le_of_lt (Nat.lt_pow_succ_log_self (by decide) _)
        _ ≤ 2 ^ (polyRepSize f) := Nat.pow_le_pow_right (by decide) (by rw [hrep]; nlinarith)
    have hb_lt : b i < 2 ^ (4 * polyRepSize f) := by
      calc b i = N * (terms.get i).1.den := rfl
        _ < 2 ^ (3 * polyRepSize f) * 2 ^ (polyRepSize f) :=
            Nat.mul_lt_mul_of_lt_of_le' hN_lt hden_lt (by positivity)
        _ = 2 ^ (4 * polyRepSize f) := by rw [← Nat.pow_add]; ring_nf
    exact log_le_of_lt_two_pow hb_lt
  refine ⟨T, c, d, N, a, b, Q, hd_pos, hN_pos, ha_pos, hb_pos, hconv, hf_eq, ?_, hterms_len,
    (log_le_of_lt_two_pow hN_lt).trans (by omega),
    log_le_of_lt_two_pow (lt_of_le_of_lt hc_le_d hd_lt),
    log_le_of_lt_two_pow hd_lt, ha_le, hb_le⟩
  intro i
  exact (hterms_prop (terms.get i) (List.get_mem terms i)).2.1

end Papers.arxiv_2504_17020
