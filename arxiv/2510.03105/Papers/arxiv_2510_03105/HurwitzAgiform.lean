module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Ghasemi, Murray Marshall, "Lower
   Bound for a Polynomial on a product of hyperellipsoids using geometric programming",
   arXiv:2510.03105, https://arxiv.org/abs/2510.03105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03105.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-!
# Hurwitz Binomial-Square Agiform Identity

Elementary proof that for any positive integer `m ≥ 1` and any `2 * m` monomials
`M : Fin (2 * m) → MvPolynomial (Fin n) ℝ`, the arithmetic–geometric difference
`∑ r, M r ^ (2 * m) - C (2 * m : ℝ) * ∏ r, M r` is a sum of binomial squares
(`IsSumOfBinomialSquares`), together with the specialization to each non-square exponent summand
`α ∈ Δ(f)` of the Ghasemi–Marshall geometric program (`arXiv:2510.03105`, Theorem 2.1).

## Main declarations

* `Papers.arxiv_2510_03105.isSumOfBinomialSquares_hurwitz_agiform`: Hurwitz's binomial-square
  decomposition for arbitrary products of `2 * m` monomials.
* `Papers.arxiv_2510_03105.isSumOfBinomialSquares_gp_summand_eq`: binomial-square decomposition
  for top-degree exponents `α ∈ Δ(f)^{=d}`.
* `Papers.arxiv_2510_03105.isSumOfBinomialSquares_gp_summand_lt`: binomial-square decomposition
  for strict-degree exponents `α ∈ Δ(f)^{<d}`.

## Source correspondence

Corresponds to the Hurwitz–Reznick binomial-square step in
`new_short_version3.tex` (`arXiv:2510.03105`, Theorem 2.1).
-/

@[expose] public section

namespace Papers.arxiv_2510_03105

open MvPolynomial

section MonomialAlgebra

variable {n : ℕ}

private def IsSingleMonomial (M : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (γ : Fin n →₀ ℕ) (c : ℝ), M = monomial γ c

private lemma isSingleMonomial_C (c : ℝ) :
    IsSingleMonomial (C c : MvPolynomial (Fin n) ℝ) :=
  ⟨0, c, by simp⟩

private lemma isSingleMonomial_X (i : Fin n) :
    IsSingleMonomial (X i : MvPolynomial (Fin n) ℝ) :=
  ⟨Finsupp.single i 1, 1, by rw [← pow_one (X i), X_pow_eq_monomial]⟩

private lemma IsSingleMonomial.mul {A B : MvPolynomial (Fin n) ℝ}
    (hA : IsSingleMonomial A) (hB : IsSingleMonomial B) : IsSingleMonomial (A * B) := by
  obtain ⟨γ₁, c₁, rfl⟩ := hA
  obtain ⟨γ₂, c₂, rfl⟩ := hB
  exact ⟨γ₁ + γ₂, c₁ * c₂, by rw [monomial_mul_monomial]⟩

private lemma IsSingleMonomial.pow {A : MvPolynomial (Fin n) ℝ}
    (hA : IsSingleMonomial A) (k : ℕ) : IsSingleMonomial (A ^ k) := by
  induction k with
  | zero => exact ⟨0, 1, by simp⟩
  | succ k ih => simpa only [pow_succ] using ih.mul hA

private lemma isSingleMonomial_prod {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (Fin n) ℝ) (hF : ∀ i ∈ s, IsSingleMonomial (F i)) :
    IsSingleMonomial (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma isBinomial_sub_of_isSingleMonomial {A B : MvPolynomial (Fin n) ℝ}
    (hA : IsSingleMonomial A) (hB : IsSingleMonomial B) : IsBinomial (A - B) := by
  obtain ⟨γ₁, c₁, rfl⟩ := hA
  obtain ⟨γ₂, c₂, rfl⟩ := hB
  exact isBinomial_sub_monomial γ₁ γ₂ c₁ c₂

private lemma geom_sum_two_mul {R : Type*} [CommRing R] (x y : R) (t : ℕ) :
    (x - y) * ∑ s ∈ Finset.range t, x ^ (t - 1 - s) * y ^ s = x ^ t - y ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hlast : t + 1 - 1 - t = 0 := by omega
    rw [Finset.sum_range_succ, hlast, pow_zero, one_mul]
    have hsplit : ∑ s ∈ Finset.range t, x ^ (t + 1 - 1 - s) * y ^ s =
        x * ∑ s ∈ Finset.range t, x ^ (t - 1 - s) * y ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hexp : t + 1 - 1 - s = (t - 1 - s) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsplit]
    calc (x - y) * (x * ∑ s ∈ Finset.range t, x ^ (t - 1 - s) * y ^ s + y ^ t)
        = x * ((x - y) * ∑ s ∈ Finset.range t, x ^ (t - 1 - s) * y ^ s) + (x - y) * y ^ t := by
            ring
      _ = x * (x ^ t - y ^ t) + (x - y) * y ^ t := by rw [ih]
      _ = x ^ (t + 1) - y ^ (t + 1) := by ring

private lemma isSumOfBinomialSquares_two_var_t_step {A B E : MvPolynomial (Fin n) ℝ}
    (hA : IsSingleMonomial A) (hB : IsSingleMonomial B) (hE : IsSingleMonomial E) (t : ℕ) :
    IsSumOfBinomialSquares
      (E ^ 2 * ((A ^ 2) ^ (t + 1) + (B ^ 2) ^ (t + 1) -
        (A ^ 2) ^ t * B ^ 2 - A ^ 2 * (B ^ 2) ^ t)) := by
  have hid : E ^ 2 * ((A ^ 2) ^ (t + 1) + (B ^ 2) ^ (t + 1) -
      (A ^ 2) ^ t * B ^ 2 - A ^ 2 * (B ^ 2) ^ t) =
      ∑ s ∈ Finset.range t,
        (E * A ^ (t + 1 - s) * B ^ s - E * A ^ (t - 1 - s) * B ^ (s + 2)) ^ 2 := by
    have hterm : ∀ s ∈ Finset.range t,
        (E * A ^ (t + 1 - s) * B ^ s - E * A ^ (t - 1 - s) * B ^ (s + 2)) ^ 2 =
          E ^ 2 * (A ^ 2 - B ^ 2) ^ 2 * ((A ^ 2) ^ (t - 1 - s) * (B ^ 2) ^ s) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hexp : t + 1 - s = (t - 1 - s) + 2 := by omega
      rw [hexp]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    calc E ^ 2 * ((A ^ 2) ^ (t + 1) + (B ^ 2) ^ (t + 1) -
            (A ^ 2) ^ t * B ^ 2 - A ^ 2 * (B ^ 2) ^ t)
        = E ^ 2 * (A ^ 2 - B ^ 2) * ((A ^ 2) ^ t - (B ^ 2) ^ t) := by ring
      _ = E ^ 2 * (A ^ 2 - B ^ 2) *
            ((A ^ 2 - B ^ 2) * ∑ s ∈ Finset.range t, (A ^ 2) ^ (t - 1 - s) * (B ^ 2) ^ s) := by
            rw [geom_sum_two_mul]
      _ = E ^ 2 * (A ^ 2 - B ^ 2) ^ 2 *
            ∑ s ∈ Finset.range t, (A ^ 2) ^ (t - 1 - s) * (B ^ 2) ^ s := by ring
  rw [hid]
  refine IsSumOfBinomialSquares.sum fun s _ ↦ isSumOfBinomialSquares_sq ?_
  exact isBinomial_sub_of_isSingleMonomial
    ((hE.mul (hA.pow _)).mul (hB.pow _))
    ((hE.mul (hA.pow _)).mul (hB.pow _))

end MonomialAlgebra

section HurwitzProof

variable {n : ℕ}

private def gammaExp (m k : ℕ) (r : Fin (2 * m)) : ℕ :=
  if r.1 = 0 then m - k + 1 else if r.1 < k then 1 else 0

private noncomputable def permMonomSum (m k : ℕ)
    (M : Fin (2 * m) → MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ σ : Equiv.Perm (Fin (2 * m)), ∏ r : Fin (2 * m), (M (σ r) ^ 2) ^ gammaExp m k r

private lemma permMonomSum_step {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (M : Fin (2 * m) → MvPolynomial (Fin n) ℝ)
    (hM : ∀ r, ∃ (γ : Fin n →₀ ℕ) (c : ℝ), M r = monomial γ c) :
    IsSumOfBinomialSquares (permMonomSum m k M - permMonomSum m (k + 1) M) := by
  have hm_pos : 0 < m := by omega
  let i₀ : Fin (2 * m) := ⟨0, by omega⟩
  let iₖ : Fin (2 * m) := ⟨k, by omega⟩
  have hi_ne : i₀ ≠ iₖ := by
    intro h
    have hval : (0 : ℕ) = k := congrArg Fin.val h
    omega
  let τ : Equiv.Perm (Fin (2 * m)) := Equiv.swap i₀ iₖ
  let F : Equiv.Perm (Fin (2 * m)) → MvPolynomial (Fin n) ℝ := fun σ ↦
    ∏ r : Fin (2 * m), (M (σ r) ^ 2) ^ gammaExp m k r -
      ∏ r : Fin (2 * m), (M (σ r) ^ 2) ^ gammaExp m (k + 1) r
  have hdiff_eq : permMonomSum m k M - permMonomSum m (k + 1) M = ∑ σ, F σ := by
    simp only [permMonomSum, F, Finset.sum_sub_distrib]
  have hdouble : (2 : ℝ) • (permMonomSum m k M - permMonomSum m (k + 1) M) =
      ∑ σ : Equiv.Perm (Fin (2 * m)), (F σ + F (σ * τ)) := by
    rw [hdiff_eq, Finset.sum_add_distrib]
    have hperm_eq : ∑ σ : Equiv.Perm (Fin (2 * m)), F (σ * τ) = ∑ σ, F σ :=
      Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ ↦ rfl
    rw [hperm_eq, ← two_nsmul]
    exact Nat.cast_smul_eq_nsmul ℝ 2 _
  have hpair_sobs : ∀ σ : Equiv.Perm (Fin (2 * m)), IsSumOfBinomialSquares (F σ + F (σ * τ)) := by
    intro σ
    let rest : Finset (Fin (2 * m)) := (Finset.univ.erase i₀).erase iₖ
    have hi₀_mem : i₀ ∈ Finset.univ := Finset.mem_univ i₀
    have hiₖ_mem : iₖ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ iₖ⟩
    have hprod_split : ∀ g : Fin (2 * m) → MvPolynomial (Fin n) ℝ,
        ∏ r : Fin (2 * m), g r = g i₀ * g iₖ * ∏ r ∈ rest, g r := by
      intro g
      rw [← Finset.mul_prod_erase Finset.univ g hi₀_mem,
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) g hiₖ_mem, mul_assoc]
    have hrest_perm : ∀ r ∈ rest, (σ * τ) r = σ r := by
      intro r hr
      rw [Finset.mem_erase] at hr
      have hrk : r ≠ iₖ := hr.1
      rw [Finset.mem_erase] at hr
      have hr0 : r ≠ i₀ := hr.2.1
      simp only [Equiv.Perm.mul_apply, τ, Equiv.swap_apply_of_ne_of_ne hr0 hrk]
    have hrest_exp : ∀ r ∈ rest, gammaExp m k r = gammaExp m (k + 1) r := by
      intro r hr
      rw [Finset.mem_erase] at hr
      have hrk : r ≠ iₖ := hr.1
      rw [Finset.mem_erase] at hr
      have hr0 : r ≠ i₀ := hr.2.1
      have hval0 : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      have hvalk : r.1 ≠ k := fun h ↦ hrk (Fin.ext h)
      simp only [gammaExp, hval0, ↓reduceIte]
      have hiff : r.1 < k ↔ r.1 < k + 1 := by omega
      simp only [hiff]
    let E : MvPolynomial (Fin n) ℝ := ∏ r ∈ rest, M (σ r) ^ gammaExp m k r
    have hE_mono : IsSingleMonomial E :=
      isSingleMonomial_prod rest _ fun r _ ↦ IsSingleMonomial.pow (hM (σ r)) _
    have hE_sq_k : ∏ r ∈ rest, (M (σ r) ^ 2) ^ gammaExp m k r = E ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← pow_mul, ← pow_mul]
      congr 1
      exact mul_comm 2 _
    have hE_sq_k1 : ∏ r ∈ rest, (M ((σ * τ) r) ^ 2) ^ gammaExp m k r = E ^ 2 := by
      rw [← hE_sq_k]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [hrest_perm r hr]
    have hE_sq_k_next : ∏ r ∈ rest, (M (σ r) ^ 2) ^ gammaExp m (k + 1) r = E ^ 2 := by
      rw [← hE_sq_k]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [hrest_exp r hr]
    have hE_sq_k1_next : ∏ r ∈ rest, (M ((σ * τ) r) ^ 2) ^ gammaExp m (k + 1) r = E ^ 2 := by
      rw [← hE_sq_k]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [hrest_perm r hr, hrest_exp r hr]
    let t : ℕ := m - k - 1
    have ht1 : gammaExp m k i₀ = t + 2 := by
      simp only [gammaExp, i₀, ↓reduceIte, t]
      omega
    have ht2 : gammaExp m k iₖ = 0 := by
      have hk_ne : iₖ.1 ≠ 0 := by simp only [iₖ]; omega
      simp only [gammaExp, hk_ne, ↓reduceIte, iₖ, lt_self_iff_false]
    have ht3 : gammaExp m (k + 1) i₀ = t + 1 := by
      simp only [gammaExp, i₀, ↓reduceIte, t]
      omega
    have ht4 : gammaExp m (k + 1) iₖ = 1 := by
      have hk_ne : iₖ.1 ≠ 0 := by simp only [iₖ]; omega
      have hk_lt : iₖ.1 < k + 1 := by simp only [iₖ]; omega
      simp only [gammaExp, hk_ne, ↓reduceIte, hk_lt]
    have hswap0 : (σ * τ) i₀ = σ iₖ := by simp [τ]
    have hswapk : (σ * τ) iₖ = σ i₀ := by simp [τ]
    let A : MvPolynomial (Fin n) ℝ := M (σ i₀)
    let B : MvPolynomial (Fin n) ℝ := M (σ iₖ)
    have hsum_eq : F σ + F (σ * τ) =
        E ^ 2 * ((A ^ 2) ^ (t + 2) + (B ^ 2) ^ (t + 2) -
          (A ^ 2) ^ (t + 1) * B ^ 2 - A ^ 2 * (B ^ 2) ^ (t + 1)) := by
      simp only [F]
      rw [hprod_split (fun r ↦ (M (σ r) ^ 2) ^ gammaExp m k r),
        hprod_split (fun r ↦ (M (σ r) ^ 2) ^ gammaExp m (k + 1) r),
        hprod_split (fun r ↦ (M ((σ * τ) r) ^ 2) ^ gammaExp m k r),
        hprod_split (fun r ↦ (M ((σ * τ) r) ^ 2) ^ gammaExp m (k + 1) r)]
      rw [hE_sq_k, hE_sq_k1, hE_sq_k_next, hE_sq_k1_next, hswap0, hswapk, ht1, ht2, ht3, ht4]
      simp only [pow_zero, pow_one, mul_one, A, B]
      ring
    rw [hsum_eq]
    exact isSumOfBinomialSquares_two_var_t_step (hM (σ i₀)) (hM (σ iₖ)) hE_mono (t + 1)
  have hdouble_sobs : IsSumOfBinomialSquares
      ((2 : ℝ) • (permMonomSum m k M - permMonomSum m (k + 1) M)) := by
    rw [hdouble]
    exact IsSumOfBinomialSquares.sum fun σ _ ↦ hpair_sobs σ
  have hscaled := hdouble_sobs.smul (c := (1 / 2 : ℝ)) (by positivity)
  rw [smul_smul] at hscaled
  simpa using hscaled

private lemma card_perm_apply_eq {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (Finset.univ.filter (fun σ : Equiv.Perm α => σ a = b)).card =
      Nat.factorial (Fintype.card α - 1) := by
  let S := Finset.univ.filter (fun σ : Equiv.Perm α => σ a = b)
  let e1 : {σ : Equiv.Perm α // σ ∈ S} ≃ {σ : Equiv.Perm α // σ a = a} :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        ⟨Equiv.swap a b * σ, by simp [(Finset.mem_filter.mp hσ).2]⟩
      invFun := fun ⟨σ, hσ⟩ ↦
        ⟨Equiv.swap a b * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hσ]⟩⟩
      left_inv := fun ⟨σ, _⟩ ↦ by ext x; simp
      right_inv := fun ⟨σ, _⟩ ↦ by ext x; simp }
  let e2 : {σ : Equiv.Perm α // σ a = a} ≃ Equiv.Perm {x : α // x ≠ a} :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, fun h ↦ hx (σ.injective (h.trans hσ.symm))⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨σ.symm y, fun h ↦ by
            have hy' := congrArg σ h
            rw [Equiv.apply_symm_apply, hσ] at hy'
            exact hy hy'⟩
          left_inv := fun ⟨x, _⟩ ↦ by ext; simp
          right_inv := fun ⟨y, _⟩ ↦ by ext; simp }
      invFun := fun τ ↦
        ⟨{ toFun := fun x ↦ if hx : x = a then a else (τ ⟨x, hx⟩).1
           invFun := fun y ↦ if hy : y = a then a else (τ.symm ⟨y, hy⟩).1
           left_inv := fun x ↦ by
             by_cases hx : x = a
             · simp [hx]
             · have hne : (τ ⟨x, hx⟩).1 ≠ a := (τ ⟨x, hx⟩).2
               simp [hx, hne]
           right_inv := fun y ↦ by
             by_cases hy : y = a
             · simp [hy]
             · have hne : (τ.symm ⟨y, hy⟩).1 ≠ a := (τ.symm ⟨y, hy⟩).2
               simp [hy, hne] }, by simp⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        ext x
        by_cases hx : x = a
        · simp [hx, hσ]
        · simp [hx]
      right_inv := fun τ ↦ by
        ext ⟨x, hx⟩
        simp [hx] }
  rw [← Fintype.card_coe S, Fintype.card_congr (e1.trans e2), Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private lemma permMonomSum_one {m : ℕ} (hm : 1 ≤ m)
    (M : Fin (2 * m) → MvPolynomial (Fin n) ℝ) :
    permMonomSum m 1 M =
      ((Nat.factorial (2 * m - 1) : ℝ)) • ∑ i : Fin (2 * m), M i ^ (2 * m) := by
  let i₀ : Fin (2 * m) := ⟨0, by omega⟩
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * m)),
      ∏ r : Fin (2 * m), (M (σ r) ^ 2) ^ gammaExp m 1 r = M (σ i₀) ^ (2 * m) := by
    intro σ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀_exp : gammaExp m 1 i₀ = m := by
      simp only [gammaExp, i₀, ↓reduceIte]
      omega
    have hrest_one : ∏ r ∈ Finset.univ.erase i₀, (M (σ r) ^ 2) ^ gammaExp m 1 r = 1 := by
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have hr0 : r.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
      have hlt : ¬ r.1 < 1 := by omega
      simp [gammaExp, hr0, hlt]
    rw [hi₀_exp, hrest_one, mul_one, ← pow_mul]
  rw [permMonomSum]
  simp_rw [hterm]
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin (2 * m))))
    (fun σ ↦ σ i₀) (fun σ ↦ M (σ i₀) ^ (2 * m))
  rw [← hfib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * m)) => σ i₀ = i),
      M (σ i₀) ^ (2 * m) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * m)) => σ i₀ = i),
        M i ^ (2 * m) := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [(Finset.mem_filter.mp hσ).2]
  rw [hconst, Finset.sum_const, card_perm_apply_eq i₀ i, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

/-- **Hurwitz's Binomial-Square Agiform Theorem**: for every positive integer `m ≥ 1` and any
`2 * m` monomials `M : Fin (2 * m) → MvPolynomial (Fin n) ℝ`, the arithmetic–geometric difference
`∑ r, M r ^ (2 * m) - C (2 * m : ℝ) * ∏ r, M r` is a sum of binomial squares. -/
theorem isSumOfBinomialSquares_hurwitz_agiform {m : ℕ} (hm : 1 ≤ m)
    (M : Fin (2 * m) → MvPolynomial (Fin n) ℝ)
    (hM : ∀ r, ∃ (γ : Fin n →₀ ℕ) (c : ℝ), M r = monomial γ c) :
    IsSumOfBinomialSquares
      (∑ r : Fin (2 * m), M r ^ (2 * m) - C (2 * m : ℝ) * ∏ r : Fin (2 * m), M r) := by
  have htel : IsSumOfBinomialSquares (permMonomSum m 1 M - permMonomSum m m M) := by
    have hind : ∀ k : ℕ, 1 ≤ k → k ≤ m →
        IsSumOfBinomialSquares (permMonomSum m 1 M - permMonomSum m k M) := by
      intro k hk1 hkm
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hk1 with heq | hgt
        · rw [← heq, sub_self]
          exact isSumOfBinomialSquares_zero
        · have hk_lt : k < m := by omega
          have h1 := ih (by omega) hk_lt.le
          have h2 := permMonomSum_step (by omega) hk_lt M hM
          have hadd : permMonomSum m 1 M - permMonomSum m (k + 1) M =
              (permMonomSum m 1 M - permMonomSum m k M) +
                (permMonomSum m k M - permMonomSum m (k + 1) M) := by ring
          rw [hadd]
          exact h1.add h2
    exact hind m hm le_rfl
  let revFun : Fin (2 * m) → Fin (2 * m) := fun r ↦
    if h : r.1 < m then ⟨r.1 + m, by omega⟩ else ⟨r.1 - m, by omega⟩
  have hrev_invol : Function.Involutive revFun := by
    intro r
    by_cases h : r.1 < m
    · have h2 : ¬ (r.1 + m < m) := by omega
      ext
      simp only [revFun, h, ↓reduceDIte, h2]
      omega
    · have h2 : r.1 - m < m := by omega
      ext
      simp only [revFun, h, ↓reduceDIte, h2]
      omega
  let rev : Equiv.Perm (Fin (2 * m)) := hrev_invol.toPerm revFun
  let P₁ : Equiv.Perm (Fin (2 * m)) → MvPolynomial (Fin n) ℝ := fun σ ↦
    ∏ r : Fin m, M (σ ⟨r.1, by omega⟩)
  let P₂ : Equiv.Perm (Fin (2 * m)) → MvPolynomial (Fin n) ℝ := fun σ ↦
    ∏ r : Fin m, M (σ ⟨r.1 + m, by omega⟩)
  have hP₁_mono : ∀ σ, IsSingleMonomial (P₁ σ) := fun σ ↦
    isSingleMonomial_prod Finset.univ _ fun r _ ↦ hM _
  have hP₂_mono : ∀ σ, IsSingleMonomial (P₂ σ) := fun σ ↦
    isSingleMonomial_prod Finset.univ _ fun r _ ↦ hM _
  have hcomp_sobs : IsSumOfBinomialSquares
      (∑ σ : Equiv.Perm (Fin (2 * m)), (P₁ σ - P₂ σ) ^ 2) :=
    IsSumOfBinomialSquares.sum fun σ _ ↦
      isSumOfBinomialSquares_sq (isBinomial_sub_of_isSingleMonomial (hP₁_mono σ) (hP₂_mono σ))
  have hP₁_sq : ∑ σ : Equiv.Perm (Fin (2 * m)), P₁ σ ^ 2 = permMonomSum m m M := by
    rw [permMonomSum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsplit : ∏ r : Fin (2 * m), (M (σ r) ^ 2) ^ gammaExp m m r =
        (∏ r ∈ Finset.univ.filter (fun r : Fin (2 * m) => r.1 < m),
          (M (σ r) ^ 2) ^ gammaExp m m r) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin (2 * m) => ¬ r.1 < m),
          (M (σ r) ^ 2) ^ gammaExp m m r) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun r : Fin (2 * m) => r.1 < m) _).symm
    have hge_one : ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * m) => ¬ r.1 < m),
        (M (σ r) ^ 2) ^ gammaExp m m r = 1 := by
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have hrn : ¬ r.1 < m := (Finset.mem_filter.mp hr).2
      have hr0 : r.1 ≠ 0 := by omega
      simp [gammaExp, hr0, hrn]
    rw [hsplit, hge_one, mul_one, ← Finset.prod_pow]
    refine Finset.prod_bij (fun (r : Fin m) _ ↦ (⟨r.1, by omega⟩ : Fin (2 * m)))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
      (fun r₁ _ r₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun r _ ↦ ?_
    have hexp : gammaExp m m ⟨r.1, by omega⟩ = 1 := by
      simp [gammaExp, r.2]
    rw [hexp, pow_one]
  have hP₂_eq : ∀ σ : Equiv.Perm (Fin (2 * m)), P₂ σ = P₁ (σ * rev) := by
    intro σ
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hrev_r : rev ⟨r.1, by omega⟩ = ⟨r.1 + m, by omega⟩ := by
      simp only [rev, Function.Involutive.coe_toPerm, revFun, r.2, ↓reduceDIte]
    simp [hrev_r]
  have hP₂_sq : ∑ σ : Equiv.Perm (Fin (2 * m)), P₂ σ ^ 2 = permMonomSum m m M := by
    simp_rw [hP₂_eq]
    rw [← hP₁_sq]
    exact Fintype.sum_equiv (Equiv.mulRight rev) _ _ fun _ ↦ rfl
  have hP_prod : ∀ σ : Equiv.Perm (Fin (2 * m)),
      P₁ σ * P₂ σ = ∏ r : Fin (2 * m), M r := by
    intro σ
    have hperm_prod : ∏ r : Fin (2 * m), M (σ r) = ∏ r : Fin (2 * m), M r :=
      Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    rw [← hperm_prod]
    have hsplit : ∏ r : Fin (2 * m), M (σ r) =
        (∏ r ∈ Finset.univ.filter (fun r : Fin (2 * m) => r.1 < m), M (σ r)) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin (2 * m) => ¬ r.1 < m), M (σ r)) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun r : Fin (2 * m) => r.1 < m) _).symm
    rw [hsplit]
    congr 1
    · have himgL : Finset.univ.filter (fun r : Fin (2 * m) => r.1 < m) =
          Finset.univ.image (fun r : Fin m ↦ (⟨r.1, by omega⟩ : Fin (2 * m))) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨q, hq⟩ ↦ hq ▸ q.2⟩
      rw [himgL, Finset.prod_image (fun r₁ _ r₂ _ h ↦ Fin.ext (Fin.mk.inj h))]
    · have himgR : Finset.univ.filter (fun r : Fin (2 * m) => ¬ r.1 < m) =
          Finset.univ.image (fun r : Fin m ↦ (⟨r.1 + m, by omega⟩ : Fin (2 * m))) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        refine ⟨fun hr ↦ ⟨⟨r.1 - m, by omega⟩, Nat.sub_add_cancel (not_lt.mp hr)⟩, ?_⟩
        rintro ⟨q, hq⟩
        omega
      rw [himgR, Finset.prod_image
        (fun r₁ _ r₂ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))]
  have hcomp_eval : ∑ σ : Equiv.Perm (Fin (2 * m)), (P₁ σ - P₂ σ) ^ 2 =
      (2 : ℝ) • permMonomSum m m M -
        (2 * (Nat.factorial (2 * m) : ℝ)) • ∏ r : Fin (2 * m), M r := by
    have hexp : ∀ σ : Equiv.Perm (Fin (2 * m)),
        (P₁ σ - P₂ σ) ^ 2 = P₁ σ ^ 2 + P₂ σ ^ 2 - (P₁ σ * P₂ σ + P₁ σ * P₂ σ) :=
      fun σ ↦ by ring
    simp_rw [hexp, hP_prod, Finset.sum_sub_distrib, Finset.sum_add_distrib, hP₁_sq, hP₂_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, two_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ (Nat.factorial (2 * m)),
      ← two_smul ℝ ((Nat.factorial (2 * m) : ℝ) • ∏ r : Fin (2 * m), M r), smul_smul]
  have hcomb : IsSumOfBinomialSquares
      ((2 * m : ℝ) • (permMonomSum m 1 M - permMonomSum m m M) +
        (m : ℝ) • ∑ σ : Equiv.Perm (Fin (2 * m)), (P₁ σ - P₂ σ) ^ 2) :=
    (htel.smul (by positivity)).add (hcomp_sobs.smul (by positivity))
  have hfact_pos : (0 : ℝ) < (Nat.factorial (2 * m) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnat : 2 * m * Nat.factorial (2 * m - 1) = Nat.factorial (2 * m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * m ≠ 0)
    rw [hk, Nat.succ_sub_one, Nat.factorial_succ]
  have hcomb_eq : (2 * m : ℝ) • (permMonomSum m 1 M - permMonomSum m m M) +
      (m : ℝ) • ∑ σ : Equiv.Perm (Fin (2 * m)), (P₁ σ - P₂ σ) ^ 2 =
      (Nat.factorial (2 * m) : ℝ) •
        (∑ r : Fin (2 * m), M r ^ (2 * m) - C (2 * m : ℝ) * ∏ r : Fin (2 * m), M r) := by
    rw [permMonomSum_one hm M, hcomp_eval]
    simp only [Algebra.smul_def, map_mul, map_ofNat, map_natCast]
    have hfact_poly : (2 : MvPolynomial (Fin n) ℝ) * (m : MvPolynomial (Fin n) ℝ) *
        (Nat.factorial (2 * m - 1) : MvPolynomial (Fin n) ℝ) =
        (Nat.factorial (2 * m) : MvPolynomial (Fin n) ℝ) := by
      exact_mod_cast (congrArg (Nat.cast : ℕ → MvPolynomial (Fin n) ℝ) hnat)
    linear_combination (∑ i : Fin (2 * m), M i ^ (2 * m)) * hfact_poly
  rw [hcomb_eq] at hcomb
  have hfinal := hcomb.smul (c := (1 / (Nat.factorial (2 * m) : ℝ))) (by positivity)
  rw [smul_smul, one_div_mul_cancel hfact_pos.ne', one_smul] at hfinal
  exact hfinal

end HurwitzProof

section GpSummands

variable {n : ℕ}

private noncomputable def repeatMonomial {m : ℕ} (negFirst : Bool)
    (w : Fin (n + 1) → ℕ) (hw : ∑ j : Fin (n + 1), w j = 2 * m)
    (U : Fin (n + 1) → MvPolynomial (Fin n) ℝ) : Fin (2 * m) → MvPolynomial (Fin n) ℝ :=
  fun r ↦
    let j : Fin (n + 1) :=
      Finset.min' (Finset.univ.filter (fun j : Fin (n + 1) =>
        r.1 < ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ j), w i))
        ⟨⟨n, Nat.lt_succ_self n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hfull : Finset.univ.filter (fun i : Fin (n + 1) => i ≤ ⟨n, Nat.lt_succ_self n⟩) =
              Finset.univ := Finset.filter_true_of_mem fun i _ ↦ Fin.is_le i
          rw [hfull, hw]
          exact r.2⟩⟩
    if negFirst && r.1 == 0 then -U j else U j

private lemma repeatMonomial_props {m : ℕ} (hm : 1 ≤ m) (negFirst : Bool)
    (w : Fin (n + 1) → ℕ) (hw : ∑ j : Fin (n + 1), w j = 2 * m)
    (U : Fin (n + 1) → MvPolynomial (Fin n) ℝ)
    (hU : ∀ j, ∃ (γ : Fin n →₀ ℕ) (c : ℝ), U j = monomial γ c) :
    (∀ r, ∃ (γ : Fin n →₀ ℕ) (c : ℝ),
      repeatMonomial negFirst w hw U r = monomial γ c) ∧
      (∑ r : Fin (2 * m), repeatMonomial negFirst w hw U r ^ (2 * m) =
        ∑ j : Fin (n + 1), (w j : ℝ) • U j ^ (2 * m)) ∧
      (∏ r : Fin (2 * m), repeatMonomial negFirst w hw U r =
        (if negFirst then -1 else 1) * ∏ j : Fin (n + 1), U j ^ w j) := by
  let pref : Fin (n + 1) → ℕ := fun j ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ j), w i
  let idxOf : Fin (2 * m) → Fin (n + 1) := fun r ↦
    Finset.min' (Finset.univ.filter (fun j : Fin (n + 1) => r.1 < pref j))
      ⟨⟨n, Nat.lt_succ_self n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hfull : Finset.univ.filter (fun i : Fin (n + 1) => i ≤ ⟨n, Nat.lt_succ_self n⟩) =
            Finset.univ := Finset.filter_true_of_mem fun i _ ↦ Fin.is_le i
        change r.1 < pref ⟨n, Nat.lt_succ_self n⟩
        simp only [pref, hfull, hw, r.2]⟩⟩
  have hpref_zero : ∀ j : Fin (n + 1), j.1 = 0 → pref j = w j := by
    intro j hj
    have hsub : Finset.univ.filter (fun i : Fin (n + 1) => i ≤ j) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    simp [pref, hsub]
  have hidxOf_iff : ∀ (r : Fin (2 * m)) (j : Fin (n + 1)),
      idxOf r = j ↔ (pref j - w j ≤ r.1 ∧ r.1 < pref j) := by
    intro r j
    have hlt_min : r.1 < pref (idxOf r) :=
      (Finset.mem_filter.mp
        (Finset.min'_mem (Finset.univ.filter (fun q : Fin (n + 1) => r.1 < pref q)) _)).2
    have hmin_le : ∀ q : Fin (n + 1), r.1 < pref q → idxOf r ≤ q :=
      fun q hq ↦ Finset.min'_le _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
    have hprev_eq : ∀ q : Fin (n + 1), pref q - w q =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < q), w i := by
      intro q
      have hsub : Finset.univ.filter (fun i : Fin (n + 1) => i ≤ q) =
          insert q (Finset.univ.filter (fun i : Fin (n + 1) => i < q)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      have hnot : q ∉ Finset.univ.filter (fun i : Fin (n + 1) => i < q) := by
        simp
      have hsum : pref q = w q + ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < q), w i := by
        dsimp only [pref]
        rw [hsub, Finset.sum_insert hnot]
      omega
    refine ⟨fun heq ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    · rw [← heq]
      refine ⟨?_, hlt_min⟩
      rcases hidx : idxOf r with ⟨k, hk⟩
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have h0 : (⟨0, hk⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
        rw [h0, hpref_zero _ rfl]
        omega
      · let prev : Fin (n + 1) := ⟨k - 1, by omega⟩
        have hprev_lt : prev < idxOf r := by
          rw [hidx]
          exact Fin.mk_lt_mk.mpr (Nat.sub_lt hpos Nat.one_pos)
        have hnot_lt : ¬ (r.1 < pref prev) := fun hlt ↦
          not_lt_of_ge (hmin_le prev hlt) hprev_lt
        have hle_pref : w ⟨k, hk⟩ ≤ pref ⟨k, hk⟩ := by
          dsimp [pref]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
        have hprev_sum : pref ⟨k, hk⟩ - w ⟨k, hk⟩ = pref prev := by
          rw [hprev_eq]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, prev]
          omega
        omega
    · refine le_antisymm (hmin_le j hhi) ?_
      by_contra hlt
      rw [not_le] at hlt
      have hle_prev : pref (idxOf r) ≤ pref j - w j := by
        rw [hprev_eq]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.trans_lt hlt
      omega
  have hcard_fiber : ∀ j : Fin (n + 1),
      (Finset.univ.filter (fun r : Fin (2 * m) => idxOf r = j)).card = w j := by
    intro j
    have hle : w j ≤ pref j := by
      dsimp [pref]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    have hpref_le : pref j ≤ 2 * m := by
      rw [← hw]
      dsimp [pref]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun i _ ↦ Finset.mem_univ i)
        (fun _ _ _ ↦ Nat.zero_le _)
    have hbij : (Finset.univ.filter (fun r : Fin (2 * m) => idxOf r = j)).card =
        (Finset.range (w j)).card := by
      refine Finset.card_bij (fun r _ ↦ r.1 - (pref j - w j))
        (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun s hs ↦ ?_)
      · have hbounds := (hidxOf_iff r j).mp (Finset.mem_filter.mp hr).2
        exact Finset.mem_range.mpr (by omega)
      · have hb₁ := (hidxOf_iff r₁ j).mp (Finset.mem_filter.mp hr₁).2
        have hb₂ := (hidxOf_iff r₂ j).mp (Finset.mem_filter.mp hr₂).2
        exact Fin.ext (by omega)
      · rw [Finset.mem_range] at hs
        have hlt_2m : pref j - w j + s < 2 * m := by omega
        have hlt_pref : pref j - w j + s < pref j := by omega
        refine ⟨⟨pref j - w j + s, hlt_2m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hidxOf_iff ⟨pref j - w j + s, hlt_2m⟩ j).mpr ⟨Nat.le_add_right _ _, hlt_pref⟩⟩,
          Nat.add_sub_cancel_left _ _⟩
    rw [hbij, Finset.card_range]
  refine ⟨fun r ↦ ?_, ?_, ?_⟩
  · obtain ⟨γ, c, hc⟩ := hU (idxOf r)
    change ∃ γ c, (if negFirst && r.1 == 0 then -U (idxOf r) else U (idxOf r)) = monomial γ c
    split_ifs
    · exact ⟨γ, -c, by rw [hc, ← map_neg]⟩
    · exact ⟨γ, c, hc⟩
  · have hpow_eq : ∀ r : Fin (2 * m),
        repeatMonomial negFirst w hw U r ^ (2 * m) = U (idxOf r) ^ (2 * m) := by
      intro r
      change (if negFirst && r.1 == 0 then -U (idxOf r) else U (idxOf r)) ^ (2 * m) =
        U (idxOf r) ^ (2 * m)
      split_ifs
      · rw [neg_pow, Even.neg_one_pow (even_two_mul m), one_mul]
      · rfl
    simp_rw [hpow_eq]
    rw [← Finset.sum_fiberwise Finset.univ idxOf (fun r ↦ U (idxOf r) ^ (2 * m))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * m) => idxOf r = j),
        U (idxOf r) ^ (2 * m) =
        ∑ _r ∈ Finset.univ.filter (fun r : Fin (2 * m) => idxOf r = j), U j ^ (2 * m) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, Finset.sum_const, hcard_fiber j, Nat.cast_smul_eq_nsmul]
  · let r₀ : Fin (2 * m) := ⟨0, by omega⟩
    have hr₀_mem : r₀ ∈ Finset.univ := Finset.mem_univ r₀
    have hprod_split : ∏ r : Fin (2 * m), repeatMonomial negFirst w hw U r =
        repeatMonomial negFirst w hw U r₀ *
          ∏ r ∈ Finset.univ.erase r₀, repeatMonomial negFirst w hw U r :=
      (Finset.mul_prod_erase Finset.univ _ hr₀_mem).symm
    have hrest_val : ∀ r ∈ Finset.univ.erase r₀,
        repeatMonomial negFirst w hw U r = U (idxOf r) := by
      intro r hr
      have hr_ne : r.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
      change (if negFirst && r.1 == 0 then -U (idxOf r) else U (idxOf r)) = U (idxOf r)
      simp [hr_ne]
    have hprod_U : ∏ r : Fin (2 * m), repeatMonomial negFirst w hw U r =
        (if negFirst then -1 else 1) * ∏ r : Fin (2 * m), U (idxOf r) := by
      rw [hprod_split, Finset.prod_congr rfl hrest_val]
      cases negFirst
      · have hr₀_val : repeatMonomial false w hw U r₀ = U (idxOf r₀) := by
          change (if false && r₀.1 == 0 then -U (idxOf r₀) else U (idxOf r₀)) = U (idxOf r₀)
          simp
        rw [hr₀_val, Finset.mul_prod_erase Finset.univ (fun r ↦ U (idxOf r)) hr₀_mem]
        simp
      · have hr₀_val : repeatMonomial true w hw U r₀ = -U (idxOf r₀) := by
          change (if true && r₀.1 == 0 then -U (idxOf r₀) else U (idxOf r₀)) = -U (idxOf r₀)
          simp [r₀]
        rw [hr₀_val, neg_mul,
          Finset.mul_prod_erase Finset.univ (fun r ↦ U (idxOf r)) hr₀_mem]
        simp
    rw [hprod_U]
    congr 1
    rw [← Finset.prod_fiberwise Finset.univ idxOf (fun r ↦ U (idxOf r))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hconst : ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * m) => idxOf r = j), U (idxOf r) =
        ∏ _r ∈ Finset.univ.filter (fun r : Fin (2 * m) => idxOf r = j), U j := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, Finset.prod_const, hcard_fiber j]

private lemma X_prod_eq_monomial (α : Fin n →₀ ℕ) :
    (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ α i) = monomial α 1 := by
  simp_rw [X_pow_eq_monomial]
  have hgen : ∀ s : Finset (Fin n),
      ∏ i ∈ s, (monomial (Finsupp.single i (α i)) (1 : ℝ)) =
        monomial (∑ i ∈ s, Finsupp.single i (α i)) 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, mul_one]
  rw [hgen Finset.univ, Finsupp.univ_sum_single]

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (r : ℝ) :
    ∏ i ∈ s, g i ^ r = (∏ i ∈ s, g i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hg a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

private lemma isSumOfBinomialSquares_gp_core {m : ℕ} (hm : 1 ≤ m)
    {f : MvPolynomial (Fin n) ℝ} {α : Fin n →₀ ℕ}
    (z : Fin n → ℝ) (hz_nonneg : ∀ i, 0 ≤ z i) (hz_zero : ∀ i, z i = 0 ↔ α i = 0)
    (w_last : ℕ) (z_last : ℝ) (hz_last_nonneg : 0 ≤ z_last)
    (hz_last_zero : z_last = 0 ↔ w_last = 0)
    (hsum_w : ∑ i : Fin n, α i + w_last = 2 * m)
    (hprod_eq : (∏ i : Fin n, (z i / (α i : ℝ)) ^ α i) *
        (z_last / (w_last : ℝ)) ^ w_last =
      (f.coeff α / ((2 * m : ℕ) : ℝ)) ^ (2 * m)) :
    IsSumOfBinomialSquares
      (∑ i : Fin n, C (z i) * X i ^ (2 * m) + C z_last + C (f.coeff α) * monomial α 1) := by
  have hd_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  let U : Fin (n + 1) → MvPolynomial (Fin n) ℝ := Fin.snoc
    (fun i : Fin n ↦ C ((z i / (α i : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))) * X i)
    (C ((z_last / (w_last : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))))
  let w : Fin (n + 1) → ℕ := Fin.snoc α w_last
  have hw : ∑ j : Fin (n + 1), w j = 2 * m := by
    rw [Fin.sum_univ_castSucc]
    simp [w, hsum_w]
  have hU_mono : ∀ j, ∃ (γ : Fin n →₀ ℕ) (c : ℝ), U j = monomial γ c := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · refine ⟨0, (z_last / (w_last : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ)), ?_⟩
      simp [U]
    · simp only [U, Fin.snoc_castSucc]
      obtain ⟨γ, c, hX⟩ := isSingleMonomial_X (n := n) i
      rw [hX, C_mul_monomial]
      exact ⟨γ, _, rfl⟩
  let negFirst : Bool := decide (0 < f.coeff α)
  let M := repeatMonomial negFirst w hw U
  obtain ⟨hM_mono, hM_sum, hM_prod⟩ := repeatMonomial_props hm negFirst w hw U hU_mono
  have hag := isSumOfBinomialSquares_hurwitz_agiform hm M hM_mono
  have hrpow_pow : ∀ x : ℝ, 0 ≤ x →
      (x ^ (1 / ((2 * m : ℕ) : ℝ))) ^ (2 * m) = x := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hsum_id : ∑ j : Fin (n + 1), (w j : ℝ) • U j ^ (2 * m) =
      ∑ i : Fin n, C (z i) * X i ^ (2 * m) + C z_last := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [U, w, Fin.snoc_castSucc, mul_pow, ← map_pow]
      rw [hrpow_pow _ (div_nonneg (hz_nonneg i) (Nat.cast_nonneg _)),
        Algebra.smul_def, ← mul_assoc]
      have hC_mul : (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) (α i : ℝ) *
          C (z i / (α i : ℝ)) = C ((α i : ℝ) * (z i / (α i : ℝ))) := by
        change C (α i : ℝ) * C (z i / (α i : ℝ)) = _
        rw [← map_mul]
      rw [hC_mul]
      by_cases hαi : α i = 0
      · simp [hαi, (hz_zero i).mpr hαi]
      · have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
        rw [mul_div_cancel₀ _ hαi_pos.ne']
    · simp only [U, w, Fin.snoc_last, ← map_pow]
      rw [hrpow_pow _ (div_nonneg hz_last_nonneg (Nat.cast_nonneg _)), Algebra.smul_def]
      have hC_mul : (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) (w_last : ℝ) *
          C (z_last / (w_last : ℝ)) = C ((w_last : ℝ) * (z_last / (w_last : ℝ))) := by
        change C (w_last : ℝ) * C (z_last / (w_last : ℝ)) = _
        rw [← map_mul]
      rw [hC_mul]
      by_cases hw0 : w_last = 0
      · simp [hw0, hz_last_zero.mpr hw0]
      · have hw_pos : (0 : ℝ) < (w_last : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
        rw [mul_div_cancel₀ _ hw_pos.ne']
  have hprod_id : C ((2 * m : ℕ) : ℝ) *
      ((if negFirst then -1 else 1) * ∏ j : Fin (n + 1), U j ^ w j) =
      -(C (f.coeff α) * monomial α 1) := by
    rw [Fin.prod_univ_castSucc]
    simp only [U, w, Fin.snoc_castSucc, Fin.snoc_last, ← map_pow]
    have hsplit : ∏ i : Fin n,
        (C ((z i / (α i : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))) * X i) ^ α i =
        C (∏ i : Fin n, ((z i / (α i : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))) ^ α i) *
          ∏ i : Fin n, X i ^ α i := by
      simp_rw [mul_pow, ← map_pow]
      rw [Finset.prod_mul_distrib, map_prod]
    rw [hsplit, X_prod_eq_monomial]
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ z i / (α i : ℝ) :=
      fun i _ ↦ div_nonneg (hz_nonneg i) (Nat.cast_nonneg _)
    have hnn_last : 0 ≤ z_last / (w_last : ℝ) :=
      div_nonneg hz_last_nonneg (Nat.cast_nonneg _)
    have hcoeff_prod : (∏ i : Fin n, ((z i / (α i : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))) ^ α i) *
        ((z_last / (w_last : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))) ^ w_last =
        |f.coeff α| / ((2 * m : ℕ) : ℝ) := by
      have hi_eq : ∀ i : Fin n,
          ((z i / (α i : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))) ^ α i =
            ((z i / (α i : ℝ)) ^ α i) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
        intro i
        rw [← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (hnn i (Finset.mem_univ i)),
          ← Real.rpow_mul (hnn i (Finset.mem_univ i)), mul_comm]
      have hlast_eq : ((z_last / (w_last : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))) ^ w_last =
          ((z_last / (w_last : ℝ)) ^ w_last) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hnn_last,
          ← Real.rpow_mul hnn_last, mul_comm]
      simp_rw [hi_eq, hlast_eq]
      rw [prod_rpow_nonneg Finset.univ (fun i ↦ (z i / (α i : ℝ)) ^ α i)
        (fun i hi ↦ pow_nonneg (hnn i hi) _),
        ← Real.mul_rpow (Finset.prod_nonneg fun i hi ↦ pow_nonneg (hnn i hi) _)
          (pow_nonneg hnn_last _),
        hprod_eq]
      have hpow_abs : (f.coeff α / ((2 * m : ℕ) : ℝ)) ^ (2 * m) =
          (|f.coeff α| / ((2 * m : ℕ) : ℝ)) ^ (2 * m) := by
        rw [div_pow, div_pow, Even.pow_abs (even_two_mul m)]
      rw [hpow_abs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    have hsgn_abs : (if negFirst then (-1 : ℝ) else 1) * |f.coeff α| = -f.coeff α := by
      by_cases hpos : 0 < f.coeff α
      · have hn : negFirst = true := decide_eq_true hpos
        simp [hn, abs_of_pos hpos]
      · have hn : negFirst = false := decide_eq_false hpos
        simp [hn, abs_of_nonpos (le_of_not_gt hpos)]
    have hif_C : (if negFirst then (-1 : MvPolynomial (Fin n) ℝ) else 1) =
        C (if negFirst then (-1 : ℝ) else 1) := by
      cases negFirst <;> simp
    rw [hif_C]
    calc C ((2 * m : ℕ) : ℝ) *
          (C (if negFirst then (-1 : ℝ) else 1) *
            ((C (∏ i : Fin n, ((z i / (α i : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))) ^ α i) *
              monomial α 1) *
              C (((z_last / (w_last : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))) ^ w_last)))
        = C (((2 * m : ℕ) : ℝ) * (if negFirst then (-1 : ℝ) else 1) *
            ((∏ i : Fin n, ((z i / (α i : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))) ^ α i) *
              ((z_last / (w_last : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ))) ^ w_last)) *
            monomial α 1 := by
          simp only [map_mul]
          ring
      _ = C (((2 * m : ℕ) : ℝ) * (if negFirst then (-1 : ℝ) else 1) *
            (|f.coeff α| / ((2 * m : ℕ) : ℝ))) * monomial α 1 := by
          rw [hcoeff_prod]
      _ = C ((if negFirst then (-1 : ℝ) else 1) * |f.coeff α|) * monomial α 1 := by
          congr 2
          field_simp [hd_pos.ne']
      _ = -(C (f.coeff α) * monomial α 1) := by
          rw [hsgn_abs, map_neg, neg_mul]
  rw [hM_sum, hM_prod, hsum_id] at hag
  have hpoly_eq : ∑ i : Fin n, C (z i) * X i ^ (2 * m) + C z_last -
      C (2 * m : ℝ) * ((if negFirst then -1 else 1) * ∏ j : Fin (n + 1), U j ^ w j) =
      ∑ i : Fin n, C (z i) * X i ^ (2 * m) + C z_last + C (f.coeff α) * monomial α 1 := by
    have h2m : (C (2 * m : ℝ) : MvPolynomial (Fin n) ℝ) = C ((2 * m : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [h2m, hprod_id, sub_neg_eq_add]
  simpa only [hpoly_eq] using hag

/-- For a top-degree exponent `α ∈ Δ(f)^{=d}` (`d = 2 * m ≥ 2`) and feasible coordinate values
`z : Fin n → ℝ` satisfying `∀ i, 0 ≤ z i`, `(z i = 0 ↔ α i = 0)`, and
`∏ i, (z i / α i) ^ α i = (f.coeff α / d) ^ d`, the polynomial
`∑ i, C (z i) * X i ^ d + C (f.coeff α) * monomial α 1` is a sum of binomial squares. -/
theorem isSumOfBinomialSquares_gp_summand_eq {m : ℕ} (hm : 1 ≤ m)
    {f : MvPolynomial (Fin n) ℝ} {α : Fin n →₀ ℕ} (hα : α ∈ deltaEqSet (2 * m) f)
    (z : Fin n → ℝ) (hz_nonneg : ∀ i, 0 ≤ z i) (hz_zero : ∀ i, z i = 0 ↔ α i = 0)
    (heq : ∏ i : Fin n, (z i / (α i : ℝ)) ^ α i =
      (f.coeff α / ((2 * m : ℕ) : ℝ)) ^ (2 * m)) :
    IsSumOfBinomialSquares
      (∑ i : Fin n, C (z i) * X i ^ (2 * m) + C (f.coeff α) * monomial α 1) := by
  have hnorm : ∑ i : Fin n, α i + 0 = 2 * m := by
    rw [add_zero, ← multiIndexNorm_eq_sum]
    exact (mem_deltaEqSet_iff.mp hα).2
  have hprod : (∏ i : Fin n, (z i / (α i : ℝ)) ^ α i) * ((0 : ℝ) / ((0 : ℕ) : ℝ)) ^ 0 =
      (f.coeff α / ((2 * m : ℕ) : ℝ)) ^ (2 * m) := by
    simpa using heq
  have hcore := isSumOfBinomialSquares_gp_core hm z hz_nonneg hz_zero 0 0 le_rfl
    (by simp) hnorm hprod
  simpa using hcore

/-- For a strict-degree exponent `α ∈ Δ(f)^{<d}` (`d = 2 * m ≥ 2`) and feasible coordinate values
`z : Fin n → ℝ` satisfying `∀ i, 0 ≤ z i` and `(z i = 0 ↔ α i = 0)`, the polynomial
`∑ i, C (z i) * X i ^ d + C ((d - |α|) * ((f.coeff α / d) ^ d *
∏ i, (α i ^ α i / z i ^ α i)) ^ (1 / (d - |α|))) + C (f.coeff α) * monomial α 1`
is a sum of binomial squares. -/
theorem isSumOfBinomialSquares_gp_summand_lt {m : ℕ} (hm : 1 ≤ m)
    {f : MvPolynomial (Fin n) ℝ} {α : Fin n →₀ ℕ} (hα : α ∈ deltaLtSet (2 * m) f)
    (z : Fin n → ℝ) (hz_nonneg : ∀ i, 0 ≤ z i) (hz_zero : ∀ i, z i = 0 ↔ α i = 0) :
    IsSumOfBinomialSquares
      (∑ i : Fin n, C (z i) * X i ^ (2 * m) +
        C (((2 * m - multiIndexNorm α : ℕ) : ℝ) *
          ((f.coeff α / ((2 * m : ℕ) : ℝ)) ^ (2 * m) *
            ∏ i : Fin n, ((α i : ℝ) ^ α i / z i ^ α i)) ^
              (1 / ((2 * m - multiIndexNorm α : ℕ) : ℝ))) +
        C (f.coeff α) * monomial α 1) := by
  have hd_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hfα_ne : f.coeff α ≠ 0 := coeff_ne_zero_of_mem_deltaSet (mem_deltaLtSet_iff.mp hα).1
  have hlt : multiIndexNorm α < 2 * m := (mem_deltaLtSet_iff.mp hα).2
  let w_last : ℕ := 2 * m - multiIndexNorm α
  have hw_pos : 0 < w_last := by omega
  have hw_rpos : (0 : ℝ) < (w_last : ℝ) := Nat.cast_pos.mpr hw_pos
  let base : ℝ := (f.coeff α / ((2 * m : ℕ) : ℝ)) ^ (2 * m) *
    ∏ i : Fin n, ((α i : ℝ) ^ α i / z i ^ α i)
  have hbase_pos : 0 < base := by
    refine mul_pos ?_ (Finset.prod_pos fun i _ ↦ ?_)
    · rw [div_pow, ← Even.pow_abs (even_two_mul m)]
      positivity
    · by_cases hαi : α i = 0
      · simp [hαi]
      · have hzi_pos : 0 < z i :=
          lt_of_le_of_ne (hz_nonneg i) (fun h ↦ hαi ((hz_zero i).mp h.symm))
        have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
        positivity
  let z_last : ℝ := (w_last : ℝ) * base ^ (1 / (w_last : ℝ))
  have hz_last_pos : 0 < z_last := mul_pos hw_rpos (Real.rpow_pos_of_pos hbase_pos _)
  have hsum_w : ∑ i : Fin n, α i + w_last = 2 * m := by
    rw [← multiIndexNorm_eq_sum]
    omega
  have hinv_prod : (∏ i : Fin n, (z i / (α i : ℝ)) ^ α i) *
      (∏ i : Fin n, ((α i : ℝ) ^ α i / z i ^ α i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hαi : α i = 0
    · simp [hαi]
    · have hzi_pos : 0 < z i :=
        lt_of_le_of_ne (hz_nonneg i) (fun h ↦ hαi ((hz_zero i).mp h.symm))
      have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
      rw [div_pow]
      field_simp [hzi_pos.ne', hαi_pos.ne']
  have hprod_eq : (∏ i : Fin n, (z i / (α i : ℝ)) ^ α i) *
      (z_last / (w_last : ℝ)) ^ w_last =
      (f.coeff α / ((2 * m : ℕ) : ℝ)) ^ (2 * m) := by
    have hz_div : z_last / (w_last : ℝ) = base ^ (1 / (w_last : ℝ)) := by
      simp only [z_last]
      field_simp [hw_rpos.ne']
    have hpow_base : (base ^ (1 / (w_last : ℝ))) ^ w_last = base := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hw_rpos.ne',
        Real.rpow_one]
    rw [hz_div, hpow_base]
    dsimp [base]
    rw [← mul_assoc, mul_comm (∏ i : Fin n, (z i / (α i : ℝ)) ^ α i),
      mul_assoc ((f.coeff α / ((2 * m : ℕ) : ℝ)) ^ (2 * m)), hinv_prod, mul_one]
  exact isSumOfBinomialSquares_gp_core hm z hz_nonneg hz_zero w_last z_last hz_last_pos.le
    ⟨fun h ↦ absurd h hz_last_pos.ne', fun h ↦ absurd h hw_pos.ne'⟩ hsum_w hprod_eq

end GpSummands

end Papers.arxiv_2510_03105
