module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franziskus Wiesnet, "Material
   Interpretation and Constructive Analysis of Maximal Ideals in $\mathbb{Z}[X]$",
   arXiv:2503.19833, https://arxiv.org/abs/2503.19833. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.CancelLeads
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2503_19833.Defs

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-!
# Constructive Analysis and the `MaxZX` Algorithm

Constructive proof that every explicit maximal ideal in $\mathbb{Z}[X]$ contains a prime number
and extraction of the `MaxZX` decision/refutation procedure for *Material Interpretation and
Constructive Analysis of Maximal Ideals in $\mathbb{Z}[X]$* (`arXiv:2503.19833`).

## Main declarations

- `Papers.arxiv_2503_19833.listProdMemOrWitness`,
  `Papers.arxiv_2503_19833.finProdMemOrWitness`,
  `Papers.arxiv_2503_19833.exists_mem_of_prod_mem_or_evidence`: constructive primality of
  explicit maximal ideals over finite products in a commutative ring.
- `Papers.arxiv_2503_19833.polyPseudoDiv`,
  `Papers.arxiv_2503_19833.polyPseudoDiv_spec`,
  `Papers.arxiv_2503_19833.exists_pow_leadingCoeff_mul_add_degree_lt`: pseudo-division in
  $\mathbb{Z}[X]$ clearing leading-coefficient denominators.
- `Papers.arxiv_2503_19833.maxZX`,
  `Papers.arxiv_2503_19833.exists_prime_mem_or_notExplicitMaximalEvidence`,
  `Papers.arxiv_2503_19833.exists_prime_mem_or_witness`,
  `Papers.arxiv_2503_19833.exists_prime_mem_of_isExplicitMaximalIdeal`: constructive `MaxZX`
  procedure and main theorem producing either a prime number in `M` or refutation evidence for
  `(M, ν)`.
- `Papers.arxiv_2503_19833.maxZX_const_false_const_one`,
  `Papers.arxiv_2503_19833.maxZX_two_X_sub_one_const_two`: concrete refutation witnesses
  computed by `maxZX` on sample non-maximal pairs over $\mathbb{Z}[X]$.

## Source correspondence

- `Lem:MaxToPrime`: `listProdMemOrWitness`, `finProdMemOrWitness`,
  `exists_mem_of_prod_mem_or_evidence`.
- `Lem:PolyDivision`: `polyPseudoDiv`, `polyPseudoDiv_spec`,
  `exists_pow_leadingCoeff_mul_add_degree_lt`.
- `Thm:Main`: `maxZX`, `exists_prime_mem_or_notExplicitMaximalEvidence`,
  `exists_prime_mem_or_witness`, `exists_prime_mem_of_isExplicitMaximalIdeal`.
- `Sec:ConstrCont`: `maxZX`, `maxZX_const_false_const_one`, `maxZX_two_X_sub_one_const_two`.
-/

@[expose] public section

namespace Papers.arxiv_2503_19833

open Polynomial Matrix

section MaxToPrime

/-- Constructive primality for list products: given `l` with `l.prod ∈ M`, produces either an
element of `l` belonging to `M` or a `NotExplicitMaximalWitness` for `(M, ν)`. -/
def listProdMemOrWitness {R : Type*} [CommRing R] (M : R → Bool) (ν : R → R) :
    (l : List R) → M l.prod = true →
      (Σ' a : R, a ∈ l ∧ M a = true) ⊕ NotExplicitMaximalWitness R M ν
  | [], hprod => Sum.inr (.oneMem (by simpa using hprod))
  | a :: t, hprod =>
    match ha : M a with
    | true => Sum.inl ⟨a, List.mem_cons_self, ha⟩
    | false =>
      match hinv : M (a * ν a - 1) with
      | false => Sum.inr (.notUnitMod a ha hinv)
      | true =>
        have hprod' : M (a * t.prod) = true := by simpa using hprod
        match hmul1 : M (ν a * (a * t.prod)) with
        | false => Sum.inr (.mulNotMem (ν a) (a * t.prod) hprod' hmul1)
        | true =>
          match hmul2 : M (-(t.prod) * (a * ν a - 1)) with
          | false => Sum.inr (.mulNotMem (-(t.prod)) (a * ν a - 1) hinv hmul2)
          | true =>
            match hsum : M (-(t.prod) * (a * ν a - 1) + ν a * (a * t.prod)) with
            | false => Sum.inr (.addNotMem _ _ hmul2 hmul1 hsum)
            | true =>
              have ht : M t.prod = true := by
                have heq : -(t.prod) * (a * ν a - 1) + ν a * (a * t.prod) = t.prod := by ring
                rwa [heq] at hsum
              match listProdMemOrWitness M ν t ht with
              | Sum.inl ⟨x, hx, hxM⟩ => Sum.inl ⟨x, List.mem_cons_of_mem a hx, hxM⟩
              | Sum.inr w => Sum.inr w

/-- Constructive primality for finite indexed products: given `∏ i, a i ∈ M`, produces either an
index `i` with `a i ∈ M` or a `NotExplicitMaximalWitness` for `(M, ν)`. -/
def finProdMemOrWitness {R : Type*} [CommRing R] (M : R → Bool) (ν : R → R)
    {n : ℕ} (a : Fin n → R) (hprod : M (∏ i, a i) = true) :
    (Σ' i : Fin n, M (a i) = true) ⊕ NotExplicitMaximalWitness R M ν :=
  match n with
  | 0 => Sum.inr (.oneMem (by simpa using hprod))
  | m + 1 =>
    match ha0 : M (a 0) with
    | true => Sum.inl ⟨0, ha0⟩
    | false =>
      match hinv : M (a 0 * ν (a 0) - 1) with
      | false => Sum.inr (.notUnitMod (a 0) ha0 hinv)
      | true =>
        let tail : R := ∏ i : Fin m, a i.succ
        have hprod' : M (a 0 * tail) = true := by
          simpa [tail, Fin.prod_univ_succ] using hprod
        match hmul1 : M (ν (a 0) * (a 0 * tail)) with
        | false => Sum.inr (.mulNotMem (ν (a 0)) (a 0 * tail) hprod' hmul1)
        | true =>
          match hmul2 : M (-tail * (a 0 * ν (a 0) - 1)) with
          | false => Sum.inr (.mulNotMem (-tail) (a 0 * ν (a 0) - 1) hinv hmul2)
          | true =>
            match hsum : M (-tail * (a 0 * ν (a 0) - 1) + ν (a 0) * (a 0 * tail)) with
            | false => Sum.inr (.addNotMem _ _ hmul2 hmul1 hsum)
            | true =>
              have htail : M tail = true := by
                have heq : -tail * (a 0 * ν (a 0) - 1) + ν (a 0) * (a 0 * tail) = tail := by
                  ring
                rwa [heq] at hsum
              match finProdMemOrWitness M ν (fun i : Fin m ↦ a i.succ) htail with
              | Sum.inl ⟨i, hi⟩ => Sum.inl ⟨i.succ, hi⟩
              | Sum.inr w => Sum.inr w

/-- Propositional form of constructive primality for finite products: if `∏ i, a i ∈ M`, then
either some `a i ∈ M` or there is evidence that `(M, ν)` is not an explicit maximal ideal. -/
theorem exists_mem_of_prod_mem_or_evidence {R : Type*} [CommRing R]
    (M : R → Bool) (ν : R → R) {n : ℕ} (a : Fin n → R)
    (hprod : M (∏ i, a i) = true) :
    (∃ i : Fin n, M (a i) = true) ∨ HasNotExplicitMaximalEvidence M ν :=
  match finProdMemOrWitness M ν a hprod with
  | Sum.inl ⟨i, hi⟩ => Or.inl ⟨i, hi⟩
  | Sum.inr w => Or.inr w.toProp

end MaxToPrime

section PolyDivision

private theorem cancelLeads_measure_lt {f g : ℤ[X]}
    (hfg : f.natDegree ≤ g.natDegree) :
    (if f.cancelLeads g = 0 then 0 else (f.cancelLeads g).natDegree + 1) <
      g.natDegree + 1 := by
  by_cases hr : f.cancelLeads g = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte, Nat.add_lt_add_iff_right]
    have hg0 : 0 < g.natDegree := by
      by_contra hle
      have hgn : g.natDegree = 0 := Nat.eq_zero_of_not_pos hle
      have hfn : f.natDegree = 0 := Nat.le_zero.mp (hfg.trans_eq hgn)
      apply hr
      rw [Polynomial.cancelLeads, hfn, hgn, Nat.sub_self, pow_zero, mul_one]
      have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfn
      have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgn
      rw [hfC, hgC]
      simp only [Polynomial.leadingCoeff_C]
      ring
    exact Polynomial.natDegree_cancelLeads_lt_of_natDegree_le_natDegree hfg hg0

private theorem cancelLeads_eq_of_natDegree_le {f g : ℤ[X]}
    (hfg : f.natDegree ≤ g.natDegree) :
    f.cancelLeads g =
      C f.leadingCoeff * g - C g.leadingCoeff * X ^ (g.natDegree - f.natDegree) * f := by
  rw [Polynomial.cancelLeads, Nat.sub_eq_zero_of_le hfg, pow_zero, mul_one]

/-- Polynomial pseudo-division in `ℤ[X]`: given divisor `f` and dividend `g`, computes a pair
`(k, h)` such that `C (f.leadingCoeff ^ k) * g + h * f` has degree strictly smaller than `f`
whenever `f.leadingCoeff ≠ 0`. -/
noncomputable def polyPseudoDiv (f g : ℤ[X]) : ℕ × ℤ[X] :=
  if h : f = 0 ∨ g.degree < f.degree then
    (0, 0)
  else
    let r := f.cancelLeads g
    let res := polyPseudoDiv f r
    (res.1 + 1,
      res.2 - C (f.leadingCoeff ^ res.1 * g.leadingCoeff) * X ^ (g.natDegree - f.natDegree))
termination_by if g = 0 then 0 else g.natDegree + 1
decreasing_by
  push Not at h
  have hg : g ≠ 0 := by
    rintro rfl
    rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree h.1] at h
    exact absurd h.2 (not_le_of_gt (WithBot.bot_lt_coe _))
  have hfg : f.natDegree ≤ g.natDegree := by
    have hdeg := h.2
    rw [Polynomial.degree_eq_natDegree h.1, Polynomial.degree_eq_natDegree hg] at hdeg
    exact WithBot.coe_le_coe.mp hdeg
  simpa [hg] using cancelLeads_measure_lt hfg

/-- Correctness specification for `polyPseudoDiv`: when `f.leadingCoeff ≠ 0`, the remainder
`C (f.leadingCoeff ^ k) * g + h * f` has degree strictly less than `f.degree`. -/
theorem polyPseudoDiv_spec (f g : ℤ[X]) (hd : f.leadingCoeff ≠ 0) :
    (C (f.leadingCoeff ^ (polyPseudoDiv f g).1) * g + (polyPseudoDiv f g).2 * f).degree <
      f.degree := by
  have hf : f ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hd
  rw [polyPseudoDiv.eq_def]
  split_ifs with h
  · rcases h with rfl | hdeg
    · exact False.elim (hf rfl)
    · simpa using hdeg
  · push Not at h
    have hg : g ≠ 0 := by
      rintro rfl
      rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hf] at h
      exact absurd h.2 (not_le_of_gt (WithBot.bot_lt_coe _))
    have hfg : f.natDegree ≤ g.natDegree := by
      have hdeg := h.2
      rw [Polynomial.degree_eq_natDegree hf, Polynomial.degree_eq_natDegree hg] at hdeg
      exact WithBot.coe_le_coe.mp hdeg
    have ih := polyPseudoDiv_spec f (f.cancelLeads g) hd
    have hrem :
        C (f.leadingCoeff ^ ((polyPseudoDiv f (f.cancelLeads g)).1 + 1)) * g +
          ((polyPseudoDiv f (f.cancelLeads g)).2 -
            C (f.leadingCoeff ^ (polyPseudoDiv f (f.cancelLeads g)).1 * g.leadingCoeff) *
              X ^ (g.natDegree - f.natDegree)) * f =
        C (f.leadingCoeff ^ (polyPseudoDiv f (f.cancelLeads g)).1) * (f.cancelLeads g) +
          (polyPseudoDiv f (f.cancelLeads g)).2 * f := by
      rw [cancelLeads_eq_of_natDegree_le hfg, pow_succ, map_mul, map_mul]
      ring
    rw [hrem]
    exact ih
termination_by if g = 0 then 0 else g.natDegree + 1
decreasing_by
  push Not at h
  have hg : g ≠ 0 := by
    rintro rfl
    rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hf] at h
    exact absurd h.2 (not_le_of_gt (WithBot.bot_lt_coe _))
  have hfg : f.natDegree ≤ g.natDegree := by
    have hdeg := h.2
    rw [Polynomial.degree_eq_natDegree hf, Polynomial.degree_eq_natDegree hg] at hdeg
    exact WithBot.coe_le_coe.mp hdeg
  simpa [hg] using cancelLeads_measure_lt hfg

/-- Existential form of polynomial pseudo-division in `ℤ[X]`: if `f.leadingCoeff ≠ 0`, there exist
`k : ℕ` and `h : ℤ[X]` with `(C (f.leadingCoeff ^ k) * g + h * f).degree < f.degree`. -/
theorem exists_pow_leadingCoeff_mul_add_degree_lt (f g : ℤ[X])
    (hd : f.leadingCoeff ≠ 0) :
    ∃ (k : ℕ) (h : ℤ[X]), (C (f.leadingCoeff ^ k) * g + h * f).degree < f.degree :=
  ⟨(polyPseudoDiv f g).1, (polyPseudoDiv f g).2, polyPseudoDiv_spec f g hd⟩

end PolyDivision

section MainAlgorithm

/-- Constructive `MaxZX` procedure over `ℤ[X]`: given a Boolean membership predicate `M` and a
modular inverse candidate `ν`, produces either a prime number `p` with `(p : ℤ[X]) ∈ M` or an
explicit `NotExplicitMaximalWitness` refuting `(M, ν)`. -/
noncomputable def maxZX (M : ℤ[X] → Bool) (ν : ℤ[X] → ℤ[X]) : MaxZXWitness M ν :=
  let sumRangeOfDegLt :
      ∀ (p : ℤ[X]) (m : ℕ), p.degree < (m : WithBot ℕ) →
        p = ∑ j ∈ Finset.range m, C (p.coeff j) * X ^ j := by
    intro p m hpdeg
    by_cases hp : p = 0
    · subst hp
      simp
    · rw [Polynomial.degree_eq_natDegree hp] at hpdeg
      simpa [← Polynomial.C_mul_X_pow_eq_monomial] using
        Polynomial.as_sum_range' p m (WithBot.coe_lt_coe.mp hpdeg)
  let fromNonConst :
      (f : ℤ[X]) → M f = true → 0 < f.natDegree → MaxZXWitness M ν :=
    fun f hfM hdeg ↦
      let n : ℕ := f.natDegree
      let d : ℤ := f.leadingCoeff
      let q : ℕ := (d.natAbs.factorial + 1).minFac
      have hf0 : f ≠ 0 := by
        intro h
        rw [h, Polynomial.natDegree_zero] at hdeg
        exact Nat.lt_irrefl 0 hdeg
      have hd0 : d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
      have hq_prime : Nat.Prime q :=
        Nat.minFac_prime (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.factorial_pos _)))
      have hqd : ¬ ((q : ℤ) ∣ d) := by
        intro hdiv
        have hq_dvd_abs : q ∣ d.natAbs := Int.ofNat_dvd_left.mp hdiv
        have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
        have hq_le : q ≤ d.natAbs := Nat.le_of_dvd hd_pos hq_dvd_abs
        have hq_dvd_fac : q ∣ d.natAbs.factorial := Nat.dvd_factorial hq_prime.pos hq_le
        have hq_dvd_succ : q ∣ d.natAbs.factorial + 1 := Nat.minFac_dvd _
        have hq_dvd_one : q ∣ 1 := (Nat.dvd_add_right hq_dvd_fac).mp hq_dvd_succ
        exact hq_prime.not_dvd_one hq_dvd_one
      match hqM : M (q : ℤ[X]) with
      | true => .prime q hq_prime hqM
      | false =>
        let y : ℤ[X] := ν (q : ℤ[X])
        let m : ℤ[X] := (q : ℤ[X]) * y - 1
        match hmM : M m with
        | false => .notMaximal (.notUnitMod (q : ℤ[X]) hqM hmM)
        | true =>
          let divRes : Fin n → ℕ × ℤ[X] := fun i ↦ polyPseudoDiv f (y * X ^ (i : ℕ))
          let k : Fin n → ℕ := fun i ↦ (divRes i).1
          let h : Fin n → ℤ[X] := fun i ↦ (divRes i).2
          let rem : Fin n → ℤ[X] := fun i ↦ C (d ^ k i) * (y * X ^ (i : ℕ)) + h i * f
          have hf_deg : f.degree = (n : WithBot ℕ) := Polynomial.degree_eq_natDegree hf0
          have hrem_deg : ∀ i : Fin n, (rem i).degree < (n : WithBot ℕ) := by
            intro i
            rw [← hf_deg]
            exact polyPseudoDiv_spec f (y * X ^ (i : ℕ)) hd0
          let a : Fin n → Fin n → ℤ := fun i j ↦ (rem i).coeff j
          have hrem_sum : ∀ i : Fin n, rem i = ∑ j : Fin n, C (a i j) * X ^ (j : ℕ) := by
            intro i
            rw [Fin.sum_univ_eq_sum_range (fun j ↦ C ((rem i).coeff j) * X ^ j) n]
            exact sumRangeOfDegLt (rem i) n (hrem_deg i)
          let A : Matrix (Fin n) (Fin n) ℤ[X] :=
            Matrix.of (fun i j ↦ if i = j then C (d ^ k i) * y - C (a i j) else -C (a i j))
          let v : Fin n → ℤ[X] := fun j ↦ X ^ (j : ℕ)
          have hAv : ∀ i : Fin n, (A *ᵥ v) i = -h i * f := by
            intro i
            simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, v]
            have hsplit :
                (∑ j : Fin n,
                  (if i = j then C (d ^ k i) * y - C (a i j) else -C (a i j)) *
                    X ^ (j : ℕ)) =
                (∑ j : Fin n, if i = j then C (d ^ k i) * y * X ^ (j : ℕ) else 0) -
                  ∑ j : Fin n, C (a i j) * X ^ (j : ℕ) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> ring
            rw [hsplit,
              Finset.sum_ite_eq Finset.univ i (fun j ↦ C (d ^ k i) * y * X ^ (j : ℕ))]
            simp only [Finset.mem_univ, ↓reduceIte, ← hrem_sum i, rem]
            ring
          let i₀ : Fin n := ⟨0, hdeg⟩
          let w_f : ℤ[X] := ∑ j : Fin n, -A.adjugate i₀ j * h j
          have hdet_f : A.det = w_f * f := by
            have hmul : ((A.adjugate * A) *ᵥ v) i₀ = (A.adjugate *ᵥ (A *ᵥ v)) i₀ := by
              rw [Matrix.mulVec_mulVec]
            have hlhs : ((A.adjugate * A) *ᵥ v) i₀ = A.det := by
              rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
                smul_eq_mul]
              simp [v, i₀]
            have hrhs : (A.adjugate *ᵥ (A *ᵥ v)) i₀ = w_f * f := by
              change ∑ j : Fin n, A.adjugate i₀ j * (A *ᵥ v) j = w_f * f
              simp_rw [hAv, w_f, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            exact hlhs.symm.trans (hmul.trans hrhs)
          let A_poly : Matrix (Fin n) (Fin n) ℤ[X] :=
            Matrix.of (fun i j ↦ if i = j then C (d ^ k i) * X - C (a i j) else -C (a i j))
          let P : ℤ[X] := A_poly.det
          have hApoly_deg : ∀ i j : Fin n, (A_poly i j).natDegree ≤ 1 := by
            intro i j
            by_cases hij : i = j
            · simp only [A_poly, Matrix.of_apply, hij, ↓reduceIte]
              compute_degree!
            · simp [A_poly, hij]
          have hApoly_off : ∀ i j : Fin n, i ≠ j → (A_poly i j).natDegree = 0 := by
            intro i j hij
            simp [A_poly, hij]
          have hP_deg : P.natDegree ≤ n := by
            dsimp [P]
            rw [Matrix.det_apply]
            refine (Polynomial.natDegree_sum_le _ _).trans ?_
            simp only [Function.comp_apply, Finset.fold_max_le, Nat.zero_le, true_and]
            intro σ _
            refine (Polynomial.natDegree_smul_le _ _).trans ?_
            refine (Polynomial.natDegree_prod_le _ _).trans ?_
            calc
              ∑ i : Fin n, (A_poly (σ i) i).natDegree ≤ ∑ _i : Fin n, 1 :=
                Finset.sum_le_sum fun i _ ↦ hApoly_deg (σ i) i
              _ = n := by simp
          have hP_coeff : P.coeff n = d ^ (∑ i : Fin n, k i) := by
            have hdet_coeff : P.coeff n = ∏ i : Fin n, (A_poly i i).coeff 1 := by
              change (Polynomial.lcoeff ℤ n) A_poly.det = ∏ i : Fin n, (A_poly i i).coeff 1
              rw [Matrix.det_apply, map_sum]
              rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
              · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq,
                  Polynomial.lcoeff_apply]
                have hprod := Polynomial.coeff_prod_of_natDegree_le
                  (Finset.univ : Finset (Fin n)) (fun i ↦ A_poly i i) 1
                  (fun i _ ↦ hApoly_deg i i)
                simpa using hprod
              · intro σ _ hσ
                have hne : ∃ i₁ : Fin n, σ i₁ ≠ i₁ := by
                  by_contra hfor
                  push Not at hfor
                  exact hσ (Equiv.ext hfor)
                rcases hne with ⟨i₁, hi₁⟩
                let b : Fin n → ℕ := fun i ↦ if i = i₁ then 0 else 1
                have hb : ∀ i ∈ (Finset.univ : Finset (Fin n)),
                    (A_poly (σ i) i).natDegree ≤ b i := by
                  intro i _
                  by_cases hi : i = i₁
                  · subst hi
                    simp [b, hApoly_off (σ i) i hi₁]
                  · simp [b, hi, hApoly_deg (σ i) i]
                have hprod_deg : (∏ i : Fin n, A_poly (σ i) i).natDegree < n := by
                  refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
                  refine (Finset.sum_le_sum hb).trans_lt ?_
                  have hsplit : ∑ i : Fin n, b i =
                      b i₁ + ∑ i ∈ Finset.univ.erase i₁, b i := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
                  rw [hsplit]
                  have herase : ∑ i ∈ Finset.univ.erase i₁, b i = n - 1 := by
                    calc
                      ∑ i ∈ Finset.univ.erase i₁, b i =
                          ∑ _i ∈ Finset.univ.erase i₁, 1 := by
                        refine Finset.sum_congr rfl fun i hi ↦ ?_
                        simp [b, Finset.ne_of_mem_erase hi]
                      _ = (Finset.univ.erase i₁).card := by simp
                      _ = n - 1 := by simp
                  simp only [b, ↓reduceIte, zero_add, herase]
                  omega
                have hcoeff0 : (∏ i : Fin n, A_poly (σ i) i).coeff n = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt hprod_deg
                rw [Units.smul_def, map_smul, Polynomial.lcoeff_apply, hcoeff0, smul_zero]
              · intro hmem
                exact False.elim (hmem (Finset.mem_univ 1))
            rw [hdet_coeff]
            have hdiag : ∀ i : Fin n, (A_poly i i).coeff 1 = d ^ k i := by
              intro i
              simp only [A_poly, Matrix.of_apply, ↓reduceIte, Polynomial.coeff_sub,
                Polynomial.coeff_C_mul_X, Polynomial.coeff_C, one_ne_zero, sub_zero]
            simp_rw [hdiag, Finset.prod_pow_eq_pow_sum]
          let φ : ℤ[X] →+* ℤ[X] := Polynomial.eval₂RingHom C y
          have hP_eval : φ P = A.det := by
            dsimp [P]
            rw [RingHom.map_det]
            congr 1
            refine Matrix.ext fun i j ↦ ?_
            change φ (A_poly i j) = A i j
            by_cases hij : i = j
            · simp only [A_poly, A, Matrix.of_apply, hij, ↓reduceIte, φ,
                Polynomial.coe_eval₂RingHom, map_sub, map_mul, Polynomial.eval₂_C,
                Polynomial.eval₂_X]
            · simp only [A_poly, A, Matrix.of_apply, hij, ↓reduceIte, φ,
                Polynomial.coe_eval₂RingHom, map_neg, Polynomial.eval₂_C]
          let Q : ℤ[X] :=
            ∑ i ∈ Finset.range (n + 1), C (P.coeff i * (q : ℤ) ^ (n - i)) * X ^ i
          let ψ : ℤ[X] →+* ℤ[X] := Polynomial.eval₂RingHom C ((q : ℤ[X]) * y)
          have hQ_eval : ψ Q = ((q : ℤ[X]) ^ n * w_f) * f := by
            have hsumQ : ψ Q =
                ∑ i ∈ Finset.range (n + 1),
                  C (P.coeff i * (q : ℤ) ^ (n - i)) * ((q : ℤ[X]) * y) ^ i := by
              simp only [Q, ψ, Polynomial.coe_eval₂RingHom, map_sum, map_mul, map_pow,
                Polynomial.eval₂_C, Polynomial.eval₂_X]
            have hterm : ∀ i ∈ Finset.range (n + 1),
                C (P.coeff i * (q : ℤ) ^ (n - i)) * ((q : ℤ[X]) * y) ^ i =
                (q : ℤ[X]) ^ n * (C (P.coeff i) * y ^ i) := by
              intro i hi
              have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [map_mul, map_pow, map_natCast, mul_pow]
              calc
                C (P.coeff i) * (q : ℤ[X]) ^ (n - i) * ((q : ℤ[X]) ^ i * y ^ i) =
                    ((q : ℤ[X]) ^ (n - i) * (q : ℤ[X]) ^ i) * (C (P.coeff i) * y ^ i) := by
                  ring
                _ = (q : ℤ[X]) ^ (n - i + i) * (C (P.coeff i) * y ^ i) := by rw [← pow_add]
                _ = (q : ℤ[X]) ^ n * (C (P.coeff i) * y ^ i) := by rw [Nat.sub_add_cancel hin]
            have hP_as_sum : P = ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * X ^ i :=
              sumRangeOfDegLt P (n + 1)
                ((Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hP_deg)).trans_lt
                  (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
            have hP_sum_eval : ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * y ^ i = φ P := by
              conv_rhs => rw [hP_as_sum]
              simp only [φ, Polynomial.coe_eval₂RingHom, map_sum, map_mul, map_pow,
                Polynomial.eval₂_C, Polynomial.eval₂_X]
            rw [hsumQ, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hP_sum_eval, hP_eval,
              hdet_f]
            ring
          let R : ℤ[X] := Q /ₘ (X - C (1 : ℤ))
          have hQ_div : C (Q.eval 1) = Q - (X - C (1 : ℤ)) * R := by
            have h1 := Polynomial.modByMonic_add_div Q (X - C (1 : ℤ))
            have h2 := Polynomial.modByMonic_X_sub_C_eq_C_eval Q (1 : ℤ)
            rw [h2] at h1
            exact eq_sub_of_add_eq h1
          let N : ℤ := Q.eval 1
          let u₁ : ℤ[X] := (q : ℤ[X]) ^ n * w_f
          let u₂ : ℤ[X] := -ψ R
          have hN_eq : (N : ℤ[X]) = u₁ * f + u₂ * m := by
            have hψC : ψ (C N) = (N : ℤ[X]) := by simp [ψ]
            rw [← hψC, hQ_div, map_sub, map_mul, hQ_eval]
            have hψX : ψ (X - C (1 : ℤ)) = m := by simp [ψ, m]
            rw [hψX]
            dsimp [u₁, u₂]
            ring
          have hN_ne : N ≠ 0 := by
            have hQ_split :
                Q = (∑ i ∈ Finset.range n, C (P.coeff i * (q : ℤ) ^ (n - i)) * X ^ i) +
                  C (d ^ ∑ i : Fin n, k i) * X ^ n := by
              dsimp [Q]
              rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hP_coeff]
            have heval1 : N =
                (∑ i ∈ Finset.range n, P.coeff i * (q : ℤ) ^ (n - i)) +
                  d ^ (∑ i : Fin n, k i) := by
              change (Polynomial.evalRingHom 1) Q = _
              rw [hQ_split, map_add, map_sum]
              simp
            intro hzero
            rw [heval1] at hzero
            have hdvd_sum :
                (q : ℤ) ∣ ∑ i ∈ Finset.range n, P.coeff i * (q : ℤ) ^ (n - i) := by
              refine Finset.dvd_sum fun i hi ↦ ?_
              have hin : i < n := Finset.mem_range.mp hi
              exact dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hin)) _
            have hdvd_pow : (q : ℤ) ∣ d ^ (∑ i : Fin n, k i) := by
              have hneg : d ^ (∑ i : Fin n, k i) =
                  -(∑ i ∈ Finset.range n, P.coeff i * (q : ℤ) ^ (n - i)) :=
                eq_neg_of_add_eq_zero_right hzero
              rw [hneg]
              exact dvd_neg.mpr hdvd_sum
            have hq_nat_pow : q ∣ d.natAbs ^ (∑ i : Fin n, k i) := by
              rw [← Int.natAbs_pow]
              exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd_pow)
            exact hqd (Int.ofNat_dvd_left.mpr (hq_prime.dvd_of_dvd_pow hq_nat_pow))
          match hu1 : M (u₁ * f) with
          | false => .notMaximal (.mulNotMem u₁ f hfM hu1)
          | true =>
            match hu2 : M (u₂ * m) with
            | false => .notMaximal (.mulNotMem u₂ m hmM hu2)
            | true =>
              match hsum : M (u₁ * f + u₂ * m) with
              | false => .notMaximal (.addNotMem _ _ hu1 hu2 hsum)
              | true =>
                have hNM : M (N : ℤ[X]) = true := by rwa [← hN_eq] at hsum
                let kAbs : ℕ := N.natAbs
                have hk0 : kAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN_ne
                let checkNat : M (kAbs : ℤ[X]) = true → MaxZXWitness M ν := fun hkM ↦
                  let factors : List ℕ := kAbs.primeFactorsList
                  let seq : Fin factors.length → ℤ[X] := fun i ↦ ((factors.get i : ℕ) : ℤ[X])
                  have hprod : M (∏ i : Fin factors.length, seq i) = true := by
                    have hlist : (∏ i : Fin factors.length, seq i) = (kAbs : ℤ[X]) := by
                      rw [← List.prod_ofFn]
                      have hmap : List.ofFn seq = factors.map Nat.cast := by
                        change
                          List.ofFn ((Nat.cast : ℕ → ℤ[X]) ∘ factors.get) =
                          factors.map Nat.cast
                        rw [← List.map_ofFn, List.ofFn_get]
                      rw [hmap, ← Nat.cast_list_prod, Nat.prod_primeFactorsList hk0]
                    rwa [hlist]
                  match finProdMemOrWitness M ν seq hprod with
                  | Sum.inl ⟨i, hiM⟩ =>
                    .prime (factors.get i)
                      (Nat.prime_of_mem_primeFactorsList (List.get_mem factors i)) hiM
                  | Sum.inr w => .notMaximal w
                match hnat : M (kAbs : ℤ[X]) with
                | true => checkNat hnat
                | false =>
                  have hneg_eq : (-1 : ℤ[X]) * (N : ℤ[X]) = (kAbs : ℤ[X]) := by
                    rcases Int.natAbs_eq N with hpos | hneg
                    · exfalso
                      have hcast : (N : ℤ[X]) = (kAbs : ℤ[X]) :=
                        (congrArg Int.cast hpos).trans (Int.cast_natCast kAbs)
                      rw [hcast] at hNM
                      exact Bool.false_ne_true (hnat.symm.trans hNM)
                    · have hcast : (N : ℤ[X]) = -(kAbs : ℤ[X]) := by
                        calc
                          (N : ℤ[X]) = ((-↑kAbs : ℤ) : ℤ[X]) := congrArg Int.cast hneg
                          _ = -(kAbs : ℤ[X]) := by push_cast; rfl
                      rw [hcast]
                      ring
                  have hmul_neg : M ((-1 : ℤ[X]) * (N : ℤ[X])) = false := by
                    rwa [hneg_eq]
                  .notMaximal (.mulNotMem (-1) (N : ℤ[X]) hNM hmul_neg)
  match hX : M X with
  | true => fromNonConst X hX (by simp)
  | false =>
    match hXinv : M (X * ν X - 1) with
    | false => .notMaximal (.notUnitMod X hX hXinv)
    | true =>
      match hdeg : (X * ν X - 1).natDegree with
      | 0 =>
        have hneg1 : M (-1 : ℤ[X]) = true := by
          have heq : X * ν X - 1 = -1 := by
            by_cases hg : ν X = 0
            · simp [hg]
            · exfalso
              have hXg_deg : (X * ν X).natDegree = 1 + (ν X).natDegree := by
                rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hg, Polynomial.natDegree_X]
              have h1_lt : (1 : ℤ[X]).natDegree < (X * ν X).natDegree := by
                rw [Polynomial.natDegree_one, hXg_deg]
                omega
              have hsub_deg : (X * ν X - 1).natDegree = (X * ν X).natDegree :=
                Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1_lt
              rw [hsub_deg, hXg_deg] at hdeg
              omega
          rwa [heq] at hXinv
        match h1 : M 1 with
        | true => .notMaximal (.oneMem h1)
        | false =>
          have hmul : M ((-1 : ℤ[X]) * (-1 : ℤ[X])) = false := by
            simpa using h1
          .notMaximal (.mulNotMem (-1) (-1) hneg1 hmul)
      | m + 1 =>
        fromNonConst (X * ν X - 1) hXinv (by rw [hdeg]; exact Nat.succ_pos m)

/-- Constructive main theorem in propositional form: for any `M : ℤ[X] → Bool` and
`ν : ℤ[X] → ℤ[X]`, either there exists a prime number `p` in `M` or there is evidence that `(M, ν)`
is not an explicit maximal ideal. -/
theorem exists_prime_mem_or_notExplicitMaximalEvidence
    (M : ℤ[X] → Bool) (ν : ℤ[X] → ℤ[X]) :
    (∃ p : ℕ, Nat.Prime p ∧ M (p : ℤ[X]) = true) ∨ HasNotExplicitMaximalEvidence M ν :=
  (maxZX M ν).toProp

/-- Witness-existence form of the main theorem: for any `M : ℤ[X] → Bool` and `ν : ℤ[X] → ℤ[X]`,
either there exists a prime number `p` in `M` or `NotExplicitMaximalWitness ℤ[X] M ν` is
inhabited. -/
theorem exists_prime_mem_or_witness
    (M : ℤ[X] → Bool) (ν : ℤ[X] → ℤ[X]) :
    (∃ p : ℕ, Nat.Prime p ∧ M (p : ℤ[X]) = true) ∨
      Nonempty (NotExplicitMaximalWitness ℤ[X] M ν) :=
  match maxZX M ν with
  | .prime p hp hpM => Or.inl ⟨p, hp, hpM⟩
  | .notMaximal w => Or.inr ⟨w⟩

/-- Every explicit maximal ideal `(M, ν)` in `ℤ[X]` contains a prime number. -/
theorem exists_prime_mem_of_isExplicitMaximalIdeal
    (M : ℤ[X] → Bool) (ν : ℤ[X] → ℤ[X]) (hM : IsExplicitMaximalIdeal M ν) :
    ∃ p : ℕ, Nat.Prime p ∧ M (p : ℤ[X]) = true := by
  rcases exists_prime_mem_or_notExplicitMaximalEvidence M ν with h | hev
  · exact h
  · exact False.elim (hM.not_hasEvidence hev)

end MainAlgorithm

section ConcreteExamples

/-- On the constantly false predicate and constant `1` inverse candidate, `maxZX` returns the
refutation witness certifying that `X * 1 - 1 ∉ M`. -/
theorem maxZX_const_false_const_one :
    maxZX (fun _ ↦ false) (fun _ ↦ 1) = .notMaximal (.notUnitMod X rfl rfl) :=
  rfl

private theorem poly_two_X_sub_one_ne_X : (X : ℤ[X]) ≠ 2 * X - 1 := by
  intro h
  have hc := congrArg (Polynomial.eval 0) h
  simp at hc

private theorem poly_three_ne_two_X_sub_one : (3 : ℤ[X]) ≠ 2 * X - 1 := by
  intro h
  have hc := congrArg (Polynomial.eval 1) h
  simp at hc

private theorem poly_five_ne_two_X_sub_one : (5 : ℤ[X]) ≠ 2 * X - 1 := by
  intro h
  have hc := congrArg (Polynomial.eval 1) h
  simp at hc

private theorem natDegree_two_X_sub_one : (X * (2 : ℤ[X]) - 1).natDegree = 1 := by
  have heq : X * (2 : ℤ[X]) - 1 = C 2 * X - 1 := by
    simp only [map_ofNat]
    ring
  have hdeg2X : (C (2 : ℤ) * X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X 2 (by norm_num)
  have h1_lt : (1 : ℤ[X]).natDegree < (C (2 : ℤ) * X).natDegree := by
    rw [Polynomial.natDegree_one, hdeg2X]
    exact Nat.zero_lt_one
  rw [heq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1_lt, hdeg2X]

private theorem leadingCoeff_two_X_sub_one : (X * (2 : ℤ[X]) - 1).leadingCoeff = 2 := by
  have heq : X * (2 : ℤ[X]) - 1 = C 2 * X - C 1 := by
    simp only [map_ofNat, map_one]
    ring
  rw [Polynomial.leadingCoeff, natDegree_two_X_sub_one, heq]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ↓reduceIte,
    one_ne_zero, sub_zero]

/-- On the singleton predicate `{2 * X - 1}` and constant `2` inverse candidate, `maxZX` returns a
concrete refutation witness (specifically `.notUnitMod 3 _ _`). -/
theorem maxZX_two_X_sub_one_const_two :
    ∃ w : NotExplicitMaximalWitness ℤ[X]
      (fun g : ℤ[X] ↦ decide (g = 2 * X - 1)) (fun _ ↦ 2),
      maxZX (fun g : ℤ[X] ↦ decide (g = 2 * X - 1)) (fun _ ↦ 2) = .notMaximal w := by
  let M : ℤ[X] → Bool := fun g : ℤ[X] ↦ decide (g = 2 * X - 1)
  let ν : ℤ[X] → ℤ[X] := fun _ ↦ 2
  have hX : M X = false := decide_eq_false poly_two_X_sub_one_ne_X
  have hXinv_eq : X * ν X - 1 = 2 * X - 1 := by
    dsimp [ν]
    ring
  have hXinv : M (X * ν X - 1) = true := decide_eq_true hXinv_eq
  have hdeg : (X * ν X - 1).natDegree = 1 := natDegree_two_X_sub_one
  have h3M : M (3 : ℤ[X]) = false := decide_eq_false poly_three_ne_two_X_sub_one
  have h5_eq : (3 : ℤ[X]) * ν (3 : ℤ[X]) - 1 = 5 := by
    dsimp [ν]
    norm_num
  have h5M : M ((3 : ℤ[X]) * ν (3 : ℤ[X]) - 1) = false := by
    rw [h5_eq]
    exact decide_eq_false poly_five_ne_two_X_sub_one
  refine ⟨.notUnitMod 3 h3M h5M, ?_⟩
  rw [maxZX]
  split
  · next h => exact False.elim (Bool.false_ne_true (hX.symm.trans h))
  · next h =>
    split
    · next hinv => exact False.elim (Bool.false_ne_true (hinv.symm.trans hXinv))
    · next hinv =>
      split
      · next h0 =>
        have h1 : (1 : ℕ) = 0 := hdeg.symm.trans h0
        exact False.elim (Nat.one_ne_zero h1)
      · next m hm =>
        have hm0 : m = 0 := by
          have h1 : m + 1 = 1 := hm.symm.trans hdeg
          omega
        subst hm0
        dsimp only
        have hq3 : ((X * ν X - 1).leadingCoeff.natAbs.factorial + 1).minFac = 3 := by
          have hlc : (X * ν X - 1).leadingCoeff = 2 := leadingCoeff_two_X_sub_one
          have habs : (2 : ℤ).natAbs = 2 := rfl
          have hfac : (Nat.factorial 2 + 1 : ℕ) = 3 := rfl
          rw [hlc, habs, hfac]
          exact Nat.Prime.minFac_eq (by decide)
        have hq_poly :
            (((X * ν X - 1).leadingCoeff.natAbs.factorial + 1).minFac : ℤ[X]) = 3 := by
          rw [hq3]
          norm_num
        have hqM_false :
            M (((X * ν X - 1).leadingCoeff.natAbs.factorial + 1).minFac : ℤ[X]) = false := by
          rw [hq_poly]
          exact h3M
        split
        · next hqt => exact False.elim (Bool.false_ne_true (hqM_false.symm.trans hqt))
        · next hqf =>
          have hmM_false :
              M ((((X * ν X - 1).leadingCoeff.natAbs.factorial + 1).minFac : ℤ[X]) *
                ν (((X * ν X - 1).leadingCoeff.natAbs.factorial + 1).minFac : ℤ[X]) - 1) =
                false := by
            rw [hq_poly]
            exact h5M
          split
          · next hmf =>
            have hq_poly' :
                (((X * (2 : ℤ[X]) - 1).leadingCoeff.natAbs.factorial + 1).minFac : ℤ[X]) = 3 :=
              hq_poly
            congr 1
            simp only [hq_poly']
          · next hmt => exact False.elim (Bool.false_ne_true (hmM_false.symm.trans hmt))

end ConcreteExamples

end Papers.arxiv_2503_19833
