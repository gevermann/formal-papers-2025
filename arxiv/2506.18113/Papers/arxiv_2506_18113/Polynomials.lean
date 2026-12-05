module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichao Dong, Zijian Xu, "Large grid subsets
   without many cospherical points", arXiv:2506.18113, https://arxiv.org/abs/2506.18113.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18113.LagrangeSystem

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nice Polynomial Systems Over Prime Fields

This module formalizes the full nice polynomial construction over $\mathbb{F}_p[t]$
($p \equiv 1 \pmod 4$, $p > (d + 1)!$) from Section 2 (`\label{sec:poly}`) of Zichao Dong and
Zijian Xu, *Large grid subsets without many cospherical points* (`arXiv:2506.18113v1`), including
the $d = 2$, $g(0) = 0$ perturbation obstruction and the existence of linearly independent nice
polynomial systems satisfying $f_1^2 + \dots + f_d^2 = g h$, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.18113».not_exists_nice_polynomials_two_eval_zero`,
  `Papers.«arxiv-2506.18113».not_exists_nice_polynomials_two_thirteen_eval_zero`: for $d = 2$ and
  any odd prime $p$ (and in particular at $p = 13 \equiv 1 \pmod{4}$ with $p > 3!$), no tuple
  $(f_1, f_2, g, h)$ satisfying the degree, identity, linear independence, and nice conditions can
  simultaneously satisfy $g(0) = 0$.
* `Papers.«arxiv-2506.18113».exists_nice_polynomials`: existence of
  $f_1, \dots, f_d, g, h \in \mathbb{F}_p[t]$ satisfying $\sum_i f_i^2 = g h$, degrees
  $(d, \dots, d, d - 1, d + 1)$, linear independence of $(f_1, \dots, f_d, g, h)$, and nice
  $f_1, \dots, f_d, h$ for all $d \ge 2$, $p \equiv 1 \pmod 4$, and $p > (d + 1)!$.

## Source correspondence

* `ex_plane_sphere.tex`, Section 2 (`\label{thm:poly_nice}`, lines
  214–227 and 295–332): `exists_nice_polynomials`.
-/

public section

namespace Papers.arxiv_2506_18113

open Polynomial

/-! ### Proof-step obstruction at `d = 2` with `g(0) = 0` -/

section ObstructionTwo

/-- For any prime `p > 2`, no tuple `(f, g, h)` at `d = 2` can simultaneously satisfy
`f 0 ^ 2 + f 1 ^ 2 = g * h`, degrees `(2, 2, 1, 3)`, linear independence of `(f 0, f 1, g, h)`,
nice `f 0, f 1, h`, and `g.eval 0 = 0`. -/
theorem not_exists_nice_polynomials_two_eval_zero {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ¬ ∃ (f : Fin 2 → Polynomial (ZMod p)) (g h : Polynomial (ZMod p)),
      (∑ i : Fin 2, (f i) ^ 2 = g * h) ∧
      (∀ i : Fin 2, (f i).degree = (2 : WithBot ℕ)) ∧
      g.degree = (1 : WithBot ℕ) ∧
      h.degree = (3 : WithBot ℕ) ∧
      LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h) ∧
      (∀ i : Fin 2, IsNicePoly (f i)) ∧
      IsNicePoly h ∧
      g.eval 0 = 0 := by
  rintro ⟨f, g, h, hid, hf_deg, hg_deg, hh_deg, hindep, hf_nice, hh_nice, hg0⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hg_nat : g.natDegree = 1 := natDegree_eq_of_degree_eq_some hg_deg
  have hg_c0 : g.coeff 0 = 0 := by rwa [coeff_zero_eq_eval_zero]
  have hg_eq : g = C (g.coeff 1) * X := by
    have hsum := as_sum_range_C_mul_X_pow g
    rw [hg_nat, Finset.sum_range_succ, Finset.sum_range_one, hg_c0] at hsum
    simpa using hsum
  have hf_eq : ∀ i : Fin 2, f i = C ((f i).coeff 0) + C ((f i).coeff 2) * X ^ 2 := by
    intro i
    have hnat : (f i).natDegree = 2 := natDegree_eq_of_degree_eq_some (hf_deg i)
    have hc1 : (f i).coeff 1 = 0 := isNicePoly_iff.mp (hf_nice i)
    have hsum := as_sum_range_C_mul_X_pow (f i)
    rw [hnat, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hc1] at hsum
    simpa using hsum
  set a : Fin 2 → ZMod p := fun i ↦ (f i).coeff 2
  set b : Fin 2 → ZMod p := fun i ↦ (f i).coeff 0
  have hgh_deg : (g * h).degree = (4 : WithBot ℕ) := by
    rw [degree_mul, hg_deg, hh_deg]; rfl
  have hgh_ne : g * h ≠ 0 := fun hz ↦ by simp [hz] at hgh_deg
  have hgh_c4 : (g * h).coeff 4 ≠ 0 := by
    have hnat : (g * h).natDegree = 4 := natDegree_eq_of_degree_eq_some hgh_deg
    rw [← hnat]
    exact leadingCoeff_ne_zero.mpr hgh_ne
  have hgh_c0 : (g * h).coeff 0 = 0 := by
    rw [hg_eq, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
  have hgh_c2 : (g * h).coeff 2 = 0 := by
    rw [hg_eq, mul_assoc, coeff_C_mul, show (2 : ℕ) = 1 + 1 from rfl, coeff_X_mul,
      isNicePoly_iff.mp hh_nice, mul_zero]
  have hsum_poly : g * h =
      C (b 0 ^ 2 + b 1 ^ 2) + C (2 * (a 0 * b 0 + a 1 * b 1)) * X ^ 2 +
        C (a 0 ^ 2 + a 1 ^ 2) * X ^ 4 := by
    rw [← hid, Fin.sum_univ_two, hf_eq 0, hf_eq 1]
    change (C (b 0) + C (a 0) * X ^ 2) ^ 2 + (C (b 1) + C (a 1) * X ^ 2) ^ 2 = _
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hb0 : b 0 ^ 2 + b 1 ^ 2 = 0 := by
    have hc := congrArg (fun P ↦ P.coeff 0) hsum_poly
    rw [hgh_c0, coeff_add, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_pow,
      coeff_C_mul, coeff_X_pow] at hc
    simpa using hc.symm
  have hab : a 0 * b 0 + a 1 * b 1 = 0 := by
    have hc := congrArg (fun P ↦ P.coeff 2) hsum_poly
    rw [hgh_c2, coeff_add, coeff_add, coeff_C_of_ne_zero (by decide), coeff_C_mul,
      coeff_X_pow_self, mul_one, coeff_C_mul, coeff_X_pow] at hc
    have h2ab : 2 * (a 0 * b 0 + a 1 * b 1) = 0 := by simpa using hc.symm
    exact (mul_eq_zero.mp h2ab).resolve_left h2
  have ha_ne : a 0 ^ 2 + a 1 ^ 2 ≠ 0 := by
    have hc := congrArg (fun P ↦ P.coeff 4) hsum_poly
    rw [coeff_add, coeff_add, coeff_C_of_ne_zero (by decide), coeff_C_mul, coeff_X_pow,
      coeff_C_mul, coeff_X_pow_self, mul_one] at hc
    have h4 : (g * h).coeff 4 = a 0 ^ 2 + a 1 ^ 2 := by simpa using hc
    exact h4 ▸ hgh_c4
  have hdet_sq : (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0) = 0 := by
    calc (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0)
        = (a 0 ^ 2 + a 1 ^ 2) * (b 0 ^ 2 + b 1 ^ 2) - (a 0 * b 0 + a 1 * b 1) ^ 2 := by ring
      _ = 0 := by rw [hb0, hab]; ring
  have hdet : a 0 * b 1 - a 1 * b 0 = 0 := by
    rcases mul_eq_zero.mp hdet_sq with h | h <;> exact h
  have hf_indep : LinearIndependent (ZMod p) f :=
    (linearIndependent_finSnoc.mp (linearIndependent_finSnoc.mp hindep).1).1
  let c : Fin 2 → ZMod p := ![a 1, -a 0]
  have hrel : ∑ i : Fin 2, c i • f i = 0 := by
    rw [Fin.sum_univ_two, hf_eq 0, hf_eq 1]
    change a 1 • (C (b 0) + C (a 0) * X ^ 2) + (-a 0) • (C (b 1) + C (a 1) * X ^ 2) = 0
    simp only [Algebra.smul_def, algebraMap_eq]
    have hconst : a 1 * b 0 + -a 0 * b 1 = 0 := by linear_combination -hdet
    calc C (a 1) * (C (b 0) + C (a 0) * X ^ 2) + C (-a 0) * (C (b 1) + C (a 1) * X ^ 2)
        = C (a 1 * b 0 + -a 0 * b 1) + C (a 1 * a 0 + -a 0 * a 1) * X ^ 2 := by
            simp only [map_add, map_mul, map_neg]; ring
      _ = 0 := by rw [hconst, show a 1 * a 0 + -a 0 * a 1 = 0 by ring, map_zero, zero_mul, add_zero]
  have hc0 := Fintype.linearIndependent_iff.mp hf_indep c hrel
  have ha1 : a 1 = 0 := by simpa [c] using hc0 0
  have ha0 : a 0 = 0 := neg_eq_zero.mp (by simpa [c] using hc0 1)
  exact ha_ne (by simp [ha0, ha1])

/-- Concrete intended-domain counterexample at $(d, p) = (2, 13)$ (where $13$ is prime,
$13 \equiv 1 \pmod 4$, and $(2 + 1)! = 6 < 13$): no nice polynomial system over
$\mathbb{Z}/13\mathbb{Z}$ can simultaneously satisfy $g(0) = 0$. -/
theorem not_exists_nice_polynomials_two_thirteen_eval_zero :
    (Nat.Prime 13 ∧ 13 % 4 = 1 ∧ (2 + 1).factorial < 13) ∧
    ¬ ∃ (f : Fin 2 → Polynomial (ZMod 13)) (g h : Polynomial (ZMod 13)),
      (∑ i : Fin 2, (f i) ^ 2 = g * h) ∧
      (∀ i : Fin 2, (f i).degree = (2 : WithBot ℕ)) ∧
      g.degree = (1 : WithBot ℕ) ∧
      h.degree = (3 : WithBot ℕ) ∧
      LinearIndependent (ZMod 13) (Fin.snoc (Fin.snoc f g) h) ∧
      (∀ i : Fin 2, IsNicePoly (f i)) ∧
      IsNicePoly h ∧
      g.eval 0 = 0 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact ⟨⟨by decide, by decide, by decide⟩, not_exists_nice_polynomials_two_eval_zero (by decide)⟩

end ObstructionTwo

/-! ### Construction of nice polynomial systems for all `d ≥ 2` -/

section MainTheorem

private lemma degree_eq_of_coeff_ne_zero_of_forall_gt {R : Type*} [Semiring R]
    {P : Polynomial R} {n : ℕ} (hne : P.coeff n ≠ 0) (hgt : ∀ m : ℕ, n < m → P.coeff m = 0) :
    P.degree = (n : WithBot ℕ) :=
  le_antisymm ((degree_le_iff_coeff_zero P n).mpr fun m hm ↦ hgt m (WithBot.coe_lt_coe.mp hm))
    (le_degree_of_ne_zero hne)

private lemma linearIndependent_snoc_snoc_of_isNicePoly {F : Type*} [Field F] {d : ℕ}
    {f : Fin d → Polynomial F} {g h : Polynomial F}
    (hf_indep : LinearIndependent F f)
    (hf_nice : ∀ i : Fin d, IsNicePoly (f i))
    (hg_not_nice : ¬ IsNicePoly g)
    (hf_deg : ∀ i : Fin d, (f i).degree ≤ (d : WithBot ℕ))
    (hg_deg : g.degree ≤ (d : WithBot ℕ))
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ)) :
    LinearIndependent F (Fin.snoc (Fin.snoc f g) h) := by
  have hg_not_mem : g ∉ Submodule.span F (Set.range f) := by
    intro hg_mem
    have hker : Submodule.span F (Set.range f) ≤ LinearMap.ker (Polynomial.lcoeff F 1) := by
      refine Submodule.span_le.mpr (Set.forall_mem_range.mpr fun i ↦ ?_)
      change (Polynomial.lcoeff F 1) (f i) = 0
      exact isNicePoly_iff.mp (hf_nice i)
    have hg0 : (Polynomial.lcoeff F 1) g = 0 := hker hg_mem
    exact hg_not_nice (isNicePoly_iff.mpr hg0)
  have hfg_indep : LinearIndependent F (Fin.snoc f g) := hf_indep.finSnoc hg_not_mem
  have hh_not_mem : h ∉ Submodule.span F (Set.range (Fin.snoc f g)) := by
    intro hh_mem
    have hdegLE : Submodule.span F (Set.range (Fin.snoc f g)) ≤ Polynomial.degreeLE F d := by
      refine Submodule.span_le.mpr (Set.forall_mem_range.mpr fun k ↦ ?_)
      change (Fin.snoc f g : Fin (d + 1) → Polynomial F) k ∈ Polynomial.degreeLE F d
      rw [Polynomial.mem_degreeLE]
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simpa using hg_deg
      · simpa using hf_deg i
    have hh_le : h.degree ≤ (d : WithBot ℕ) := Polynomial.mem_degreeLE.mp (hdegLE hh_mem)
    rw [hh_deg] at hh_le
    have hbad : d + 1 ≤ d := WithBot.coe_le_coe.mp hh_le
    omega
  exact hfg_indep.finSnoc hh_not_mem

private lemma exists_nice_polynomials_two {p : ℕ} [Fact p.Prime]
    (hp_mod : p % 4 = 1) (hp_gt : (2 + 1).factorial < p) :
    ∃ (f : Fin 2 → Polynomial (ZMod p)) (g h : Polynomial (ZMod p)),
      (∑ i : Fin 2, (f i) ^ 2 = g * h) ∧
      (∀ i : Fin 2, (f i).degree = (2 : WithBot ℕ)) ∧
      g.degree = ((2 - 1 : ℕ) : WithBot ℕ) ∧
      h.degree = ((2 + 1 : ℕ) : WithBot ℕ) ∧
      LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h) ∧
      (∀ i : Fin 2, IsNicePoly (f i)) ∧
      IsNicePoly h := by
  have hp6 : 6 < p := by
    have : (2 + 1).factorial = 6 := by decide
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  obtain ⟨α, hα'⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hα : α ^ 2 = -1 := by linear_combination -hα'
  have h1a_mul : (1 + α) * (1 - α) = 2 := by
    calc (1 + α) * (1 - α) = 1 - α ^ 2 := by ring
      _ = 1 - (-1) := by rw [hα]
      _ = 2 := by norm_num
  have h1a : 1 + α ≠ 0 := fun hz ↦ h2 (by rw [← h1a_mul, hz, zero_mul])
  have h1sub : α - 1 ≠ 0 := fun hz ↦
    h2 (by rw [← h1a_mul, show 1 - α = 0 by linear_combination -hz, mul_zero])
  set c := (1 + α)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero h1a
  have hc_mul : (1 + α) * c = 1 := mul_inv_cancel₀ h1a
  let f : Fin 2 → Polynomial (ZMod p) := ![X ^ 2 - C c, X ^ 2 - C (α * c)]
  let g : Polynomial (ZMod p) := X - C 1
  let h : Polynomial (ZMod p) := C 2 * X ^ 3 + C 2 * X ^ 2
  have hf_deg : ∀ i : Fin 2, (f i).degree = (2 : WithBot ℕ) := by
    intro i
    fin_cases i <;>
    · refine degree_eq_of_coeff_ne_zero_of_forall_gt ?_ fun m (hm : 2 < m) ↦ ?_
      · simp [f, coeff_X_pow]
      · have hm0 : m ≠ 0 := by omega
        have hm2 : m ≠ 2 := by omega
        simp [f, coeff_X_pow, coeff_C, hm0, hm2]
  have hg_deg : g.degree = (1 : WithBot ℕ) := degree_X_sub_C 1
  have hh_deg : h.degree = (3 : WithBot ℕ) := by
    refine degree_eq_of_coeff_ne_zero_of_forall_gt (by simpa [h, coeff_X_pow] using h2)
      fun m (hm : 3 < m) ↦ ?_
    have hm3 : m ≠ 3 := by omega
    have hm2 : m ≠ 2 := by omega
    simp [h, coeff_X_pow, hm3, hm2]
  have hf_nice : ∀ i : Fin 2, IsNicePoly (f i) := by
    intro i
    fin_cases i <;>
      exact IsNicePoly.sub (IsNicePoly.X_pow (by decide)) (IsNicePoly.C _)
  have hh_nice : IsNicePoly h :=
    IsNicePoly.add (IsNicePoly.C_mul 2 (IsNicePoly.X_pow (by decide)))
      (IsNicePoly.C_mul 2 (IsNicePoly.X_pow (by decide)))
  refine ⟨f, g, h, ?_, hf_deg, hg_deg, hh_deg, ?_, hf_nice, hh_nice⟩
  · rw [Fin.sum_univ_two]
    change (X ^ 2 - C c) ^ 2 + (X ^ 2 - C (α * c)) ^ 2 = (X - C 1) * (C 2 * X ^ 3 + C 2 * X ^ 2)
    have h1a2 : 1 + α ^ 2 = 0 := by rw [hα]; ring
    have hsum1 : C c + C (α * c) = 1 := by
      rw [← map_add, show c + α * c = (1 + α) * c by ring, hc_mul, map_one]
    have hsum2 : C c ^ 2 + C (α * c) ^ 2 = 0 := by
      rw [← map_pow, ← map_pow, ← map_add, show c ^ 2 + (α * c) ^ 2 = (1 + α ^ 2) * c ^ 2 by ring,
        h1a2, zero_mul, map_zero]
    calc (X ^ 2 - C c) ^ 2 + (X ^ 2 - C (α * c)) ^ 2
        = 2 * X ^ 4 - 2 * (C c + C (α * c)) * X ^ 2 + (C c ^ 2 + C (α * c) ^ 2) := by ring
      _ = 2 * X ^ 4 - 2 * X ^ 2 := by rw [hsum1, mul_one, hsum2, add_zero]
      _ = (X - C 1) * (C 2 * X ^ 3 + C 2 * X ^ 2) := by simp only [map_one, map_ofNat]; ring
  · have hg_not_nice : ¬ IsNicePoly g := by
      rw [isNicePoly_iff]
      change (X - C (1 : ZMod p)).coeff 1 ≠ 0
      rw [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero]
      exact one_ne_zero
    have hf_indep : LinearIndependent (ZMod p) f := by
      rw [Fintype.linearIndependent_iff]
      intro w hw
      rw [Fin.sum_univ_two] at hw
      have hc2 : w 0 + w 1 = 0 := by
        have := congrArg (fun P ↦ P.coeff 2) hw
        simpa [f, coeff_X_pow] using this
      have hc0 : -(w 0 * c) - w 1 * (α * c) = 0 := by
        have := congrArg (fun P ↦ P.coeff 0) hw
        simpa [f, coeff_X_pow, sub_eq_add_neg] using this
      have hw1 : w 1 = -w 0 := eq_neg_of_add_eq_zero_right hc2
      rw [hw1] at hc0
      have hprod0 : w 0 * ((α - 1) * c) = 0 := by linear_combination hc0
      have hw0 : w 0 = 0 :=
        (mul_eq_zero.mp hprod0).resolve_right (mul_ne_zero h1sub hc_ne)
      intro i
      fin_cases i
      · exact hw0
      · simp [hw1, hw0]
    exact linearIndependent_snoc_snoc_of_isNicePoly hf_indep hf_nice hg_not_nice
      (fun i ↦ (hf_deg i).le) (hg_deg.trans_le (by decide)) hh_deg

private lemma linearIndependent_tail_basis {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {cu : F} {c : Fin d → F}
    (hc : cu • ((X : Polynomial F) ^ d - X ^ (d - 1) + X ^ 2) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.val), c i • (X ^ d + X ^ i.val) = 0) :
    cu = 0 ∧ ∀ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.val), c i = 0 := by
  set tailSet : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.val)
  by_cases hd3 : d = 3
  · subst hd3
    let i₂ : Fin 3 := ⟨2, by omega⟩
    have hts : tailSet = {i₂} := by ext i; fin_cases i <;> simp [tailSet, i₂]
    rw [hts, Finset.sum_singleton] at hc
    have hx : (X : Polynomial F) ^ 3 - X ^ (3 - 1) + X ^ 2 = X ^ 3 := by
      change (X : Polynomial F) ^ 3 - X ^ 2 + X ^ 2 = X ^ 3; ring
    rw [hx] at hc
    have hc2_eq : c i₂ = 0 := by simpa [i₂, coeff_X_pow] using congrArg (fun P ↦ P.coeff 2) hc
    have hcu_eq : cu = 0 := by
      have h3 := congrArg (fun P ↦ P.coeff 3) hc
      rw [hc2_eq, zero_smul, add_zero] at h3
      simpa [coeff_X_pow] using h3
    refine ⟨hcu_eq, fun i hi ↦ ?_⟩
    rw [hts, Finset.mem_singleton] at hi
    exact hi ▸ hc2_eq
  · have hd4 : 4 ≤ d := by omega
    have hmid : ∀ i ∈ tailSet, 2 < i.val → i.val < d - 1 → c i = 0 := by
      intro i hi hgt2 hlt
      have hci := congrArg (fun P ↦ P.coeff i.val) hc
      rw [coeff_add, coeff_zero] at hci
      change cu • ((X : Polynomial F) ^ d - X ^ (d - 1) + X ^ 2).coeff i.val +
          (∑ j ∈ tailSet, c j • ((X : Polynomial F) ^ d + X ^ j.val)).coeff i.val = 0 at hci
      rw [smul_eq_mul] at hci
      have hu_ci : ((X : Polynomial F) ^ d - X ^ (d - 1) + X ^ 2).coeff i.val = 0 := by
        simp [coeff_X_pow, show i.val ≠ d by omega, show i.val ≠ d - 1 by omega,
          show i.val ≠ 2 by omega]
      have hsum_ci : (∑ j ∈ tailSet, c j • ((X : Polynomial F) ^ d + X ^ j.val)).coeff i.val =
          c i := by
        rw [finsetSum_coeff, Finset.sum_eq_single i]
        · simp [coeff_X_pow, show i.val ≠ d by omega]
        · intro j _ hji
          simp [coeff_X_pow, show i.val ≠ d by omega,
            show i.val ≠ j.val from fun hv ↦ hji (Fin.ext hv.symm)]
        · exact fun hi' ↦ absurd hi hi'
      rw [hu_ci, mul_zero, zero_add, hsum_ci] at hci
      exact hci
    let i₂ : Fin d := ⟨2, by omega⟩
    let i_last : Fin d := ⟨d - 1, by omega⟩
    have hi₂_mem : i₂ ∈ tailSet := by simp [tailSet, i₂]
    have hil_mem : i_last ∈ tailSet := by simp [tailSet, i_last]; omega
    have hi₂_ne : i₂ ≠ i_last := fun hEq ↦ by
      have hv : (2 : ℕ) = d - 1 := congrArg Fin.val hEq; omega
    have hsum2 : ∑ j ∈ tailSet, c j • ((X : Polynomial F) ^ d + X ^ j.val) =
        c i₂ • (X ^ d + X ^ 2) + c i_last • (X ^ d + X ^ (d - 1)) := by
      rw [← Finset.add_sum_erase _ _ hi₂_mem,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₂_ne.symm, hil_mem⟩)]
      have hzero : ∑ j ∈ (tailSet.erase i₂).erase i_last,
          c j • ((X : Polynomial F) ^ d + X ^ j.val) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rcases Finset.mem_erase.mp hj with ⟨hjl, hj'⟩
        rcases Finset.mem_erase.mp hj' with ⟨hj2, hjt⟩
        have hj2_le : 2 ≤ j.val := (Finset.mem_filter.mp hjt).2
        have hj_ne2 : j.val ≠ 2 := fun hv ↦ hj2 (Fin.ext hv)
        have hj_nel : j.val ≠ d - 1 := fun hv ↦ hjl (Fin.ext hv)
        rw [hmid j hjt (by omega) (by omega), zero_smul]
      rw [hzero, add_zero]
    rw [hsum2] at hc
    have eq2 : cu + c i₂ = 0 := by
      simpa [coeff_X_pow, show (2 : ℕ) ≠ d by omega, show (2 : ℕ) ≠ d - 1 by omega] using
        congrArg (fun P ↦ P.coeff 2) hc
    have eq_last : -cu + c i_last = 0 := by
      simpa [coeff_X_pow, show d - 1 ≠ d by omega, show d - 1 ≠ 2 by omega, sub_eq_add_neg] using
        congrArg (fun P ↦ P.coeff (d - 1)) hc
    have eq_d : cu + c i₂ + c i_last = 0 := by
      simpa [coeff_X_pow, show d ≠ d - 1 by omega, show d ≠ 2 by omega, add_assoc] using
        congrArg (fun P ↦ P.coeff d) hc
    have hcil : c i_last = 0 := by linear_combination eq_d - eq2
    have hcu0 : cu = 0 := by linear_combination hcil - eq_last
    have hci2 : c i₂ = 0 := by linear_combination eq2 - hcu0
    refine ⟨hcu0, fun j hj ↦ ?_⟩
    by_cases hj2 : j = i₂
    · exact hj2 ▸ hci2
    · by_cases hjl : j = i_last
      · exact hjl ▸ hcil
      · have hj2_le : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
        have hj_ne2 : j.val ≠ 2 := fun hv ↦ hj2 (Fin.ext hv)
        have hj_nel : j.val ≠ d - 1 := fun hv ↦ hjl (Fin.ext hv)
        exact hmid j hj (by omega) (by omega)

private lemma exists_nice_polynomials_ge_three {d p : ℕ} (hd : 3 ≤ d) [Fact p.Prime]
    (hp_mod : p % 4 = 1) (hp_gt : (d + 1).factorial < p) :
    ∃ (f : Fin d → Polynomial (ZMod p)) (g h : Polynomial (ZMod p)),
      (∑ i : Fin d, (f i) ^ 2 = g * h) ∧
      (∀ i : Fin d, (f i).degree = (d : WithBot ℕ)) ∧
      g.degree = ((d - 1 : ℕ) : WithBot ℕ) ∧
      h.degree = ((d + 1 : ℕ) : WithBot ℕ) ∧
      LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h) ∧
      (∀ i : Fin d, IsNicePoly (f i)) ∧
      IsNicePoly h := by
  classical
  have hp24 : 24 < p := by
    have hfac4 : (4 : ℕ).factorial ≤ (d + 1).factorial := Nat.factorial_le (by omega)
    have h24 : (4 : ℕ).factorial = 24 := by decide
    omega
  have h2 : (2 : ZMod p) ≠ 0 := fun hz ↦
    absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)))
      (by omega)
  obtain ⟨α, hα'⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hα : α ^ 2 = -1 := by linear_combination -hα'
  have hα_ne : α ≠ 0 := fun hz ↦ by
    rw [hz, zero_pow (by decide)] at hα; exact one_ne_zero (neg_eq_zero.mp hα.symm)
  have h2α_ne : 2 * α ≠ 0 := mul_ne_zero h2 hα_ne
  let g : Polynomial (ZMod p) := X ^ (d - 1) + X + C 1
  have hg_monic : g.Monic := by
    have hEq : g = X ^ (d - 1) + (X + C 1) := by dsimp [g]; rw [add_assoc]
    rw [hEq]
    refine (monic_X_pow (d - 1)).add_of_left ?_
    rw [degree_X_pow]
    have hlt12 : 1 < d - 1 := by omega
    have hlt1 : ((1 : ℕ) : WithBot ℕ) < ((d - 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt12
    refine lt_of_le_of_lt ((degree_le_iff_coeff_zero _ (1 : ℕ)).mpr fun m hm ↦ ?_) hlt1
    have hm_gt : 1 < m := WithBot.coe_lt_coe.mp hm
    rw [coeff_add, coeff_X_of_ne_one (by omega), coeff_C_of_ne_zero (by omega), add_zero]
  have hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ) := by
    refine degree_eq_of_coeff_ne_zero_of_forall_gt ?_ fun m (hm : d - 1 < m) ↦ ?_
    · change (X ^ (d - 1) + X + C 1 : Polynomial (ZMod p)).coeff (d - 1) ≠ 0
      rw [coeff_add, coeff_add, coeff_X_pow_self, coeff_X_of_ne_one (by omega),
        coeff_C_of_ne_zero (by omega), add_zero, add_zero]
      exact one_ne_zero
    · change (X ^ (d - 1) + X + C 1 : Polynomial (ZMod p)).coeff m = 0
      rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_of_ne_one (by omega),
        coeff_C_of_ne_zero (by omega)]
      simp [show m ≠ d - 1 by omega]
  have hg_c0 : g.coeff 0 = 1 := by
    change (X ^ (d - 1) + X + C 1 : Polynomial (ZMod p)).coeff 0 = 1
    rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_zero, coeff_C_zero]
    simp [show 0 ≠ d - 1 by omega]
  have hg_c1 : g.coeff 1 = 1 := by
    change (X ^ (d - 1) + X + C 1 : Polynomial (ZMod p)).coeff 1 = 1
    rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_one, coeff_C_succ]
    simp [show 1 ≠ d - 1 by omega]
  let u : Polynomial (ZMod p) := (X - 1) * g + 1
  have hu_expand : u = X ^ d - X ^ (d - 1) + X ^ 2 := by
    have hXd : (X : Polynomial (ZMod p)) * X ^ (d - 1) = X ^ d := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    calc u = (X - 1) * (X ^ (d - 1) + X + 1) + 1 := by simp [u, g]
      _ = X * X ^ (d - 1) - X ^ (d - 1) + X ^ 2 := by ring
      _ = X ^ d - X ^ (d - 1) + X ^ 2 := by rw [hXd]
  have hu_c0 : u.coeff 0 = 0 := by
    rw [hu_expand]; simp [coeff_X_pow, show 0 ≠ d by omega, show 0 ≠ d - 1 by omega]
  have hu_nice : IsNicePoly u := by
    rw [hu_expand]
    exact IsNicePoly.add
      (IsNicePoly.sub (IsNicePoly.X_pow (by omega)) (IsNicePoly.X_pow (by omega)))
      (IsNicePoly.X_pow (by decide))
  have hu_cd : u.coeff d = 1 := by
    rw [hu_expand]; simp [coeff_X_pow, show d ≠ d - 1 by omega, show d ≠ 2 by omega]
  have hu_gt : ∀ m : ℕ, d < m → u.coeff m = 0 := fun m hm ↦ by
    rw [hu_expand]
    simp [coeff_X_pow, show m ≠ d by omega, show m ≠ d - 1 by omega, show m ≠ 2 by omega]
  set tailSet : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.val)
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ by have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  have htail_eq : tailSet = (Finset.univ.erase i₀).erase i₁ := by
    ext i
    simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro hi2
      refine ⟨fun h ↦ ?_, ⟨fun h ↦ ?_, trivial⟩⟩
      · have hv : i.val = 1 := congrArg Fin.val h; omega
      · have hv : i.val = 0 := congrArg Fin.val h; omega
    · rintro ⟨hi1, hi0, -⟩
      have hv1 : i.val ≠ 1 := fun hv ↦ hi1 (Fin.ext hv)
      have hv0 : i.val ≠ 0 := fun hv ↦ hi0 (Fin.ext hv)
      omega
  have htail_card : tailSet.card = d - 2 := by
    rw [htail_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₁₀, Finset.mem_univ i₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    omega
  let S : Polynomial (ZMod p) := ∑ i ∈ tailSet, ((X : Polynomial (ZMod p)) ^ d + X ^ i.val) ^ 2
  have hterm_sq : ∀ i : Fin d, ((X : Polynomial (ZMod p)) ^ d + X ^ i.val) ^ 2 =
      X ^ (2 * d) + 2 * X ^ (d + i.val) + X ^ (2 * i.val) := fun i ↦ by
    calc ((X : Polynomial (ZMod p)) ^ d + X ^ i.val) ^ 2
        = (X ^ d) ^ 2 + 2 * (X ^ d * X ^ i.val) + (X ^ i.val) ^ 2 := by ring
      _ = X ^ (2 * d) + 2 * X ^ (d + i.val) + X ^ (2 * i.val) := by
          rw [← pow_mul, mul_comm d 2, ← pow_add, ← pow_mul, mul_comm i.val 2]
  have hS_c0 : S.coeff 0 = 0 := by
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [hterm_sq i]
    simp [coeff_X_pow, show 0 ≠ 2 * d by omega, show 0 ≠ d + i.val by omega,
      show 0 ≠ 2 * i.val by omega]
  have hS_c1 : S.coeff 1 = 0 := by
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [hterm_sq i]
    simp [coeff_X_pow, show 1 ≠ 2 * d by omega, show 1 ≠ d + i.val by omega,
      show 1 ≠ 2 * i.val by omega]
  have hS_c2d : S.coeff (2 * d) = ((d - 2 : ℕ) : ZMod p) := by
    rw [finsetSum_coeff]
    have h1 : ∀ i ∈ tailSet,
        (((X : Polynomial (ZMod p)) ^ d + X ^ i.val) ^ 2).coeff (2 * d) = 1 := fun i _ ↦ by
      rw [hterm_sq i]
      simp [coeff_X_pow, show 2 * d ≠ d + i.val by omega, show 2 * d ≠ 2 * i.val by omega]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, htail_card, nsmul_one]
  have hS_gt : ∀ m : ℕ, 2 * d < m → S.coeff m = 0 := fun m hm ↦ by
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hterm_sq i]
    simp [coeff_X_pow, show m ≠ 2 * d by omega, show m ≠ d + i.val by omega,
      show m ≠ 2 * i.val by omega]
  let Q₀ : Polynomial (ZMod p) := (-S) /ₘ g
  let R : Polynomial (ZMod p) := (-S) %ₘ g
  have hdiv : R + g * Q₀ = -S := modByMonic_add_div (-S) g
  have hR_deg : R.degree < ((d - 1 : ℕ) : WithBot ℕ) := hg_deg ▸ degree_modByMonic_lt (-S) hg_monic
  have hR_coeff_ge : ∀ m : ℕ, d - 1 ≤ m → R.coeff m = 0 := fun m hm ↦
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hR_deg (WithBot.coe_le_coe.mpr hm))
  set r₀ := R.coeff 0
  set r₁ := R.coeff 1
  let bad : Finset (ZMod p) := {-1, 1, r₀ - r₁, -((d - 2 : ℕ) : ZMod p)}
  have hbad_card : bad.card < (Finset.univ : Finset (ZMod p)).card := by
    have hc1 : bad.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ <|
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
    rw [Finset.card_univ, ZMod.card]; omega
  obtain ⟨a, _, ha_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not_bad
  rcases ha_not_bad with ⟨ha_neg1, ha_pos1, ha_r, ha_deg⟩
  let b : ZMod p := -a - r₁
  let v : Polynomial (ZMod p) := (C a * X + C b) * g + R
  have hv_expand : v =
      C a * X ^ d + C b * X ^ (d - 1) + C a * X ^ 2 + C (a + b) * X + C b + R := by
    have hXd : (X : Polynomial (ZMod p)) * X ^ (d - 1) = X ^ d := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    calc v = (C a * X + C b) * (X ^ (d - 1) + X + C 1) + R := rfl
      _ = C a * (X * X ^ (d - 1)) + C b * X ^ (d - 1) + C a * X ^ 2 +
            C (a + b) * X + C b + R := by simp only [map_add, map_one]; ring
      _ = C a * X ^ d + C b * X ^ (d - 1) + C a * X ^ 2 + C (a + b) * X + C b + R := by rw [hXd]
  have hv_c0 : v.coeff 0 = (r₀ - r₁) - a := by
    change ((C a * X + C b) * g + R).coeff 0 = (r₀ - r₁) - a
    rw [coeff_add, mul_coeff_zero, coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, zero_add,
      coeff_C_zero, hg_c0, mul_one]
    dsimp only [b, r₀]
    ring
  have hv_c0_ne : v.coeff 0 ≠ 0 := hv_c0 ▸ sub_ne_zero.mpr (Ne.symm ha_r)
  have hv_nice : IsNicePoly v := by
    rw [isNicePoly_iff]
    change ((C a * X + C b) * g + R).coeff 1 = 0
    have hl0 : (C a * X + C b).coeff 0 = b := by
      rw [coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, zero_add, coeff_C_zero]
    have hl1 : (C a * X + C b).coeff 1 = a := by
      rw [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero]
    rw [coeff_add, mul_coeff_one, hl0, hl1, hg_c1, hg_c0]
    dsimp only [b, r₁]
    ring
  have hv_cd : v.coeff d = a := by
    rw [hv_expand]
    rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add,
      coeff_C_mul, coeff_X_pow_self, mul_one,
      coeff_C_mul, coeff_X_pow,
      coeff_C_mul, coeff_X_pow,
      coeff_C_mul, coeff_X_of_ne_one (show d ≠ 1 by omega), mul_zero,
      coeff_C_of_ne_zero (show d ≠ 0 by omega), hR_coeff_ge d (by omega)]
    simp [show d ≠ d - 1 by omega, show d ≠ 2 by omega]
  have hv_gt : ∀ m : ℕ, d < m → v.coeff m = 0 := fun m hm ↦ by
    rw [hv_expand]
    rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add,
      coeff_C_mul, coeff_X_pow,
      coeff_C_mul, coeff_X_pow,
      coeff_C_mul, coeff_X_pow,
      coeff_C_mul, coeff_X_of_ne_one (show m ≠ 1 by omega), mul_zero,
      coeff_C_of_ne_zero (show m ≠ 0 by omega), hR_coeff_ge m (by omega)]
    simp [show m ≠ d by omega, show m ≠ d - 1 by omega, show m ≠ 2 by omega]
  let f : Fin d → Polynomial (ZMod p) := fun i ↦
    if i.val = 0 then C (2⁻¹) * (u + v)
    else if i.val = 1 then C ((2 * α)⁻¹) * (u - v)
    else X ^ d + X ^ i.val
  let h : Polynomial (ZMod p) := (X - 1) * v + (C a * X + C b) - Q₀
  have hf01_sq : (f i₀) ^ 2 + (f i₁) ^ 2 = u * v := by
    have hi₀_eq : f i₀ = C (2⁻¹) * (u + v) := by simp [f, i₀]
    have hi₁_eq : f i₁ = C ((2 * α)⁻¹) * (u - v) := by simp [f, i₁]
    rw [hi₀_eq, hi₁_eq]
    have hsq1 : (2⁻¹ : ZMod p) ^ 2 = (4 : ZMod p)⁻¹ := by rw [inv_pow]; norm_num
    have hsq2 : ((2 * α)⁻¹ : ZMod p) ^ 2 = -(4 : ZMod p)⁻¹ := by
      rw [inv_pow, mul_pow, hα]
      norm_num
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    calc (C (2⁻¹) * (u + v)) ^ 2 + (C ((2 * α)⁻¹) * (u - v)) ^ 2
        = C ((2⁻¹ : ZMod p) ^ 2) * (u + v) ^ 2 + C (((2 * α)⁻¹ : ZMod p) ^ 2) * (u - v) ^ 2 := by
            simp only [mul_pow, map_pow]
      _ = C ((4 : ZMod p)⁻¹) * ((u + v) ^ 2 - (u - v) ^ 2) := by rw [hsq1, hsq2, map_neg]; ring
      _ = C ((4 : ZMod p)⁻¹) * (4 * (u * v)) := by ring
      _ = C ((4 : ZMod p)⁻¹ * 4) * (u * v) := by rw [map_mul, map_ofNat, mul_assoc]
      _ = u * v := by rw [inv_mul_cancel₀ h4, map_one, one_mul]
  have huvS : u * v + S = g * h := by
    have hS_eq : S = -(g * Q₀ + R) := by
      have := neg_eq_iff_eq_neg.mp hdiv.symm; rwa [add_comm] at this
    rw [hS_eq]; dsimp only [u, v, h]; ring
  have hsum_id : ∑ i : Fin d, (f i) ^ 2 = g * h := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₁₀, Finset.mem_univ i₁⟩), ← htail_eq]
    have htail_sq : ∑ i ∈ tailSet, (f i) ^ 2 = S := Finset.sum_congr rfl fun i hi ↦ by
      have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
      simp [f, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
    rw [htail_sq, ← add_assoc, hf01_sq, huvS]
  have hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ) := by
    intro i
    by_cases h0 : i.val = 0
    · simp only [f, h0, ↓reduceIte]
      refine degree_eq_of_coeff_ne_zero_of_forall_gt ?_ fun m hm ↦ ?_
      · rw [coeff_C_mul, coeff_add, hu_cd, hv_cd]
        exact mul_ne_zero (inv_ne_zero h2) fun h1a ↦ ha_neg1 (eq_neg_of_add_eq_zero_right h1a)
      · rw [coeff_C_mul, coeff_add, hu_gt m hm, hv_gt m hm, add_zero, mul_zero]
    · by_cases h1 : i.val = 1
      · have hf1 : f i = C ((2 * α)⁻¹) * (u - v) := by simp [f, h1]
        rw [hf1]
        refine degree_eq_of_coeff_ne_zero_of_forall_gt ?_ fun m hm ↦ ?_
        · rw [coeff_C_mul, coeff_sub, hu_cd, hv_cd]
          exact mul_ne_zero (inv_ne_zero h2α_ne) fun h1a ↦ ha_pos1 (sub_eq_zero.mp h1a).symm
        · rw [coeff_C_mul, coeff_sub, hu_gt m hm, hv_gt m hm, sub_zero, mul_zero]
      · have hfk : f i = X ^ d + X ^ i.val := by simp [f, h0, h1]
        rw [hfk]
        refine degree_eq_of_coeff_ne_zero_of_forall_gt ?_ fun m hm ↦ ?_
        · simp [coeff_X_pow, show d ≠ i.val by omega]
        · simp [coeff_X_pow, show m ≠ d by omega, show m ≠ i.val by omega]
  have huv_c2d : (u * v).coeff (2 * d) = a := by
    rw [coeff_mul, Finset.sum_eq_single (d, d)]
    · rw [hu_cd, hv_cd, one_mul]
    · rintro ⟨k, l⟩ hkl hne
      rw [Finset.mem_antidiagonal] at hkl
      by_cases hk : d < k
      · rw [hu_gt k hk, zero_mul]
      · have hkl_ne : k ≠ d ∨ l ≠ d := by
          by_contra! hboth; exact hne (Prod.ext hboth.1 hboth.2)
        rw [hv_gt l (by omega), mul_zero]
    · exact fun hdd ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hdd
  have huv_gt : ∀ m : ℕ, 2 * d < m → (u * v).coeff m = 0 := fun m hm ↦ by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    by_cases hk : d < kl.1
    · rw [hu_gt kl.1 hk, zero_mul]
    · rw [hv_gt kl.2 (by omega), mul_zero]
  have hgh_deg : (g * h).degree = ((2 * d : ℕ) : WithBot ℕ) := by
    rw [← huvS]
    refine degree_eq_of_coeff_ne_zero_of_forall_gt ?_ fun m hm ↦ ?_
    · rw [coeff_add, huv_c2d, hS_c2d]
      exact fun hz ↦ ha_deg (eq_neg_of_add_eq_zero_left hz)
    · rw [coeff_add, huv_gt m hm, hS_gt m hm, add_zero]
  have hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ) := by
    have hh_ne : h ≠ 0 := by
      intro hz
      rw [hz, mul_zero, degree_zero] at hgh_deg
      exact WithBot.bot_ne_coe hgh_deg
    have hnat_gh : (g * h).natDegree = 2 * d := natDegree_eq_of_degree_eq_some hgh_deg
    have hnat_g : g.natDegree = d - 1 := natDegree_eq_of_degree_eq_some hg_deg
    rw [natDegree_mul hg_monic.ne_zero hh_ne, hnat_g] at hnat_gh
    have hnat_h : h.natDegree = d + 1 := by omega
    rw [degree_eq_natDegree hh_ne, hnat_h]
  have hf_nice : ∀ i : Fin d, IsNicePoly (f i) := fun i ↦ by
    by_cases h0 : i.val = 0
    · simp only [f, h0, ↓reduceIte]; exact IsNicePoly.C_mul _ (IsNicePoly.add hu_nice hv_nice)
    · by_cases h1 : i.val = 1
      · have hf1 : f i = C ((2 * α)⁻¹) * (u - v) := by simp [f, h1]
        rw [hf1]; exact IsNicePoly.C_mul _ (IsNicePoly.sub hu_nice hv_nice)
      · have hfk : f i = X ^ d + X ^ i.val := by simp [f, h0, h1]
        rw [hfk]; exact IsNicePoly.add (IsNicePoly.X_pow (by omega)) (IsNicePoly.X_pow (by omega))
  have hh_nice : IsNicePoly h := by
    have hgh0 : (g * h).coeff 0 = 0 := by
      rw [← huvS, coeff_add, mul_coeff_zero, hu_c0, zero_mul, hS_c0, add_zero]
    rw [mul_coeff_zero, hg_c0, one_mul] at hgh0
    have hgh1 : (g * h).coeff 1 = 0 := by
      rw [← huvS, coeff_add, mul_coeff_one, hu_c0, zero_mul, isNicePoly_iff.mp hu_nice,
        zero_mul, add_zero, hS_c1, add_zero]
    rw [mul_coeff_one, hg_c0, one_mul, hg_c1, hgh0, mul_zero, add_zero] at hgh1
    exact isNicePoly_iff.mpr hgh1
  have hf_indep : LinearIndependent (ZMod p) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₁₀, Finset.mem_univ i₁⟩),
      ← htail_eq] at hc
    set cu : ZMod p := c i₀ * 2⁻¹ + c i₁ * (2 * α)⁻¹
    set cv : ZMod p := c i₀ * 2⁻¹ - c i₁ * (2 * α)⁻¹
    have hhead : c i₀ • f i₀ + c i₁ • f i₁ = cu • u + cv • v := by
      have hi₀_eq : f i₀ = C (2⁻¹) * (u + v) := by simp [f, i₀]
      have hi₁_eq : f i₁ = C ((2 * α)⁻¹) * (u - v) := by simp [f, i₁]
      rw [hi₀_eq, hi₁_eq]
      simp only [Algebra.smul_def, algebraMap_eq, cu, cv, map_add, map_sub, map_mul]; ring
    have htail_rw : ∑ i ∈ tailSet, c i • f i =
        ∑ i ∈ tailSet, c i • ((X : Polynomial (ZMod p)) ^ d + X ^ i.val) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
        simp [f, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
    rw [← add_assoc, hhead, htail_rw] at hc
    have hcv0 : cv = 0 := by
      have hc0 := congrArg (fun P ↦ P.coeff 0) hc
      have htail_c0 : (∑ i ∈ tailSet,
          c i • ((X : Polynomial (ZMod p)) ^ d + X ^ i.val)).coeff 0 = 0 := by
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
        simp [coeff_X_pow, show 0 ≠ d by omega, show 0 ≠ i.val by omega]
      rw [coeff_add, coeff_add, htail_c0, add_zero, coeff_zero] at hc0
      change cu • u.coeff 0 + cv • v.coeff 0 = 0 at hc0
      rw [smul_eq_mul, smul_eq_mul, hu_c0, mul_zero, zero_add] at hc0
      exact (mul_eq_zero.mp hc0).resolve_right hv_c0_ne
    rw [hcv0, zero_smul, add_zero, hu_expand] at hc
    rcases linearIndependent_tail_basis hd hc with ⟨hcu0, htail0⟩
    have hci0 : c i₀ = 0 := by
      have hsum : cu + cv = c i₀ * (2 * 2⁻¹) := by dsimp only [cu, cv]; ring
      rw [hcu0, hcv0, add_zero, mul_inv_cancel₀ h2, mul_one] at hsum; exact hsum.symm
    have hci1 : c i₁ = 0 := by
      have hdiff : cu - cv = c i₁ * (2 * (2 * α)⁻¹) := by dsimp only [cu, cv]; ring
      rw [hcu0, hcv0, sub_zero] at hdiff
      exact (mul_eq_zero.mp hdiff.symm).resolve_right (mul_ne_zero h2 (inv_ne_zero h2α_ne))
    intro i
    by_cases hi0 : i = i₀
    · exact hi0 ▸ hci0
    · by_cases hi1 : i = i₁
      · exact hi1 ▸ hci1
      · refine htail0 i ?_
        have hmem_erase : i ∈ (Finset.univ.erase i₀).erase i₁ :=
          Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩
        rwa [← htail_eq] at hmem_erase
  have hg_not_nice : ¬ IsNicePoly g := by rw [isNicePoly_iff, hg_c1]; exact one_ne_zero
  have hg_deg_le : g.degree ≤ (d : WithBot ℕ) := by
    have hd_sub_le : d - 1 ≤ d := by omega
    rw [hg_deg]
    exact WithBot.coe_le_coe.mpr hd_sub_le
  exact ⟨f, g, h, hsum_id, hf_deg, hg_deg, hh_deg,
    linearIndependent_snoc_snoc_of_isNicePoly hf_indep hf_nice hg_not_nice
      (fun i ↦ (hf_deg i).le) hg_deg_le hh_deg,
    hf_nice, hh_nice⟩

/-- For every integer `d ≥ 2` and prime `p` with `p % 4 = 1` and `(d + 1)! < p`, there exist
`f : Fin d → Polynomial (ZMod p)` and `g, h : Polynomial (ZMod p)` satisfying
`∑ i, (f i) ^ 2 = g * h`, degrees `(d, ..., d, d - 1, d + 1)`, linear independence of the
`(d + 2)`-tuple `(f_0, ..., f_{d-1}, g, h)`, and vanishing linear coefficients on each `f i`
and `h`. -/
theorem exists_nice_polynomials {d p : ℕ} (hd : 2 ≤ d) [Fact p.Prime]
    (hp_mod : p % 4 = 1) (hp_gt : (d + 1).factorial < p) :
    ∃ (f : Fin d → Polynomial (ZMod p)) (g h : Polynomial (ZMod p)),
      (∑ i : Fin d, (f i) ^ 2 = g * h) ∧
      (∀ i : Fin d, (f i).degree = (d : WithBot ℕ)) ∧
      g.degree = ((d - 1 : ℕ) : WithBot ℕ) ∧
      h.degree = ((d + 1 : ℕ) : WithBot ℕ) ∧
      LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h) ∧
      (∀ i : Fin d, IsNicePoly (f i)) ∧
      IsNicePoly h := by
  by_cases hd2 : d = 2
  · subst hd2
    exact exists_nice_polynomials_two hp_mod hp_gt
  · exact exists_nice_polynomials_ge_three (by omega) hp_mod hp_gt

end MainTheorem

end Papers.arxiv_2506_18113

end
