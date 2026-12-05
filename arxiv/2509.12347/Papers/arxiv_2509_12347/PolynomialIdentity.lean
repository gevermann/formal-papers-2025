module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Identity Testing (Schwartz–Zippel) and Weighted Modular Sampling

This module formalizes Proposition `prop:PIT` (`main.tex:474-479`) of Shyan Akmal and Tomohiro
Koana, "Graph Coloring Below Guarantees via Co-Triangle Packing" (`arXiv:2509.12347`), together
with a weighted Schwartz–Zippel bound for independent near-uniform residues modulo a prime `q`
obtained from fair coin flips.

## Main results

* `Papers.arxiv_2509_12347.prop_PIT`, `Papers.arxiv_2509_12347.prop_PIT_pmf`:
  Proposition `prop:PIT` (`main.tex:474-479`): a nonzero multivariate polynomial of total degree at
  most `d` over a finite field `F` evaluates to a nonzero value at a uniform random point in
  `σ → F` with probability at least `1 - d / |F|`.
* `Papers.arxiv_2509_12347.weighted_schwartz_zippel`: weighted Schwartz–Zippel lemma for
  independent per-coordinate distributions bounded by `ρ`.
* `Papers.arxiv_2509_12347.modPowTwo_schwartz_zippel`: for a prime `q ≥ 6d` and `2 ^ w ≥ 6d`
  (`d ≥ 1`), independent `w`-bit uniform integers reduced modulo `q` evaluate any nonzero
  polynomial of total degree at most `d` to a nonzero value with probability at least `2 / 3`.
-/

public section

namespace Papers.arxiv_2509_12347

open Finset MvPolynomial Cslib.Probability
open scoped NNReal ENNReal

/-! ### Proposition `prop:PIT` (`main.tex:474-479`) -/

/-- **Proposition `prop:PIT` (`main.tex:474-479`)**: let `P` be a nonzero polynomial over a finite
field `F` of total degree at most `d`. If each variable of `P` is assigned an independent uniform
random value from `F`, then `P` evaluates to a nonzero value with probability at least
`1 - d / |F|`. -/
theorem prop_PIT {F σ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype σ] [DecidableEq σ] {d : ℕ} {P : MvPolynomial σ F}
    (hP : P ≠ 0) (hd : P.totalDegree ≤ d) :
    (1 : ℚ) - (d : ℚ) / (Fintype.card F : ℚ) ≤
      (#(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P ≠ 0) : ℚ) /
        ((Fintype.card F : ℚ) ^ Fintype.card σ) := by
  have hFpos : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hpow : (0 : ℚ) < (Fintype.card F : ℚ) ^ Fintype.card σ := pow_pos hFpos _
  have hsz_nn := MvPolynomial.schwartz_zippel_totalDegree_fintype hP (Finset.univ : Finset F)
  rw [Fintype.piFinset_univ, Finset.card_univ] at hsz_nn
  have hsz : (#(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P = 0) : ℚ) /
      ((Fintype.card F : ℚ) ^ Fintype.card σ) ≤ (d : ℚ) / (Fintype.card F : ℚ) := by
    have h1 : (#(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P = 0) : ℚ) /
        ((Fintype.card F : ℚ) ^ Fintype.card σ) ≤
        (P.totalDegree : ℚ) / (Fintype.card F : ℚ) := by
      exact_mod_cast hsz_nn
    exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hd) hFpos.le)
  have hpart :
      #(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P = 0) +
      #(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P ≠ 0) =
      Fintype.card F ^ Fintype.card σ := by
    simpa only [Finset.card_univ, Fintype.card_fun] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (σ → F))) (p := fun x => MvPolynomial.eval x P = 0)
  have hpartQ :
      (#(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P = 0) : ℚ) /
          ((Fintype.card F : ℚ) ^ Fintype.card σ) +
      (#(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P ≠ 0) : ℚ) /
          ((Fintype.card F : ℚ) ^ Fintype.card σ) = 1 := by
    rw [← add_div]
    have hnum :
        (#(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P = 0) : ℚ) +
        (#(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P ≠ 0) : ℚ) =
        (Fintype.card F : ℚ) ^ Fintype.card σ := by
      exact_mod_cast hpart
    rw [hnum, div_self hpow.ne']
  linarith

/-- PMF form of **Proposition `prop:PIT` (`main.tex:474-479`)** under the uniform distribution
`Cslib.Probability.PMF.uniformOfFintype (σ → F)`. -/
theorem prop_PIT_pmf {F σ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype σ] [DecidableEq σ] {d : ℕ} {P : MvPolynomial σ F}
    (hP : P ≠ 0) (hd : P.totalDegree ≤ d) :
    (1 : ℝ≥0∞) - (d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤
      ∑' x : σ → F,
        if MvPolynomial.eval x P ≠ 0 then PMF.uniformOfFintype (σ → F) x else 0 := by
  have hFpos : (0 : ℝ≥0∞) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hFne : (Fintype.card F : ℝ≥0∞) ≠ 0 := hFpos.ne'
  have hFtop : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum :
      (∑' x : σ → F,
        if MvPolynomial.eval x P ≠ 0 then PMF.uniformOfFintype (σ → F) x else 0) =
      (#(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P ≠ 0) : ℝ≥0∞) /
        ((Fintype.card F : ℝ≥0∞) ^ Fintype.card σ) := by
    rw [tsum_fintype, ← Finset.sum_filter]
    simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, Fintype.card_fun,
      Nat.cast_pow, div_eq_mul_inv]
  rw [hsum]
  have hpit := prop_PIT hP hd
  by_cases hdF : d ≤ Fintype.card F
  · have hFposQ : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    have hpowQ : (0 : ℚ) < (Fintype.card F : ℚ) ^ Fintype.card σ := pow_pos hFposQ _
    have hmul :
        (Fintype.card F - d) * Fintype.card F ^ Fintype.card σ ≤
        #(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P ≠ 0) * Fintype.card F := by
      have hmulQ :
          ((Fintype.card F : ℚ) - (d : ℚ)) * ((Fintype.card F : ℚ) ^ Fintype.card σ) ≤
          (#(Finset.univ.filter fun x : σ → F => MvPolynomial.eval x P ≠ 0) : ℚ) *
            (Fintype.card F : ℚ) := by
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpit hFposQ.le) hpowQ.le
        field_simp [hFposQ.ne', hpowQ.ne'] at hstep ⊢
        linarith
      have hcast : ((Fintype.card F - d : ℕ) : ℚ) = (Fintype.card F : ℚ) - (d : ℚ) :=
        Nat.cast_sub hdF
      rw [← hcast] at hmulQ
      exact_mod_cast hmulQ
    have hpow_ne : ((Fintype.card F : ℝ≥0∞) ^ Fintype.card σ) ≠ 0 :=
      pow_ne_zero _ hFne
    have hpow_top : ((Fintype.card F : ℝ≥0∞) ^ Fintype.card σ) ≠ ⊤ :=
      ENNReal.pow_ne_top hFtop
    have hsub : (1 : ℝ≥0∞) - (d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) =
        ((Fintype.card F - d : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      rw [← ENNReal.div_self hFne hFtop, ← ENNReal.sub_div fun _ _ => hFne]
      congr 1
      have hcast : ((Fintype.card F - d : ℕ) : ℝ≥0∞) + (d : ℝ≥0∞) = (Fintype.card F : ℝ≥0∞) := by
        exact_mod_cast Nat.sub_add_cancel hdF
      exact (ENNReal.eq_sub_of_add_eq (ENNReal.natCast_ne_top d) hcast).symm
    rw [hsub, ENNReal.div_le_iff hFne hFtop, mul_comm, ← mul_div_assoc,
      ENNReal.le_div_iff_mul_le (Or.inl hpow_ne) (Or.inl hpow_top),
      mul_comm (Fintype.card F : ℝ≥0∞)]
    exact_mod_cast hmul
  · have hge : (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hFne) (Or.inl hFtop), one_mul]
      exact_mod_cast Nat.le_of_not_ge hdF
    rw [tsub_eq_zero_of_le hge]
    exact zero_le

/-! ### Weighted Schwartz–Zippel lemma -/

private lemma totalDegree_leadingCoeff_finSuccEquiv_add_natDegree_le {R : Type*} [CommRing R]
    {n : ℕ} (P : MvPolynomial (Fin (n + 1)) R) :
    (finSuccEquiv R n P).leadingCoeff.totalDegree + (finSuccEquiv R n P).natDegree ≤
      P.totalDegree := by
  set Q := finSuccEquiv R n P
  set k := Q.natDegree
  by_cases hlead : Q.leadingCoeff = 0
  · have hQ0 : Q = 0 := Polynomial.leadingCoeff_eq_zero.mp hlead
    simp [k, hQ0]
  · have hle_each : ∀ s ∈ Q.leadingCoeff.support,
        s.sum (fun _ e => e) + k ≤ P.totalDegree := by
      intro s hs
      have hs_ne : Q.leadingCoeff.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      have hcoeff : P.coeff (Finsupp.cons k s) = Q.leadingCoeff.coeff s := by
        have h := MvPolynomial.finSuccEquiv_coeff_coeff (R := R) s P k
        simpa only [Q, k, Polynomial.leadingCoeff] using h.symm
      have hmem : Finsupp.cons k s ∈ P.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]
        exact hs_ne
      have hsum : (Finsupp.cons k s).sum (fun _ e => e) = s.sum (fun _ e => e) + k := by
        rw [Finsupp.sum_cons]
        omega
      have hle := Finset.le_sup (f := fun m : Fin (n + 1) →₀ ℕ => m.sum fun _ e => e) hmem
      rw [MvPolynomial.totalDegree]
      omega
    have hsup : Q.leadingCoeff.totalDegree ≤ P.totalDegree - k := by
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro s hs
      have := hle_each s hs
      omega
    have hk_le : k ≤ P.totalDegree := by
      have hne : Q.leadingCoeff.support.Nonempty := MvPolynomial.support_nonempty.mpr hlead
      obtain ⟨s, hs⟩ := hne
      have := hle_each s hs
      omega
    omega

private lemma eval_finSuccEquiv_map {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (a : R) (y : Fin n → R) :
    ((finSuccEquiv R n P).map (MvPolynomial.eval y)).eval a =
      MvPolynomial.eval (Fin.cons a y) P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    have hC : finSuccEquiv R n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      simpa using (finSuccEquiv R n).commutes r
    simp [hC]
  | add p q hp hq =>
    simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ]

/-- **Weighted Schwartz–Zippel lemma** over any finite integral domain `F`: if coordinates are
sampled independently from distributions `μ i` satisfying `∑ a, μ i a = 1` and
`∀ a, μ i a ≤ ρ`, then any nonzero polynomial `P` vanishes with probability at most
`P.totalDegree * ρ`. -/
theorem weighted_schwartz_zippel {F : Type*} [CommRing F] [IsDomain F]
    [Fintype F] [DecidableEq F] :
    ∀ {n : ℕ} (μ : Fin n → F → ℝ≥0)
      (_hsum : ∀ i, ∑ a : F, μ i a = 1) {ρ : ℝ≥0} (_hρ : ∀ i a, μ i a ≤ ρ)
      {P : MvPolynomial (Fin n) F} (_hP : P ≠ 0),
      ∑ x : Fin n → F, (if MvPolynomial.eval x P = 0 then ∏ i, μ i (x i) else 0) ≤
        (P.totalDegree : ℝ≥0) * ρ
  | 0, μ, _, ρ, _, P, hP => by
    have hne : ∀ x : Fin 0 → F, MvPolynomial.eval x P ≠ 0 := by
      intro x hx
      apply hP
      have hP' : P = MvPolynomial.C (MvPolynomial.eval x P) := by
        ext m
        have hm : m = 0 := by
          ext i
          exact Fin.elim0 i
        subst hm
        simp only [MvPolynomial.coeff_C, ↓reduceIte, MvPolynomial.eval_eq']
        symm
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          exact absurd (by ext i; exact Fin.elim0 i) hb
        · intro h0
          simp [MvPolynomial.notMem_support_iff.mp h0]
      rw [hx, map_zero] at hP'
      exact hP'
    simp [hne]
  | n + 1, μ, hsum, ρ, hρ, P, hP => by
    set Q := finSuccEquiv F n P
    have hQ : Q ≠ 0 := by
      intro h
      exact hP ((finSuccEquiv F n).injective (by simpa [Q] using h))
    set k := Q.natDegree
    set lead := Q.leadingCoeff
    have hlead : lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    let μ' : Fin n → F → ℝ≥0 := fun j => μ j.succ
    have hsum' : ∀ j, ∑ a : F, μ' j a = 1 := fun j => hsum j.succ
    have hρ' : ∀ j a, μ' j a ≤ ρ := fun j a => hρ j.succ a
    have hprod_sum : ∑ y : Fin n → F, ∏ j : Fin n, μ' j (y j) = 1 := by
      rw [← Fintype.prod_sum (fun j a => μ' j a)]
      simp [hsum']
    let e : (F × (Fin n → F)) ≃ (Fin (n + 1) → F) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun ⟨a, y⟩ => by ext <;> simp
        right_inv := fun x => by
          ext i
          refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i }
    have hsplit :
        ∑ x : Fin (n + 1) → F, (if MvPolynomial.eval x P = 0 then ∏ i, μ i (x i) else 0) =
        ∑ y : Fin n → F, (∏ j : Fin n, μ' j (y j)) *
          ∑ a : F, (if MvPolynomial.eval (Fin.cons a y) P = 0 then μ 0 a else 0) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, μ']
      split_ifs <;> ring
    rw [hsplit]
    have hpoint : ∀ y : Fin n → F,
        (∏ j : Fin n, μ' j (y j)) *
          ∑ a : F, (if MvPolynomial.eval (Fin.cons a y) P = 0 then μ 0 a else 0) ≤
        (if MvPolynomial.eval y lead = 0 then ∏ j : Fin n, μ' j (y j) else 0) +
          (k : ℝ≥0) * ρ * (∏ j : Fin n, μ' j (y j)) := by
      intro y
      by_cases hy : MvPolynomial.eval y lead = 0
      · simp only [hy, ↓reduceIte]
        have hinner :
            ∑ a : F, (if MvPolynomial.eval (Fin.cons a y) P = 0 then μ 0 a else 0) ≤ 1 := by
          calc
            ∑ a : F, (if MvPolynomial.eval (Fin.cons a y) P = 0 then μ 0 a else 0)
                ≤ ∑ a : F, μ 0 a := by
                  refine Finset.sum_le_sum fun a _ => ?_
                  split_ifs <;> simp
            _ = 1 := hsum 0
        calc
          (∏ j : Fin n, μ' j (y j)) *
              ∑ a : F, (if MvPolynomial.eval (Fin.cons a y) P = 0 then μ 0 a else 0)
              ≤ (∏ j : Fin n, μ' j (y j)) * 1 := mul_le_mul_of_nonneg_left hinner zero_le
          _ = ∏ j : Fin n, μ' j (y j) := mul_one _
          _ ≤ (∏ j : Fin n, μ' j (y j)) + (k : ℝ≥0) * ρ * (∏ j : Fin n, μ' j (y j)) :=
              le_self_add
      · simp only [hy, ↓reduceIte, zero_add]
        set qy : Polynomial F := Q.map (MvPolynomial.eval y)
        have hqy_ne : qy ≠ 0 := by
          intro hzero
          have hcoeff : qy.coeff k = 0 := by rw [hzero, Polynomial.coeff_zero]
          rw [Polynomial.coeff_map] at hcoeff
          exact hy hcoeff
        have hqy_deg : qy.natDegree ≤ k := Polynomial.natDegree_map_le
        have hroots :
            #(Finset.univ.filter fun a : F => MvPolynomial.eval (Fin.cons a y) P = 0) ≤ k := by
          have hsub :
              (Finset.univ.filter fun a : F => MvPolynomial.eval (Fin.cons a y) P = 0) ⊆
                qy.roots.toFinset := by
            intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hqy_ne, Polynomial.IsRoot.def,
              eval_finSuccEquiv_map]
            exact ha
          calc
            #(Finset.univ.filter fun a : F => MvPolynomial.eval (Fin.cons a y) P = 0)
                ≤ qy.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ qy.roots.card := Multiset.toFinset_card_le _
            _ ≤ qy.natDegree := Polynomial.card_roots' qy
            _ ≤ k := hqy_deg
        have hinner :
            ∑ a : F, (if MvPolynomial.eval (Fin.cons a y) P = 0 then μ 0 a else 0) ≤
              (k : ℝ≥0) * ρ := by
          rw [← Finset.sum_filter]
          calc
            ∑ a ∈ Finset.univ.filter (fun a : F => MvPolynomial.eval (Fin.cons a y) P = 0),
                μ 0 a
                ≤ ∑ _a ∈ Finset.univ.filter (fun a : F => MvPolynomial.eval (Fin.cons a y) P = 0),
                    ρ := Finset.sum_le_sum fun a _ => hρ 0 a
            _ = (#(Finset.univ.filter fun a : F => MvPolynomial.eval (Fin.cons a y) P = 0) : ℝ≥0) *
                  ρ := by simp
            _ ≤ (k : ℝ≥0) * ρ := mul_le_mul_of_nonneg_right (by exact_mod_cast hroots) zero_le
        calc
          (∏ j : Fin n, μ' j (y j)) *
              ∑ a : F, (if MvPolynomial.eval (Fin.cons a y) P = 0 then μ 0 a else 0)
              ≤ (∏ j : Fin n, μ' j (y j)) * ((k : ℝ≥0) * ρ) :=
                mul_le_mul_of_nonneg_left hinner zero_le
          _ = (k : ℝ≥0) * ρ * (∏ j : Fin n, μ' j (y j)) := by ring
    have hih := weighted_schwartz_zippel μ' hsum' hρ' hlead
    have hdeg := totalDegree_leadingCoeff_finSuccEquiv_add_natDegree_le P
    calc
      ∑ y : Fin n → F, (∏ j : Fin n, μ' j (y j)) *
          ∑ a : F, (if MvPolynomial.eval (Fin.cons a y) P = 0 then μ 0 a else 0)
          ≤ ∑ y : Fin n → F,
              ((if MvPolynomial.eval y lead = 0 then ∏ j : Fin n, μ' j (y j) else 0) +
                (k : ℝ≥0) * ρ * (∏ j : Fin n, μ' j (y j))) :=
            Finset.sum_le_sum fun y _ => hpoint y
      _ = (∑ y : Fin n → F,
            if MvPolynomial.eval y lead = 0 then ∏ j : Fin n, μ' j (y j) else 0) +
          (k : ℝ≥0) * ρ * (∑ y : Fin n → F, ∏ j : Fin n, μ' j (y j)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (lead.totalDegree : ℝ≥0) * ρ + (k : ℝ≥0) * ρ * 1 := by
            rw [hprod_sum]
            gcongr
      _ = ((lead.totalDegree + k : ℕ) : ℝ≥0) * ρ := by push_cast; ring
      _ ≤ (P.totalDegree : ℝ≥0) * ρ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) zero_le

/-! ### Near-uniform `w`-bit modular sampling over `ZMod q` -/

/-- At most `2 ^ w / q + 1` integers in `{0, ..., 2 ^ w - 1}` lie in any residue class modulo
`q ≥ 1`. -/
lemma card_filter_natCast_eq_zmod_le {q : ℕ} (hq : 0 < q) (w : ℕ) (a : ZMod q) :
    #(Finset.univ.filter fun m : Fin (2 ^ w) => (m.val : ZMod q) = a) ≤ 2 ^ w / q + 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  let S := Finset.univ.filter fun m : Fin (2 ^ w) => (m.val : ZMod q) = a
  have hle : S.card ≤ (Finset.range (2 ^ w / q + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m : Fin (2 ^ w) => m.val / q) ?_ ?_
    · intro m _
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt m.isLt))
    · intro m₁ hm₁ m₂ hm₂ hdiv
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      have hmod : m₁.val % q = m₂.val % q := by
        have h1 : (m₁.val : ZMod q).val = a.val := congrArg ZMod.val hm₁
        have h2 : (m₂.val : ZMod q).val = a.val := congrArg ZMod.val hm₂
        rw [ZMod.val_natCast] at h1 h2
        exact h1.trans h2.symm
      have hdiv' : m₁.val / q = m₂.val / q := hdiv
      ext
      have h1 := (Nat.div_add_mod m₁.val q).symm
      have h2 := (Nat.div_add_mod m₂.val q).symm
      rw [hdiv', hmod] at h1
      exact h1.trans h2.symm
  simpa using hle

/-- **Modular `w`-bit Schwartz–Zippel counting bound**: if `q` is prime with `6 * d ≤ q` and
`6 * d ≤ 2 ^ w` (`1 ≤ d`), then any nonzero polynomial `P ∈ (ZMod q)[X₁, ..., Xₙ]` of total
degree at most `d` vanishes on at most `1 / 3` of all tuples in `(Fin (2 ^ w)) ^ n` (reduced
coordinatewise modulo `q`). -/
theorem modPowTwo_schwartz_zippel_zero_le {q n w d : ℕ} [Fact (Nat.Prime q)]
    (hd1 : 1 ≤ d) (hq : 6 * d ≤ q) (hw : 6 * d ≤ 2 ^ w)
    {P : MvPolynomial (Fin n) (ZMod q)} (hP : P ≠ 0) (hdeg : P.totalDegree ≤ d) :
    3 * #(Finset.univ.filter fun v : Fin n → Fin (2 ^ w) =>
      MvPolynomial.eval (fun i => ((v i).val : ZMod q)) P = 0) ≤ (2 ^ w) ^ n := by
  have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
  have hq_pos_nn : (0 : ℝ≥0) < q := by exact_mod_cast hq_pos
  have h2w_pos : (0 : ℝ≥0) < (2 ^ w : ℕ) := by positivity
  have h2w_pow_pos : (0 : ℝ≥0) < ((2 ^ w : ℕ) : ℝ≥0) ^ n := pow_pos h2w_pos n
  let fiber : ZMod q → Finset (Fin (2 ^ w)) :=
    fun a => Finset.univ.filter fun m : Fin (2 ^ w) => (m.val : ZMod q) = a
  let μ : Fin n → ZMod q → ℝ≥0 :=
    fun _ a => ((fiber a).card : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0)
  have hsum : ∀ i, ∑ a : ZMod q, μ i a = 1 := by
    intro i
    simp only [μ, ← Finset.sum_div]
    have hcard : ∑ a : ZMod q, (fiber a).card = 2 ^ w := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin (2 ^ w))))
        (t := (Finset.univ : Finset (ZMod q)))
        (f := fun m : Fin (2 ^ w) => (m.val : ZMod q))
        (fun _ _ => Finset.mem_univ _)
      simpa [fiber] using h.symm
    rw [show (∑ a : ZMod q, ((fiber a).card : ℝ≥0)) = ((2 ^ w : ℕ) : ℝ≥0) by exact_mod_cast hcard]
    exact div_self h2w_pos.ne'
  let ρ : ℝ≥0 := (1 : ℝ≥0) / ((3 * d : ℕ) : ℝ≥0)
  have hρ : ∀ i a, μ i a ≤ ρ := by
    intro i a
    have hcard : (fiber a).card ≤ 2 ^ w / q + 1 := card_filter_natCast_eq_zmod_le hq_pos w a
    have hdiv_le : ((2 ^ w / q : ℕ) : ℝ≥0) ≤ ((2 ^ w : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
      rw [le_div_iff₀ hq_pos_nn]
      exact_mod_cast Nat.div_mul_le_self (2 ^ w) q
    have h6d_pos : (0 : ℝ≥0) < ((6 * d : ℕ) : ℝ≥0) := by positivity
    have h1q : (1 : ℝ≥0) / (q : ℝ≥0) ≤ 1 / ((6 * d : ℕ) : ℝ≥0) :=
      one_div_le_one_div_of_le h6d_pos (by exact_mod_cast hq)
    have h1w : (1 : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0) ≤ 1 / ((6 * d : ℕ) : ℝ≥0) :=
      one_div_le_one_div_of_le h6d_pos (by exact_mod_cast hw)
    calc
      μ i a ≤ ((2 ^ w / q + 1 : ℕ) : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) zero_le
      _ = ((2 ^ w / q : ℕ) : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0) + 1 / ((2 ^ w : ℕ) : ℝ≥0) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
      _ ≤ (((2 ^ w : ℕ) : ℝ≥0) / (q : ℝ≥0)) / ((2 ^ w : ℕ) : ℝ≥0) + 1 / ((2 ^ w : ℕ) : ℝ≥0) := by
        gcongr
      _ = 1 / (q : ℝ≥0) + 1 / ((2 ^ w : ℕ) : ℝ≥0) := by
        field_simp [h2w_pos.ne', hq_pos_nn.ne']
      _ ≤ 1 / ((6 * d : ℕ) : ℝ≥0) + 1 / ((6 * d : ℕ) : ℝ≥0) := add_le_add h1q h1w
      _ = ρ := by
        simp only [ρ, Nat.cast_mul, Nat.cast_ofNat]
        have hd0 : (d : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        field_simp [hd0]
        ring
  have hwsz := weighted_schwartz_zippel μ hsum hρ hP
  have hfib_sum :
      (#(Finset.univ.filter fun v : Fin n → Fin (2 ^ w) =>
          MvPolynomial.eval (fun i => ((v i).val : ZMod q)) P = 0) : ℝ≥0) /
        ((2 ^ w : ℕ) : ℝ≥0) ^ n =
      ∑ x : Fin n → ZMod q, (if MvPolynomial.eval x P = 0 then ∏ i, μ i (x i) else 0) := by
    have hcard_eq :
        #(Finset.univ.filter fun v : Fin n → Fin (2 ^ w) =>
            MvPolynomial.eval (fun i => ((v i).val : ZMod q)) P = 0) =
        ∑ x : Fin n → ZMod q,
          if MvPolynomial.eval x P = 0 then ∏ i : Fin n, (fiber (x i)).card else 0 := by
      let proj : (Fin n → Fin (2 ^ w)) → (Fin n → ZMod q) := fun v i => ((v i).val : ZMod q)
      have h := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun v : Fin n → Fin (2 ^ w) => MvPolynomial.eval (proj v) P = 0)
        (t := (Finset.univ : Finset (Fin n → ZMod q)))
        (f := proj) (fun _ _ => Finset.mem_univ _)
      rw [h]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : MvPolynomial.eval x P = 0
      · simp only [hx, ↓reduceIte]
        have heq :
            (Finset.univ.filter fun v : Fin n → Fin (2 ^ w) =>
                MvPolynomial.eval (proj v) P = 0).filter (fun v => proj v = x) =
            Fintype.piFinset fun i => fiber (x i) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiber,
            proj]
          constructor
          · rintro ⟨_, hEq⟩ i
            exact congrFun hEq i
          · intro hv
            have hEq : (fun i => ((v i).val : ZMod q)) = x := funext hv
            exact ⟨by rw [hEq]; exact hx, hEq⟩
        rw [heq, Fintype.card_piFinset]
      · simp only [hx, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv hpx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [hpx] at hv
        exact hx hv
    rw [hcard_eq]
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · simp only [μ, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · simp
  have hle_third :
      (#(Finset.univ.filter fun v : Fin n → Fin (2 ^ w) =>
          MvPolynomial.eval (fun i => ((v i).val : ZMod q)) P = 0) : ℝ≥0) /
        ((2 ^ w : ℕ) : ℝ≥0) ^ n ≤ 1 / 3 := by
    calc
      (#(Finset.univ.filter fun v : Fin n → Fin (2 ^ w) =>
            MvPolynomial.eval (fun i => ((v i).val : ZMod q)) P = 0) : ℝ≥0) /
          ((2 ^ w : ℕ) : ℝ≥0) ^ n
          ≤ (P.totalDegree : ℝ≥0) * ρ := by rw [hfib_sum]; exact hwsz
      _ ≤ (d : ℝ≥0) * ρ := mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) zero_le
      _ = 1 / 3 := by
        simp only [ρ, Nat.cast_mul, Nat.cast_ofNat]
        have hd0 : (d : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        field_simp [hd0]
  have hmul :
      (3 : ℝ≥0) *
        (#(Finset.univ.filter fun v : Fin n → Fin (2 ^ w) =>
            MvPolynomial.eval (fun i => ((v i).val : ZMod q)) P = 0) : ℝ≥0) ≤
      ((2 ^ w : ℕ) : ℝ≥0) ^ n := by
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hle_third h2w_pow_pos.le) (by norm_num : (0 : ℝ≥0) ≤ 3)
    rw [div_mul_cancel₀ _ h2w_pow_pos.ne'] at hstep
    simpa [mul_div_assoc] using hstep
  exact_mod_cast hmul

/-- Nonzero-evaluation counting form of `modPowTwo_schwartz_zippel_zero_le`: at least `2 / 3` of
all `w`-bit tuples yield a nonzero evaluation of `P` modulo `q`. -/
theorem modPowTwo_schwartz_zippel {q n w d : ℕ} [Fact (Nat.Prime q)]
    (hd1 : 1 ≤ d) (hq : 6 * d ≤ q) (hw : 6 * d ≤ 2 ^ w)
    {P : MvPolynomial (Fin n) (ZMod q)} (hP : P ≠ 0) (hdeg : P.totalDegree ≤ d) :
    2 * (2 ^ w) ^ n ≤
      3 * #(Finset.univ.filter fun v : Fin n → Fin (2 ^ w) =>
        MvPolynomial.eval (fun i => ((v i).val : ZMod q)) P ≠ 0) := by
  have hzero := modPowTwo_schwartz_zippel_zero_le hd1 hq hw hP hdeg
  have hpart :
      #(Finset.univ.filter fun v : Fin n → Fin (2 ^ w) =>
          MvPolynomial.eval (fun i => ((v i).val : ZMod q)) P = 0) +
      #(Finset.univ.filter fun v : Fin n → Fin (2 ^ w) =>
          MvPolynomial.eval (fun i => ((v i).val : ZMod q)) P ≠ 0) =
      (2 ^ w) ^ n := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → Fin (2 ^ w))))
        (p := fun v => MvPolynomial.eval (fun i => ((v i).val : ZMod q)) P = 0)
  omega

/-- Bertrand's postulate in `[m, 2 * m]`: for every `m ≥ 2`, there is a prime `q` with
`m ≤ q ≤ 2 * m`. -/
theorem exists_prime_le_two_mul {m : ℕ} (hm : 2 ≤ m) :
    ∃ q : ℕ, Nat.Prime q ∧ m ≤ q ∧ q ≤ 2 * m := by
  obtain ⟨q, hq, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (m - 1) (by omega)
  exact ⟨q, hq, by omega, by omega⟩

end Papers.arxiv_2509_12347
