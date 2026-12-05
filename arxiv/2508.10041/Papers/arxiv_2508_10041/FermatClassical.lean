module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mellaerts, "Quantum Prime
   Factorization: A Novel Approach Based on Fermat Method", arXiv:2508.10041,
   https://arxiv.org/abs/2508.10041. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10041.Defs
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Fermat Factorization and the 4-Fold Modular Improvement (§2–§3)

Formalizes Sections 2 and 3 of Julien Mellaerts, *Quantum Prime Factorization: A Novel Approach
Based on Fermat Method* (`arXiv:2508.10041`):

- §2.1 (`main.tex:162-183`): Fermat's difference-of-squares representation `N = x^2 - y^2`,
  bounds `⌈√N⌉ ≤ x ≤ (N + δ_min^2) / (2 δ_min)` and `0 ≤ y ≤ √(x_max^2 - N)`, and correctness
  of Fermat's iterative search algorithm.
- §2.2 (`main.tex:185-238`): Xiang's mod-4 parity filter (exact 2-fold candidate reduction) and
  Somsuk et al.'s mod-6 congruence constraints for primes `p, q > 3`.
- §3 (`main.tex:239-314`): the proposed mod-8 (`N ≡ -1 (mod 4)`) and mod-16 (`N ≡ 1 (mod 4)`,
  `mod_sixteen_of_mod_four_one`) congruence conditions via `k = (N ± 1) / 4`, exact 4-fold
  candidate reduction in every block of length `4m` / `8m`, correctness of the filtered search,
  and counterexamples documenting the missing outer modular reductions in
  `main.tex:270, 274, 277` and `main.tex:302, 306, 309`.
-/

public section

namespace Papers.arxiv_2508_10041

/-! ### §2.1 Initial Fermat's Formulation (`main.tex:162-183`) -/

/-- A Fermat representation `N = x^2 - y^2` factors `N` as `(x - y) * (x + y)`
(§2.1, `main.tex:165, 175`). -/
theorem IsFermatRep.mul_factors {N x y : ℕ} (h : IsFermatRep N x y) :
    (x - y) * (x + y) = N := by
  have hint : ((x - y : ℕ) : ℤ) * ((x + y : ℕ) : ℤ) = (N : ℤ) := by
    rw [Nat.cast_sub h.le, Nat.cast_add]
    linarith [h.int_eq]
  exact_mod_cast hint

/-- Every odd product `N = p * q` with `q ≤ p` admits the Fermat representation
`x = (p + q) / 2`, `y = (p - q) / 2` recovering `p = x + y` and `q = x - y`
(§2.1, `main.tex:165-175`). -/
theorem exists_isFermatRep_of_odd_mul {N p q : ℕ} (hN : N = p * q) (hp : Odd p) (hq : Odd q)
    (hqp : q ≤ p) :
    IsFermatRep N ((p + q) / 2) ((p - q) / 2) ∧
      (p + q) / 2 + (p - q) / 2 = p ∧ (p + q) / 2 - (p - q) / 2 = q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have hab : b ≤ a := by omega
  have hx : (p + q) / 2 = a + b + 1 := by omega
  have hy : (p - q) / 2 = a - b := by omega
  rw [hx, hy]
  refine ⟨IsFermatRep.mk (by omega) ?_, by omega, by omega⟩
  have hint : (((a + b + 1 : ℕ) : ℤ) ^ 2 - ((a - b : ℕ) : ℤ) ^ 2) = (N : ℤ) := by
    rw [Nat.cast_sub hab, hN, ha, hb]
    push_cast
    ring
  have hle : (a - b) ^ 2 ≤ (a + b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hcast : (((a + b + 1) ^ 2 - (a - b) ^ 2 : ℕ) : ℤ) = (N : ℤ) := by
    rw [Nat.cast_sub hle]
    simpa using hint
  exact_mod_cast hcast

/-- Every composite odd integer `N` admits a nontrivial Fermat representation `N = x^2 - y^2`
with `1 < x - y ≤ x + y < N` (§2.1, `main.tex:163-167`). -/
theorem exists_nontrivial_isFermatRep_of_odd_composite {N : ℕ} (hodd : Odd N) (hgt : 1 < N)
    (hcomp : ¬ N.Prime) :
    ∃ x y : ℕ, IsFermatRep N x y ∧ 1 < x - y ∧ x + y < N := by
  obtain ⟨d, hd_dvd, hd_ge2, hd_ltN⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hcomp
  obtain ⟨e, he⟩ := hd_dvd
  have hd_odd : Odd d := hodd.of_dvd_nat ⟨e, he⟩
  have he_odd : Odd e := hodd.of_dvd_nat ⟨d, by rw [mul_comm]; exact he⟩
  have he_gt1 : 1 < e := by
    by_contra hle
    have he1 : e = 0 ∨ e = 1 := by omega
    rcases he1 with rfl | rfl <;> omega
  have he_ltN : e < N := by
    by_contra hge
    nlinarith
  rcases le_total d e with hde | hed
  · obtain ⟨hrep, hadd, hsub⟩ :=
      exists_isFermatRep_of_odd_mul (N := N) (by rw [he, mul_comm]) he_odd hd_odd hde
    exact ⟨(e + d) / 2, (e - d) / 2, hrep, by omega, by omega⟩
  · obtain ⟨hrep, hadd, hsub⟩ := exists_isFermatRep_of_odd_mul (N := N) he hd_odd he_odd hed
    exact ⟨(d + e) / 2, (d - e) / 2, hrep, by omega, by omega⟩

/-- Lower bound `⌈√N⌉ ≤ x` for any Fermat representation `N = x^2 - y^2`
(§2.1, `main.tex:179`). -/
theorem ceilSqrt_le_of_isFermatRep {N x y : ℕ} (h : IsFermatRep N x y) :
    ceilSqrt N ≤ x := by
  rw [ceilSqrt_le_iff]
  have hyx : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h.le 2
  have h2 := h.sq_sub_eq
  omega

/-- Exact integer identity relating `x = (p + q) / 2` to the upper bound `(N + d^2) / (2d)`:
`(N + d^2) - 2 d x = (p - d)(q - d)` (§2.1, `main.tex:179`). -/
theorem fermatXMax_gap_int {N p q d : ℕ} (hN : N = p * q) (hp : Odd p) (hq : Odd q) :
    ((N : ℤ) + (d : ℤ) ^ 2) - 2 * (d : ℤ) * (((p + q) / 2 : ℕ) : ℤ) =
      ((p : ℤ) - d) * ((q : ℤ) - d) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have hx : (p + q) / 2 = a + b + 1 := by omega
  rw [hx, hN, ha, hb]
  push_cast
  ring

/-- Upper bound `x ≤ x_max = (N + d^2) / (2 d)` whenever `N = p * q` with odd factors `p, q ≥ d`
and `d > 0` (§2.1, `main.tex:179`). -/
theorem x_le_fermatXMax {N p q d : ℕ} (hN : N = p * q) (hp : Odd p) (hq : Odd q)
    (hd : 0 < d) (hdp : d ≤ p) (hdq : d ≤ q) :
    (((p + q) / 2 : ℕ) : ℝ) ≤ fermatXMax N d := by
  rw [fermatXMax_eq]
  have hdR : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  rw [le_div_iff₀ hdR]
  have hgap :
      ((N : ℝ) + (d : ℝ) ^ 2) - 2 * (d : ℝ) * (((p + q) / 2 : ℕ) : ℝ) =
        ((p : ℝ) - d) * ((q : ℝ) - d) := by
    exact_mod_cast fermatXMax_gap_int (d := d) hN hp hq
  have hp' : (0 : ℝ) ≤ (p : ℝ) - d := by
    have : (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdp
    linarith
  have hq' : (0 : ℝ) ≤ (q : ℝ) - d := by
    have : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdq
    linarith
  nlinarith

/-- Theoretical upper bound `x ≤ (N + 9) / 6` for odd composite `N = p * q` with `p, q > 1`
(taking `δ_min = 3`, §2.1, `main.tex:179`). -/
theorem x_le_fermatXMax_three {N p q : ℕ} (hN : N = p * q) (hp : Odd p) (hq : Odd q)
    (hp1 : 1 < p) (hq1 : 1 < q) :
    (((p + q) / 2 : ℕ) : ℝ) ≤ ((N : ℝ) + 9) / 6 := by
  have hp3 : 3 ≤ p := by obtain ⟨a, rfl⟩ := hp; omega
  have hq3 : 3 ≤ q := by obtain ⟨b, rfl⟩ := hq; omega
  have h := x_le_fermatXMax hN hp hq (by omega) hp3 hq3
  rw [fermatXMax_eq] at h
  norm_num at h ⊢
  exact h

/-- For an odd factor `p` of bitlength `m ≥ 2` (`2^(m - 1) ≤ p`), `p ≥ 2^(m - 1) + 1 = δ_min`
(§2.1, `main.tex:182`). -/
theorem rsa_deltaMin_le_of_odd {m p : ℕ} (hm : 2 ≤ m) (hp : Odd p) (hlo : 2 ^ (m - 1) ≤ p) :
    2 ^ (m - 1) + 1 ≤ p := by
  have heven : Even (2 ^ (m - 1)) := by
    have hm1 : 1 ≤ m - 1 := by omega
    rw [← Nat.sub_add_cancel hm1, pow_succ]
    exact (by decide : Even 2).mul_left _
  have hne : p ≠ 2 ^ (m - 1) := by
    intro hEq
    rw [hEq] at hp
    exact (Nat.not_even_iff_odd.2 hp) heven
  omega

/-- Algebraic simplification of `y_max = √(x_max^2 - N) = (N - d^2) / (2 d)` when `0 < d` and
`d^2 ≤ N` (§2.1, `main.tex:182`). -/
theorem fermatYMax_eq_div {N d : ℕ} (hd : 0 < d) (hd2 : d ^ 2 ≤ N) :
    fermatYMax N d = ((N : ℝ) - (d : ℝ) ^ 2) / (2 * (d : ℝ)) := by
  rw [fermatYMax_eq_sqrt, fermatXMax_eq]
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have hsq :
      (((N : ℝ) + (d : ℝ) ^ 2) / (2 * (d : ℝ))) ^ 2 - (N : ℝ) =
        (((N : ℝ) - (d : ℝ) ^ 2) / (2 * (d : ℝ))) ^ 2 := by
    field_simp
    ring
  rw [hsq]
  have hnonneg : (0 : ℝ) ≤ ((N : ℝ) - (d : ℝ) ^ 2) / (2 * (d : ℝ)) := by
    have h1 : (d : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hd2
    have h2 : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    exact div_nonneg (by linarith) (le_of_lt h2)
  exact Real.sqrt_sq hnonneg

/-- Upper bound `y ≤ y_max = √(x_max^2 - N)` for any Fermat representation with `x ≤ x_max`
(§2.1, `main.tex:182`). -/
theorem y_le_fermatYMax {N d x y : ℕ} (hrep : IsFermatRep N x y)
    (hx : (x : ℝ) ≤ fermatXMax N d) :
    (y : ℝ) ≤ fermatYMax N d := by
  rw [fermatYMax_eq_sqrt]
  have hy2 : (y : ℝ) ^ 2 = (x : ℝ) ^ 2 - (N : ℝ) := by linarith [hrep.real_eq]
  have hx2 : (x : ℝ) ^ 2 ≤ fermatXMax N d ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) x]
  rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) y), hy2]
  exact Real.sqrt_le_sqrt (by linarith)

/-! ### Correctness of Iterative and Residue-Filtered Fermat Search (§2.1–§3) -/

private lemma exists_sq_eq_sub_of_isFermatRep {N x y : ℕ} (h : IsFermatRep N x y) :
    (x ^ 2 - N).sqrt = y ∧ (x ^ 2 - N).sqrt ^ 2 = x ^ 2 - N := by
  have hyx : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h.le 2
  have h2 := h.sq_sub_eq
  have hsub : x ^ 2 - N = y ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq']
  exact ⟨rfl, rfl⟩

private lemma isFermatRep_of_sqrt_sq_eq {N x : ℕ} (hNx : N ≤ x ^ 2)
    (hsq : (x ^ 2 - N).sqrt ^ 2 = x ^ 2 - N) :
    IsFermatRep N x (x ^ 2 - N).sqrt := by
  refine IsFermatRep.mk ?_ ?_
  · have hle : (x ^ 2 - N).sqrt ^ 2 ≤ x ^ 2 := by omega
    nlinarith
  · omega

/-- Core correctness and minimality invariant for `fermatSearchFilteredAux`: if `P` accepts
every Fermat representation of `N` in `[x, x + fuel]` and at least one representation exists in
that interval, the search returns the least Fermat representation with first coordinate `≥ x`. -/
theorem fermatSearchFilteredAux_spec (P : ℕ → Bool) {N : ℕ}
    (hP : ∀ a b, IsFermatRep N a b → P a = true) :
    ∀ (fuel x : ℕ), N ≤ x ^ 2 →
      (∃ a b, x ≤ a ∧ a ≤ x + fuel ∧ IsFermatRep N a b) →
      let res := fermatSearchFilteredAux P N x fuel
      IsFermatRep N res.1 res.2 ∧ x ≤ res.1 ∧
        ∀ a b, x ≤ a → IsFermatRep N a b → res.1 ≤ a := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hNx ⟨a, b, hxa, hax, hrep⟩
    have ha : a = x := by omega
    subst ha
    obtain ⟨hsqrt, hsq⟩ := exists_sq_eq_sub_of_isFermatRep hrep
    simp only [fermatSearchFilteredAux_zero]
    refine ⟨?_, le_rfl, fun a' b' hxa' _ ↦ hxa'⟩
    rw [hsqrt]
    exact hrep
  | succ fuel ih =>
    intro x hNx ⟨a, b, hxa, hax, hrep⟩
    simp only [fermatSearchFilteredAux_succ]
    by_cases hPx : P x = true
    · simp only [hPx, ↓reduceIte]
      by_cases hsq : (x ^ 2 - N).sqrt ^ 2 = x ^ 2 - N
      · simp only [hsq, ↓reduceIte]
        exact ⟨isFermatRep_of_sqrt_sq_eq hNx hsq, le_rfl, fun a' b' hxa' _ ↦ hxa'⟩
      · simp only [hsq, ↓reduceIte]
        have hx_ne_a : x ≠ a := by
          intro hEq
          subst hEq
          exact hsq (exists_sq_eq_sub_of_isFermatRep hrep).2
        have hNx1 : N ≤ (x + 1) ^ 2 := le_trans hNx (Nat.pow_le_pow_left (by omega) 2)
        obtain ⟨hres_rep, hres_ge, hres_min⟩ :=
          ih (x + 1) hNx1 ⟨a, b, by omega, by omega, hrep⟩
        refine ⟨hres_rep, by omega, fun a' b' hxa' hrep' ↦ ?_⟩
        have hne : x ≠ a' := by
          intro hEq
          subst hEq
          exact hsq (exists_sq_eq_sub_of_isFermatRep hrep').2
        exact hres_min a' b' (by omega) hrep'
    · simp only [hPx, Bool.false_eq_true, ↓reduceIte]
      have hx_ne_a : x ≠ a := by
        intro hEq
        subst hEq
        exact hPx (hP x b hrep)
      have hNx1 : N ≤ (x + 1) ^ 2 := le_trans hNx (Nat.pow_le_pow_left (by omega) 2)
      obtain ⟨hres_rep, hres_ge, hres_min⟩ :=
        ih (x + 1) hNx1 ⟨a, b, by omega, by omega, hrep⟩
      refine ⟨hres_rep, by omega, fun a' b' hxa' hrep' ↦ ?_⟩
      have hne : x ≠ a' := by
        intro hEq
        subst hEq
        exact hPx (hP x b' hrep')
      exact hres_min a' b' (by omega) hrep'

/-- Trivial Fermat representation `((N + 1) / 2, (N - 1) / 2)` for any odd `N`. -/
theorem trivial_isFermatRep_of_odd {N : ℕ} (hodd : Odd N) :
    IsFermatRep N ((N + 1) / 2) ((N - 1) / 2) := by
  have h1 : 1 ≤ N := by obtain ⟨k, rfl⟩ := hodd; omega
  have := exists_isFermatRep_of_odd_mul (N := N) (p := N) (q := 1) (by ring) hodd odd_one h1
  exact this.1

/-- Soundness and minimality of any sound filtered Fermat search on odd integers. -/
theorem fermatSearchFiltered_spec (P : ℕ → Bool) {N : ℕ} (hodd : Odd N)
    (hP : ∀ a b, IsFermatRep N a b → P a = true) :
    let res := fermatSearchFiltered P N
    IsFermatRep N res.1 res.2 ∧
      ∀ a b, IsFermatRep N a b → res.1 ≤ a := by
  rw [fermatSearchFiltered_eq]
  have htriv := trivial_isFermatRep_of_odd hodd
  have hle : ceilSqrt N ≤ (N + 1) / 2 := ceilSqrt_le_of_isFermatRep htriv
  obtain ⟨hrep, _, hmin⟩ :=
    fermatSearchFilteredAux_spec P hP ((N + 1) / 2 - ceilSqrt N) (ceilSqrt N)
      (le_ceilSqrt_sq N) ⟨(N + 1) / 2, (N - 1) / 2, hle, by omega, htriv⟩
  exact ⟨hrep, fun a b hab ↦ hmin a b (ceilSqrt_le_of_isFermatRep hab) hab⟩

/-- Any sound residue filter `P` yields the exact same output `(x, y)` as classical Fermat search
`fermatSearch N` on every odd integer `N`. -/
theorem fermatSearchFiltered_eq_fermatSearch (P : ℕ → Bool) {N : ℕ} (hodd : Odd N)
    (hP : ∀ a b, IsFermatRep N a b → P a = true) :
    fermatSearchFiltered P N = fermatSearch N := by
  obtain ⟨hrep1, hmin1⟩ := fermatSearchFiltered_spec P hodd hP
  obtain ⟨hrep2, hmin2⟩ :=
    fermatSearchFiltered_spec (fun _ ↦ true) hodd (fun _ _ _ ↦ rfl)
  rw [← fermatSearch_eq_filtered] at hrep2 hmin2
  have hx : (fermatSearchFiltered P N).1 = (fermatSearch N).1 :=
    le_antisymm (hmin1 _ _ hrep2) (hmin2 _ _ hrep1)
  have hy2 : (fermatSearchFiltered P N).2 ^ 2 = (fermatSearch N).2 ^ 2 := by
    have h1 := hrep1.int_eq
    have h2 := hrep2.int_eq
    rw [hx] at h1
    have : ((fermatSearchFiltered P N).2 : ℤ) ^ 2 = ((fermatSearch N).2 : ℤ) ^ 2 := by linarith
    exact_mod_cast this
  have hy : (fermatSearchFiltered P N).2 = (fermatSearch N).2 := by
    nlinarith
  exact Prod.ext hx hy

/-- Classical `fermatSearch N` produces a nontrivial factorization `(x - y) * (x + y) = N` for
every composite odd integer `N` (§2.1, `main.tex:173-175`). -/
theorem fermatSearch_nontrivial_of_odd_composite {N : ℕ} (hodd : Odd N) (hgt : 1 < N)
    (hcomp : ¬ N.Prime) :
    let res := fermatSearch N
    IsFermatRep N res.1 res.2 ∧
      1 < res.1 - res.2 ∧ res.1 + res.2 < N ∧ (res.1 - res.2) * (res.1 + res.2) = N := by
  obtain ⟨hrep, hmin⟩ := fermatSearchFiltered_spec (fun _ ↦ true) hodd (fun _ _ _ ↦ rfl)
  rw [← fermatSearch_eq_filtered] at hrep hmin
  obtain ⟨x', y', hrep', hsub', hadd'⟩ :=
    exists_nontrivial_isFermatRep_of_odd_composite hodd hgt hcomp
  have hx_le : (fermatSearch N).1 ≤ x' := hmin x' y' hrep'
  have hmul := hrep.mul_factors
  have hN_pos : 0 < N := by omega
  have hsub_ne1 : (fermatSearch N).1 - (fermatSearch N).2 ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hmul
    have hx_eq : (fermatSearch N).1 = (N + 1) / 2 := by
      have hle_rep := hrep.le
      omega
    have hmul' := hrep'.mul_factors
    have hle' := hrep'.le
    have hge2 : 2 ≤ x' - y' := by omega
    have hge3 : 3 ≤ x' + y' := by
      have : 2 ≤ x' + y' := by omega
      by_contra hlt3
      have h2 : x' + y' = 2 := by omega
      have h2' : x' - y' = 2 := by omega
      rw [h2, h2'] at hmul'
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum_lt : 2 * x' + 1 ≤ N := by
      have h2x : (x' - y') + (x' + y') = 2 * x' := by omega
      nlinarith
    obtain ⟨k, hk⟩ := hodd
    omega
  have hsub_pos : 0 < (fermatSearch N).1 - (fermatSearch N).2 := by
    by_contra h0
    have hEq0 : (fermatSearch N).1 - (fermatSearch N).2 = 0 := by omega
    rw [hEq0, zero_mul] at hmul
    omega
  have hsub_gt1 : 1 < (fermatSearch N).1 - (fermatSearch N).2 := by omega
  have hadd_lt : (fermatSearch N).1 + (fermatSearch N).2 < N := by
    by_contra hge
    nlinarith
  exact ⟨hrep, hsub_gt1, hadd_lt, hmul⟩

/-! ### §2.2 Fermat's Method Improvements: Xiang (mod 4) and Somsuk et al. (mod 6) -/

/-- Equation (1) (`main.tex:192`): every odd natural number satisfies `N ≡ 1 (mod 4)` or
`N ≡ 3 (mod 4)`. -/
theorem odd_mod_four {N : ℕ} (hodd : Odd N) : N % 4 = 1 ∨ N % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hodd
  omega

/-- Equation (2a) (`main.tex:200`): `n` is even iff `n^2 ≡ 0 (mod 4)`. -/
theorem even_iff_sq_mod_four (n : ℕ) : Even n ↔ n ^ 2 % 4 = 0 := by
  rw [Nat.even_iff]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h0 | h1 | h2 | h3
  · rw [sq, Nat.mul_mod, h0]; omega
  · rw [sq, Nat.mul_mod, h1]; omega
  · rw [sq, Nat.mul_mod, h2]; omega
  · rw [sq, Nat.mul_mod, h3]; omega

/-- Equation (2b) (`main.tex:201`): `n` is odd iff `n^2 ≡ 1 (mod 4)`. -/
theorem odd_iff_sq_mod_four (n : ℕ) : Odd n ↔ n ^ 2 % 4 = 1 := by
  rw [Nat.odd_iff]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h0 | h1 | h2 | h3
  · rw [sq, Nat.mul_mod, h0]; omega
  · rw [sq, Nat.mul_mod, h1]; omega
  · rw [sq, Nat.mul_mod, h2]; omega
  · rw [sq, Nat.mul_mod, h3]; omega

/-- Xiang's parity rule, Case 1 (`main.tex:213-218`): if `N ≡ 1 (mod 4)` and `N = x^2 - y^2`,
then `x` is odd and `y` is even. -/
theorem fermatRep_parity_of_mod_four_one {N x y : ℕ} (hN : N % 4 = 1) (h : IsFermatRep N x y) :
    Odd x ∧ Even y := by
  have hyx : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h.le 2
  have hsum : x ^ 2 = N + y ^ 2 := by have := h.sq_sub_eq; omega
  have hx4 : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd x with he | ho
    · exact Or.inl ((even_iff_sq_mod_four x).1 he)
    · exact Or.inr ((odd_iff_sq_mod_four x).1 ho)
  have hy4 : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd y with he | ho
    · exact Or.inl ((even_iff_sq_mod_four y).1 he)
    · exact Or.inr ((odd_iff_sq_mod_four y).1 ho)
  have hmod : x ^ 2 % 4 = (N % 4 + y ^ 2 % 4) % 4 := by
    rw [hsum, Nat.add_mod]
  rw [hN] at hmod
  refine ⟨(odd_iff_sq_mod_four x).2 (by omega), (even_iff_sq_mod_four y).2 (by omega)⟩

/-- Xiang's parity rule, Case 2 (`main.tex:219-224`): if `N ≡ 3 (mod 4)` and `N = x^2 - y^2`,
then `x` is even and `y` is odd. -/
theorem fermatRep_parity_of_mod_four_three {N x y : ℕ} (hN : N % 4 = 3) (h : IsFermatRep N x y) :
    Even x ∧ Odd y := by
  have hyx : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h.le 2
  have hsum : x ^ 2 = N + y ^ 2 := by have := h.sq_sub_eq; omega
  have hx4 : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd x with he | ho
    · exact Or.inl ((even_iff_sq_mod_four x).1 he)
    · exact Or.inr ((odd_iff_sq_mod_four x).1 ho)
  have hy4 : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd y with he | ho
    · exact Or.inl ((even_iff_sq_mod_four y).1 he)
    · exact Or.inr ((odd_iff_sq_mod_four y).1 ho)
  have hmod : x ^ 2 % 4 = (N % 4 + y ^ 2 % 4) % 4 := by
    rw [hsum, Nat.add_mod]
  rw [hN] at hmod
  refine ⟨(even_iff_sq_mod_four x).2 (by omega), (odd_iff_sq_mod_four y).2 (by omega)⟩

/-- Soundness of Xiang's mod-4 filter on all Fermat representations of an odd `N`. -/
theorem isFermatMod4Candidate_of_isFermatRep {N x y : ℕ} (hodd : Odd N) (h : IsFermatRep N x y) :
    isFermatMod4Candidate N x = true := by
  rcases odd_mod_four hodd with h1 | h3
  · rw [isFermatMod4Candidate_of_mod_four_one h1]
    exact (fermatRep_parity_of_mod_four_one h1 h).1
  · rw [isFermatMod4Candidate_of_mod_four_three h3]
    exact (fermatRep_parity_of_mod_four_three h3 h).1

private lemma card_filter_Ico_periodic (P : ℕ → Bool) (d c : ℕ)
    (hblock : ∀ a, ((Finset.Ico a (a + d)).filter (fun x ↦ P x = true)).card = c) :
    ∀ m a, ((Finset.Ico a (a + d * m)).filter (fun x ↦ P x = true)).card = c * m := by
  intro m
  induction m with
  | zero =>
    intro a
    simp
  | succ m ih =>
    intro a
    have hsplit : Finset.Ico a (a + d * (m + 1)) =
        Finset.Ico a (a + d * m) ∪ Finset.Ico (a + d * m) (a + d * m + d) := by
      have heq : a + d * (m + 1) = a + d * m + d := by ring
      rw [heq]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico a (a + d * m))
        (Finset.Ico (a + d * m) (a + d * m + d)) :=
      Finset.Ico_disjoint_Ico_consecutive a (a + d * m) (a + d * m + d)
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih a, hblock (a + d * m)]
    ring

/-- Exact 2-fold candidate reduction of Xiang's mod-4 method (`main.tex:229`): in any block of
`2 m` consecutive integers, exactly `m` satisfy Xiang's parity condition. -/
theorem card_fermatMod4Candidate_Ico {N : ℕ} (hodd : Odd N) (a m : ℕ) :
    ((Finset.Ico a (a + 2 * m)).filter (fun x ↦ isFermatMod4Candidate N x = true)).card = m := by
  have h1 := card_filter_Ico_periodic (isFermatMod4Candidate N) 2 1
    (fun b ↦ by
      have hset : Finset.Ico b (b + 2) = {b, b + 1} := by
        ext z
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hset]
      have hne : b ≠ b + 1 := by omega
      rcases odd_mod_four hodd with h1 | h3
      · simp only [Finset.filter_insert, Finset.filter_singleton,
          isFermatMod4Candidate_of_mod_four_one h1]
        rcases Nat.even_or_odd b with hb | hb
        · have hb1 : Odd (b + 1) := hb.add_one
          have hnb : ¬ Odd b := Nat.not_odd_iff_even.2 hb
          simp [hnb, hb1]
        · have hnb1 : ¬ Odd (b + 1) := Nat.not_odd_iff_even.2 (hb.add_odd odd_one)
          simp [hb, hnb1]
      · simp only [Finset.filter_insert, Finset.filter_singleton,
          isFermatMod4Candidate_of_mod_four_three h3]
        rcases Nat.even_or_odd b with hb | hb
        · have hnb1 : ¬ Even (b + 1) := Nat.not_even_iff_odd.2 hb.add_one
          simp [hb, hnb1]
        · have hb1 : Even (b + 1) := hb.add_odd odd_one
          have hnb : ¬ Even b := Nat.not_even_iff_odd.2 hb
          simp [hnb, hb1])
    m a
  simpa using h1

/-- Somsuk et al.'s premise (`main.tex:232`): every prime `p > 3` satisfies `p ≡ ±1 (mod 6)`. -/
theorem prime_gt_three_mod_six {p : ℕ} (hp : p.Prime) (hgt : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h
    omega
  have h3 : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
    omega
  omega

/-- Somsuk et al.'s Case 1 (`main.tex:234`): if `p ≡ q ≡ ±1 (mod 6)`, then `N = p * q ≡ 1 (mod 6)`
and `p + q ≡ ±2 (mod 6)`. -/
theorem somsuk_mod_six_same_sign {p q : ℕ}
    (h : (p % 6 = 1 ∧ q % 6 = 1) ∨ (p % 6 = 5 ∧ q % 6 = 5)) :
    (p * q) % 6 = 1 ∧ ((p + q) % 6 = 2 ∨ (p + q) % 6 = 4) := by
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · refine ⟨by rw [Nat.mul_mod, hp, hq], Or.inl (by omega)⟩
  · refine ⟨by rw [Nat.mul_mod, hp, hq], Or.inr (by omega)⟩

/-- Somsuk et al.'s Case 2 (`main.tex:235`): if `p ≡ ±1 (mod 6)` and `q ≡ ∓1 (mod 6)`, then
`N = p * q ≡ -1 (mod 6)` (i.e. `5 (mod 6)`) and `p + q ≡ 0 (mod 6)`. -/
theorem somsuk_mod_six_opp_sign {p q : ℕ}
    (h : (p % 6 = 1 ∧ q % 6 = 5) ∨ (p % 6 = 5 ∧ q % 6 = 1)) :
    (p * q) % 6 = 5 ∧ (p + q) % 6 = 0 := by
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · refine ⟨by rw [Nat.mul_mod, hp, hq], by omega⟩
  · refine ⟨by rw [Nat.mul_mod, hp, hq], by omega⟩

/-- Induced mod-3 constraint on `x = (p + q) / 2` from Somsuk et al.'s mod-6 analysis
(`main.tex:232-237`): for primes `p, q > 3` with `N = p * q`, `N % 6 = 1` implies `x % 3 ≠ 0`
while `N % 6 = 5` implies `x % 3 = 0`. -/
theorem somsuk_x_mod_three_of_primes {N p q : ℕ} (hN : N = p * q) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 < p) (hq3 : 3 < q) :
    (N % 6 = 1 → ((p + q) / 2) % 3 = 1 ∨ ((p + q) / 2) % 3 = 2) ∧
      (N % 6 = 5 → ((p + q) / 2) % 3 = 0) := by
  have hp6 := prime_gt_three_mod_six hp hp3
  have hq6 := prime_gt_three_mod_six hq hq3
  rcases hp6 with hp1 | hp5 <;> rcases hq6 with hq1 | hq5
  · obtain ⟨hN1, hsum⟩ := somsuk_mod_six_same_sign (Or.inl ⟨hp1, hq1⟩)
    rw [hN]; constructor <;> intro h <;> omega
  · obtain ⟨hN5, hsum⟩ := somsuk_mod_six_opp_sign (Or.inl ⟨hp1, hq5⟩)
    rw [hN]; constructor <;> intro h <;> omega
  · obtain ⟨hN5, hsum⟩ := somsuk_mod_six_opp_sign (Or.inr ⟨hp5, hq1⟩)
    rw [hN]; constructor <;> intro h <;> omega
  · obtain ⟨hN1, hsum⟩ := somsuk_mod_six_same_sign (Or.inr ⟨hp5, hq5⟩)
    rw [hN]; constructor <;> intro h <;> omega

/-! ### §3 Proposed Fermat's Method Improvement (`main.tex:239-314`) -/

/-- Exact relation `4 * k = N + 1` when `N ≡ 3 (mod 4)` (`main.tex:245`). -/
theorem four_mul_fermatParamK_of_mod_four_three {N : ℕ} (hN : N % 4 = 3) :
    4 * fermatParamK N = N + 1 := by
  rw [fermatParamK_of_mod_four_three hN]
  omega

/-- Exact relation `4 * k + 1 = N` when `N ≡ 1 (mod 4)` (`main.tex:246`). -/
theorem four_mul_fermatParamK_of_mod_four_one {N : ℕ} (hN : N % 4 = 1) :
    4 * fermatParamK N + 1 = N := by
  rw [fermatParamK_of_mod_four_one hN]
  omega

private lemma card_filter_Ico_mod_eq_range (P : ℕ → Bool) (d : ℕ) (hd : 0 < d)
    (hmod : ∀ z, P z = P (z % d)) (b : ℕ) :
    ((Finset.Ico b (b + d)).filter (fun x ↦ P x = true)).card =
      ((Finset.range d).filter (fun r ↦ P r = true)).card := by
  refine Finset.card_bij (fun z _ ↦ z % d) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_range.2 (Nat.mod_lt z hd), ?_⟩
    rw [← hmod z]
    exact hz.2
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 := Finset.mem_Ico.1 (Finset.mem_filter.1 hz₁).1
    have h2 := Finset.mem_Ico.1 (Finset.mem_filter.1 hz₂).1
    have hd1 := Nat.div_add_mod z₁ d
    have hd2 := Nat.div_add_mod z₂ d
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hq : z₁ / d + 1 ≤ z₂ / d := by
        by_contra hle
        have hEq : z₂ / d ≤ z₁ / d := by omega
        nlinarith
      nlinarith
    · have hq : z₂ / d + 1 ≤ z₁ / d := by
        by_contra hle
        have hEq : z₁ / d ≤ z₂ / d := by omega
        nlinarith
      nlinarith
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    by_cases hbr : b % d ≤ r
    · refine ⟨b + (r - b % d), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Ico]
        have hmr : (b + (r - b % d)) % d = r := by
          have hb := Nat.div_add_mod b d
          have h1 : b + (r - b % d) = d * (b / d) + r := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr.1]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [hmod, hmr]
        exact hr.2
      · have hb := Nat.div_add_mod b d
        have h1 : b + (r - b % d) = d * (b / d) + r := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr.1]
    · refine ⟨b + (d + r - b % d), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Ico]
        have hblt : b % d < d := Nat.mod_lt b hd
        have hmr : (b + (d + r - b % d)) % d = r := by
          have hb := Nat.div_add_mod b d
          have h1 : b + (d + r - b % d) = d * (b / d + 1) + r := by
            rw [mul_add, mul_one]
            omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr.1]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [hmod, hmr]
        exact hr.2
      · have hblt : b % d < d := Nat.mod_lt b hd
        have hb := Nat.div_add_mod b d
        have h1 : b + (d + r - b % d) = d * (b / d + 1) + r := by
          rw [mul_add, mul_one]
          omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr.1]

/-- Equation (3a) (`main.tex:257`): `n` is even iff `n^2 mod 8 ∈ {0, 4}`. -/
theorem even_iff_sq_mod_eight (n : ℕ) : Even n ↔ n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 4 := by
  rw [Nat.even_iff]
  have hsq : n ^ 2 % 8 = (n % 8) * (n % 8) % 8 := by rw [sq, Nat.mul_mod]
  rw [hsq]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by omega)
  generalize hr : n % 8 = r at hlt ⊢
  interval_cases r <;> omega

/-- Equation (3b) (`main.tex:258`): `n` is odd iff `n^2 mod 8 = 1`. -/
theorem odd_iff_sq_mod_eight (n : ℕ) : Odd n ↔ n ^ 2 % 8 = 1 := by
  rw [Nat.odd_iff]
  have hsq : n ^ 2 % 8 = (n % 8) * (n % 8) % 8 := by rw [sq, Nat.mul_mod]
  rw [hsq]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by omega)
  generalize hr : n % 8 = r at hlt ⊢
  interval_cases r <;> omega

/-- Equation (4) (`main.tex:264, 270`): for `N ≡ 3 (mod 4)`, `N mod 8 ∈ {3, 7}` and precisely
`N mod 8 = 7 - 4 * (k mod 2)`. -/
theorem mod_eight_of_mod_four_three {N : ℕ} (hN : N % 4 = 3) :
    (N % 8 = 3 ∨ N % 8 = 7) ∧ N % 8 = 7 - 4 * (fermatParamK N % 2) := by
  have hk := four_mul_fermatParamK_of_mod_four_three hN
  omega

/-- Main mod-8 theorem for `N ≡ -1 (mod 4)` (§3, `main.tex:270-278`): any Fermat representation
`N = x^2 - y^2` satisfies `y^2 ≡ 1 (mod 8)` and `x^2 ≡ (7 - 4 * (k mod 2)) + 1 (mod 8)`
(equivalently `x^2 % 8 = 4 * (k % 2)`). -/
theorem fermatRep_sq_mod_eight_of_mod_four_three {N x y : ℕ} (hN : N % 4 = 3)
    (h : IsFermatRep N x y) :
    y ^ 2 % 8 = 1 ∧ x ^ 2 % 8 = (7 - 4 * (fermatParamK N % 2) + 1) % 8 := by
  obtain ⟨_, hyodd⟩ := fermatRep_parity_of_mod_four_three hN h
  have hy8 : y ^ 2 % 8 = 1 := (odd_iff_sq_mod_eight y).1 hyodd
  have hN8 := (mod_eight_of_mod_four_three hN).2
  have hyx : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h.le 2
  have hsum : x ^ 2 = N + y ^ 2 := by have := h.sq_sub_eq; omega
  refine ⟨hy8, ?_⟩
  rw [hsum, Nat.add_mod, hN8, hy8]

/-- Residue class of `x mod 4` determined by `k mod 2` when `N ≡ -1 (mod 4)` (§3, `main.tex:281`):
`x ≡ 0 (mod 4)` when `k` is even (`N ≡ 7 (mod 8)`), and `x ≡ 2 (mod 4)` when `k` is odd
(`N ≡ 3 (mod 8)`). -/
theorem fermatRep_x_mod_four_of_mod_four_three {N x y : ℕ} (hN : N % 4 = 3)
    (h : IsFermatRep N x y) :
    x % 4 = 2 * (fermatParamK N % 2) := by
  have hx8 := (fermatRep_sq_mod_eight_of_mod_four_three hN h).2
  have hsq : x ^ 2 % 8 = (x % 8) * (x % 8) % 8 := by rw [sq, Nat.mul_mod]
  rw [hsq] at hx8
  have hxlt : x % 8 < 8 := Nat.mod_lt x (by omega)
  have hklt : fermatParamK N % 2 < 2 := Nat.mod_lt _ (by omega)
  generalize hrx : x % 8 = rx at hxlt hx8
  generalize hrk : fermatParamK N % 2 = rk at hklt hx8 ⊢
  interval_cases rx <;> interval_cases rk <;> omega

/-- Counterexample for `main.tex:270, 274, 277` (logged in `README.md` `## Formalization Notes`):
at `N = 15 = 4^2 - 1^2` (`15 ≡ 7 (mod 8)`, `k = 4` even), the literal unreduced equalities
without an outer `mod 8` fail (`0 - 1 ≠ 7` and `0 ≠ 7 + 1 = 8`), whereas the congruence modulo `8`
holds. -/
theorem sec3_mod_eight_literal_eq_counterexample :
    IsFermatRep 15 4 1 ∧ 15 % 4 = 3 ∧
      4 ^ 2 % 8 ≠ ((7 - 4 * (fermatParamK 15 % 2)) % 8) + (1 % 8) ∧
      ((4 ^ 2 % 8 : ℕ) : ℤ) - ((1 ^ 2 % 8 : ℕ) : ℤ) ≠
        (((7 - 4 * (fermatParamK 15 % 2)) % 8 : ℕ) : ℤ) := by
  have hk : fermatParamK 15 = 4 := by
    rw [fermatParamK_of_mod_four_three (by norm_num)]
  refine ⟨IsFermatRep.mk (by omega) (by norm_num), by norm_num, ?_, ?_⟩ <;> rw [hk] <;> norm_num

private lemma isFermatSec3Candidate_mod_four_three_iff_mod_four {N x : ℕ} (hN : N % 4 = 3) :
    isFermatSec3Candidate N x = true ↔ x % 4 = 2 * (fermatParamK N % 2) := by
  rw [isFermatSec3Candidate_of_mod_four_three hN]
  have hsq : x ^ 2 % 8 = (x % 8) * (x % 8) % 8 := by rw [sq, Nat.mul_mod]
  rw [hsq]
  have hxlt : x % 8 < 8 := Nat.mod_lt x (by omega)
  have hklt : fermatParamK N % 2 < 2 := Nat.mod_lt _ (by omega)
  generalize hrx : x % 8 = rx at hxlt ⊢
  generalize hrk : fermatParamK N % 2 = rk at hklt ⊢
  interval_cases rx <;> interval_cases rk <;> omega

/-- Exact 4-fold candidate reduction for `N ≡ -1 (mod 4)` (§3, `main.tex:281`): in every block
of `4 m` consecutive integers, exactly `m` satisfy the Section 3 mod-8 filter. -/
theorem card_fermatSec3Candidate_mod_four_three_Ico {N : ℕ} (hN : N % 4 = 3) (a m : ℕ) :
    ((Finset.Ico a (a + 4 * m)).filter (fun x ↦ isFermatSec3Candidate N x = true)).card = m := by
  have h := card_filter_Ico_periodic (isFermatSec3Candidate N) 4 1
    (fun b ↦ by
      rw [card_filter_Ico_mod_eq_range (isFermatSec3Candidate N) 4 (by omega)
        (fun z ↦ by
          rw [Bool.eq_iff_iff, isFermatSec3Candidate_mod_four_three_iff_mod_four hN,
            isFermatSec3Candidate_mod_four_three_iff_mod_four hN, Nat.mod_mod]) b]
      have hsub : ∀ z, isFermatSec3Candidate N z = true ↔ z % 4 = 2 * (fermatParamK N % 2) :=
        fun z ↦ isFermatSec3Candidate_mod_four_three_iff_mod_four hN
      have hfilt : (Finset.range 4).filter (fun r ↦ isFermatSec3Candidate N r = true) =
          (Finset.range 4).filter (fun r ↦ r % 4 = 2 * (fermatParamK N % 2)) := by
        ext r
        simp only [Finset.mem_filter, hsub]
      rw [hfilt]
      have hklt : fermatParamK N % 2 < 2 := Nat.mod_lt _ (by omega)
      generalize hrk : fermatParamK N % 2 = rk at hklt ⊢
      interval_cases rk <;> decide)
    m a
  simpa using h

/-- Equation (5a) (`main.tex:290`): `n` is even iff `n^2 mod 16 ∈ {0, 4}`. -/
theorem even_iff_sq_mod_sixteen (n : ℕ) : Even n ↔ n ^ 2 % 16 = 0 ∨ n ^ 2 % 16 = 4 := by
  rw [Nat.even_iff]
  have hsq : n ^ 2 % 16 = (n % 16) * (n % 16) % 16 := by rw [sq, Nat.mul_mod]
  rw [hsq]
  have hlt : n % 16 < 16 := Nat.mod_lt n (by omega)
  generalize hr : n % 16 = r at hlt ⊢
  interval_cases r <;> omega

/-- Equation (5b) (`main.tex:291`): `n` is odd iff `n^2 mod 16 ∈ {1, 9}`. -/
theorem odd_iff_sq_mod_sixteen (n : ℕ) : Odd n ↔ n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 9 := by
  rw [Nat.odd_iff]
  have hsq : n ^ 2 % 16 = (n % 16) * (n % 16) % 16 := by rw [sq, Nat.mul_mod]
  rw [hsq]
  have hlt : n % 16 < 16 := Nat.mod_lt n (by omega)
  generalize hr : n % 16 = r at hlt ⊢
  interval_cases r <;> omega

/-- Equation (6) (`main.tex:297`): if `N ≡ 1 (mod 4)`, then `N mod 16 ∈ {1, 5, 9, 13}`. -/
theorem mod_sixteen_of_mod_four_one {N : ℕ} (hN : N % 4 = 1) :
    N % 16 = 1 ∨ N % 16 = 5 ∨ N % 16 = 9 ∨ N % 16 = 13 := by
  omega

/-- Main mod-16 theorem for `N ≡ 1 (mod 4)` (§3, `main.tex:302-310`): any Fermat representation
`N = x^2 - y^2` satisfies `y^2 mod 16 = 4 * (k mod 2)` and
`x^2 ≡ N + 4 * (k mod 2) (mod 16)`. -/
theorem fermatRep_sq_mod_sixteen_of_mod_four_one {N x y : ℕ} (hN : N % 4 = 1)
    (h : IsFermatRep N x y) :
    y ^ 2 % 16 = 4 * (fermatParamK N % 2) ∧
      x ^ 2 % 16 = (N + 4 * (fermatParamK N % 2)) % 16 := by
  obtain ⟨hxodd, hyeven⟩ := fermatRep_parity_of_mod_four_one hN h
  have hx16 := (odd_iff_sq_mod_sixteen x).1 hxodd
  have hy16 := (even_iff_sq_mod_sixteen y).1 hyeven
  have hk := four_mul_fermatParamK_of_mod_four_one hN
  have hyx : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h.le 2
  have hsum : x ^ 2 = N + y ^ 2 := by have := h.sq_sub_eq; omega
  have hmod : x ^ 2 % 16 = (N % 16 + y ^ 2 % 16) % 16 := by rw [hsum, Nat.add_mod]
  have hN16 := mod_sixteen_of_mod_four_one hN
  have hy_eq : y ^ 2 % 16 = 4 * (fermatParamK N % 2) := by
    rcases hN16 with h1 | h5 | h9 | h13 <;>
      rcases hx16 with hx1 | hx9 <;>
      rcases hy16 with hy0 | hy4 <;>
      omega
  refine ⟨hy_eq, ?_⟩
  rw [hmod, hy_eq]
  omega

/-- Residue class of `x mod 8` determined by `N mod 16` when `N ≡ 1 (mod 4)` (§3, `main.tex:313`):
`x ≡ ±1 (mod 8)` when `N mod 16 ∈ {1, 13}`, and `x ≡ ±3 (mod 8)` when `N mod 16 ∈ {5, 9}`. -/
theorem fermatRep_x_mod_eight_of_mod_four_one {N x y : ℕ} (hN : N % 4 = 1)
    (h : IsFermatRep N x y) :
    ((N % 16 = 1 ∨ N % 16 = 13) → x % 8 = 1 ∨ x % 8 = 7) ∧
      ((N % 16 = 5 ∨ N % 16 = 9) → x % 8 = 3 ∨ x % 8 = 5) := by
  have hx16 := (fermatRep_sq_mod_sixteen_of_mod_four_one hN h).2
  have hk := four_mul_fermatParamK_of_mod_four_one hN
  have hsq : x ^ 2 % 16 = (x % 16) * (x % 16) % 16 := by rw [sq, Nat.mul_mod]
  rw [hsq] at hx16
  have hxlt : x % 16 < 16 := Nat.mod_lt x (by omega)
  generalize hrx : x % 16 = rx at hxlt hx16
  constructor <;> intro hres
  · rcases hres with h1 | h13
    · have htarget : rx * rx % 16 = 1 := by omega
      interval_cases rx <;> omega
    · have htarget : rx * rx % 16 = 1 := by omega
      interval_cases rx <;> omega
  · rcases hres with h5 | h9
    · have htarget : rx * rx % 16 = 9 := by omega
      interval_cases rx <;> omega
    · have htarget : rx * rx % 16 = 9 := by omega
      interval_cases rx <;> omega

/-- Counterexample for `main.tex:302, 306, 309` (logged in `README.md` `## Formalization Notes`):
at `N = 45 = 7^2 - 2^2` (`45 ≡ 13 (mod 16)`, `k = 11` odd), the literal unreduced equalities
without an outer `mod 16` fail (`1 - 4 ≠ 13` and `1 ≠ 13 + 4 = 17`), whereas the congruence modulo
`16` holds. -/
theorem sec3_mod_sixteen_literal_eq_counterexample :
    IsFermatRep 45 7 2 ∧ 45 % 4 = 1 ∧
      7 ^ 2 % 16 ≠ (45 % 16) + (4 * (fermatParamK 45 % 2) % 16) ∧
      ((7 ^ 2 % 16 : ℕ) : ℤ) - ((2 ^ 2 % 16 : ℕ) : ℤ) ≠ ((45 % 16 : ℕ) : ℤ) := by
  have hk : fermatParamK 45 = 11 := by
    rw [fermatParamK_of_mod_four_one (by norm_num)]
  refine ⟨IsFermatRep.mk (by omega) (by norm_num), by norm_num, ?_, by norm_num⟩
  rw [hk]
  norm_num

private lemma isFermatSec3Candidate_mod_four_one_iff_mod_eight {N x : ℕ} (hN : N % 4 = 1) :
    isFermatSec3Candidate N x = true ↔
      if N % 16 = 1 ∨ N % 16 = 13 then x % 8 = 1 ∨ x % 8 = 7 else x % 8 = 3 ∨ x % 8 = 5 := by
  rw [isFermatSec3Candidate_of_mod_four_one hN]
  have hk := four_mul_fermatParamK_of_mod_four_one hN
  have hsq : x ^ 2 % 16 = (x % 16) * (x % 16) % 16 := by rw [sq, Nat.mul_mod]
  rw [hsq]
  have hxlt : x % 16 < 16 := Nat.mod_lt x (by omega)
  generalize hrx : x % 16 = rx at hxlt ⊢
  rcases mod_sixteen_of_mod_four_one hN with h1 | h5 | h9 | h13
  · simp only [h1, true_or, ↓reduceIte]
    have ht : (N + 4 * (fermatParamK N % 2)) % 16 = 1 := by omega
    rw [ht]
    interval_cases rx <;> omega
  · simp only [h5, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, ↓reduceIte]
    have ht : (N + 4 * (fermatParamK N % 2)) % 16 = 9 := by omega
    rw [ht]
    interval_cases rx <;> omega
  · simp only [h9, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, ↓reduceIte]
    have ht : (N + 4 * (fermatParamK N % 2)) % 16 = 9 := by omega
    rw [ht]
    interval_cases rx <;> omega
  · simp only [h13, or_true, ↓reduceIte]
    have ht : (N + 4 * (fermatParamK N % 2)) % 16 = 1 := by omega
    rw [ht]
    interval_cases rx <;> omega

/-- Exact 4-fold candidate reduction for `N ≡ 1 (mod 4)` (§3, `main.tex:313`): in every block of
`8 m` consecutive integers, exactly `2 m` (i.e. `1/4`) satisfy the Section 3 mod-16 filter. -/
theorem card_fermatSec3Candidate_mod_four_one_Ico {N : ℕ} (hN : N % 4 = 1) (a m : ℕ) :
    ((Finset.Ico a (a + 8 * m)).filter (fun x ↦ isFermatSec3Candidate N x = true)).card =
      2 * m := by
  exact card_filter_Ico_periodic (isFermatSec3Candidate N) 8 2
    (fun b ↦ by
      rw [card_filter_Ico_mod_eq_range (isFermatSec3Candidate N) 8 (by omega)
        (fun z ↦ by
          rw [Bool.eq_iff_iff, isFermatSec3Candidate_mod_four_one_iff_mod_eight hN,
            isFermatSec3Candidate_mod_four_one_iff_mod_eight hN, Nat.mod_mod]) b]
      have hsub : ∀ z, isFermatSec3Candidate N z = true ↔
          if N % 16 = 1 ∨ N % 16 = 13 then z % 8 = 1 ∨ z % 8 = 7
          else z % 8 = 3 ∨ z % 8 = 5 :=
        fun z ↦ isFermatSec3Candidate_mod_four_one_iff_mod_eight hN
      by_cases hcond : N % 16 = 1 ∨ N % 16 = 13
      · have hfilt : (Finset.range 8).filter (fun r ↦ isFermatSec3Candidate N r = true) =
            (Finset.range 8).filter (fun r ↦ r % 8 = 1 ∨ r % 8 = 7) := by
          ext r
          simp only [Finset.mem_filter, hsub, hcond, ↓reduceIte]
        rw [hfilt]
        decide
      · have hfilt : (Finset.range 8).filter (fun r ↦ isFermatSec3Candidate N r = true) =
            (Finset.range 8).filter (fun r ↦ r % 8 = 3 ∨ r % 8 = 5) := by
          ext r
          simp only [Finset.mem_filter, hsub, hcond, ↓reduceIte]
        rw [hfilt]
        decide)
    m a

/-- Soundness of Section 3's filter on every Fermat representation of any odd `N`. -/
theorem isFermatSec3Candidate_of_isFermatRep {N x y : ℕ} (hodd : Odd N) (h : IsFermatRep N x y) :
    isFermatSec3Candidate N x = true := by
  rcases odd_mod_four hodd with h1 | h3
  · rw [isFermatSec3Candidate_of_mod_four_one h1]
    exact (fermatRep_sq_mod_sixteen_of_mod_four_one h1 h).2
  · rw [isFermatSec3Candidate_of_mod_four_three h3]
    exact (fermatRep_sq_mod_eight_of_mod_four_three h3 h).2

/-- Unified exact 4-fold candidate reduction across all odd `N` (§3, `main.tex:281, 313`): in every
block of `8 m` consecutive integers, exactly `2 m` (one quarter) pass the Section 3 filter. -/
theorem card_fermatSec3Candidate_Ico {N : ℕ} (hodd : Odd N) (a m : ℕ) :
    ((Finset.Ico a (a + 8 * m)).filter (fun x ↦ isFermatSec3Candidate N x = true)).card =
      2 * m := by
  rcases odd_mod_four hodd with h1 | h3
  · exact card_fermatSec3Candidate_mod_four_one_Ico h1 a m
  · have heq : a + 8 * m = a + 4 * (2 * m) := by ring
    rw [heq]
    exact card_fermatSec3Candidate_mod_four_three_Ico h3 a (2 * m)

/-- Section 3's filtered Fermat search returns the exact same `(x, y)` as classical Fermat search
on every odd integer `N`. -/
theorem fermatSearchSec3_eq_fermatSearch {N : ℕ} (hodd : Odd N) :
    fermatSearchSec3 N = fermatSearch N := by
  rw [fermatSearchSec3_eq]
  exact fermatSearchFiltered_eq_fermatSearch (isFermatSec3Candidate N) hodd
    (fun _ _ h ↦ isFermatSec3Candidate_of_isFermatRep hodd h)

/-- Section 3's filtered Fermat search produces a nontrivial factorization for every composite
odd integer `N`. -/
theorem fermatSearchSec3_nontrivial_of_odd_composite {N : ℕ} (hodd : Odd N) (hgt : 1 < N)
    (hcomp : ¬ N.Prime) :
    let res := fermatSearchSec3 N
    IsFermatRep N res.1 res.2 ∧
      1 < res.1 - res.2 ∧ res.1 + res.2 < N ∧ (res.1 - res.2) * (res.1 + res.2) = N := by
  rw [fermatSearchSec3_eq_fermatSearch hodd]
  exact fermatSearch_nontrivial_of_odd_composite hodd hgt hcomp

/-! ### Non-Degenerate Joint Witnesses (§2–§3) -/

/-- Non-degenerate witness for §2–§3 (`N = 91 = 7 * 13 = 10^2 - 3^2`, `N ≡ 3 (mod 8)`, primes
`> 3`): verifies Fermat representation, Somsuk mod-6 constraint, Section 3 mod-8 filter, and
`fermatSearchSec3`. -/
theorem fermat_sec3_witness_91 :
    Odd 91 ∧ ¬ Nat.Prime 91 ∧ Nat.Prime 7 ∧ Nat.Prime 13 ∧
      IsFermatRep 91 10 3 ∧ isFermatSec3Candidate 91 10 = true ∧
      fermatSearchSec3 91 = (10, 3) := by
  have hodd : Odd 91 := ⟨45, rfl⟩
  have hrep : IsFermatRep 91 10 3 := IsFermatRep.mk (by omega) (by norm_num)
  have hcand : isFermatSec3Candidate 91 10 = true :=
    isFermatSec3Candidate_of_isFermatRep hodd hrep
  have hsearch : fermatSearchSec3 91 = (10, 3) := by
    rw [fermatSearchSec3_eq]
    obtain ⟨hs_rep, hs_min⟩ :=
      fermatSearchFiltered_spec (isFermatSec3Candidate 91) hodd
        (fun _ _ h ↦ isFermatSec3Candidate_of_isFermatRep hodd h)
    have hge : 10 ≤ (fermatSearchFiltered (isFermatSec3Candidate 91) 91).1 := by
      have hceil : ceilSqrt 91 = 10 := by
        have hle : ceilSqrt 91 ≤ 10 := ceilSqrt_le_iff.2 (by norm_num)
        have hgt : ¬ ceilSqrt 91 ≤ 9 := fun h ↦ by
          have := ceilSqrt_le_iff.1 h
          omega
        omega
      have := ceilSqrt_le_of_isFermatRep hs_rep
      omega
    have hle : (fermatSearchFiltered (isFermatSec3Candidate 91) 91).1 ≤ 10 := hs_min 10 3 hrep
    have hx : (fermatSearchFiltered (isFermatSec3Candidate 91) 91).1 = 10 := le_antisymm hle hge
    have hy2 : (fermatSearchFiltered (isFermatSec3Candidate 91) 91).2 ^ 2 = 9 := by
      have h1 := hs_rep.int_eq
      rw [hx] at h1
      push_cast at h1
      have : ((fermatSearchFiltered (isFermatSec3Candidate 91) 91).2 : ℤ) ^ 2 = 9 := by linarith
      exact_mod_cast this
    have hy : (fermatSearchFiltered (isFermatSec3Candidate 91) 91).2 = 3 := by nlinarith
    exact Prod.ext hx hy
  refine ⟨hodd, by decide, by decide, by decide, hrep, hcand, hsearch⟩

/-- Non-degenerate witness for §3 Case `N ≡ 1 (mod 4)` (`N = 21 = 3 * 7 = 5^2 - 2^2`,
`N ≡ 5 (mod 16)`): verifies Fermat representation, Section 3 mod-16 filter, and
`fermatSearchSec3`. -/
theorem fermat_sec3_witness_21 :
    Odd 21 ∧ ¬ Nat.Prime 21 ∧ IsFermatRep 21 5 2 ∧
      isFermatSec3Candidate 21 5 = true ∧ fermatSearchSec3 21 = (5, 2) := by
  have hodd : Odd 21 := ⟨10, rfl⟩
  have hrep : IsFermatRep 21 5 2 := IsFermatRep.mk (by omega) (by norm_num)
  have hcand : isFermatSec3Candidate 21 5 = true :=
    isFermatSec3Candidate_of_isFermatRep hodd hrep
  have hsearch : fermatSearchSec3 21 = (5, 2) := by
    rw [fermatSearchSec3_eq]
    obtain ⟨hs_rep, hs_min⟩ :=
      fermatSearchFiltered_spec (isFermatSec3Candidate 21) hodd
        (fun _ _ h ↦ isFermatSec3Candidate_of_isFermatRep hodd h)
    have hge : 5 ≤ (fermatSearchFiltered (isFermatSec3Candidate 21) 21).1 := by
      have hceil : ceilSqrt 21 = 5 := by
        have hle : ceilSqrt 21 ≤ 5 := ceilSqrt_le_iff.2 (by norm_num)
        have hgt : ¬ ceilSqrt 21 ≤ 4 := fun h ↦ by
          have := ceilSqrt_le_iff.1 h
          omega
        omega
      have := ceilSqrt_le_of_isFermatRep hs_rep
      omega
    have hle : (fermatSearchFiltered (isFermatSec3Candidate 21) 21).1 ≤ 5 := hs_min 5 2 hrep
    have hx : (fermatSearchFiltered (isFermatSec3Candidate 21) 21).1 = 5 := le_antisymm hle hge
    have hy2 : (fermatSearchFiltered (isFermatSec3Candidate 21) 21).2 ^ 2 = 4 := by
      have h1 := hs_rep.int_eq
      rw [hx] at h1
      push_cast at h1
      have : ((fermatSearchFiltered (isFermatSec3Candidate 21) 21).2 : ℤ) ^ 2 = 4 := by linarith
      exact_mod_cast this
    have hy : (fermatSearchFiltered (isFermatSec3Candidate 21) 21).2 = 2 := by nlinarith
    exact Prod.ext hx hy
  refine ⟨hodd, by decide, hrep, hcand, hsearch⟩

end Papers.arxiv_2508_10041
