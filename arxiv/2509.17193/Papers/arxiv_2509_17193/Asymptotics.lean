module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. David Christopher and M. Davamani Christober, "On asymptotic formula of the partition function
p_A(n)", arXiv:2509.17193 (v1; originally INTEGERS, Vol. 14 (2014) #A2),
https://arxiv.org/abs/2509.17193. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2509_17193.Basic

import Mathlib.Analysis.Polynomial.Basic
import Papers.arxiv_2509_17193.QuasiPoly

/-!
# Asymptotic Formula for Restricted Partitions

Proof of the Schur–Netto asymptotic formula for the restricted partition function $p_A(n)$ via the
constituent polynomials constructed in `Papers.«arxiv-2509.17193».QuasiPoly`, together with
Erdős's classical interval case, sharpness counterexamples when $\gcd(A) > 1$, and a concrete
non-pairwise-coprime instantiation on $A = \{2, 4, 3\}$.

## Main declarations

- `Papers.«arxiv-2509.17193».tendsto_partCount_residue_div_pow`: residue-class limit
  $\lim_{l \to \infty} p_A(M l + r) / (M l + r)^{k - 1} = 1 / (M (k - 1)!)$ for each
  $r < M := \prod_{a \in A} a$.
- `Papers.«arxiv-2509.17193».tendsto_partCount_div_pow`: full-sequence limit
  $\lim_{n \to \infty} p_A(n) / n^{k - 1} = 1 / (M (k - 1)!)$.
- `Papers.«arxiv-2509.17193».tendsto_partCount_div_target_one`: normalized ratio limit
  $\lim_{n \to \infty} p_A(n) / (n^{k - 1} / (M (k - 1)!)) = 1$.
- `Papers.«arxiv-2509.17193».partCount_isEquivalent`: asymptotic equivalence
  $p_A(n) \sim n^{k - 1} / ((\prod_{a \in A} a)(k - 1)!)$ for every finite set $A$ of positive
  integers with $\gcd(A) = 1$.
- `Papers.«arxiv-2509.17193».partCount_Icc_isEquivalent`: Erdős's special case
  $p_{\{1, \dots, k\}}(n) \sim n^{k - 1} / (k!(k - 1)!)$ for $1 \le k$.
- `Papers.«arxiv-2509.17193».not_isEquivalent_of_one_lt_gcd`: sharpness theorem showing
  that the asymptotic equivalence fails whenever $1 < \gcd(A)$.
- `Papers.«arxiv-2509.17193».not_partCount_isEquivalent_two_four`: concrete counterexample
  for $A = \{2, 4\}$.
- `Papers.«arxiv-2509.17193».partCount_two_four_three_isEquivalent`: concrete
  non-pairwise-coprime instantiation $p_{\{2, 4, 3\}}(n) \sim n^2 / 48$.
- `Papers.«arxiv-2509.17193».joint_nonvacuity_two_four_three`: bundled joint non-vacuity
  witness verifying all hypotheses and conclusions of both `exists_constituent_poly_partCount` and
  `partCount_isEquivalent` simultaneously on $A = \{2, 4, 3\}$.

## Source correspondence

Source paper: `arXiv:2509.17193v1` (`p_A_n_.tex`):
- Abstract (lines 77–80) and `\label{eqn2}` (lines 104–106): `partCount_isEquivalent`,
  `tendsto_partCount_div_target_one`, `tendsto_partCount_div_pow`.
- Section 1, Erdős's estimate for $A = \{1, \dots, k\}$ (line 107): `partCount_Icc_isEquivalent`.
- Section 2.2, residue-class limit and asymptotic deduction (lines 153–156):
  `tendsto_partCount_residue_div_pow`, `tendsto_partCount_div_pow`, `partCount_isEquivalent`.
- Sharpness and concrete verification: `not_isEquivalent_of_one_lt_gcd`,
  `not_partCount_isEquivalent_two_four`, `partCount_two_four_three_isEquivalent`,
  `joint_nonvacuity_two_four_three`.
- The singleton $A = \{1\}$ quasi-period boundary case is handled uniformly in
  `tendsto_partCount_residue_div_pow` and `partCount_isEquivalent` without requiring $2 \le |A|$,
  and the inductive-step bounds are imported from `Papers/arxiv-2509.17193/QuasiPoly.lean`.
-/

public section

namespace Papers.arxiv_2509_17193

open scoped Asymptotics BigOperators Finset Polynomial

private lemma nonempty_of_gcd_ne_zero {A : Finset ℕ} (h : A.gcd id ≠ 0) : A.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  simp at h

private lemma tendsto_of_tendsto_mul_add {M : ℕ} (hM : 0 < M) {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ r : Fin M, Filter.Tendsto (fun l : ℕ ↦ f (M * l + r.val)) Filter.atTop (nhds L)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  rw [Filter.tendsto_atTop']
  intro U hU
  have hN : ∀ r : Fin M, ∃ N : ℕ, ∀ l : ℕ, N ≤ l → f (M * l + r.val) ∈ U :=
    fun r ↦ Filter.eventually_atTop.mp ((h r).eventually hU)
  let N : Fin M → ℕ := fun r ↦ Classical.choose (hN r)
  have hN_spec : ∀ (r : Fin M) (l : ℕ), N r ≤ l → f (M * l + r.val) ∈ U :=
    fun r ↦ Classical.choose_spec (hN r)
  refine ⟨M * (Finset.univ.sup N), fun n hn ↦ ?_⟩
  let r : Fin M := ⟨n % M, Nat.mod_lt n hM⟩
  have hdiv : M * (n / M) + r.val = n := Nat.div_add_mod n M
  have hle : N r ≤ n / M := by
    have hsup : N r ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ r)
    have hmul : Finset.univ.sup N * M ≤ n := by rwa [mul_comm]
    exact le_trans hsup ((Nat.le_div_iff_mul_le hM).mpr hmul)
  rw [← hdiv]
  exact hN_spec r (n / M) hle

/-- Residue-class asymptotic limit for `partCount`: for any finite set `A` of positive integers
with `A.gcd id = 1` and any residue `r < ∏ a ∈ A, a`, the normalized count
`partCount A ((∏ a ∈ A, a) * l + r) / ((∏ a ∈ A, a) * l + r) ^ (A.card - 1)` converges to
`1 / ((∏ a ∈ A, a) * (A.card - 1)!)` as `l → ∞`. -/
theorem tendsto_partCount_residue_div_pow {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) {r : ℕ} (hr : r < ∏ a ∈ A, a) :
    Filter.Tendsto
      (fun l : ℕ ↦
        (partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r) : ℝ) /
          (((∏ a ∈ A, a) * l + r : ℕ) : ℝ) ^ (A.card - 1))
      Filter.atTop
      (nhds (1 / ((∏ a ∈ A, a : ℝ) * ((A.card - 1).factorial : ℝ)))) := by
  have hA : A.Nonempty := nonempty_of_gcd_ne_zero (by rw [hgcd]; exact one_ne_zero)
  by_cases hk : 2 ≤ A.card
  · set M : ℕ := ∏ a ∈ A, a
    set k : ℕ := A.card
    obtain ⟨h1M, Q, hQ_eval, _, hQ_deg, hQ_lc⟩ :=
      exists_constituent_poly_partCount hk hpos hgcd
    have hM_pos : 0 < M := lt_trans Nat.zero_lt_one h1M
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    let Pℝ : ℝ[X] := (Q ⟨r, hr⟩).map (Rat.castHom ℝ)
    let Lℝ : ℝ[X] := Polynomial.C (M : ℝ) * Polynomial.X + Polynomial.C (r : ℝ)
    let Dℝ : ℝ[X] := Lℝ ^ (k - 1)
    have hdeg_C : (Polynomial.C (r : ℝ)).degree <
        (Polynomial.C (M : ℝ) * Polynomial.X).degree := by
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      rw [Polynomial.degree_C_mul_X hM_ne]
      exact WithBot.coe_lt_coe.mpr Nat.zero_lt_one
    have hL_deg : Lℝ.degree = (1 : ℕ) := by
      dsimp only [Lℝ]
      rw [add_comm, Polynomial.degree_add_eq_right_of_degree_lt hdeg_C,
        Polynomial.degree_C_mul_X hM_ne]
      rfl
    have hL_lc : Lℝ.leadingCoeff = (M : ℝ) := by
      dsimp only [Lℝ]
      rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hdeg_C,
        Polynomial.leadingCoeff_C_mul_X]
    have hP_deg : Pℝ.degree = ((k - 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_map_eq_of_injective Rat.cast_injective, hQ_deg ⟨r, hr⟩]
    have hD_deg : Dℝ.degree = ((k - 1 : ℕ) : WithBot ℕ) := by
      have hL_ne : Lℝ ≠ 0 := by
        intro h0
        rw [h0, Polynomial.degree_zero] at hL_deg
        exact absurd hL_deg (by simp)
      have hL_nat : Lℝ.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hL_deg
      rw [Polynomial.degree_eq_natDegree (pow_ne_zero (k - 1) hL_ne), Polynomial.natDegree_pow,
        hL_nat, mul_one]
    have hdeg_eq : Pℝ.degree = Dℝ.degree := hP_deg.trans hD_deg.symm
    have hP_lc : Pℝ.leadingCoeff =
        ((M : ℝ) ^ (k - 2)) / (((k - 1).factorial : ℕ) : ℝ) := by
      rw [Polynomial.leadingCoeff_map_of_injective Rat.cast_injective, hQ_lc ⟨r, hr⟩]
      simp [Rat.castHom, M, k]
    have hD_lc : Dℝ.leadingCoeff = (M : ℝ) ^ (k - 1) := by
      rw [Polynomial.leadingCoeff_pow, hL_lc]
    have hlim_real :=
      (Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg_eq).comp
        tendsto_natCast_atTop_atTop
    have hfun : (fun l : ℕ ↦
        (partCount (A : Set ℕ) (M * l + r) : ℝ) / (((M * l + r : ℕ) : ℝ) ^ (k - 1))) =
        (fun x : ℕ ↦ Pℝ.eval (x : ℝ) / Dℝ.eval (x : ℝ)) := by
      ext l
      have hnum : (partCount (A : Set ℕ) (M * l + r) : ℝ) = Pℝ.eval (l : ℝ) := by
        have hq := hQ_eval ⟨r, hr⟩ l
        have hqR := congrArg (fun q : ℚ ↦ (q : ℝ)) hq
        simpa [Pℝ, Polynomial.eval_map] using hqR
      have hden : (((M * l + r : ℕ) : ℝ) ^ (k - 1)) = Dℝ.eval (l : ℝ) := by
        simp [Dℝ, Lℝ, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X]
      rw [hnum, hden]
    have htarget : Pℝ.leadingCoeff / Dℝ.leadingCoeff =
        1 / ((∏ a ∈ A, a : ℝ) * (((k - 1).factorial : ℕ) : ℝ)) := by
      rw [hP_lc, hD_lc]
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      have hM_prod : (M : ℝ) = (∏ a ∈ A, a : ℝ) := by
        simp [M]
      have hfac0 : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
      rw [hk1, pow_add, pow_one, ← hM_prod]
      field_simp [hM_ne, hfac0]
    rw [hfun, ← htarget]
    exact hlim_real
  · have hcard1 : A.card = 1 := by
      have hpos_card : 0 < A.card := Finset.card_pos.mpr hA
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
    have ha : a = 1 := by simpa using hgcd
    subst ha
    have hr0 : r = 0 := by
      simp only [Finset.prod_singleton] at hr
      omega
    subst hr0
    have hconst :
        (fun l : ℕ ↦
          (partCount (({1} : Finset ℕ) : Set ℕ) ((∏ x ∈ ({1} : Finset ℕ), x) * l + 0) : ℝ) /
            ((((∏ x ∈ ({1} : Finset ℕ), x) * l + 0 : ℕ) : ℝ) ^
              (({1} : Finset ℕ).card - 1))) =
          fun _ ↦ (1 : ℝ) := by
      ext l
      simp [partCount_singleton one_pos]
    have hval : (1 / ((∏ x ∈ ({1} : Finset ℕ), x : ℝ) *
        ((({1} : Finset ℕ).card - 1).factorial : ℝ))) = (1 : ℝ) := by
      simp
    rw [hconst, hval]
    exact tendsto_const_nhds

/-- Full-sequence ratio limit for `partCount`: for any finite set `A` of positive integers with
`A.gcd id = 1`, `partCount A n / n ^ (A.card - 1)` converges to `1 / ((∏ a ∈ A, a) * (A.card - 1)!)`
as `n → ∞`. -/
theorem tendsto_partCount_div_pow {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) (hgcd : A.gcd id = 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (partCount (A : Set ℕ) n : ℝ) / (n : ℝ) ^ (A.card - 1))
      Filter.atTop
      (nhds (1 / ((∏ a ∈ A, a : ℝ) * ((A.card - 1).factorial : ℝ)))) := by
  have hM : 0 < ∏ a ∈ A, a := Finset.prod_pos hpos
  exact tendsto_of_tendsto_mul_add hM fun r ↦ tendsto_partCount_residue_div_pow hpos hgcd r.isLt

/-- Normalized ratio limit for `partCount`: for any finite set `A` of positive integers with
`A.gcd id = 1`, the ratio of `partCount A n` to `n ^ (A.card - 1) / ((∏ a ∈ A, a) * (A.card - 1)!)`
converges to `1` as `n → ∞`. -/
theorem tendsto_partCount_div_target_one {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (partCount (A : Set ℕ) n : ℝ) /
          ((n : ℝ) ^ (A.card - 1) / ((∏ a ∈ A, a : ℝ) * ((A.card - 1).factorial : ℝ))))
      Filter.atTop
      (nhds 1) := by
  have hlim := tendsto_partCount_div_pow hpos hgcd
  have hprod_pos : (0 : ℝ) < (∏ a ∈ A, a : ℝ) :=
    Finset.prod_pos fun a ha ↦ Nat.cast_pos.mpr (hpos a ha)
  have hfac_pos : (0 : ℝ) < ((A.card - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (A.card - 1))
  have hc_ne : (∏ a ∈ A, a : ℝ) * ((A.card - 1).factorial : ℝ) ≠ 0 := by positivity
  have hmul := hlim.mul_const ((∏ a ∈ A, a : ℝ) * ((A.card - 1).factorial : ℝ))
  have h1 : (1 / ((∏ a ∈ A, a : ℝ) * ((A.card - 1).factorial : ℝ))) *
      ((∏ a ∈ A, a : ℝ) * ((A.card - 1).factorial : ℝ)) = 1 :=
    one_div_mul_cancel hc_ne
  rw [h1] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (n : ℝ) ^ (A.card - 1) ≠ 0 := pow_ne_zero _ hn_ne
  field_simp [hpow_ne, hc_ne]

/-- Headline Schur–Netto asymptotic formula: for any finite set `A` of positive integers with
`A.gcd id = 1`, `partCount (A : Set ℕ) n` is asymptotically equivalent as `n → ∞` to
`n ^ (A.card - 1) / ((∏ a ∈ A, a) * (A.card - 1)!)`. -/
theorem partCount_isEquivalent {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) (hgcd : A.gcd id = 1) :
    (fun n : ℕ ↦ (partCount (A : Set ℕ) n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (A.card - 1) / ((∏ a ∈ A, a : ℝ) * ((A.card - 1).factorial : ℝ))) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_partCount_div_target_one hpos hgcd)

/-- Erdős's classical special case: for every `k ≥ 1`, `partCount (Finset.Icc 1 k : Set ℕ) n` is
asymptotically equivalent as `n → ∞` to `n ^ (k - 1) / (k! * (k - 1)!)`. -/
theorem partCount_Icc_isEquivalent {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (partCount (Finset.Icc 1 k : Set ℕ) n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (k - 1) / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ))) := by
  have hpos : ∀ a ∈ Finset.Icc 1 k, 0 < a := fun a ha ↦ (Finset.mem_Icc.mp ha).1
  have hgcd : (Finset.Icc 1 k).gcd id = 1 := by
    have h1 : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
    exact Nat.dvd_one.mp (Finset.gcd_dvd h1)
  have hcard : (Finset.Icc 1 k).card = k := by
    rw [Nat.card_Icc]
    omega
  have hprod : (∏ a ∈ Finset.Icc 1 k, a : ℝ) = (k.factorial : ℝ) := by
    have hnat : ∏ a ∈ Finset.Icc 1 k, a = k.factorial := by
      rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.prod_Ico_id_eq_factorial]
    rw [← Nat.cast_prod]
    exact_mod_cast hnat
  simpa only [hcard, hprod] using partCount_isEquivalent hpos hgcd

/-- Sharpness of the coprimality hypothesis: for any finite set `A` of positive integers with
`1 < A.gcd id`, `partCount (A : Set ℕ)` is not asymptotically equivalent to
`n ^ (A.card - 1) / ((∏ a ∈ A, a) * (A.card - 1)!)`. -/
theorem not_isEquivalent_of_one_lt_gcd {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : 1 < A.gcd id) :
    ¬ ((fun n : ℕ ↦ (partCount (A : Set ℕ) n : ℝ)) ~[Filter.atTop]
        (fun n : ℕ ↦
          (n : ℝ) ^ (A.card - 1) / ((∏ a ∈ A, a : ℝ) * ((A.card - 1).factorial : ℝ)))) := by
  intro hequiv
  have hA : A.Nonempty := nonempty_of_gcd_ne_zero (by omega)
  have hprod_pos : (0 : ℝ) < (∏ a ∈ A, a : ℝ) :=
    Finset.prod_pos fun a ha ↦ Nat.cast_pos.mpr (hpos a ha)
  have hfac_pos : (0 : ℝ) < ((A.card - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (A.card - 1))
  have hv_pos : ∀ᶠ n : ℕ in Filter.atTop,
      0 < (n : ℝ) ^ (A.card - 1) / ((∏ a ∈ A, a : ℝ) * ((A.card - 1).factorial : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hequiv.eventually_pos hv_pos)
  set d : ℕ := A.gcd id
  set n : ℕ := d * N + 1
  have hn_ge : N ≤ n := by
    have : 1 * N ≤ d * N := Nat.mul_le_mul_right N hgcd.le
    omega
  have hndvd : ¬ d ∣ n := by
    intro hd
    have h1 : d ∣ 1 := (Nat.dvd_add_right (dvd_mul_right d N)).mp hd
    exact absurd (Nat.dvd_one.mp h1) (by omega)
  have hzero : partCount (A : Set ℕ) n = 0 := by
    rw [partCount_eq_div_gcd hA hpos n, ite_eq_right hndvd]
  have hpos_n := hN n hn_ge
  rw [hzero] at hpos_n
  norm_num at hpos_n

/-- Concrete sharpness counterexample: `partCount ({2, 4} : Set ℕ)` is not asymptotically
equivalent to `n ↦ (n : ℝ) / 8`. -/
theorem not_partCount_isEquivalent_two_four :
    ¬ ((fun n : ℕ ↦ (partCount ({2, 4} : Set ℕ) n : ℝ)) ~[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) / 8)) := by
  have hpos : ∀ a ∈ ({2, 4} : Finset ℕ), 0 < a := by decide
  have hgcd : 1 < ({2, 4} : Finset ℕ).gcd id := by decide
  have hcard : ({2, 4} : Finset ℕ).card = 2 := by decide
  have hprod : (∏ a ∈ ({2, 4} : Finset ℕ), a : ℝ) = 8 := by norm_num
  have hcoe : (({2, 4} : Finset ℕ) : Set ℕ) = ({2, 4} : Set ℕ) := by simp
  have hnot := not_isEquivalent_of_one_lt_gcd hpos hgcd
  rw [hcoe] at hnot
  refine fun heq ↦ hnot (heq.congr_right (Filter.EventuallyEq.of_eq (funext fun n ↦ ?_)))
  rw [hcard, hprod]
  norm_num [Nat.factorial]

/-- Concrete non-pairwise-coprime instantiation: for `A = {2, 4, 3}` (where `gcd(2, 4) = 2 > 1`
and `gcd(2, 4, 3) = 1`), `partCount ({2, 4, 3} : Set ℕ) n` is asymptotically equivalent to
`n ^ 2 / 48`. -/
theorem partCount_two_four_three_isEquivalent :
    (fun n : ℕ ↦ (partCount ({2, 4, 3} : Set ℕ) n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 / 48) := by
  have hpos : ∀ a ∈ ({2, 4, 3} : Finset ℕ), 0 < a := by decide
  have hgcd : ({2, 4, 3} : Finset ℕ).gcd id = 1 := by decide
  have hcard : ({2, 4, 3} : Finset ℕ).card = 3 := by decide
  have hprod : (∏ a ∈ ({2, 4, 3} : Finset ℕ), a : ℝ) = 24 := by norm_num
  have hcoe : (({2, 4, 3} : Finset ℕ) : Set ℕ) = ({2, 4, 3} : Set ℕ) := by simp
  have heq := partCount_isEquivalent hpos hgcd
  rw [hcoe] at heq
  refine heq.congr_right (Filter.EventuallyEq.of_eq (funext fun n ↦ ?_))
  rw [hcard, hprod]
  norm_num [Nat.factorial]

/-- Bundled joint non-vacuity check on `A = {2, 4, 3}`: `A` simultaneously satisfies every
hypothesis of `exists_constituent_poly_partCount` and `partCount_isEquivalent`, is genuinely
non-pairwise-coprime (`(A.erase 3).gcd id = 2 > 1`), admits degree-`2` constituent polynomials
with leading coefficient `12`, and satisfies `partCount A n ~ n ^ 2 / 48`. -/
theorem joint_nonvacuity_two_four_three :
    let A : Finset ℕ := {2, 4, 3}
    2 ≤ A.card ∧ (∀ a ∈ A, 0 < a) ∧ A.gcd id = 1 ∧ 1 < (A.erase 3).gcd id ∧
      (1 < ∏ a ∈ A, a ∧
        ∃ Q : Fin (∏ a ∈ A, a) → ℚ[X],
          (∀ (r : Fin (∏ a ∈ A, a)) (l : ℕ),
            (partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r.val) : ℚ) = (Q r).eval (l : ℚ)) ∧
          (∀ r : Fin (∏ a ∈ A, a), (Q r).degree = (2 : WithBot ℕ)) ∧
          (∀ r : Fin (∏ a ∈ A, a), (Q r).leadingCoeff = 12)) ∧
      ((fun n : ℕ ↦ (partCount (A : Set ℕ) n : ℝ)) ~[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 2 / 48)) := by
  intro A
  have hk : 2 ≤ A.card := by decide
  have hpos : ∀ a ∈ A, 0 < a := by decide
  have hgcd : A.gcd id = 1 := by decide
  have hs : 1 < (A.erase 3).gcd id := by decide
  obtain ⟨h1M, Q, hQ_eval, _, hQ_deg, hQ_lc⟩ :=
    exists_constituent_poly_partCount hk hpos hgcd
  have hcard : A.card = 3 := by decide
  have hprod : (∏ a ∈ A, a : ℚ) = 24 := by norm_num [A]
  refine ⟨hk, hpos, hgcd, hs, ⟨h1M, Q, hQ_eval, ?_, ?_⟩, ?_⟩
  · intro r
    rw [hQ_deg r, hcard]
    rfl
  · intro r
    rw [hQ_lc r, hcard, hprod]
    norm_num [Nat.factorial]
  · simpa [A] using partCount_two_four_three_isEquivalent

end Papers.arxiv_2509_17193

end
