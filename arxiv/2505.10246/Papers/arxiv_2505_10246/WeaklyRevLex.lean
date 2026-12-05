module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosuke Sakata, Tsuyoshi Takagi, "An
   Algorithm for Computing the Leading Monomials of a Minimal Groebner Basis of Generic
   Sequences", arXiv:2505.10246, https://arxiv.org/abs/2505.10246. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10246.HPS

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.MvPolynomial.Funext

/-!
# Weakly Reverse-Lexicographic Ideals, Positive Truncation, and Generic-Sequence Conjectures

This module formalizes Definitions 4–5 and Conjectures 1–2 from Section 2.5 of Sakata–Takagi
(`arXiv:2505.10246`, `main.tex` lines 285–330):

* `IsWeaklyRevLex`: weakly reverse-lexicographic monomial ideals (Definition 4,
  `main.tex:306-308`) and their maximal-rank property under powers of the last variable
  (`hilbertFunction_sup_X_last_pow_of_isWeaklyRevLex`).
* `posPart`: positive truncation `[h(z)]` of an integer power series (Definition 5,
  `main.tex:316-322`), together with `coeff_one_sub_X_pow_mul`,
  `posPart_one_sub_X_pow_mul_posPart`, `frobergRawSeries`, and `frobergSeries`.
* `HomogSeq`, `HoldsGenerically`, `MorenoSociasConjecture` (Conjecture 1, `main.tex:310-312`),
  and `FrobergConjecture` (Conjecture 2, `main.tex:324-329`).
-/

public section

namespace Papers.arxiv_2505_10246

open MvPolynomial Finsupp
open scoped MonomialOrder

attribute [local instance] MvPolynomial.gradedAlgebra

section WeaklyRevLex

/-- A monomial ideal `J ⊆ k[σ]` is *weakly reverse-lexicographic* if, for every minimal
generator `r` of `J` and every monomial `r'` of the same total degree with `r ≺[degRevLex] r'`,
we have `r' ∈ J` (Definition 4, `main.tex:306-308`). -/
def IsWeaklyRevLex {k σ : Type*} [CommSemiring k] [LinearOrder σ] [WellFoundedGT σ]
    (J : Ideal (MvPolynomial σ k)) : Prop :=
  IsMonomialIdeal J ∧
    ∀ r ∈ minGenerators (monomialExponents J),
      ∀ r' : σ →₀ ℕ, r'.degree = r.degree → r ≺[degRevLex] r' → r' ∈ monomialExponents J

/-- Characterization of `IsWeaklyRevLex`. -/
theorem isWeaklyRevLex_iff {k σ : Type*} [CommSemiring k] [LinearOrder σ] [WellFoundedGT σ]
    {J : Ideal (MvPolynomial σ k)} :
    IsWeaklyRevLex J ↔
      IsMonomialIdeal J ∧
        ∀ r ∈ minGenerators (monomialExponents J),
          ∀ r' : σ →₀ ℕ, r'.degree = r.degree → r ≺[degRevLex] r' → r' ∈ monomialExponents J := by
  rfl

/-- Helper: total degree of an exponent vector on a finite index set equals the sum over
`Finset.univ`. -/
theorem degree_eq_sum_univ {σ : Type*} [Fintype σ] (a : σ →₀ ℕ) :
    a.degree = ∑ j : σ, a j := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ a.support) fun i _ hi ↦
    Finsupp.notMem_support_iff.1 hi

/-- Key combinatorial property of weakly reverse-lexicographic ideals: if `x_n^d * u ∈ J` for
some `u ∈ M_{t - d} \ J`, then every degree-`t` monomial with `x_n`-exponent `< d` belongs to
`J`. -/
theorem mem_monomialExponents_of_last_lt_of_isWeaklyRevLex {k : Type*} [Field k] {n d t : ℕ}
    {J : Ideal (MvPolynomial (Fin (n + 1)) k)} (hJ : IsWeaklyRevLex J)
    {u : Fin (n + 1) →₀ ℕ} (hu_deg : u.degree = t - d) (hu_not : u ∉ monomialExponents J)
    (hu_in : u + Finsupp.single (Fin.last n) d ∈ monomialExponents J) (hdt : d ≤ t)
    {w : Fin (n + 1) →₀ ℕ} (hw_deg : w.degree = t) (hw_last : w (Fin.last n) < d) :
    w ∈ monomialExponents J := by
  obtain ⟨r, hr_min, hr_le⟩ := exists_mem_minGenerators_le hu_in
  have hr_deg : r.degree ≤ t := by
    have h1 := Finsupp.degree_mono hr_le
    simp only [map_add, Finsupp.degree_single] at h1
    omega
  have hr_not_u : ¬ r ≤ u :=
    fun hru ↦ hu_not (monomialExponents_upward_closed (mem_minGenerators_iff.1 hr_min).1 hru)
  have hr_last_gt_u : u (Fin.last n) < r (Fin.last n) := by
    by_contra hle
    push Not at hle
    refine hr_not_u fun j ↦ ?_
    by_cases hj : j = Fin.last n
    · subst hj; exact hle
    · have := hr_le j
      simpa [hj] using this
  have hr_last_pos : 0 < r (Fin.last n) := Nat.lt_of_le_of_lt (Nat.zero_le _) hr_last_gt_u
  have hsum_erase : r.degree - r (Fin.last n) ≤ u.degree - u (Fin.last n) := by
    have hdeg_split : ∀ a : Fin (n + 1) →₀ ℕ,
        a.degree = ∑ j ∈ Finset.univ.erase (Fin.last n), a j + a (Fin.last n) := by
      intro a
      rw [degree_eq_sum_univ, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    have hle_sum : ∑ j ∈ Finset.univ.erase (Fin.last n), r j ≤
        ∑ j ∈ Finset.univ.erase (Fin.last n), u j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hne : j ≠ Fin.last n := (Finset.mem_erase.1 hj).1
      have := hr_le j
      simpa [hne] using this
    rw [hdeg_split r, hdeg_split u]
    omega
  let w' : Fin (n + 1) →₀ ℕ := w.erase (Fin.last n)
  have hw'_le : w' ≤ w := fun j ↦ by
    by_cases hj : j = Fin.last n
    · subst hj; simp [w']
    · simp [w', hj]
  have hw'_deg : w'.degree = t - w (Fin.last n) := by
    have hadd : w' + Finsupp.single (Fin.last n) (w (Fin.last n)) = w :=
      Finsupp.erase_add_single (Fin.last n) w
    have hdeg_add := congrArg Finsupp.degree hadd
    simp only [map_add, Finsupp.degree_single, hw_deg] at hdeg_add
    omega
  let q := min r.degree w'.degree
  obtain ⟨v', hv'_le, hv'_deg⟩ := exists_le_degree_eq (a := w') (d := q) (Nat.min_le_right _ _)
  let v : Fin (n + 1) →₀ ℕ := v' + Finsupp.single (Fin.last n) (r.degree - q)
  have hv'_last : v' (Fin.last n) = 0 := by
    have h1 := hv'_le (Fin.last n)
    simp only [w', Finsupp.erase_same] at h1
    exact Nat.le_zero.1 h1
  have hv_le_w : v ≤ w := by
    intro j
    by_cases hj : j = Fin.last n
    · subst hj
      simp only [v, Finsupp.coe_add, Pi.add_apply, hv'_last, zero_add, Finsupp.single_eq_same]
      omega
    · have h1 := hv'_le j
      have h2 := hw'_le j
      simpa [v, hj] using h1.trans h2
  have hv_deg : v.degree = r.degree := by
    simp only [v, map_add, hv'_deg, Finsupp.degree_single]
    have : q ≤ r.degree := Nat.min_le_left _ _
    omega
  have hv_last_lt : v (Fin.last n) < r (Fin.last n) := by
    simp only [v, Finsupp.coe_add, Pi.add_apply, hv'_last, zero_add, Finsupp.single_eq_same]
    omega
  have hr_lt_v : r ≺[degRevLex] v :=
    degRevLex_lt_of_last_lt hv_deg.symm Fin.le_last hv_last_lt
  have hv_mem : v ∈ monomialExponents J := hJ.2 r hr_min v hv_deg hr_lt_v
  exact monomialExponents_upward_closed hv_mem hv_le_w

/-- **Weakly revlex maximal-rank theorem**: for a weakly reverse-lexicographic ideal
`J ⊆ k[x_1, …, x_{n+1}]`, adjoining `x_{n+1}^d` yields
`h_{R/(J + ⟨x_{n+1}^d⟩)}(t) = max(0, h_{R/J}(t) - h_{R/J}(t - d))` in every degree `t`. -/
theorem hilbertFunction_sup_X_last_pow_of_isWeaklyRevLex {k : Type*} [Field k] {n d : ℕ}
    {J : Ideal (MvPolynomial (Fin (n + 1)) k)} (hJ : IsWeaklyRevLex J) (t : ℕ) :
    hilbertFunction (J ⊔ Ideal.span {MvPolynomial.X (Fin.last n) ^ d}) t =
      if d ≤ t then hilbertFunction J t - hilbertFunction J (t - d) else hilbertFunction J t := by
  have hXpow : Ideal.span {MvPolynomial.X (Fin.last n) ^ d} =
      monomialIdeal k ({Finsupp.single (Fin.last n) d} : Set (Fin (n + 1) →₀ ℕ)) := by
    rw [monomialIdeal_singleton, MvPolynomial.X_pow_eq_monomial]
  have hsup : J ⊔ Ideal.span {MvPolynomial.X (Fin.last n) ^ d} =
      monomialIdeal k (insert (Finsupp.single (Fin.last n) d) (monomialExponents J)) := by
    conv_lhs => rw [hJ.1.eq_monomialIdeal_exponents, hXpow]
    rw [← monomialIdeal_union, Set.union_comm, Set.singleton_union]
  rw [hsup, hilbertFunction_monomialIdeal_eq_ncard,
    hilbertFunction_isMonomialIdeal_eq_ncard hJ.1 t]
  have hset_sup : {a : Fin (n + 1) →₀ ℕ | a.degree = t ∧
      ∀ s ∈ insert (Finsupp.single (Fin.last n) d) (monomialExponents J), ¬ s ≤ a} =
      {a : Fin (n + 1) →₀ ℕ | a.degree = t ∧ a ∉ monomialExponents J ∧ a (Fin.last n) < d} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, forall_eq_or_imp, Finsupp.single_le_iff,
      not_le]
    constructor
    · rintro ⟨hdeg, hlt, hnot⟩
      exact ⟨hdeg, fun ha ↦ hnot a ha le_rfl, hlt⟩
    · rintro ⟨hdeg, hnot, hlt⟩
      exact ⟨hdeg, hlt, fun s hs hsa ↦ hnot (monomialExponents_upward_closed hs hsa)⟩
  rw [hset_sup]
  split_ifs with hdt
  · rw [hilbertFunction_isMonomialIdeal_eq_ncard hJ.1 (t - d)]
    set S_t := {a : Fin (n + 1) →₀ ℕ | a.degree = t ∧ a ∉ monomialExponents J}
    set S_td := {u : Fin (n + 1) →₀ ℕ | u.degree = t - d ∧ u ∉ monomialExponents J}
    set T_t := {a : Fin (n + 1) →₀ ℕ | a.degree = t ∧ a ∉ monomialExponents J ∧ a (Fin.last n) < d}
    set U_t := {a : Fin (n + 1) →₀ ℕ | a.degree = t ∧ a ∉ monomialExponents J ∧ d ≤ a (Fin.last n)}
    have hS_fin : S_t.Finite := (finite_degree_eq (σ := Fin (n + 1)) t).subset fun _ h ↦ h.1
    have hS_td_fin : S_td.Finite :=
      (finite_degree_eq (σ := Fin (n + 1)) (t - d)).subset fun _ h ↦ h.1
    have hunion : S_t = T_t ∪ U_t := by
      ext a
      simp only [S_t, T_t, U_t, Set.mem_union, Set.mem_ofPred_eq]
      by_cases h : a (Fin.last n) < d
      · simp [h, not_le.2 h]
      · simp [h, not_lt.1 h]
    have hdisj : Disjoint T_t U_t := by
      rw [Set.disjoint_left]
      intro a haT haU
      exact (not_le.2 haT.2.2) haU.2.2
    have hcard_S : S_t.ncard = T_t.ncard + U_t.ncard := by
      rw [hunion]
      exact Set.ncard_union_eq hdisj (hS_fin.subset (hunion ▸ Set.subset_union_left))
        (hS_fin.subset (hunion ▸ Set.subset_union_right))
    let φ : (Fin (n + 1) →₀ ℕ) → (Fin (n + 1) →₀ ℕ) :=
      fun u ↦ u + Finsupp.single (Fin.last n) d
    have hφ_inj : Function.Injective φ := add_left_injective _
    have hU_sub : U_t ⊆ φ '' S_td := by
      rintro a ⟨hadeg, ha_not, halast⟩
      refine ⟨a - Finsupp.single (Fin.last n) d, ⟨?_, ?_⟩, ?_⟩
      · have hsub : a - Finsupp.single (Fin.last n) d + Finsupp.single (Fin.last n) d = a := by
          ext j
          by_cases hj : j = Fin.last n
          · subst hj; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_eq_same]; omega
          · simp [hj]
        have hdeg_eq := congrArg Finsupp.degree hsub
        simp only [map_add, Finsupp.degree_single, hadeg] at hdeg_eq
        omega
      · intro hmem
        exact ha_not (monomialExponents_upward_closed hmem tsub_le_self)
      · ext j
        by_cases hj : j = Fin.last n
        · subst hj; simp only [φ, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]; omega
        · simp [φ, hj]
    have hU_le : U_t.ncard ≤ S_td.ncard := by
      calc U_t.ncard ≤ (φ '' S_td).ncard := Set.ncard_le_ncard hU_sub (hS_td_fin.image φ)
        _ = S_td.ncard := Set.ncard_image_of_injective S_td hφ_inj
    by_cases hall : ∀ u ∈ S_td, φ u ∉ monomialExponents J
    · have hU_eq : U_t = φ '' S_td := by
        refine Set.Subset.antisymm hU_sub ?_
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨?_, hall u hu, by simp [φ]⟩
        simp only [φ, map_add, hu.1, Finsupp.degree_single]
        omega
      have hU_card : U_t.ncard = S_td.ncard := by
        rw [hU_eq, Set.ncard_image_of_injective S_td hφ_inj]
      omega
    · push Not at hall
      obtain ⟨u, hu, hu_in⟩ := hall
      have hT_empty : T_t = ∅ := by
        ext w
        simp only [T_t, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hw_deg, hw_not, hw_last⟩
        exact hw_not (mem_monomialExponents_of_last_lt_of_isWeaklyRevLex hJ hu.1 hu.2 hu_in hdt
          hw_deg hw_last)
      have hT_zero : T_t.ncard = 0 := by rw [hT_empty, Set.ncard_empty]
      omega
  · congr 1
    ext a
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hadeg
    have hlt : a (Fin.last n) < d := by
      have hle : a (Fin.last n) ≤ a.degree := by
        rw [degree_eq_sum_univ]
        exact Finset.single_le_sum (f := fun j ↦ a j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      omega
    simp [hlt]

end WeaklyRevLex

section PosPartAndFroberg

/-- The positive truncation `[h(z)]` of a formal power series `h(z) = ∑ a_i z^i ∈ ℤ⟦z⟧`
(Definition 5, `main.tex:316-322`): retains terms strictly before the first non-positive
coefficient and truncates to `0` from that index onward. -/
noncomputable def posPart (h : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun i ↦ if ∀ j ≤ i, 0 < PowerSeries.coeff j h then PowerSeries.coeff i h else 0

/-- Coefficient formula for `posPart`. -/
@[simp]
theorem coeff_posPart (h : PowerSeries ℤ) (i : ℕ) :
    PowerSeries.coeff i (posPart h) =
      if ∀ j ≤ i, 0 < PowerSeries.coeff j h then PowerSeries.coeff i h else 0 :=
  PowerSeries.coeff_mk i _

/-- Every coefficient of `posPart h` is nonnegative. -/
theorem coeff_posPart_nonneg (h : PowerSeries ℤ) (i : ℕ) :
    0 ≤ PowerSeries.coeff i (posPart h) := by
  rw [coeff_posPart]
  split_ifs with hpos
  · exact (hpos i le_rfl).le
  · exact le_rfl

/-- If every coefficient of `h` is strictly positive, then `[h] = h`. -/
theorem posPart_eq_self_of_pos {h : PowerSeries ℤ} (hpos : ∀ i, 0 < PowerSeries.coeff i h) :
    posPart h = h := by
  ext i
  simp [hpos]

/-- Coefficient formula for multiplying a power series by `1 - X^d`. -/
theorem coeff_one_sub_X_pow_mul (h : PowerSeries ℤ) (d i : ℕ) :
    PowerSeries.coeff i ((1 - PowerSeries.X ^ d) * h) =
      PowerSeries.coeff i h - if d ≤ i then PowerSeries.coeff (i - d) h else 0 := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']

/-- Key truncation identity: for `d > 0`, `[(1 - z^d) [h(z)]] = [(1 - z^d) h(z)]`. -/
theorem posPart_one_sub_X_pow_mul_posPart (h : PowerSeries ℤ) {d : ℕ} (hd : 0 < d) :
    posPart ((1 - PowerSeries.X ^ d) * posPart h) = posPart ((1 - PowerSeries.X ^ d) * h) := by
  ext i
  simp only [coeff_posPart]
  have hiff : (∀ j ≤ i, 0 < PowerSeries.coeff j ((1 - PowerSeries.X ^ d) * posPart h)) ↔
      (∀ j ≤ i, 0 < PowerSeries.coeff j ((1 - PowerSeries.X ^ d) * h)) := by
    constructor
    · intro hpos
      have hpos_h : ∀ j ≤ i, 0 < PowerSeries.coeff j h := by
        intro j hji
        by_contra hle
        push Not at hle
        have hzero : PowerSeries.coeff j (posPart h) = 0 := by
          rw [coeff_posPart, ite_eq_right_iff.2 (fun hall ↦ absurd (hall j le_rfl) (not_lt.2 hle))]
        have hj := hpos j hji
        rw [coeff_one_sub_X_pow_mul, hzero] at hj
        split_ifs at hj
        · linarith [coeff_posPart_nonneg h (j - d)]
        · omega
      intro j hji
      have hj := hpos j hji
      rw [coeff_one_sub_X_pow_mul] at hj ⊢
      have heq1 : PowerSeries.coeff j (posPart h) = PowerSeries.coeff j h := by
        rw [coeff_posPart, ite_eq_left_iff.2 (fun hneg ↦
          absurd (fun l hl ↦ hpos_h l (hl.trans hji)) hneg)]
      rw [heq1] at hj
      split_ifs at hj ⊢ with hdj
      · have heq2 : PowerSeries.coeff (j - d) (posPart h) = PowerSeries.coeff (j - d) h := by
          rw [coeff_posPart, ite_eq_left_iff.2 (fun hneg ↦
            absurd (fun l hl ↦ hpos_h l (hl.trans ((Nat.sub_le j d).trans hji))) hneg)]
        rwa [heq2] at hj
      · exact hj
    · intro hpos
      have hpos_h : ∀ j ≤ i, 0 < PowerSeries.coeff j h := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j ih =>
          intro hji
          by_contra hle
          push Not at hle
          have hj := hpos j hji
          rw [coeff_one_sub_X_pow_mul] at hj
          split_ifs at hj with hdj
          · have hsub_lt : j - d < j := Nat.sub_lt (Nat.lt_of_lt_of_le hd hdj) hd
            have hprev := ih (j - d) hsub_lt ((Nat.sub_le j d).trans hji)
            omega
          · omega
      intro j hji
      have hj := hpos j hji
      rw [coeff_one_sub_X_pow_mul] at hj ⊢
      have heq1 : PowerSeries.coeff j (posPart h) = PowerSeries.coeff j h := by
        rw [coeff_posPart, ite_eq_left_iff.2 (fun hneg ↦
          absurd (fun l hl ↦ hpos_h l (hl.trans hji)) hneg)]
      rw [heq1]
      split_ifs at hj ⊢ with hdj
      · have heq2 : PowerSeries.coeff (j - d) (posPart h) = PowerSeries.coeff (j - d) h := by
          rw [coeff_posPart, ite_eq_left_iff.2 (fun hneg ↦
            absurd (fun l hl ↦ hpos_h l (hl.trans ((Nat.sub_le j d).trans hji))) hneg)]
        rwa [heq2]
      · exact hj
  by_cases h1 : ∀ j ≤ i, 0 < PowerSeries.coeff j ((1 - PowerSeries.X ^ d) * posPart h)
  · have h2 : ∀ j ≤ i, 0 < PowerSeries.coeff j ((1 - PowerSeries.X ^ d) * h) := hiff.1 h1
    split_ifs
    have hpos_h : ∀ j ≤ i, 0 < PowerSeries.coeff j h := by
      intro j hji
      by_contra hle
      push Not at hle
      have hzero : PowerSeries.coeff j (posPart h) = 0 := by
        rw [coeff_posPart, ite_eq_right_iff.2 (fun hall ↦ absurd (hall j le_rfl) (not_lt.2 hle))]
      have hj := h1 j hji
      rw [coeff_one_sub_X_pow_mul, hzero] at hj
      split_ifs at hj
      · linarith [coeff_posPart_nonneg h (j - d)]
      · omega
    rw [coeff_one_sub_X_pow_mul, coeff_one_sub_X_pow_mul, coeff_posPart]
    rw [ite_eq_left_iff.2 (fun hn ↦ absurd hpos_h hn)]
    split_ifs with hdi
    · rw [coeff_posPart,
        ite_eq_left_iff.2 (fun hn ↦ absurd (fun l hl ↦ hpos_h l (hl.trans (Nat.sub_le i d))) hn)]
    · rfl
  · have h2 : ¬ ∀ j ≤ i, 0 < PowerSeries.coeff j ((1 - PowerSeries.X ^ d) * h) :=
      fun h ↦ h1 (hiff.2 h)
    split_ifs
    rfl

/-- If all coefficients of `h` up to `i` are strictly positive, `posPart h` agrees with `h` at
degree `i`. -/
theorem coeff_posPart_of_forall_pos {h : PowerSeries ℤ} {i : ℕ}
    (hpos : ∀ j ≤ i, 0 < PowerSeries.coeff j h) :
    PowerSeries.coeff i (posPart h) = PowerSeries.coeff i h := by
  rw [coeff_posPart]
  exact ite_eq_left_iff.2 fun hn ↦ absurd hpos hn

/-- If some coefficient of `h` at degree `k ≤ i` is non-positive, `posPart h` vanishes at degree
`i`. -/
theorem coeff_posPart_of_exists_le_zero {h : PowerSeries ℤ} {i k : ℕ} (hki : k ≤ i)
    (hk : PowerSeries.coeff k h ≤ 0) :
    PowerSeries.coeff i (posPart h) = 0 := by
  rw [coeff_posPart]
  exact ite_eq_right_iff.2 fun hall ↦ absurd (hall k hki) (not_lt.2 hk)

/-- The untruncated rational series `∏_{i=1}^m (1 - z^{d_i}) / (1 - z)^n ∈ ℤ⟦z⟧`. -/
noncomputable def frobergRawSeries (n : ℕ) {m : ℕ} (d : Fin m → ℕ) : PowerSeries ℤ :=
  (∏ i : Fin m, (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) * invOneSubX ^ n

/-- The conjectured Hilbert series `[∏_{i=1}^m (1 - z^{d_i}) / (1 - z)^n]` of a generic sequence
of `m` homogeneous polynomials of degrees `d_1, …, d_m` in `n` variables (`main.tex:327`). -/
noncomputable def frobergSeries (n : ℕ) {m : ℕ} (d : Fin m → ℕ) : PowerSeries ℤ :=
  posPart (frobergRawSeries n d)

/-- If the untruncated Fröberg series has a non-positive coefficient at degree `k ≤ t`, then
`frobergSeries n d` vanishes at degree `t`. -/
theorem coeff_frobergSeries_eq_zero_of_raw_le_zero {n m : ℕ} {d : Fin m → ℕ} {t k : ℕ}
    (hkt : k ≤ t) (hk : PowerSeries.coeff k (frobergRawSeries n d) ≤ 0) :
    PowerSeries.coeff t (frobergSeries n d) = 0 :=
  coeff_posPart_of_exists_le_zero hkt hk

/-- For positive degrees `d_i > 0`, the constant term of `frobergSeries n d` is `1`. -/
theorem coeff_zero_frobergSeries (n : ℕ) {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) :
    PowerSeries.coeff 0 (frobergSeries n d) = 1 := by
  have hraw0 : PowerSeries.coeff 0 (frobergRawSeries n d) = 1 := by
    rw [frobergRawSeries, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_prod, map_pow]
    have h1 : (∏ i : Fin m,
        PowerSeries.constantCoeff (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
          zero_pow (hd i).ne', sub_zero]
    have h2 : PowerSeries.constantCoeff invOneSubX = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_invOneSubX]
    rw [h1, h2, one_pow, mul_one]
  rw [frobergSeries, coeff_posPart_of_forall_pos]
  · exact hraw0
  · intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0; omega

/-- For `m = 0`, `frobergSeries n d = (1 - z)⁻ⁿ`. -/
theorem frobergSeries_zero_m (n : ℕ) (d : Fin 0 → ℕ) :
    frobergSeries n d = invOneSubX ^ n := by
  ext i
  rw [frobergSeries, frobergRawSeries, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    coeff_posPart]
  cases n with
  | zero =>
    cases i with
    | zero => simp
    | succ i =>
      split_ifs with hall
      · rfl
      · simp [PowerSeries.coeff_one]
  | succ n =>
    split_ifs with hall
    · rfl
    · exfalso
      refine hall fun j _ ↦ ?_
      rw [coeff_invOneSubX_pow]
      norm_cast
      exact Nat.choose_pos (by omega)

/-- For `n = 0` and positive degrees `d_i > 0`, `frobergSeries 0 d = 1`. -/
theorem frobergSeries_zero_n {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) :
    frobergSeries 0 d = 1 := by
  ext t
  rw [frobergSeries, frobergRawSeries, pow_zero, mul_one, coeff_posPart]
  have hconst :
      PowerSeries.coeff 0 (∏ i : Fin m, (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (hd i).ne', sub_zero]
  cases t with
  | zero =>
    simp [hconst]
  | succ t =>
    have hc1 : ∀ (k : ℕ) (e : Fin k → ℕ), (∀ i, 0 < e i) →
        PowerSeries.coeff 1 (∏ i : Fin k, (1 - PowerSeries.X ^ e i : PowerSeries ℤ)) ≤ 0 := by
      intro k
      induction k with
      | zero => intro e _; simp [PowerSeries.coeff_one]
      | succ k ih =>
        intro e he
        rw [Fin.prod_univ_castSucc, mul_comm, coeff_one_sub_X_pow_mul]
        have hih := ih (fun i ↦ e i.castSucc) (fun i ↦ he i.castSucc)
        have h0 : PowerSeries.coeff 0
            (∏ i : Fin k, (1 - PowerSeries.X ^ e i.castSucc : PowerSeries ℤ)) = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
            zero_pow (he i.castSucc).ne', sub_zero]
        split_ifs with hle
        · have heq : e (Fin.last k) = 1 := by have := he (Fin.last k); omega
          rw [heq, Nat.sub_self, h0]
          omega
        · linarith
    have hneg : ¬ ∀ j ≤ t + 1,
        0 < PowerSeries.coeff j (∏ i : Fin m, (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) := by
      intro hall
      linarith [hall 1 (Nat.succ_le_succ (Nat.zero_le t)), hc1 m d hd]
    simp only [hneg, ↓reduceIte, PowerSeries.coeff_one, Nat.succ_ne_zero]

/-- Step recursion in `m`:
`frobergSeries n (d₀, …, d_m) = [(1 - z^{d_m}) * frobergSeries n (d₀, …, d_{m-1})]`. -/
theorem frobergSeries_succ_m (n m : ℕ) (d : Fin (m + 1) → ℕ) (hd : 0 < d (Fin.last m)) :
    frobergSeries n d =
      posPart ((1 - PowerSeries.X ^ d (Fin.last m)) *
        frobergSeries n (fun i : Fin m ↦ d i.castSucc)) := by
  rw [frobergSeries, frobergSeries, posPart_one_sub_X_pow_mul_posPart _ hd]
  congr 1
  rw [frobergRawSeries, frobergRawSeries, Fin.prod_univ_castSucc]
  ring

/-- Polynomial factorization `1 - X^k = (1 - X) * ∑_{j < k} X^j` in `ℤ⟦X⟧`. -/
theorem one_sub_X_pow_eq_one_sub_X_mul_geomSum (k : ℕ) :
    (1 - PowerSeries.X ^ k : PowerSeries ℤ) =
      (1 - PowerSeries.X) * ∑ j ∈ Finset.range k, PowerSeries.X ^ j := by
  have h := geom_sum_mul (PowerSeries.X : PowerSeries ℤ) k
  linear_combination h

/-- Every finite product `∏_{i : Fin m} ∑_{j < d_i} X^j` is supported in degrees
`≤ ∑_i (d_i - 1)`, with strictly positive coefficients throughout `[0, ∑_i (d_i - 1)]`. -/
theorem coeff_prod_geomSum {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) :
    (∀ t ≤ ∑ i, (d i - 1),
      0 < PowerSeries.coeff t
        (∏ i : Fin m, ∑ j ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ j)) ∧
    (∀ t > ∑ i, (d i - 1),
      PowerSeries.coeff t
        (∏ i : Fin m, ∑ j ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ j) = 0) := by
  induction m with
  | zero =>
    constructor
    · intro t ht
      have ht0 : t = 0 := by simpa using ht
      subst ht0; simp
    · intro t ht
      have ht0 : t ≠ 0 := by
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at ht; omega
      simp [PowerSeries.coeff_one, ht0]
  | succ m ih =>
    set d' : Fin m → ℕ := fun i ↦ d i.castSucc
    have hd' : ∀ i, 0 < d' i := fun i ↦ hd i.castSucc
    obtain ⟨hpos, hzero⟩ := ih d' hd'
    set P := ∏ i : Fin m, ∑ j ∈ Finset.range (d' i), (PowerSeries.X : PowerSeries ℤ) ^ j
    set D' := ∑ i : Fin m, (d' i - 1)
    set dm := d (Fin.last m)
    have hdm : 0 < dm := hd (Fin.last m)
    have hD_eq : ∑ i : Fin (m + 1), (d i - 1) = D' + (dm - 1) := Fin.sum_univ_castSucc _
    have hP_nonneg : ∀ t, 0 ≤ PowerSeries.coeff t P := fun t ↦ by
      by_cases ht : t ≤ D'
      · exact (hpos t ht).le
      · rw [hzero t (not_le.1 ht)]
    have hgeom_coeff : ∀ j, PowerSeries.coeff j
        (∑ l ∈ Finset.range dm, (PowerSeries.X : PowerSeries ℤ) ^ l) =
          if j < dm then 1 else 0 := by
      intro j
      rw [map_sum]
      simp [PowerSeries.coeff_X_pow]
    have hmul_coeff : ∀ t, PowerSeries.coeff t
        (∏ i : Fin (m + 1), ∑ j ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ j) =
        ∑ p ∈ Finset.antidiagonal t,
          PowerSeries.coeff p.1 P * (if p.2 < dm then 1 else 0) := by
      intro t
      rw [Fin.prod_univ_castSucc, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hgeom_coeff p.2]
    constructor
    · intro t ht
      rw [hmul_coeff t]
      rw [hD_eq] at ht
      let a := min t D'
      let b := t - a
      have hab : (a, b) ∈ Finset.antidiagonal t := Finset.mem_antidiagonal.2 (by omega)
      have ha_le : a ≤ D' := Nat.min_le_right t D'
      have hb_lt : b < dm := by omega
      have hterm_pos : 0 < PowerSeries.coeff a P * (if b < dm then (1 : ℤ) else 0) := by
        simp [hb_lt, hpos a ha_le]
      have hall_nonneg : ∀ p ∈ Finset.antidiagonal t,
          0 ≤ PowerSeries.coeff p.1 P * (if p.2 < dm then (1 : ℤ) else 0) := by
        intro p _
        split_ifs
        · simpa using hP_nonneg p.1
        · simp
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hall_nonneg hab)
    · intro t ht
      rw [hmul_coeff t]
      rw [hD_eq] at ht
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_eq : p.1 + p.2 = t := Finset.mem_antidiagonal.1 hp
      split_ifs with hlt
      · have hp1 : p.1 > D' := by omega
        rw [hzero p.1 hp1, zero_mul]
      · rw [mul_zero]

/-- When `m ≤ n` and `d_i > 0`, `frobergRawSeries n d` equals
`(∏_{i : Fin m} ∑_{j < d_i} X^j) * invOneSubX ^ (n - m)`. -/
theorem frobergRawSeries_eq_prod_geomSum_mul_invOneSubX {n m : ℕ} (hmn : m ≤ n)
    (d : Fin m → ℕ) :
    frobergRawSeries n d =
      (∏ i : Fin m, ∑ j ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ j) *
        invOneSubX ^ (n - m) := by
  rw [frobergRawSeries]
  have hprod : (∏ i : Fin m, (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) =
      (1 - PowerSeries.X) ^ m *
        ∏ i : Fin m, ∑ j ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ j := by
    simp_rw [one_sub_X_pow_eq_one_sub_X_mul_geomSum, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hpow : invOneSubX ^ n = invOneSubX ^ m * invOneSubX ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  have hcancel : (1 - PowerSeries.X : PowerSeries ℤ) ^ m * invOneSubX ^ m = 1 := by
    rw [← mul_pow, one_sub_X_mul_invOneSubX, one_pow]
  rw [hprod, hpow]
  calc ((1 - PowerSeries.X) ^ m *
          ∏ i : Fin m, ∑ j ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ j) *
        (invOneSubX ^ m * invOneSubX ^ (n - m))
      = ((1 - PowerSeries.X) ^ m * invOneSubX ^ m) *
        ((∏ i : Fin m, ∑ j ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ j) *
          invOneSubX ^ (n - m)) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- When `m < n` and all `d_i > 0`, every coefficient of `frobergRawSeries n d` is strictly
positive, so `frobergSeries n d = frobergRawSeries n d`. -/
theorem coeff_frobergRawSeries_pos_of_lt {n m : ℕ} (hmn : m < n) (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) (t : ℕ) :
    0 < PowerSeries.coeff t (frobergRawSeries n d) := by
  rw [frobergRawSeries_eq_prod_geomSum_mul_invOneSubX hmn.le d, PowerSeries.coeff_mul]
  obtain ⟨hpos, hzero⟩ := coeff_prod_geomSum d hd
  have hP0 : 0 < PowerSeries.coeff 0
      (∏ i : Fin m, ∑ j ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ j) :=
    hpos 0 (Nat.zero_le _)
  have hP_nonneg : ∀ a, 0 ≤ PowerSeries.coeff a
      (∏ i : Fin m, ∑ j ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ j) := fun a ↦ by
    by_cases ha : a ≤ ∑ i, (d i - 1)
    · exact (hpos a ha).le
    · rw [hzero a (not_le.1 ha)]
  have hinv_pos : ∀ b, 0 < PowerSeries.coeff b (invOneSubX ^ (n - m)) := fun b ↦ by
    rw [coeff_invOneSubX_pow]
    norm_cast
    exact Nat.choose_pos (by omega)
  have hterm : 0 < PowerSeries.coeff 0
      (∏ i : Fin m, ∑ j ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ j) *
      PowerSeries.coeff t (invOneSubX ^ (n - m)) := mul_pos hP0 (hinv_pos t)
  have hmem : ((0, t) : ℕ × ℕ) ∈ Finset.antidiagonal t := Finset.mem_antidiagonal.2 (zero_add t)
  exact lt_of_lt_of_le hterm <|
    Finset.single_le_sum
      (f := fun p : ℕ × ℕ ↦
        PowerSeries.coeff p.1
          (∏ i : Fin m, ∑ j ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ j) *
          PowerSeries.coeff p.2 (invOneSubX ^ (n - m)))
      (fun p _ ↦ mul_nonneg (hP_nonneg p.1) (hinv_pos p.2).le) hmem

/-- When `m ≤ n` and all `d_i > 0`, the positive truncation leaves `frobergRawSeries n d`
unchanged: `frobergSeries n d = frobergRawSeries n d`. -/
theorem frobergSeries_eq_raw_of_le {n m : ℕ} (hmn : m ≤ n) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) :
    frobergSeries n d = frobergRawSeries n d := by
  rcases hmn.lt_or_eq with hlt | rfl
  · exact posPart_eq_self_of_pos (coeff_frobergRawSeries_pos_of_lt hlt d hd)
  · ext t
    rw [frobergSeries, coeff_posPart,
      frobergRawSeries_eq_prod_geomSum_mul_invOneSubX le_rfl d, Nat.sub_self, pow_zero, mul_one]
    obtain ⟨hpos, hzero⟩ := coeff_prod_geomSum d hd
    by_cases ht : t ≤ ∑ i, (d i - 1)
    · split_ifs with hall
      · rfl
      · exact absurd (fun j hj ↦ hpos j (hj.trans ht)) hall
    · split_ifs with hall
      · exfalso
        linarith [hall t le_rfl, hzero t (not_le.1 ht)]
      · exact (hzero t (not_le.1 ht)).symm

/-- When `m + 1 ≤ n` and all `d_i > 0`, adding the `(m + 1)`-st degree multiplies `frobergSeries`
by `1 - z^{d_m}` without truncation. -/
theorem frobergSeries_succ_m_of_le {n m : ℕ} (hmn : m + 1 ≤ n) (d : Fin (m + 1) → ℕ)
    (hd : ∀ i, 0 < d i) :
    frobergSeries n d =
      (1 - PowerSeries.X ^ d (Fin.last m)) * frobergSeries n (fun i : Fin m ↦ d i.castSucc) := by
  rw [frobergSeries_eq_raw_of_le hmn d hd,
    frobergSeries_eq_raw_of_le (by omega) (fun i : Fin m ↦ d i.castSucc) (fun i ↦ hd i.castSucc),
    frobergRawSeries, frobergRawSeries, Fin.prod_univ_castSucc]
  ring

/-- When `m < n` and all `d_i > 0`, `(1 - z) * frobergSeries n d = frobergSeries (n - 1) d`. -/
theorem one_sub_X_mul_frobergSeries_of_lt {n m : ℕ} (hmn : m < n) (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) :
    (1 - PowerSeries.X) * frobergSeries n d = frobergSeries (n - 1) d := by
  rw [frobergSeries_eq_raw_of_le hmn.le d hd, frobergSeries_eq_raw_of_le (by omega) d hd,
    frobergRawSeries, frobergRawSeries]
  have hpow : invOneSubX ^ n = invOneSubX * invOneSubX ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hpow]
  calc (1 - PowerSeries.X) *
        ((∏ i : Fin m, (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) *
          (invOneSubX * invOneSubX ^ (n - 1)))
      = ((1 - PowerSeries.X) * invOneSubX) *
        ((∏ i : Fin m, (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) * invOneSubX ^ (n - 1)) := by
          ring
    _ = _ := by rw [one_sub_X_mul_invOneSubX, one_mul]

/-- When `n ≤ m`, `frobergRawSeries n d` vanishes at all sufficiently large degrees,
so `frobergSeries n d` has a finite first non-positive cutoff `k'`. -/
theorem exists_coeff_frobergRawSeries_le_zero_of_le {n m : ℕ} (hnm : n ≤ m) (d : Fin m → ℕ) :
    ∃ k, PowerSeries.coeff k (frobergRawSeries n d) ≤ 0 := by
  let d₁ : Fin n → ℕ := fun i ↦ d (Fin.castLE hnm i)
  let S₁ : Finset (Fin m) := Finset.univ.image (Fin.castLE hnm)
  have hprod_split : (∏ i : Fin m, (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) =
      (∏ i : Fin n, (1 - PowerSeries.X ^ d₁ i : PowerSeries ℤ)) *
        (∏ i ∈ S₁ᶜ, (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) := by
    rw [← Finset.prod_mul_prod_compl S₁]
    congr 1
    rw [Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hnm h)]
  have hfirst : (∏ i : Fin n, (1 - PowerSeries.X ^ d₁ i : PowerSeries ℤ)) * invOneSubX ^ n =
      ∏ i : Fin n, ∑ j ∈ Finset.range (d₁ i), (PowerSeries.X : PowerSeries ℤ) ^ j := by
    simpa [frobergRawSeries] using frobergRawSeries_eq_prod_geomSum_mul_invOneSubX le_rfl d₁
  have hraw : frobergRawSeries n d =
      (∏ i : Fin n, ∑ j ∈ Finset.range (d₁ i), (PowerSeries.X : PowerSeries ℤ) ^ j) *
        (∏ i ∈ S₁ᶜ, (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) := by
    rw [frobergRawSeries, hprod_split]
    calc ((∏ i : Fin n, (1 - PowerSeries.X ^ d₁ i : PowerSeries ℤ)) *
            ∏ i ∈ S₁ᶜ, (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) * invOneSubX ^ n
        = ((∏ i : Fin n, (1 - PowerSeries.X ^ d₁ i : PowerSeries ℤ)) * invOneSubX ^ n) *
            ∏ i ∈ S₁ᶜ, (1 - PowerSeries.X ^ d i : PowerSeries ℤ) := by ring
      _ = _ := by rw [hfirst]
  let φ : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
  let P₁ : Polynomial ℤ := ∏ i : Fin n, ∑ j ∈ Finset.range (d₁ i), Polynomial.X ^ j
  let P₂ : Polynomial ℤ := ∏ i ∈ S₁ᶜ, (1 - Polynomial.X ^ d i)
  have hcoe : frobergRawSeries n d = ((P₁ * P₂ : Polynomial ℤ) : PowerSeries ℤ) := by
    change frobergRawSeries n d = φ (P₁ * P₂)
    rw [hraw, map_mul]
    congr 1
    · simp [P₁, φ, map_prod, map_sum]
    · simp [P₂, φ, map_prod]
  refine ⟨(P₁ * P₂).natDegree + 1, ?_⟩
  rw [hcoe, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]

/-- When `n ≤ m`, `frobergSeries n d` has a finite cutoff `k'` where
`coeff t (frobergSeries n d) = 0` for all `t ≥ k'`. -/
theorem exists_frobergSeries_eq_zero_from_of_le {n m : ℕ} (hnm : n ≤ m) (d : Fin m → ℕ) :
    ∃ k', ∀ t ≥ k', PowerSeries.coeff t (frobergSeries n d) = 0 := by
  obtain ⟨k, hk⟩ := exists_coeff_frobergRawSeries_le_zero_of_le hnm d
  refine ⟨k, fun t hkt ↦ ?_⟩
  rw [frobergSeries, coeff_posPart]
  split_ifs with hall
  · exfalso; exact not_lt.2 hk (hall k hkt)
  · rfl

end PosPartAndFroberg

section GenericSequences

/-- The type of sequences `F = (f_1, …, f_m)` of homogeneous polynomials in `k[x_1, …, x_n]` of
degrees `d_1, …, d_m`. -/
abbrev HomogSeq (k : Type*) [CommSemiring k] (n : ℕ) {m : ℕ} (d : Fin m → ℕ) :=
  ∀ i : Fin m, MvPolynomial.homogeneousSubmodule (Fin n) k (d i)

/-- The finite index type of all monomial coefficients parametrizing `HomogSeq k n d`. -/
abbrev SeqCoordIdx (n : ℕ) {m : ℕ} (d : Fin m → ℕ) :=
  Σ i : Fin m, {a : Fin n →₀ ℕ // a.degree = d i}

/-- Extract the coordinate vector of a homogeneous polynomial sequence `F`. -/
def seqCoords {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    (F : HomogSeq k n d) (idx : SeqCoordIdx n d) : k :=
  (F idx.1 : MvPolynomial (Fin n) k).coeff idx.2.1

/-- Evaluation of `seqCoords` at a coordinate index returns the corresponding monomial
coefficient. -/
theorem seqCoords_apply {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    (F : HomogSeq k n d) (idx : SeqCoordIdx n d) :
    seqCoords F idx = (F idx.1 : MvPolynomial (Fin n) k).coeff idx.2.1 := by
  rfl

/-- Construct a homogeneous polynomial sequence from a coordinate vector. -/
noncomputable def seqOfCoords {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    (v : SeqCoordIdx n d → k) : HomogSeq k n d :=
  fun i ↦
    ⟨∑ a ∈ (monomialsOfDegree (Fin n) (d i)).attach,
        MvPolynomial.monomial a.1 (v ⟨i, ⟨a.1, mem_monomialsOfDegree.1 a.2⟩⟩),
      Submodule.sum_mem _ fun a _ ↦
        MvPolynomial.isHomogeneous_monomial _ (mem_monomialsOfDegree.1 a.2)⟩

/-- `seqCoords (seqOfCoords v) = v`. -/
@[simp]
theorem seqCoords_seqOfCoords {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    (v : SeqCoordIdx n d → k) : seqCoords (seqOfCoords v) = v := by
  funext ⟨i, ⟨a, ha⟩⟩
  simp only [seqCoords, seqOfCoords, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have ha_mem : ⟨a, mem_monomialsOfDegree.2 ha⟩ ∈ (monomialsOfDegree (Fin n) (d i)).attach :=
    Finset.mem_attach _ _
  rw [Finset.sum_eq_single ⟨a, mem_monomialsOfDegree.2 ha⟩]
  · simp
  · intro b _ hne
    have hval : b.1 ≠ a := fun h ↦ hne (Subtype.ext h)
    simp [hval]
  · intro h
    exact absurd ha_mem h

/-- The ideal `⟨F⟩ ⊆ k[x_1, …, x_n]` generated by a homogeneous sequence `F`. -/
noncomputable def seqIdeal {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    (F : HomogSeq k n d) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (Set.range fun i ↦ (F i : MvPolynomial (Fin n) k))

/-- The ideal `⟨F⟩` generated by a homogeneous sequence `F` is homogeneous. -/
theorem isHomogeneous_seqIdeal {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    (F : HomogSeq k n d) :
    (seqIdeal F).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨d i, (F i).2⟩

/-- Membership of `F i` in `seqIdeal F`. -/
theorem mem_seqIdeal {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    (F : HomogSeq k n d) (i : Fin m) :
    (F i : MvPolynomial (Fin n) k) ∈ seqIdeal F :=
  Ideal.subset_span ⟨i, rfl⟩

/-- `seqIdeal F` equals `Ideal.span (Set.range fun i ↦ (F i : MvPolynomial (Fin n) k))`. -/
theorem seqIdeal_eq_span {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    (F : HomogSeq k n d) :
    seqIdeal F = Ideal.span (Set.range fun i ↦ (F i : MvPolynomial (Fin n) k)) := by
  rfl

/-- A property `P` holds for a *generic sequence* of homogeneous polynomials of degrees `d`
(`main.tex:302-335`) if it holds on a nonempty (principal) Zariski-open subset of `HomogSeq k n d`,
i.e., outside the vanishing locus of some nonzero polynomial `Q` in the coefficients. -/
def HoldsGenerically {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    (P : HomogSeq k n d → Prop) : Prop :=
  ∃ Q : MvPolynomial (SeqCoordIdx n d) k, Q ≠ 0 ∧
    ∀ F : HomogSeq k n d, MvPolynomial.eval (seqCoords F) Q ≠ 0 → P F

/-- Characterization of `HoldsGenerically`. -/
theorem holdsGenerically_iff {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    {P : HomogSeq k n d → Prop} :
    HoldsGenerically P ↔
      ∃ Q : MvPolynomial (SeqCoordIdx n d) k, Q ≠ 0 ∧
        ∀ F : HomogSeq k n d, MvPolynomial.eval (seqCoords F) Q ≠ 0 → P F := by
  rfl

/-- Over an infinite field, any generic property is inhabited by at least one sequence `F`. -/
theorem HoldsGenerically.exists {k : Type*} [Field k] [Infinite k] {n m : ℕ} {d : Fin m → ℕ}
    {P : HomogSeq k n d → Prop} (hP : HoldsGenerically P) : ∃ F, P F := by
  obtain ⟨Q, hQ0, hQP⟩ := hP
  obtain ⟨v, hv⟩ := MvPolynomial.exists_eval_ne_zero hQ0
  refine ⟨seqOfCoords v, hQP (seqOfCoords v) ?_⟩
  simpa using hv

/-- Monotonicity of `HoldsGenerically`. -/
theorem HoldsGenerically.mono {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    {P P' : HomogSeq k n d → Prop} (hP : HoldsGenerically P) (himp : ∀ F, P F → P' F) :
    HoldsGenerically P' := by
  obtain ⟨Q, hQ0, hQP⟩ := hP
  exact ⟨Q, hQ0, fun F hF ↦ himp F (hQP F hF)⟩

/-- A property holding for all sequences holds generically. -/
theorem holdsGenerically_of_forall {k : Type*} [CommSemiring k] [Nontrivial k] {n m : ℕ}
    {d : Fin m → ℕ} {P : HomogSeq k n d → Prop} (h : ∀ F, P F) : HoldsGenerically P :=
  ⟨1, one_ne_zero, fun F _ ↦ h F⟩

/-- Over a field, the conjunction of two generic properties is generic. -/
theorem HoldsGenerically.and {k : Type*} [Field k] {n m : ℕ} {d : Fin m → ℕ}
    {P₁ P₂ : HomogSeq k n d → Prop} (h₁ : HoldsGenerically P₁) (h₂ : HoldsGenerically P₂) :
    HoldsGenerically (fun F ↦ P₁ F ∧ P₂ F) := by
  obtain ⟨Q₁, hQ₁, hP₁⟩ := h₁
  obtain ⟨Q₂, hQ₂, hP₂⟩ := h₂
  refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, fun F hF ↦ ?_⟩
  rw [map_mul] at hF
  exact ⟨hP₁ F (left_ne_zero_of_mul hF), hP₂ F (right_ne_zero_of_mul hF)⟩

/-- Over a field, a finite intersection of generic properties is generic. -/
theorem holdsGenerically_finset_all {k ι : Type*} [Field k] {n m : ℕ} {d : Fin m → ℕ}
    (s : Finset ι) {P : ι → HomogSeq k n d → Prop} (h : ∀ i ∈ s, HoldsGenerically (P i)) :
    HoldsGenerically (fun F ↦ ∀ i ∈ s, P i F) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact holdsGenerically_of_forall fun _ _ hmem ↦ (Finset.notMem_empty _ hmem).elim
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    refine (h1.and h2).mono fun F ⟨hFa, hFs⟩ i hi ↦ ?_
    rcases Finset.mem_insert.1 hi with rfl | his
    · exact hFa
    · exact hFs i his

/-- **Conjecture 1 (Moreno–Socías conjecture)** (`main.tex:310-312`, Pardue 2010 /
Moreno–Socías 1991): for every `n, m` and positive degrees `d_1, …, d_m`, a generic sequence
`F ⊆ k[x_1, …, x_n]` has a weakly reverse-lexicographic leading-term ideal under `degRevLex`. -/
def MorenoSociasConjecture (k : Type*) [Field k] : Prop :=
  ∀ (n m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) →
    HoldsGenerically (k := k) (n := n) (d := d) fun F ↦
      IsWeaklyRevLex
        (Ideal.span ((degRevLex (σ := Fin n)).leadingTerm ''
          (seqIdeal F : Set (MvPolynomial (Fin n) k))))

/-- Characterization of `MorenoSociasConjecture`. -/
theorem morenoSociasConjecture_iff (k : Type*) [Field k] :
    MorenoSociasConjecture k ↔
      ∀ (n m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) →
        HoldsGenerically (k := k) (n := n) (d := d) fun F ↦
          IsWeaklyRevLex
            (Ideal.span ((degRevLex (σ := Fin n)).leadingTerm ''
              (seqIdeal F : Set (MvPolynomial (Fin n) k)))) := by
  rfl

/-- **Conjecture 2 (Fröberg's Hilbert series conjecture)** (`main.tex:324-329`, Fröberg 1985 /
Pardue 2010): for every `n, m` and positive degrees `d_1, …, d_m`, a generic sequence
`F ⊆ k[x_1, …, x_n]` satisfies `H_{R/⟨F⟩}(z) = [∏_{i=1}^m (1 - z^{d_i}) / (1 - z)^n]`. -/
def FrobergConjecture (k : Type*) [Field k] : Prop :=
  ∀ (n m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) →
    HoldsGenerically (k := k) (n := n) (d := d) fun F ↦
      hilbertSeries (seqIdeal F) = frobergSeries n d

/-- Characterization of `FrobergConjecture`. -/
theorem frobergConjecture_iff (k : Type*) [Field k] :
    FrobergConjecture k ↔
      ∀ (n m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) →
        HoldsGenerically (k := k) (n := n) (d := d) fun F ↦
          hilbertSeries (seqIdeal F) = frobergSeries n d := by
  rfl

end GenericSequences

end Papers.arxiv_2505_10246
