module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25030.FiveDimRays

/-! # `n = 6` Hypermetric Ratios and Conjecture 1.9 for `n ≤ 5`

This module completes Section 1 of *Bounded ratios for Lorentzian matrices*
(`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`):

- **Dimension `n = 6` hypermetric bounded ratios**: `hypermetricRatio h` gives integral bounded
  ratios whenever `∑ i, h i = 1` (`hypermetricRatio_mem_boundedRatios`), specializing to the two
  new `6 × 6` hypermetric inequalities for `h₁ = (2, 1, 1, -1, -1, -1)` and
  `h₂ = (-2, -1, 1, 1, 1, 1)` (`hypermetric_six_h1_mem_boundedRatios`,
  `hypermetric_six_h2_mem_boundedRatios`, `hypermetric_six_h1_inequality`,
  `hypermetric_six_h2_inequality`).
- **Conjecture 1.9 reduction and `n ≤ 5` verification**:
  `NormalizedBoundedRatioAtMostTwoConjecture` reduces to primitive bounded ratios
  (`normalizedBoundedRatioAtMostTwoConjecture_iff_primitive`) and holds unconditionally for all
  `n ≤ 5` (`optimalReducedConst_le_two_of_le_five`, `optimalConst_le_two_pow_of_le_five`).
  (The v3 revision notes later counterexamples for general `n` in `[BaldiKummer]` and `[Zhou]`,
  while both the primitive-ray reduction and the `n ≤ 5` theorem remain valid.)

## Main declarations

- `hypermetricRatio`, `hypermetricRatioInt`, `hypermetricRatio_mem_boundedRatios`,
  `hypermetric_six_h1_mem_boundedRatios`, `hypermetric_six_h2_mem_boundedRatios`,
  `hypermetric_six_h1_inequality`, `hypermetric_six_h2_inequality`
- `optimalConst_triangularRatio_le_two`, `normalizedBoundedRatioAtMostTwoConjecture_iff_primitive`,
  `optimalReducedConst_le_two_of_le_five`, `optimalConst_le_two_pow_of_le_five`

## Source correspondence

- Section 1, hypermetric ratios (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`,
  lines 353–357, 431–435): `hypermetricRatio`, `hypermetricRatioInt`,
  `hypermetricRatio_mem_boundedRatios`, `hypermetric_six_h1_mem_boundedRatios`,
  `hypermetric_six_h2_mem_boundedRatios`, `hypermetric_six_h1_inequality`,
  `hypermetric_six_h2_inequality`.
- Section 1, Conjecture 1.9 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`, lines 524–539):
  `normalizedBoundedRatioAtMostTwoConjecture_iff_primitive`,
  `optimalReducedConst_le_two_of_le_five`, `optimalConst_le_two_pow_of_le_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25030

open Matrix Finset

/-! ### Dimension `n = 6`: Hypermetric Bounded Ratios -/

/-- The integral exponent vector `UpperIndex n → ℤ` associated to an integer vector `h : Fin n → ℤ`.
-/
def hypermetricRatioInt {n : ℕ} (h : Fin n → ℤ) (e : UpperIndex n) : ℤ :=
  if e.1.1 = e.1.2 then (h e.1.1 * (h e.1.1 - 1)) / 2 else h e.1.1 * h e.1.2

/-- The hypermetric bounded ratio vector associated to an integer vector `h : Fin n → ℤ`. -/
noncomputable def hypermetricRatio {n : ℕ} (h : Fin n → ℤ) : UpperIndex n → ℝ :=
  liftReducedRatio fun e ↦ (h e.1.1 : ℝ) * (h e.1.2 : ℝ)

private lemma hypermetricRatio_eq_cast {n : ℕ} (h : Fin n → ℤ)
    (hsum : ∑ i : Fin n, h i = 1) (e : UpperIndex n) :
    hypermetricRatio h e = (hypermetricRatioInt h e : ℝ) := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  by_cases heq : i = j
  · subst heq
    have hpair : (⟨(i, i), hij⟩ : UpperIndex n) = UpperIndex.ofPair i i :=
      (UpperIndex.ofPair_self i).symm
    rw [hypermetricRatio, hpair, liftReducedRatio_self]
    have hsum_er :
        (∑ k ∈ (Finset.univ.erase i).attach,
          (h (StrictUpperIndex.ofPair (Finset.ne_of_mem_erase k.2).symm).1.1 : ℝ) *
            (h (StrictUpperIndex.ofPair (Finset.ne_of_mem_erase k.2).symm).1.2 : ℝ)) =
          (h i : ℝ) * (1 - (h i : ℝ)) := by
      have hpart : ∑ k ∈ Finset.univ.erase i, (h k : ℝ) = 1 - (h i : ℝ) := by
        have h0 : ∑ k : Fin n, (h k : ℝ) = 1 := by exact_mod_cast hsum
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), h0]
      rw [← hpart, Finset.mul_sum, ← Finset.sum_attach (Finset.univ.erase i)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hik : i ≠ k.1 := (Finset.ne_of_mem_erase k.2).symm
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · simp [StrictUpperIndex.ofPair_of_lt hlt]
      · simp [StrictUpperIndex.ofPair_of_gt hgt, mul_comm]
    have heven : ∃ q : ℤ, h i * (h i - 1) = 2 * q := by
      rcases Int.even_or_odd (h i) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q * (h i - 1), by rw [hq]; ring⟩
      · exact ⟨h i * q, by rw [hq]; ring⟩
    obtain ⟨q, hq⟩ := heven
    have hdiv : (h i * (h i - 1)) / 2 = q := by rw [hq]; omega
    have hqR : (h i : ℝ) * ((h i : ℝ) - 1) = 2 * (q : ℝ) := by exact_mod_cast hq
    rw [hsum_er, hypermetricRatioInt, UpperIndex.ofPair_self, hdiv]
    simp only [↓reduceIte]
    linarith
  · have hlt : i < j := lt_of_le_of_ne hij heq
    rw [hypermetricRatio, show (⟨(i, j), hij⟩ : UpperIndex n) = ⟨(i, j), le_of_lt hlt⟩ from rfl,
      liftReducedRatio_of_lt _ hlt, hypermetricRatioInt]
    simp only [heq, ↓reduceIte]
    push_cast
    rfl

/-- When `∑ i, h i = 1`, `hypermetricRatio h` is integral and belongs to `BR(𝕃_n^+)`. -/
theorem hypermetricRatio_mem_boundedRatios {n : ℕ} (h : Fin n → ℤ)
    (hsum : ∑ i : Fin n, h i = 1) :
    hypermetricRatio h ∈ boundedRatios (posLorentzianSet n) ∧
      IsIntegralRatio (hypermetricRatio h) := by
  refine ⟨?_, ?_⟩
  · rw [hypermetricRatio, liftReducedRatio_mem_boundedRatios_iff (posLorentzianSet_pos n)
      (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp)]
    exact hypermetric_int_mem_reducedBoundedRatios h hsum
  · exact fun e ↦ ⟨hypermetricRatioInt h e, hypermetricRatio_eq_cast h hsum e⟩

/-- First `n = 6` hypermetric bounded ratio from Section 1 (`h₁ = (2, 1, 1, -1, -1, -1)`). -/
theorem hypermetric_six_h1_mem_boundedRatios :
    let h₁ : Fin 6 → ℤ := ![2, 1, 1, -1, -1, -1]
    hypermetricRatio h₁ ∈ boundedRatios (posLorentzianSet 6) ∧
      IsIntegralRatio (hypermetricRatio h₁) :=
  hypermetricRatio_mem_boundedRatios ![2, 1, 1, -1, -1, -1] (by decide)

/-- Second `n = 6` hypermetric bounded ratio from Section 1 (`h₂ = (-2, -1, 1, 1, 1, 1)`). -/
theorem hypermetric_six_h2_mem_boundedRatios :
    let h₂ : Fin 6 → ℤ := ![-2, -1, 1, 1, 1, 1]
    hypermetricRatio h₂ ∈ boundedRatios (posLorentzianSet 6) ∧
      IsIntegralRatio (hypermetricRatio h₂) :=
  hypermetricRatio_mem_boundedRatios ![-2, -1, 1, 1, 1, 1] (by decide)

private lemma prod_upperIndex_six (f : UpperIndex 6 → ℝ) :
    (∏ e : UpperIndex 6, f e) =
      ∏ i : Fin 6, ∏ j : Fin 6, if h : i ≤ j then f ⟨(i, j), h⟩ else 1 := by
  classical
  have h1 :
      (∏ e : UpperIndex 6, f e) =
        ∏ p ∈ Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1 ≤ p.2,
          if h : p.1 ≤ p.2 then f ⟨p, h⟩ else 1 := by
    calc (∏ e : UpperIndex 6, f e)
        = ∏ e : UpperIndex 6, if h : e.1.1 ≤ e.1.2 then f ⟨e.1, h⟩ else 1 :=
            Finset.prod_congr rfl fun e _ ↦ by
              split_ifs with h
              · rfl
              · exact absurd e.2 h
      _ = ∏ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 ≤ p.2),
            if h : p.1 ≤ p.2 then f ⟨p, h⟩ else 1 :=
            (Finset.prod_subtype
              (Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1 ≤ p.2)
              (fun p ↦ by simp)
              (fun p : Fin 6 × Fin 6 ↦ if h : p.1 ≤ p.2 then f ⟨p, h⟩ else 1)).symm
  rw [h1]
  have h2 :
      (∏ p ∈ Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1 ≤ p.2,
          if h : p.1 ≤ p.2 then f ⟨p, h⟩ else 1) =
        ∏ p : Fin 6 × Fin 6, if h : p.1 ≤ p.2 then f ⟨p, h⟩ else 1 := by
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p _ hnot ↦ ?_
    have hnot_le : ¬ p.1 ≤ p.2 := by
      simpa [Finset.mem_filter] using hnot
    simp [hnot_le]
  rw [h2, Fintype.prod_prod_type]

/-- Explicit multiplicative inequality on `𝕃_6` corresponding to `h₁ = (2, 1, 1, -1, -1, -1)`
(`arXiv:2510.25030`, Section 1). -/
theorem hypermetric_six_h1_inequality :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ lorentzianSet 6,
      p 0 0 * p 0 1 ^ 2 * p 0 2 ^ 2 * p 1 2 * p 3 3 * p 3 4 * p 3 5 *
        p 4 4 * p 4 5 * p 5 5 ≤
      c * (p 0 3 ^ 2 * p 0 4 ^ 2 * p 0 5 ^ 2 * p 1 3 * p 1 4 * p 1 5 *
        p 2 3 * p 2 4 * p 2 5) := by
  let h₁ : Fin 6 → ℤ := ![2, 1, 1, -1, -1, -1]
  have hsum : ∑ i : Fin 6, h₁ i = 1 := by decide
  obtain ⟨c, hc, hbound⟩ := hypermetric_six_h1_mem_boundedRatios.1
  refine ⟨c, hc, fun p hp ↦ ?_⟩
  have hbound' : ∀ q ∈ posLorentzianSet 6,
      ratioMonomial q (fun e ↦ (hypermetricRatioInt h₁ e : ℝ)) ≤ c := fun q hq ↦ by
    have hcast : (fun e : UpperIndex 6 ↦ (hypermetricRatioInt h₁ e : ℝ)) = hypermetricRatio h₁ :=
      funext fun e ↦ (hypermetricRatio_eq_cast h₁ hsum e).symm
    rw [hcast]
    exact hbound q hq
  have hcl := cleared_inequality_of_mem_boundedRatios (hypermetricRatioInt h₁) hbound' hp
  rw [prod_upperIndex_six, prod_upperIndex_six] at hcl
  have hv0 : h₁ 0 = 2 := rfl
  have hv1 : h₁ 1 = 1 := rfl
  have hv2 : h₁ 2 = 1 := rfl
  have hv3 : h₁ 3 = -1 := rfl
  have hv4 : h₁ 4 = -1 := rfl
  have hv5 : h₁ 5 = -1 := rfl
  simp only [Fin.prod_univ_six, Fin.isValue, hypermetricRatioInt,
    hv0, hv1, hv2, hv3, hv4, hv5] at hcl
  norm_num at hcl
  linarith

/-- Explicit multiplicative inequality on `𝕃_6` corresponding to `h₂ = (-2, -1, 1, 1, 1, 1)`
(`arXiv:2510.25030`, Section 1). -/
theorem hypermetric_six_h2_inequality :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ lorentzianSet 6,
      p 0 0 ^ 3 * p 0 1 ^ 2 * p 1 1 * p 2 3 * p 2 4 * p 2 5 *
        p 3 4 * p 3 5 * p 4 5 ≤
      c * (p 0 2 ^ 2 * p 0 3 ^ 2 * p 0 4 ^ 2 * p 0 5 ^ 2 *
        p 1 2 * p 1 3 * p 1 4 * p 1 5) := by
  let h₂ : Fin 6 → ℤ := ![-2, -1, 1, 1, 1, 1]
  have hsum : ∑ i : Fin 6, h₂ i = 1 := by decide
  obtain ⟨c, hc, hbound⟩ := hypermetric_six_h2_mem_boundedRatios.1
  refine ⟨c, hc, fun p hp ↦ ?_⟩
  have hbound' : ∀ q ∈ posLorentzianSet 6,
      ratioMonomial q (fun e ↦ (hypermetricRatioInt h₂ e : ℝ)) ≤ c := fun q hq ↦ by
    have hcast : (fun e : UpperIndex 6 ↦ (hypermetricRatioInt h₂ e : ℝ)) = hypermetricRatio h₂ :=
      funext fun e ↦ (hypermetricRatio_eq_cast h₂ hsum e).symm
    rw [hcast]
    exact hbound q hq
  have hcl := cleared_inequality_of_mem_boundedRatios (hypermetricRatioInt h₂) hbound' hp
  rw [prod_upperIndex_six, prod_upperIndex_six] at hcl
  have hv0 : h₂ 0 = -2 := rfl
  have hv1 : h₂ 1 = -1 := rfl
  have hv2 : h₂ 2 = 1 := rfl
  have hv3 : h₂ 3 = 1 := rfl
  have hv4 : h₂ 4 = 1 := rfl
  have hv5 : h₂ 5 = 1 := rfl
  simp only [Fin.prod_univ_six, Fin.isValue, hypermetricRatioInt,
    hv0, hv1, hv2, hv3, hv4, hv5] at hcl
  norm_num at hcl
  linarith

/-! ### Reduction of Conjecture 1.9 and Verification for `n ≤ 5` -/

/-- Every triangular ratio `α^{ij|k}` in any dimension has optimal bounding constant at most `2`
on `𝕃_n^+`. -/
theorem optimalConst_triangularRatio_le_two {n : ℕ} (i j k : Fin n) :
    optimalConst (posLorentzianSet n) (triangularRatio i j k) ≤ 2 := by
  by_cases hik : i = k
  · subst hik
    have h0 : triangularRatio i j i = 0 := by
      ext e
      have hs := congrFun (basisVec_symm j i) e
      simp only [triangularRatio_def, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      linarith
    rw [h0]
    have hmem : (0 : UpperIndex n → ℝ) ∈ boundedRatios (posLorentzianSet n) :=
      (boundedRatiosCone (posLorentzianSet n) (posLorentzianSet_pos n)).zero_mem
    have hle1 : optimalConst (posLorentzianSet n) 0 ≤ 1 :=
      (optimalConst_le_iff hmem zero_lt_one).mpr fun p hp ↦ by simp
    linarith
  · by_cases hjk : j = k
    · subst hjk
      rw [triangularRatio_self_right i j]
      have hmem : (0 : UpperIndex n → ℝ) ∈ boundedRatios (posLorentzianSet n) :=
        (boundedRatiosCone (posLorentzianSet n) (posLorentzianSet_pos n)).zero_mem
      have hle1 : optimalConst (posLorentzianSet n) 0 ≤ 1 :=
        (optimalConst_le_iff hmem zero_lt_one).mpr fun p hp ↦ by simp
      linarith
    · by_cases hij : i = j
      · subst hij
        rw [triangularRatio_self_left i k, optimalConst_afRatio_eq_one hik]
        norm_num
      · have hmem := triangularRatio_mem_boundedRatios i j k
        refine (optimalConst_le_iff hmem zero_lt_two).mpr fun p hp ↦ ?_
        have hpos := hp.2
        have hne_ij_kk : UpperIndex.ofPair i j ≠ UpperIndex.ofPair k k := fun h ↦ by
          rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hik h1
        have hne_ij_ik : UpperIndex.ofPair i j ≠ UpperIndex.ofPair i k := fun h ↦ by
          rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hjk h2
          · exact hik h1
        have hne_ij_jk : UpperIndex.ofPair i j ≠ UpperIndex.ofPair j k := fun h ↦ by
          rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hij h1
          · exact hik h1
        have hne_kk_ik : UpperIndex.ofPair k k ≠ UpperIndex.ofPair i k := fun h ↦ by
          rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hik h1.symm
          · exact hik h2.symm
        have hne_kk_jk : UpperIndex.ofPair k k ≠ UpperIndex.ofPair j k := fun h ↦ by
          rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hjk h1.symm
          · exact hjk h2.symm
        have hne_ik_jk : UpperIndex.ofPair i k ≠ UpperIndex.ofPair j k := fun h ↦ by
          rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hij h1
          · exact hik h1
        let S : Finset (UpperIndex n) :=
          {UpperIndex.ofPair i j, UpperIndex.ofPair k k,
           UpperIndex.ofPair i k, UpperIndex.ofPair j k}
        have hrest : ∀ e ∈ Finset.univ, e ∉ S →
            (p e.1.1 e.1.2) ^ (triangularRatio i j k e) = 1 := fun e _ he ↦ by
          have ha : e ≠ UpperIndex.ofPair i j := fun h ↦ he (by simp [S, h])
          have hb : e ≠ UpperIndex.ofPair k k := fun h ↦ he (by simp [S, h])
          have hc : e ≠ UpperIndex.ofPair i k := fun h ↦ he (by simp [S, h])
          have hd : e ≠ UpperIndex.ofPair j k := fun h ↦ he (by simp [S, h])
          have h0 : triangularRatio i j k e = 0 := by
            simp only [triangularRatio_def, Pi.sub_apply, Pi.add_apply, basisVec_apply,
              ha, hb, hc, hd, ↓reduceIte]
            norm_num
          rw [h0, Real.rpow_zero]
        have hs1 : UpperIndex.ofPair i j ∉ ({UpperIndex.ofPair k k, UpperIndex.ofPair i k,
            UpperIndex.ofPair j k} : Finset (UpperIndex n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_ij_kk, hne_ij_ik, hne_ij_jk⟩
        have hs2 : UpperIndex.ofPair k k ∉ ({UpperIndex.ofPair i k,
            UpperIndex.ofPair j k} : Finset (UpperIndex n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_kk_ik, hne_kk_jk⟩
        have hs3 : UpperIndex.ofPair i k ∉ ({UpperIndex.ofPair j k} :
            Finset (UpperIndex n)) := by
          simp only [Finset.mem_singleton]
          exact hne_ik_jk
        have hprod_eq : ratioMonomial p (triangularRatio i j k) =
            (p i j * p k k) / (p i k * p j k) := by
          rw [ratioMonomial_def, ← Finset.prod_subset (Finset.subset_univ S) hrest,
            Finset.prod_insert hs1, Finset.prod_insert hs2, Finset.prod_insert hs3,
            Finset.prod_singleton]
          have h1 : triangularRatio i j k (UpperIndex.ofPair i j) = 1 := by
            rw [triangularRatio_def, Pi.sub_apply, Pi.sub_apply, Pi.add_apply,
              basisVec_apply, basisVec_apply, basisVec_apply, basisVec_apply,
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ij_kk),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ij_ik),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ij_jk)]
            norm_num
          have h2 : triangularRatio i j k (UpperIndex.ofPair k k) = 1 := by
            rw [triangularRatio_def, Pi.sub_apply, Pi.sub_apply, Pi.add_apply,
              basisVec_apply, basisVec_apply, basisVec_apply, basisVec_apply,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ij_kk.symm),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_kk_ik),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_kk_jk)]
            norm_num
          have h3 : triangularRatio i j k (UpperIndex.ofPair i k) = -1 := by
            rw [triangularRatio_def, Pi.sub_apply, Pi.sub_apply, Pi.add_apply,
              basisVec_apply, basisVec_apply, basisVec_apply, basisVec_apply,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ij_ik.symm),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_kk_ik.symm),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ik_jk)]
            norm_num
          have h4 : triangularRatio i j k (UpperIndex.ofPair j k) = -1 := by
            rw [triangularRatio_def, Pi.sub_apply, Pi.sub_apply, Pi.add_apply,
              basisVec_apply, basisVec_apply, basisVec_apply, basisVec_apply,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ij_jk.symm),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_kk_jk.symm),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ik_jk.symm),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            norm_num
          rw [h1, h2, h3, h4, Real.rpow_one, Real.rpow_one, Real.rpow_neg_one, Real.rpow_neg_one,
            UpperIndex.ofPair_self]
          have h_ent : ∀ a b : Fin n,
              p (UpperIndex.ofPair a b).1.1 (UpperIndex.ofPair a b).1.2 = p a b := fun a b ↦ by
            by_cases hab : a ≤ b
            · rw [UpperIndex.ofPair_of_le hab]
            · rw [UpperIndex.ofPair_of_gt (lt_of_not_ge hab), hp.1.isSymm.apply b a]
          dsimp only
          rw [h_ent i j, h_ent i k, h_ent j k, div_eq_mul_inv, mul_inv]
          ring
        rw [hprod_eq]
        have hdet := ((hp.1.submatrix ![i, j, k]).zeroDiagOn {0, 1}).three_by_three_det_nonneg
        rw [Matrix.det_fin_three] at hdet
        simp only [Matrix.of_apply, Finset.mem_insert, Finset.mem_singleton, submatrix_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue] at hdet
        norm_num at hdet
        have hji : p j i = p i j := hp.1.isSymm.apply i j
        have hki : p k i = p i k := hp.1.isSymm.apply i k
        have hkj : p k j = p j k := hp.1.isSymm.apply j k
        rw [hji, hki, hkj] at hdet
        have hdet' : p i j * (2 * p i k * p j k - p i j * p k k) ≥ 0 := by linarith
        have hle_mul : p i j * p k k ≤ 2 * (p i k * p j k) := by
          nlinarith [hpos i j]
        exact (div_le_iff₀ (mul_pos (hpos i k) (hpos j k))).mpr hle_mul

private lemma reducedMonomial_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (v : ι → StrictUpperIndex n → ℝ)
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : ∀ i j, 0 < p i j) :
    reducedMonomial p (∑ g ∈ s, w g • v g) =
      ∏ g ∈ s, (reducedMonomial p (v g)) ^ (w g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      reducedMonomial_add hp, reducedMonomial_smul hp, ih]

private lemma optimalReducedConst_finset_convex_le {n : ℕ} {ι : Type*} (G : Finset ι)
    (t : ι → ℝ) (v : ι → StrictUpperIndex n → ℝ) (ht_nn : ∀ g ∈ G, 0 ≤ t g)
    (ht_sum : ∑ g ∈ G, t g = 1)
    (hv_mem : ∀ g ∈ G, v g ∈ reducedBoundedRatios (posLorentzianSet n))
    (hv_le : ∀ g ∈ G, optimalReducedConst (posLorentzianSet n) (v g) ≤ 2) :
    optimalReducedConst (posLorentzianSet n) (∑ g ∈ G, t g • v g) ≤ 2 := by
  classical
  have hsum_mem : (∑ g ∈ G, t g • v g) ∈ reducedBoundedRatios (posLorentzianSet n) :=
    Submodule.sum_mem (reducedBoundedRatiosCone (posLorentzianSet n) (posLorentzianSet_pos n))
      fun g hg ↦ (reducedBoundedRatiosCone (posLorentzianSet n) (posLorentzianSet_pos n)).smul_mem
        (ht_nn g hg) (hv_mem g hg)
  rw [optimalReducedConst_le_iff hsum_mem zero_lt_two]
  intro p hp hdiag
  rw [reducedMonomial_finset_sum G t v (posLorentzianSet_pos n p hp)]
  calc ∏ g ∈ G, (reducedMonomial p (v g)) ^ (t g)
      ≤ ∏ g ∈ G, (2 : ℝ) ^ (t g) := by
        have hle_pt : ∀ g ∈ G, (reducedMonomial p (v g)) ^ (t g) ≤ (2 : ℝ) ^ (t g) :=
          fun g hg ↦ Real.rpow_le_rpow
            (le_of_lt (reducedMonomial_pos (posLorentzianSet_pos n p hp) _))
            (le_trans (reducedMonomial_le_optimalReducedConst (hv_mem g hg) hp hdiag) (hv_le g hg))
            (ht_nn g hg)
        clear ht_nn ht_sum hv_mem hv_le hsum_mem hdiag
        induction G using Finset.induction_on with
        | empty => simp
        | insert a G ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hle_pt a (Finset.mem_insert_self a G))
            (ih fun g hg ↦ hle_pt g (Finset.mem_insert_of_mem hg))
            (Finset.prod_nonneg fun g _ ↦
              Real.rpow_nonneg (le_of_lt (reducedMonomial_pos (posLorentzianSet_pos n p hp) _)) _)
            (Real.rpow_nonneg zero_le_two _)
    _ = (2 : ℝ) ^ (∑ g ∈ G, t g) := by
        clear ht_nn ht_sum hv_mem hv_le hsum_mem p hp hdiag
        induction G using Finset.induction_on with
        | empty => simp
        | insert a G ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add zero_lt_two]
    _ = 2 := by rw [ht_sum, Real.rpow_one]

private lemma normalizedBoundedRatioAtMostTwo_of_hull_generators {n : ℕ}
    (S : Set (UpperIndex n → ℝ))
    (hcone : boundedRatios (posLorentzianSet n) =
      (PointedCone.hull ℝ S : Set (UpperIndex n → ℝ)))
    (hgen : ∀ g ∈ S, g ∈ boundedRatios (posLorentzianSet n) ∧
      optimalConst (posLorentzianSet n) g ≤ (2 : ℝ) ^ (∑ i : Fin n, g (UpperIndex.ofPair i i))) :
    ∀ β : StrictUpperIndex n → ℝ,
      IsNormalizedReducedRatio β → optimalReducedConst (posLorentzianSet n) β ≤ 2 := by
  classical
  intro β hβ
  rw [isNormalizedReducedRatio_iff] at hβ
  have hlift_mem : liftReducedRatio β ∈ boundedRatios (posLorentzianSet n) :=
    (liftReducedRatio_mem_boundedRatios_iff (posLorentzianSet_pos n)
      (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp) β).mpr hβ.1
  rw [hcone, SetLike.mem_coe, PointedCone.mem_hull_set] at hlift_mem
  obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := hlift_mem
  let F₀ : Finset (UpperIndex n → ℝ) := c.support.filter fun g ↦ offDiagProj g ≠ 0
  have hF₀_mem : ∀ g ∈ F₀, g ∈ boundedRatios (posLorentzianSet n) := fun g hg ↦
    (hgen g (hc_supp (Finset.mem_filter.mp hg).1)).1
  let sg : (UpperIndex n → ℝ) → ℝ := fun g ↦ ∑ i : Fin n, g (UpperIndex.ofPair i i)
  have hF₀_sg_pos : ∀ g ∈ F₀, 0 < sg g := fun g hg ↦ by
    refine diag_sum_pos_of_mem_boundedRatios_ne_zero (hF₀_mem g hg) fun h0 ↦ ?_
    exact (Finset.mem_filter.mp hg).2 (by ext e; simp [offDiagProj_apply, h0])
  have hoff_β : β = ∑ g ∈ F₀, (c g : ℝ) • offDiagProj g := by
    have h1 : β = offDiagProj (Finsupp.sum c fun g r ↦ r • g) := by
      rw [hc_sum, offDiagProj_liftReducedRatio]
    ext e
    rw [h1, Finsupp.sum]
    simp only [offDiagProj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hnot ↦ ?_
    have h0 : offDiagProj g = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hg, hne⟩)
    have h0e : g ⟨e.1, le_of_lt e.2⟩ = 0 := by
      have he0 := congrFun h0 e
      rwa [offDiagProj_apply, Pi.zero_apply] at he0
    rw [h0e, mul_zero]
  let t : (UpperIndex n → ℝ) → ℝ := fun g ↦ (c g : ℝ) * sg g
  let v : (UpperIndex n → ℝ) → StrictUpperIndex n → ℝ := fun g ↦ (sg g)⁻¹ • offDiagProj g
  have hβ_sum : β = ∑ g ∈ F₀, t g • v g := by
    rw [hoff_β]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    dsimp only [t, v]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt (hF₀_sg_pos g hg)), mul_one]
  have ht_nn : ∀ g ∈ F₀, 0 ≤ t g := fun g hg ↦
    mul_nonneg (hc_nn g) (le_of_lt (hF₀_sg_pos g hg))
  have ht_sum : ∑ g ∈ F₀, t g = 1 := by
    have hsg_eq : ∀ g ∈ F₀, sg g = - ∑ e : StrictUpperIndex n, offDiagProj g e := fun g hg ↦
      diag_sum_eq_neg_sum_offDiagProj (hF₀_mem g hg)
    calc ∑ g ∈ F₀, (c g : ℝ) * sg g
        = ∑ g ∈ F₀, (c g : ℝ) * (- ∑ e : StrictUpperIndex n, offDiagProj g e) :=
            Finset.sum_congr rfl fun g hg ↦ by rw [hsg_eq g hg]
      _ = - ∑ g ∈ F₀, ∑ e : StrictUpperIndex n, (c g : ℝ) * offDiagProj g e := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [← Finset.mul_sum]
            ring
      _ = - ∑ e : StrictUpperIndex n, β e := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [hoff_β]
            simp [Finset.sum_apply, smul_eq_mul]
      _ = 1 := by rw [hβ.2]; ring
  have hv_mem : ∀ g ∈ F₀, v g ∈ reducedBoundedRatios (posLorentzianSet n) := fun g hg ↦ by
    have hbal := balancing_of_mem_boundedRatios (posLorentzianSet_nonempty_cone n)
      (posLorentzianSet_pos n) (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp)
      (hF₀_mem g hg)
    have hoff_mem : offDiagProj g ∈ reducedBoundedRatios (posLorentzianSet n) :=
      (liftReducedRatio_mem_boundedRatios_iff (posLorentzianSet_pos n)
        (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp) _).mp
        ((liftReducedRatio_offDiagProj hbal).symm ▸ hF₀_mem g hg)
    exact (reducedBoundedRatiosCone (posLorentzianSet n) (posLorentzianSet_pos n)).smul_mem
      (inv_nonneg.mpr (le_of_lt (hF₀_sg_pos g hg))) hoff_mem
  have hv_le : ∀ g ∈ F₀, optimalReducedConst (posLorentzianSet n) (v g) ≤ 2 := fun g hg ↦ by
    have hbal := balancing_of_mem_boundedRatios (posLorentzianSet_nonempty_cone n)
      (posLorentzianSet_pos n) (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp)
      (hF₀_mem g hg)
    have hoff_mem : offDiagProj g ∈ reducedBoundedRatios (posLorentzianSet n) :=
      (liftReducedRatio_mem_boundedRatios_iff (posLorentzianSet_pos n)
        (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp) _).mp
        ((liftReducedRatio_offDiagProj hbal).symm ▸ hF₀_mem g hg)
    have hopt_eq : optimalReducedConst (posLorentzianSet n) (offDiagProj g) =
        optimalConst (posLorentzianSet n) g :=
      (optimalConst_eq_optimalReducedConst_offDiagProj (posLorentzianSet_nonempty_cone n)
        (posLorentzianSet_pos n) (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp)
        (hF₀_mem g hg)).symm
    have hpos_opt : 0 < optimalReducedConst (posLorentzianSet n) (offDiagProj g) :=
      optimalReducedConst_pos (posLorentzianSet_norm_nonempty_cone n)
        (posLorentzianSet_pos n) hoff_mem
    have hs_pos : 0 < sg g := hF₀_sg_pos g hg
    have hgen_g := (hgen g (hc_supp (Finset.mem_filter.mp hg).1)).2
    rw [optimalReducedConst_smul (posLorentzianSet_norm_nonempty_cone n)
      (posLorentzianSet_pos n) hoff_mem (inv_pos.mpr hs_pos), hopt_eq]
    calc (optimalConst (posLorentzianSet n) g) ^ (sg g)⁻¹
        ≤ ((2 : ℝ) ^ sg g) ^ (sg g)⁻¹ :=
            Real.rpow_le_rpow (le_of_lt (hopt_eq ▸ hpos_opt)) hgen_g
              (inv_nonneg.mpr (le_of_lt hs_pos))
      _ = 2 := by
            rw [← Real.rpow_mul zero_le_two, mul_inv_cancel₀ (ne_of_gt hs_pos), Real.rpow_one]
  rw [hβ_sum]
  exact optimalReducedConst_finset_convex_le F₀ t v ht_nn ht_sum hv_mem hv_le

/-- Equivalence between Conjecture 1.9 (`NormalizedBoundedRatioAtMostTwoConjecture`) and its
formulation over all primitive bounded ratios `α` (`arXiv:2510.25030`, Section 1):
`f_{𝕃_n^+}(α) ≤ 2^{∑_i α_{ii}}`. -/
theorem normalizedBoundedRatioAtMostTwoConjecture_iff_primitive :
    NormalizedBoundedRatioAtMostTwoConjecture ↔
      ∀ (n : ℕ) (α : UpperIndex n → ℝ), IsPrimitiveRatio (posLorentzianSet n) α →
        optimalConst (posLorentzianSet n) α ≤
          (2 : ℝ) ^ (∑ i : Fin n, α (UpperIndex.ofPair i i)) := by
  rw [normalizedBoundedRatioAtMostTwoConjecture_iff]
  constructor
  · intro hconj n α hprim
    have hα_mem := hprim.1
    obtain ⟨m, hm1, hm_eq⟩ := one_le_diag_sum_nat_of_integral hα_mem hprim.2.1 hprim.2.2.1
    let sg : ℝ := ∑ i : Fin n, α (UpperIndex.ofPair i i)
    have hsg_pos : 0 < sg := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hbal := balancing_of_mem_boundedRatios (posLorentzianSet_nonempty_cone n)
      (posLorentzianSet_pos n) (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp) hα_mem
    have hoff_mem : offDiagProj α ∈ reducedBoundedRatios (posLorentzianSet n) :=
      (liftReducedRatio_mem_boundedRatios_iff (posLorentzianSet_pos n)
        (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp) _).mp
        ((liftReducedRatio_offDiagProj hbal).symm ▸ hα_mem)
    let β : StrictUpperIndex n → ℝ := sg⁻¹ • offDiagProj α
    have hβ_norm : IsNormalizedReducedRatio β := by
      rw [isNormalizedReducedRatio_iff]
      refine ⟨(reducedBoundedRatiosCone (posLorentzianSet n) (posLorentzianSet_pos n)).smul_mem
          (inv_nonneg.mpr (le_of_lt hsg_pos)) hoff_mem, ?_⟩
      have hneg_sum : ∑ e : StrictUpperIndex n, offDiagProj α e = -sg := by
        have hd := diag_sum_eq_neg_sum_offDiagProj hα_mem
        dsimp only [sg]
        linarith
      simp only [β, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hneg_sum]
      rw [mul_neg, inv_mul_cancel₀ (ne_of_gt hsg_pos)]
    have hβ_le := hconj n β hβ_norm
    have hoff_eq : offDiagProj α = sg • β := by
      dsimp only [β]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hsg_pos), one_smul]
    have hβ_mem : β ∈ reducedBoundedRatios (posLorentzianSet n) :=
      (isNormalizedReducedRatio_iff.mp hβ_norm).1
    have hβ_pos : 0 < optimalReducedConst (posLorentzianSet n) β :=
      optimalReducedConst_pos (posLorentzianSet_norm_nonempty_cone n)
        (posLorentzianSet_pos n) hβ_mem
    rw [optimalConst_eq_optimalReducedConst_offDiagProj (posLorentzianSet_nonempty_cone n)
      (posLorentzianSet_pos n) (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp) hα_mem,
      hoff_eq, optimalReducedConst_smul (posLorentzianSet_norm_nonempty_cone n)
        (posLorentzianSet_pos n) hβ_mem hsg_pos]
    exact Real.rpow_le_rpow (le_of_lt hβ_pos) hβ_le (le_of_lt hsg_pos)
  · intro hprim n β hβ
    exact normalizedBoundedRatioAtMostTwo_of_hull_generators
      { α : UpperIndex n → ℝ | IsPrimitiveRatio (posLorentzianSet n) α }
      (boundedRatios_posLorentzian_eq_hull_primitive n)
      (fun g hg ↦ ⟨hg.1, hprim n g hg⟩) β hβ

/-- Verification of Conjecture 1.9 for all `n ≤ 5` (`arXiv:2510.25030`, Section 1):
every normalized reduced bounded ratio on `𝕃_n^+` (`n ≤ 5`) has optimal bounding constant at
most `2`. -/
theorem optimalReducedConst_le_two_of_le_five {n : ℕ} (hn : n ≤ 5)
    {β : StrictUpperIndex n → ℝ} (hβ : IsNormalizedReducedRatio β) :
    optimalReducedConst (posLorentzianSet n) β ≤ 2 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    have hsum := (isNormalizedReducedRatio_iff.mp hβ).2
    have : IsEmpty (StrictUpperIndex 0) := ⟨fun ⟨⟨i, _⟩, _⟩ ↦ Fin.elim0 i⟩
    rw [Fintype.sum_empty] at hsum
    norm_num at hsum
  · exfalso
    have hsum := (isNormalizedReducedRatio_iff.mp hβ).2
    have : IsEmpty (StrictUpperIndex 1) := ⟨fun ⟨⟨i, j⟩, h⟩ ↦ by
      fin_cases i; fin_cases j; exact lt_irrefl 0 h⟩
    rw [Fintype.sum_empty] at hsum
    norm_num at hsum
  · refine normalizedBoundedRatioAtMostTwo_of_hull_generators { afRatio (0 : Fin 2) 1 }
      boundedRatios_posLorentzian_two ?_ β hβ
    rintro g rfl
    refine ⟨afRatio_mem_boundedRatios 0 1, ?_⟩
    rw [optimalConst_afRatio_two, Fin.sum_univ_two]
    simp [afRatio_def, basisVec_apply]
    norm_num
  · refine normalizedBoundedRatioAtMostTwo_of_hull_generators
      { triangularRatio (1 : Fin 3) 2 0, triangularRatio 0 2 1, triangularRatio 0 1 2 }
      boundedRatios_posLorentzian_three ?_ β hβ
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · refine ⟨triangularRatio_mem_boundedRatios 1 2 0, ?_⟩
      rw [optimalConst_triangularRatio_three_of_distinct (by decide) (by decide) (by decide),
        Fin.sum_univ_three]
      simp [triangularRatio_def, basisVec_apply]
    · refine ⟨triangularRatio_mem_boundedRatios 0 2 1, ?_⟩
      rw [optimalConst_triangularRatio_three_of_distinct (by decide) (by decide) (by decide),
        Fin.sum_univ_three]
      simp [triangularRatio_def, basisVec_apply]
    · refine ⟨triangularRatio_mem_boundedRatios 0 1 2, ?_⟩
      rw [optimalConst_triangularRatio_three_of_distinct (by decide) (by decide) (by decide),
        Fin.sum_univ_three]
      simp [triangularRatio_def, basisVec_apply]
  · refine normalizedBoundedRatioAtMostTwo_of_hull_generators _
      boundedRatios_posLorentzian_four_eq_distinct_cone ?_ β hβ
    rintro g ⟨i, j, k, hij, hik, hjk, rfl⟩
    refine ⟨triangularRatio_mem_boundedRatios i j k, ?_⟩
    have hdiag : ∑ u : Fin 4, triangularRatio i j k (UpperIndex.ofPair u u) = 1 := by
      simp_rw [triangularRatio_diag_apply hij hik hjk]
      simp
    rw [hdiag, Real.rpow_one]
    exact optimalConst_triangularRatio_le_two i j k
  · refine normalizedBoundedRatioAtMostTwo_of_hull_generators
      (fortyRaysFive : Set (UpperIndex 5 → ℝ))
      boundedRatios_posLorentzian_five_eq_forty_rays ?_ β hβ
    intro g hg
    change g ∈ fortyRaysFive at hg
    rcases (mem_fortyRaysFive_iff g).mp hg with ⟨i, j, k, hij, hik, hjk, rfl⟩ |
        ⟨i, j, k, l, m, hij, hik, hil, him, hjk, hjl, hjm, hkl, hkm, hlm, rfl⟩
    · refine ⟨triangularRatio_mem_boundedRatios i j k, ?_⟩
      have hdiag : ∑ u : Fin 5, triangularRatio i j k (UpperIndex.ofPair u u) = 1 := by
        simp_rw [triangularRatio_diag_apply hij hik hjk]
        simp
      rw [hdiag, Real.rpow_one]
      exact optimalConst_triangularRatio_le_two i j k
    · refine ⟨pentagonalRatio_mem_boundedRatios i j k l m, ?_⟩
      have hdiag : ∑ u : Fin 5, pentagonalRatio i j k l m (UpperIndex.ofPair u u) = 2 := by
        rw [pentagonalRatio_eq_pentFivePair hij hik hil him hjk hjl hjm hkl hkm hlm]
        simp_rw [pentFivePair_diag_apply l m]
        rw [sum_fin5_of_distinct hij hik hil him hjk hjl hjm hkl hkm hlm]
        simp [hil, him, hjl, hjm, hkl, hkm]
        norm_num
      rw [hdiag]
      norm_num
      exact optimalConst_pentagonalRatio_le_four i j k l m

/-- Equivalent unreduced form of Conjecture 1.9 for `n ≤ 5`: for every `α ∈ BR(𝕃_n^+)` (`n ≤ 5`),
`f_{𝕃_n^+}(α) ≤ 2^{∑_i α_{ii}}`. -/
theorem optimalConst_le_two_pow_of_le_five {n : ℕ} (hn : n ≤ 5) {α : UpperIndex n → ℝ}
    (hα : α ∈ boundedRatios (posLorentzianSet n)) :
    optimalConst (posLorentzianSet n) α ≤
      (2 : ℝ) ^ (∑ i : Fin n, α (UpperIndex.ofPair i i)) := by
  by_cases h0 : α = 0
  · subst h0
    simp only [Pi.zero_apply, Finset.sum_const_zero, Real.rpow_zero]
    exact (optimalConst_le_iff hα zero_lt_one).mpr fun p hp ↦ by simp
  · let sg : ℝ := ∑ i : Fin n, α (UpperIndex.ofPair i i)
    have hsg_pos : 0 < sg := diag_sum_pos_of_mem_boundedRatios_ne_zero hα h0
    have hbal := balancing_of_mem_boundedRatios (posLorentzianSet_nonempty_cone n)
      (posLorentzianSet_pos n) (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp) hα
    have hoff_mem : offDiagProj α ∈ reducedBoundedRatios (posLorentzianSet n) :=
      (liftReducedRatio_mem_boundedRatios_iff (posLorentzianSet_pos n)
        (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp) _).mp
        ((liftReducedRatio_offDiagProj hbal).symm ▸ hα)
    let β : StrictUpperIndex n → ℝ := sg⁻¹ • offDiagProj α
    have hβ_norm : IsNormalizedReducedRatio β := by
      rw [isNormalizedReducedRatio_iff]
      refine ⟨(reducedBoundedRatiosCone (posLorentzianSet n) (posLorentzianSet_pos n)).smul_mem
          (inv_nonneg.mpr (le_of_lt hsg_pos)) hoff_mem, ?_⟩
      have hneg_sum : ∑ e : StrictUpperIndex n, offDiagProj α e = -sg := by
        have hd := diag_sum_eq_neg_sum_offDiagProj hα
        dsimp only [sg]
        linarith
      simp only [β, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hneg_sum]
      rw [mul_neg, inv_mul_cancel₀ (ne_of_gt hsg_pos)]
    have hβ_le := optimalReducedConst_le_two_of_le_five hn hβ_norm
    have hβ_mem : β ∈ reducedBoundedRatios (posLorentzianSet n) :=
      (isNormalizedReducedRatio_iff.mp hβ_norm).1
    have hβ_pos : 0 < optimalReducedConst (posLorentzianSet n) β :=
      optimalReducedConst_pos (posLorentzianSet_norm_nonempty_cone n)
        (posLorentzianSet_pos n) hβ_mem
    have hoff_eq : offDiagProj α = sg • β := by
      dsimp only [β]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hsg_pos), one_smul]
    rw [optimalConst_eq_optimalReducedConst_offDiagProj (posLorentzianSet_nonempty_cone n)
      (posLorentzianSet_pos n) (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian_cone hc hp) hα,
      hoff_eq, optimalReducedConst_smul (posLorentzianSet_norm_nonempty_cone n)
        (posLorentzianSet_pos n) hβ_mem hsg_pos]
    exact Real.rpow_le_rpow (le_of_lt hβ_pos) hβ_le (le_of_lt hsg_pos)

end Papers.arxiv_2510_25030
