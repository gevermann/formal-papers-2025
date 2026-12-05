module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, "An Elementary Characterization of the
Gauss--Kuzmin Measure in the Theory of Continued Fractions", arXiv:2511.01992 (v1),
https://arxiv.org/abs/2511.01992v1 (Integers 25 (2025), Paper No. A89, 32 pp.). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2511_01992.GenStableStrings

/-!
# Distinct Permutation Probabilities, Exceptional Tuples, and Sporadic Symmetries

Formalization of the combinatorial counting functions and permutation-symmetry invariants from
Sections 6 and 7 of Singh, Zhang, and Hildebrand: (1) the distinct permutation Gauss--Kuzmin
value count `distinctPermProbCount` (`ν(a)`), its multiset-permutation invariance, its sharp bound
`2 * ν(a) ≤ n!` on duplicate-free positive strings of length `n ≥ 2` with equality iff no
permutation of `a` has a nontrivial symmetry, and the exceptional permutation ratio
`exceptionalPermRatio` (`ε(a) = 1 - ν(a) / (n! / 2)`); (2) the exceptional ordered-tuple count
`exceptionalTupleCount` (`f(N, n)`), unordered `powersetCard` equivalence, density
`exceptionalTupleDensity` (`δ(N, n) = f(N, n) / N.choose n`), and full-cube count
`cubeNontrivialSymmetryCount`; and (3) exact evaluations `f(N, n) = 0` (`n ≤ 3`), the sporadic
quadruple family `[t + 1, 1, t + 3, t + 2]` (`t ≥ 1`) outside the stable/generalized-stable
constructions, and `f(4, 4) = 1` under standard Lean axioms.

## Main declarations

`distinctPermProbCount`, `distinctPermProbCount_perm`, `distinctPermProbCount_eq_card_charNumber`,
`distinctPermProbCount_le_factorial`, `two_mul_distinctPermProbCount_le_factorial`,
`two_mul_distinctPermProbCount_eq_factorial_iff`, `two_mul_distinctPermProbCount_lt_factorial_iff`,
`exceptionalPermRatio`, `exceptionalPermRatio_nonneg`, `exceptionalPermRatio_eq_zero_iff`,
`exceptionalTupleCount`, `exceptionalTupleCount_eq_ncard_powersetCard`,
`exceptionalTupleCount_le_choose`, `exceptionalTupleDensity`, `exceptionalTupleCount_three`,
`hasNontrivialSymmetry_sporadic_quadruple`, `sporadic_quadruple_not_mem_stable_families`,
`exceptionalTupleCount_four_four`, `cubeNontrivialSymmetryCount`,
`cubeNontrivialSymmetryCount_le_pow`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- `\label{eq:nubfa-def}` and Section 6 (`\label{sec:numerical-data}`, L2145–2185):
  `distinctPermProbCount`, `two_mul_distinctPermProbCount_le_factorial`,
  `two_mul_distinctPermProbCount_eq_factorial_iff`, `exceptionalTupleCount`,
  `exceptionalTupleDensity`, `exceptionalTupleCount_three`, `exceptionalTupleCount_four_four`.
- `\label{conj:nontrivial-symmetries}` (count functional, L630–631): `cubeNontrivialSymmetryCount`.
- Section 7 (`\label{sec:concluding-remarks}`, L2458–2481): `exceptionalPermRatio`,
  `exceptionalPermRatio_nonneg`, `exceptionalPermRatio_eq_zero_iff`,
  `hasNontrivialSymmetry_sporadic_quadruple`, `sporadic_quadruple_not_mem_stable_families`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01992

open Function Set

/-! ### 1. Distinct Permutation Probabilities `ν(a)` and Ratio `ε(a)` -/

section DistinctPermProbCount

/-- Number `ν(a) = #{P_{GK}(σ(a)) : σ ∈ S_n}` of distinct Gauss--Kuzmin probabilities attained
across all index permutations `σ : Equiv.Perm (Fin a.length)` of `a`. -/
noncomputable def distinctPermProbCount (a : List ℕ) : ℕ :=
  (Set.range fun σ : Equiv.Perm (Fin a.length) ↦ gaussKuzminProb (permuteString a σ)).ncard

theorem distinctPermProbCount_def (a : List ℕ) :
    distinctPermProbCount a =
      (Set.range fun σ : Equiv.Perm (Fin a.length) ↦
        gaussKuzminProb (permuteString a σ)).ncard := by
  rfl

/-- Reformulation of `distinctPermProbCount a` as the cardinality of `gaussKuzminProb` on the set
of multiset permutations `{b : List ℕ | b.Perm a}`. -/
theorem distinctPermProbCount_eq_ncard_perm_image (a : List ℕ) :
    distinctPermProbCount a = (gaussKuzminProb '' {b : List ℕ | b.Perm a}).ncard := by
  rw [distinctPermProbCount_def]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨permuteString a σ, perm_permuteString a σ, rfl⟩
  · rintro ⟨b, hba, rfl⟩
    obtain ⟨σ, rfl⟩ := perm_iff_exists_permuteString.mp hba
    exact ⟨σ, rfl⟩

/-- `distinctPermProbCount` is invariant under permuting the digits of `a`. -/
theorem distinctPermProbCount_perm {a b : List ℕ} (h : b.Perm a) :
    distinctPermProbCount b = distinctPermProbCount a := by
  rw [distinctPermProbCount_eq_ncard_perm_image, distinctPermProbCount_eq_ncard_perm_image]
  have hset : {c : List ℕ | c.Perm b} = {c : List ℕ | c.Perm a} :=
    Set.ext fun c ↦ ⟨fun hcb ↦ hcb.trans h, fun hca ↦ hca.trans h.symm⟩
  rw [hset]

/-- For a string `a` of positive integers, `distinctPermProbCount a` equals the cardinality of the
`Finset` of characteristic numbers `charNumber (permuteString a σ)` across `σ ∈ S_n`. -/
theorem distinctPermProbCount_eq_card_charNumber {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    distinctPermProbCount a =
      ((Finset.univ : Finset (Equiv.Perm (Fin a.length))).image
        fun σ ↦ charNumber (permuteString a σ)).card := by
  rw [distinctPermProbCount_def]
  let F := (Finset.univ : Finset (Equiv.Perm (Fin a.length))).image
    fun σ ↦ charNumber (permuteString a σ)
  let S : Set ℝ := Set.range fun σ : Equiv.Perm (Fin a.length) ↦
    gaussKuzminProb (permuteString a σ)
  let T : Set ℕ := Set.range fun σ : Equiv.Perm (Fin a.length) ↦ charNumber (permuteString a σ)
  have hTF : T = (F : Set ℕ) := by
    ext m
    simp [T, F]
  have hpos_perm : ∀ σ : Equiv.Perm (Fin a.length), ∀ d ∈ permuteString a σ, 1 ≤ d :=
    fun σ d hd ↦ ha d ((perm_permuteString a σ).subset hd)
  have hperm_pair : ∀ σ₁ σ₂ : Equiv.Perm (Fin a.length),
      (permuteString a σ₁).Perm (permuteString a σ₂) :=
    fun σ₁ σ₂ ↦ (perm_permuteString a σ₁).trans (perm_permuteString a σ₂).symm
  have hcongr : T.ncard = S.ncard := by
    refine Set.ncard_congr (fun m (hm : m ∈ T) ↦ gaussKuzminProb (permuteString a hm.choose))
      (fun m hm ↦ ⟨hm.choose, rfl⟩) (fun m₁ m₂ hm₁ hm₂ heq ↦ ?_) (fun y hy ↦ ?_)
    · have hchi := (gaussKuzminProb_eq_iff_charNumber_eq_of_perm (hpos_perm hm₂.choose)
        (hperm_pair hm₁.choose hm₂.choose)).mp heq
      exact hm₁.choose_spec.symm.trans (hchi.trans hm₂.choose_spec)
    · obtain ⟨σ, rfl⟩ := hy
      refine ⟨charNumber (permuteString a σ), ⟨σ, rfl⟩, ?_⟩
      have hm : charNumber (permuteString a σ) ∈ T := ⟨σ, rfl⟩
      exact (gaussKuzminProb_eq_iff_charNumber_eq_of_perm (hpos_perm σ)
        (hperm_pair hm.choose σ)).mpr hm.choose_spec
  rw [← hcongr, hTF, Set.ncard_coe_finset]

/-- Trivial upper bound `ν(a) ≤ n!`. -/
theorem distinctPermProbCount_le_factorial (a : List ℕ) :
    distinctPermProbCount a ≤ a.length.factorial := by
  rw [distinctPermProbCount_def, ← Set.image_univ]
  calc
    ((fun σ : Equiv.Perm (Fin a.length) ↦ gaussKuzminProb (permuteString a σ)) '' Set.univ).ncard
      ≤ (Set.univ : Set (Equiv.Perm (Fin a.length))).ncard := Set.ncard_image_le Set.finite_univ
    _ = Nat.card (Equiv.Perm (Fin a.length)) := Set.ncard_univ _
    _ = Fintype.card (Equiv.Perm (Fin a.length)) := Nat.card_eq_fintype_card
    _ = a.length.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

private lemma reverse_ne_self_of_nodup {b : List ℕ} (hlen : 2 ≤ b.length) (hnod : b.Nodup) :
    b.reverse ≠ b := by
  intro hrev
  have h0 : 0 < b.length := by omega
  have hl : b.length - 1 < b.length := by omega
  have heq : b[b.length - 1] = b[0] := by
    have hopt : b.reverse[0]? = b[0]? := congrArg (·[0]?) hrev
    rw [List.getElem?_reverse (by omega), Nat.sub_zero,
      List.getElem?_eq_getElem hl, List.getElem?_eq_getElem h0] at hopt
    exact Option.some.inj hopt
  have hinj := List.nodup_iff_injective_getElem.mp hnod (a₁ := ⟨b.length - 1, hl⟩)
    (a₂ := ⟨0, h0⟩) heq
  have hv := Fin.mk.inj hinj
  omega

/-- Reversal-pairing bound: for every string `a` of `n ≥ 2` pairwise distinct positive integers,
`2 * distinctPermProbCount a ≤ a.length.factorial`. -/
theorem two_mul_distinctPermProbCount_le_factorial {a : List ℕ} (hlen : 2 ≤ a.length)
    (hnodup : a.Nodup) (ha : ∀ d ∈ a, 1 ≤ d) :
    2 * distinctPermProbCount a ≤ a.length.factorial := by
  rw [distinctPermProbCount_eq_card_charNumber ha]
  let P : Finset (List ℕ) :=
    (Finset.univ : Finset (Equiv.Perm (Fin a.length))).image (permuteString a)
  have hP_card : P.card = a.length.factorial := by
    rw [Finset.card_image_of_injective _ (permuteString_injective_of_nodup hnodup),
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hmem_P : ∀ b : List ℕ, b ∈ P ↔ b.Perm a := by
    intro b
    simp only [P, Finset.mem_image, Finset.mem_univ, true_and]
    exact perm_iff_exists_permuteString.symm
  have himg : ((Finset.univ : Finset (Equiv.Perm (Fin a.length))).image
      fun σ ↦ charNumber (permuteString a σ)) = P.image charNumber := by
    ext m
    simp [P]
  rw [himg, ← hP_card, Finset.card_eq_sum_card_image charNumber P]
  have htwo_le : ∀ m ∈ P.image charNumber, 2 ≤ (P.filter fun b ↦ charNumber b = m).card := by
    intro m hm
    obtain ⟨b, hbP, rfl⟩ := Finset.mem_image.mp hm
    have hb_perm : b.Perm a := (hmem_P b).mp hbP
    have hb_rev_ne : b ≠ b.reverse :=
      (reverse_ne_self_of_nodup (hb_perm.length_eq ▸ hlen) (hb_perm.nodup_iff.mpr hnodup)).symm
    have hsub :
        ({b, b.reverse} : Finset (List ℕ)) ⊆ P.filter fun c ↦ charNumber c = charNumber b := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact Finset.mem_filter.mpr ⟨hbP, rfl⟩
      · rw [Finset.mem_singleton.mp hc]
        exact Finset.mem_filter.mpr ⟨(hmem_P _).mpr ((List.reverse_perm b).trans hb_perm),
          charNumber_reverse b⟩
    calc
      2 = ({b, b.reverse} : Finset (List ℕ)).card := (Finset.card_pair hb_rev_ne).symm
      _ ≤ (P.filter fun c ↦ charNumber c = charNumber b).card := Finset.card_le_card hsub
  calc
    2 * (P.image charNumber).card = ∑ _m ∈ P.image charNumber, 2 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ m ∈ P.image charNumber, (P.filter fun b ↦ charNumber b = m).card :=
      Finset.sum_le_sum htwo_le

/-- For `a` of length `n ≥ 2` with pairwise distinct positive integers, `2 * ν(a) = n!` if and only
if no permutation `b` of `a` possesses a nontrivial symmetry. -/
theorem two_mul_distinctPermProbCount_eq_factorial_iff {a : List ℕ} (hlen : 2 ≤ a.length)
    (hnodup : a.Nodup) (ha : ∀ d ∈ a, 1 ≤ d) :
    2 * distinctPermProbCount a = a.length.factorial ↔
      ∀ b : List ℕ, b.Perm a → ¬ HasNontrivialSymmetry b := by
  rw [distinctPermProbCount_eq_card_charNumber ha]
  let P : Finset (List ℕ) :=
    (Finset.univ : Finset (Equiv.Perm (Fin a.length))).image (permuteString a)
  have hP_card : P.card = a.length.factorial := by
    rw [Finset.card_image_of_injective _ (permuteString_injective_of_nodup hnodup),
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hmem_P : ∀ b : List ℕ, b ∈ P ↔ b.Perm a := by
    intro b
    simp only [P, Finset.mem_image, Finset.mem_univ, true_and]
    exact perm_iff_exists_permuteString.symm
  have himg : ((Finset.univ : Finset (Equiv.Perm (Fin a.length))).image
      fun σ ↦ charNumber (permuteString a σ)) = P.image charNumber := by
    ext m
    simp [P]
  rw [himg, ← hP_card, Finset.card_eq_sum_card_image charNumber P]
  have hpair_sub : ∀ b ∈ P,
      ({b, b.reverse} : Finset (List ℕ)) ⊆ P.filter fun c ↦ charNumber c = charNumber b := by
    intro b hbP c hc
    have hb_perm : b.Perm a := (hmem_P b).mp hbP
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Finset.mem_filter.mpr ⟨hbP, rfl⟩
    · rw [Finset.mem_singleton.mp hc]
      exact Finset.mem_filter.mpr ⟨(hmem_P _).mpr ((List.reverse_perm b).trans hb_perm),
        charNumber_reverse b⟩
  have hpair_card : ∀ b ∈ P, ({b, b.reverse} : Finset (List ℕ)).card = 2 := by
    intro b hbP
    have hb_perm : b.Perm a := (hmem_P b).mp hbP
    exact Finset.card_pair
      (reverse_ne_self_of_nodup (hb_perm.length_eq ▸ hlen) (hb_perm.nodup_iff.mpr hnodup)).symm
  have htwo_le : ∀ m ∈ P.image charNumber, 2 ≤ (P.filter fun c ↦ charNumber c = m).card := by
    intro m hm
    obtain ⟨b, hbP, rfl⟩ := Finset.mem_image.mp hm
    rw [← hpair_card b hbP]
    exact Finset.card_le_card (hpair_sub b hbP)
  have hconst : 2 * (P.image charNumber).card = ∑ _m ∈ P.image charNumber, 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hconst]
  constructor
  · intro heq b hb_perm hsym
    rw [hasNontrivialSymmetry_iff_exists_perm] at hsym
    obtain ⟨c, hcb, hne_b, hne_rev, hprob⟩ := hsym
    have hbP : b ∈ P := (hmem_P b).mpr hb_perm
    have hcP : c ∈ P := (hmem_P c).mpr (hcb.trans hb_perm)
    have hb_pos : ∀ d ∈ b, 1 ≤ d := fun d hd ↦ ha d (hb_perm.subset hd)
    have hchi : charNumber c = charNumber b :=
      (gaussKuzminProb_eq_iff_charNumber_eq_of_perm hb_pos hcb).mp hprob
    have hm_mem : charNumber b ∈ P.image charNumber := Finset.mem_image_of_mem charNumber hbP
    have hcard_eq_two : (P.filter fun x ↦ charNumber x = charNumber b).card = 2 := by
      by_contra hne2
      have hlt : 2 < (P.filter fun x ↦ charNumber x = charNumber b).card := by
        have := htwo_le _ hm_mem
        omega
      exact absurd heq (Finset.sum_lt_sum htwo_le ⟨charNumber b, hm_mem, hlt⟩).ne
    have hfib_eq : ({b, b.reverse} : Finset (List ℕ)) =
        P.filter fun x ↦ charNumber x = charNumber b :=
      Finset.eq_of_subset_of_card_le (hpair_sub b hbP) (by rw [hcard_eq_two, hpair_card b hbP])
    have hc_mem : c ∈ ({b, b.reverse} : Finset (List ℕ)) := by
      rw [hfib_eq]
      exact Finset.mem_filter.mpr ⟨hcP, hchi⟩
    rcases Finset.mem_insert.mp hc_mem with rfl | hc_rev
    · exact hne_b rfl
    · exact hne_rev (Finset.mem_singleton.mp hc_rev)
  · intro hno
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨b, hbP, rfl⟩ := Finset.mem_image.mp hm
    have hb_perm : b.Perm a := (hmem_P b).mp hbP
    have hb_pos : ∀ d ∈ b, 1 ≤ d := fun d hd ↦ ha d (hb_perm.subset hd)
    have hsub_rev : (P.filter fun c ↦ charNumber c = charNumber b) ⊆ {b, b.reverse} := by
      intro c hc
      obtain ⟨hcP, hchi⟩ := Finset.mem_filter.mp hc
      have hcb : c.Perm b := ((hmem_P c).mp hcP).trans hb_perm.symm
      by_contra hc_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
      exact hno b hb_perm (hasNontrivialSymmetry_iff_exists_perm b |>.mpr
        ⟨c, hcb, hc_not.1, hc_not.2,
          (gaussKuzminProb_eq_iff_charNumber_eq_of_perm hb_pos hcb).mpr hchi⟩)
    have heq_set := Finset.Subset.antisymm (hpair_sub b hbP) hsub_rev
    rw [← heq_set, hpair_card b hbP]

/-- Strict inequality characterization: for `a` of length `n ≥ 2` with pairwise distinct positive
integers, `2 * ν(a) < n!` (equivalently `(ν(a) : ℝ) < n! / 2`) if and only if some permutation of
`a` possesses a nontrivial symmetry. -/
theorem two_mul_distinctPermProbCount_lt_factorial_iff {a : List ℕ} (hlen : 2 ≤ a.length)
    (hnodup : a.Nodup) (ha : ∀ d ∈ a, 1 ≤ d) :
    2 * distinctPermProbCount a < a.length.factorial ↔
      ∃ b : List ℕ, b.Perm a ∧ HasNontrivialSymmetry b := by
  have hle := two_mul_distinctPermProbCount_le_factorial hlen hnodup ha
  have heq := two_mul_distinctPermProbCount_eq_factorial_iff hlen hnodup ha
  constructor
  · intro hlt
    by_contra! hno
    have := heq.mpr hno
    omega
  · intro ⟨b, hba, hsym⟩
    have hne : 2 * distinctPermProbCount a ≠ a.length.factorial := fun h ↦
      heq.mp h b hba hsym
    omega

/-- Exceptional permutation ratio `ε(a) = 1 - ν(a) / (n! / 2)` measuring the deficit of distinct
Gauss--Kuzmin values among permutations of `a` relative to `n! / 2`. -/
noncomputable def exceptionalPermRatio (a : List ℕ) : ℝ :=
  1 - (distinctPermProbCount a : ℝ) / ((a.length.factorial : ℝ) / 2)

theorem exceptionalPermRatio_def (a : List ℕ) :
    exceptionalPermRatio a =
      1 - (distinctPermProbCount a : ℝ) / ((a.length.factorial : ℝ) / 2) := by
  rfl

/-- For every string `a` of `n ≥ 2` pairwise distinct positive integers, `0 ≤ ε(a)`. -/
theorem exceptionalPermRatio_nonneg {a : List ℕ} (hlen : 2 ≤ a.length) (hnodup : a.Nodup)
    (ha : ∀ d ∈ a, 1 ≤ d) : 0 ≤ exceptionalPermRatio a := by
  rw [exceptionalPermRatio_def, sub_nonneg, div_le_one (by positivity)]
  have hle : (2 * distinctPermProbCount a : ℝ) ≤ a.length.factorial := by
    exact_mod_cast two_mul_distinctPermProbCount_le_factorial hlen hnodup ha
  linarith

/-- For `a` of length `n ≥ 2` with pairwise distinct positive integers, `ε(a) = 0` if and only if
no permutation of `a` has a nontrivial symmetry. -/
theorem exceptionalPermRatio_eq_zero_iff {a : List ℕ} (hlen : 2 ≤ a.length) (hnodup : a.Nodup)
    (ha : ∀ d ∈ a, 1 ≤ d) :
    exceptionalPermRatio a = 0 ↔ ∀ b : List ℕ, b.Perm a → ¬ HasNontrivialSymmetry b := by
  have hfac_pos : (0 : ℝ) < (a.length.factorial : ℝ) / 2 := by positivity
  rw [exceptionalPermRatio_def, sub_eq_zero, eq_comm, div_eq_one_iff_eq hfac_pos.ne']
  have hmul : ((distinctPermProbCount a : ℝ) = (a.length.factorial : ℝ) / 2) ↔
      2 * distinctPermProbCount a = a.length.factorial := by
    constructor
    · intro h
      have h2 : (2 * distinctPermProbCount a : ℝ) = a.length.factorial := by linarith
      exact_mod_cast h2
    · intro h
      have h2 : (2 * distinctPermProbCount a : ℝ) = a.length.factorial := by exact_mod_cast h
      linarith
  exact hmul.trans (two_mul_distinctPermProbCount_eq_factorial_iff hlen hnodup ha)

end DistinctPermProbCount

/-! ### 2. Exceptional Tuple Counts `f(N, n)`, Densities `δ(N, n)`, and Cube Counts -/

section ExceptionalTupleCounts

/-- Count `f(N, n)` of strictly increasing `n`-tuples `a = (a₁, …, aₙ)` of positive integers at
most `N` satisfying `ν(a) < n! / 2`. -/
noncomputable def exceptionalTupleCount (N n : ℕ) : ℕ :=
  {a : List ℕ | a.length = n ∧ a.Pairwise (· < ·) ∧ (∀ d ∈ a, 1 ≤ d ∧ d ≤ N) ∧
    (distinctPermProbCount a : ℝ) < (n.factorial : ℝ) / 2}.ncard

theorem exceptionalTupleCount_def (N n : ℕ) :
    exceptionalTupleCount N n =
      {a : List ℕ | a.length = n ∧ a.Pairwise (· < ·) ∧ (∀ d ∈ a, 1 ≤ d ∧ d ≤ N) ∧
        (distinctPermProbCount a : ℝ) < (n.factorial : ℝ) / 2}.ncard := by
  rfl

private lemma sort_le_pairwise_lt (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2

private lemma eq_sort_toFinset_of_pairwise_lt {a : List ℕ} (hpw : a.Pairwise (· < ·)) :
    a.toFinset.sort (· ≤ ·) = a :=
  (List.toFinset_sort (· ≤ ·) (hpw.imp ne_of_lt)).mpr (hpw.imp le_of_lt)

/-- Equivalence of `exceptionalTupleCount N n` with the cardinality of unordered `n`-element
subsets `s ∈ (Finset.Icc 1 N).powersetCard n` satisfying `2 * ν(s.sort (· ≤ ·)) < n!`. -/
theorem exceptionalTupleCount_eq_ncard_powersetCard (N n : ℕ) :
    exceptionalTupleCount N n =
      {s ∈ ((Finset.Icc 1 N).powersetCard n : Set (Finset ℕ)) |
        2 * distinctPermProbCount (s.sort (· ≤ ·)) < n.factorial}.ncard := by
  rw [exceptionalTupleCount_def]
  refine Set.ncard_congr (fun a _ ↦ a.toFinset) (fun a ha ↦ ?_) (fun a₁ a₂ ha₁ ha₂ heq ↦ ?_)
    (fun s hs ↦ ?_)
  · obtain ⟨hlen, hpw, hbnd, hlt⟩ := ha
    have hnod : a.Nodup := hpw.imp ne_of_lt
    refine ⟨Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun d hd ↦ ?_, ?_⟩), ?_⟩
    · exact Finset.mem_Icc.mpr (hbnd d (List.mem_toFinset.mp hd))
    · rw [List.toFinset_card_of_nodup hnod, hlen]
    · rw [eq_sort_toFinset_of_pairwise_lt hpw]
      have h2 : (2 * distinctPermProbCount a : ℝ) < n.factorial := by linarith
      exact_mod_cast h2
  · rw [← eq_sort_toFinset_of_pairwise_lt ha₁.2.1, ← eq_sort_toFinset_of_pairwise_lt ha₂.2.1, heq]
  · obtain ⟨hs_pow, hlt⟩ := hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs_pow)
    refine ⟨s.sort (· ≤ ·), ⟨by rw [Finset.length_sort, hcard], sort_le_pairwise_lt s,
      fun d hd ↦ Finset.mem_Icc.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hd)), ?_⟩,
      s.sort_toFinset (· ≤ ·)⟩
    have h2 : (2 * distinctPermProbCount (s.sort (· ≤ ·)) : ℝ) < n.factorial := by
      exact_mod_cast hlt
    linarith

/-- Characterization of `exceptionalTupleCount N n` via existence of a permutation possessing a
nontrivial symmetry among `n`-element subsets of `{1, …, N}`. -/
theorem exceptionalTupleCount_eq_ncard_hasNontrivialSymmetry (N n : ℕ) :
    exceptionalTupleCount N n =
      {s ∈ ((Finset.Icc 1 N).powersetCard n : Set (Finset ℕ)) |
        ∃ b : List ℕ, b.Perm (s.sort (· ≤ ·)) ∧ HasNontrivialSymmetry b}.ncard := by
  rw [exceptionalTupleCount_eq_ncard_powersetCard]
  congr 1
  ext s
  simp only [Set.mem_sep_iff]
  refine and_congr_right fun hs_pow ↦ ?_
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs_pow)
  have hlen : (s.sort (· ≤ ·)).length = n := by rw [Finset.length_sort, hcard]
  rcases lt_or_ge n 2 with hn2 | hn2
  · constructor
    · intro hlt
      have hnu_pos : 0 < distinctPermProbCount (s.sort (· ≤ ·)) := by
        rw [distinctPermProbCount_def]
        exact (Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _)
      interval_cases n <;> simp [Nat.factorial] at hlt <;> omega
    · rintro ⟨b, hbp, hsym⟩
      exact absurd hsym (not_hasNontrivialSymmetry_of_length_le_two
        (by rw [hbp.length_eq, hlen]; omega))
  · have h2 := two_mul_distinctPermProbCount_lt_factorial_iff (hlen ▸ hn2)
      (s.sort_nodup (· ≤ ·)) fun d hd ↦ (Finset.mem_Icc.mp (hsub ((Finset.mem_sort _).mp hd))).1
    rwa [hlen] at h2

/-- Upper bound `f(N, n) ≤ N.choose n`. -/
theorem exceptionalTupleCount_le_choose (N n : ℕ) :
    exceptionalTupleCount N n ≤ N.choose n := by
  rw [exceptionalTupleCount_eq_ncard_powersetCard]
  calc
    {s ∈ ((Finset.Icc 1 N).powersetCard n : Set (Finset ℕ)) |
      2 * distinctPermProbCount (s.sort (· ≤ ·)) < n.factorial}.ncard
      ≤ (((Finset.Icc 1 N).powersetCard n : Finset (Finset ℕ)) : Set (Finset ℕ)).ncard :=
      Set.ncard_le_ncard (fun _ h ↦ h.1) (Finset.finite_toSet _)
    _ = ((Finset.Icc 1 N).powersetCard n).card := Set.ncard_coe_finset _
    _ = N.choose n := by rw [Finset.card_powersetCard, Nat.card_Icc]; simp

/-- Monotonicity of `N ↦ exceptionalTupleCount N n`. -/
theorem exceptionalTupleCount_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (n : ℕ) :
    exceptionalTupleCount N₁ n ≤ exceptionalTupleCount N₂ n := by
  rw [exceptionalTupleCount_eq_ncard_powersetCard, exceptionalTupleCount_eq_ncard_powersetCard]
  refine Set.ncard_le_ncard (fun s hs ↦ ⟨?_, hs.2⟩)
    ((Finset.finite_toSet _).subset fun _ h ↦ h.1)
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs.1)
  exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
    ⟨hsub.trans (Finset.Icc_subset_Icc_right hN), hcard⟩)

/-- Proportion `δ(N, n) = f(N, n) / N.choose n` of unordered `n`-tuples in `{1, …, N}` possessing a
permutation with a nontrivial symmetry. -/
noncomputable def exceptionalTupleDensity (N n : ℕ) : ℝ :=
  (exceptionalTupleCount N n : ℝ) / (N.choose n : ℝ)

theorem exceptionalTupleDensity_def (N n : ℕ) :
    exceptionalTupleDensity N n = (exceptionalTupleCount N n : ℝ) / (N.choose n : ℝ) := by
  rfl

/-- `0 ≤ δ(N, n)` and `δ(N, n) ≤ 1` for all `N, n : ℕ`. -/
theorem exceptionalTupleDensity_mem_Icc (N n : ℕ) :
    exceptionalTupleDensity N n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [exceptionalTupleDensity_def, Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (N.choose n) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by positivity)]
    exact_mod_cast exceptionalTupleCount_le_choose N n

/-- Count `#{a ∈ {1, …, N}^n : HasNontrivialSymmetry a}` of all strings (allowing repeated digits)
in `{1, …, N}^n` possessing a nontrivial Gauss--Kuzmin symmetry. -/
noncomputable def cubeNontrivialSymmetryCount (N n : ℕ) : ℕ :=
  {a : List ℕ | a.length = n ∧ (∀ d ∈ a, 1 ≤ d ∧ d ≤ N) ∧ HasNontrivialSymmetry a}.ncard

theorem cubeNontrivialSymmetryCount_def (N n : ℕ) :
    cubeNontrivialSymmetryCount N n =
      {a : List ℕ | a.length = n ∧ (∀ d ∈ a, 1 ≤ d ∧ d ≤ N) ∧ HasNontrivialSymmetry a}.ncard := by
  rfl

/-- Finite `Finset` model `(Finset.Icc 1 N)^n` of `{a | a.length = n ∧ ∀ d ∈ a, 1 ≤ d ∧ d ≤ N}`. -/
def digitCubeFinset (N n : ℕ) : Finset (List ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 N).map ⟨List.ofFn, List.ofFn_injective⟩

theorem mem_digitCubeFinset {N n : ℕ} {a : List ℕ} :
    a ∈ digitCubeFinset N n ↔ a.length = n ∧ ∀ d ∈ a, 1 ≤ d ∧ d ≤ N := by
  simp only [digitCubeFinset, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Icc,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨List.length_ofFn, fun d hd ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact hf i
  · rintro ⟨hlen, hd⟩
    refine ⟨fun i ↦ a[i.val]'(by omega), fun i ↦ hd _ (List.getElem_mem _), ?_⟩
    exact List.ext_getElem (by rw [List.length_ofFn, hlen]) fun k hk₁ hk₂ ↦ by simp

@[simp, grind =]
theorem card_digitCubeFinset (N n : ℕ) : (digitCubeFinset N n).card = N ^ n := by
  simp [digitCubeFinset, Fintype.card_piFinset]

/-- Upper bound `cubeNontrivialSymmetryCount N n ≤ N ^ n`. -/
theorem cubeNontrivialSymmetryCount_le_pow (N n : ℕ) :
    cubeNontrivialSymmetryCount N n ≤ N ^ n := by
  rw [cubeNontrivialSymmetryCount_def, ← card_digitCubeFinset N n, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun a ha ↦ Finset.mem_coe.mpr (mem_digitCubeFinset.mpr ⟨ha.1, ha.2.1⟩))
    (Finset.finite_toSet _)

end ExceptionalTupleCounts

/-! ### 3. Exact Small-Length Values and Sporadic Quadruple Family -/

section SmallLengthsAndSporadic

/-- For `n ≤ 3` (in particular `n = 3`), `exceptionalTupleCount N n = 0` for all `N`. -/
theorem exceptionalTupleCount_eq_zero_of_le_three (N : ℕ) {n : ℕ} (hn : n ≤ 3) :
    exceptionalTupleCount N n = 0 := by
  rw [exceptionalTupleCount_eq_ncard_hasNontrivialSymmetry]
  have hemp : {s ∈ ((Finset.Icc 1 N).powersetCard n : Set (Finset ℕ)) |
      ∃ b : List ℕ, b.Perm (s.sort (· ≤ ·)) ∧ HasNontrivialSymmetry b} = ∅ := by
    ext s
    simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hs ⟨b, hbp, hsym⟩
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs)
    have hlen : b.length ≤ 3 := by rw [hbp.length_eq, Finset.length_sort, hcard]; exact hn
    have hpos : ∀ d ∈ b, 1 ≤ d := fun d hd ↦
      (Finset.mem_Icc.mp (hsub ((Finset.mem_sort _).mp (hbp.subset hd)))).1
    exact not_hasNontrivialSymmetry_of_length_le_three hlen hpos hsym
  rw [hemp, Set.ncard_empty]

@[simp]
theorem exceptionalTupleCount_three (N : ℕ) : exceptionalTupleCount N 3 = 0 :=
  exceptionalTupleCount_eq_zero_of_le_three N le_rfl

@[simp]
theorem exceptionalTupleDensity_three (N : ℕ) : exceptionalTupleDensity N 3 = 0 := by
  simp [exceptionalTupleDensity_def]

/-- For `n ≤ 3`, `cubeNontrivialSymmetryCount N n = 0` for all `N`. -/
theorem cubeNontrivialSymmetryCount_eq_zero_of_le_three (N : ℕ) {n : ℕ} (hn : n ≤ 3) :
    cubeNontrivialSymmetryCount N n = 0 := by
  rw [cubeNontrivialSymmetryCount_def]
  have hemp :
      {a : List ℕ | a.length = n ∧ (∀ d ∈ a, 1 ≤ d ∧ d ≤ N) ∧ HasNontrivialSymmetry a} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hlen, hbnd, hsym⟩
    exact not_hasNontrivialSymmetry_of_length_le_three (hlen ▸ hn) (fun d hd ↦ (hbnd d hd).1) hsym
  rw [hemp, Set.ncard_empty]

/-- For every `1 ≤ t`, the quadruple `[t + 1, 1, t + 3, t + 2]` of pairwise distinct positive
integers has a nontrivial symmetry witnessed by the permutation `[t + 2, 1, t + 1, t + 3]`. -/
theorem hasNontrivialSymmetry_sporadic_quadruple {t : ℕ} (ht : 1 ≤ t) :
    gaussKuzminProb [t + 2, 1, t + 1, t + 3] = gaussKuzminProb [t + 1, 1, t + 3, t + 2] ∧
      HasNontrivialSymmetry [t + 1, 1, t + 3, t + 2] := by
  let a := [t + 1, 1, t + 3, t + 2]
  let b := [t + 2, 1, t + 1, t + 3]
  have hperm : b.Perm a := by
    dsimp [a, b]
    have h1 : [t + 2, 1, t + 1, t + 3].Perm [t + 2, t + 1, 1, t + 3] :=
      List.Perm.cons (t + 2) (List.Perm.swap (t + 1) 1 [t + 3])
    have h2 : [t + 2, t + 1, 1, t + 3].Perm [t + 1, t + 2, 1, t + 3] :=
      List.Perm.swap (t + 1) (t + 2) [1, t + 3]
    have h3 : [t + 1, t + 2, 1, t + 3].Perm [t + 1, 1, t + 2, t + 3] :=
      List.Perm.cons (t + 1) (List.Perm.swap 1 (t + 2) [t + 3])
    have h4 : [t + 1, 1, t + 2, t + 3].Perm [t + 1, 1, t + 3, t + 2] :=
      List.Perm.cons (t + 1) (List.Perm.cons 1 (List.Perm.swap (t + 3) (t + 2) []))
    exact ((h1.trans h2).trans h3).trans h4
  have ha_pos : ∀ d ∈ a, 1 ≤ d := by
    intro d hd
    simp only [a, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hchi : charNumber b = charNumber a := by
    dsimp [a, b]
    rw [charNumber_def, charNumber_def,
      convergentMatrix_cons, convergentMatrix_cons, convergentMatrix_cons,
      convergentMatrix_singleton,
      convergentMatrix_cons, convergentMatrix_cons, convergentMatrix_cons,
      convergentMatrix_singleton]
    simp only [Matrix.of_apply, cfDigitMatrix_zero_zero, cfDigitMatrix_zero_one,
      cfDigitMatrix_one_zero, cfDigitMatrix_one_one]
    ring
  have hprob : gaussKuzminProb b = gaussKuzminProb a :=
    (gaussKuzminProb_eq_iff_charNumber_eq_of_perm ha_pos hperm).mpr hchi
  have hne_self : b ≠ a := by
    intro heq
    have := (List.cons.inj heq).1
    omega
  have hne_rev : b ≠ a.reverse := by
    dsimp [a, b]
    intro heq
    have h2 := (List.cons.inj heq).2
    have := (List.cons.inj h2).1
    omega
  exact ⟨hprob,
    hasNontrivialSymmetry_iff_exists_perm a |>.mpr ⟨b, hperm, hne_self, hne_rev, hprob⟩⟩

/-- For every `t : ℕ`, the sporadic quadruple `[t + 1, 1, t + 3, t + 2]` lies outside
`augmentString a` for every stable string `a` (even at `t = 1`, where
`[2, 1, 4, 3] = augmentString [4, 2]` and `[4, 2]` is not stable), outside
`nontrivialSymmetryFamily 4`, and outside `genAugmentString s a` for every `s` and `a`
(and contains no digit `2` when `2 ≤ t`). -/
theorem sporadic_quadruple_not_mem_stable_families (t : ℕ) :
    (∀ a : List ℕ, IsStableString a → [t + 1, 1, t + 3, t + 2] ≠ augmentString a) ∧
      (∀ u : Fin 1 → ℕ, [t + 1, 1, t + 3, t + 2] ≠ nontrivialSymmetryFamily 4 u) ∧
      (∀ (s : ℕ) (a : List ℕ), [t + 1, 1, t + 3, t + 2] ≠ genAugmentString s a) ∧
      (2 ≤ t → 2 ∉ [t + 1, 1, t + 3, t + 2]) := by
  have haug : ∀ a : List ℕ, IsStableString a → [t + 1, 1, t + 3, t + 2] ≠ augmentString a := by
    intro a ha heq
    rw [augmentString_def] at heq
    obtain ⟨ht1, heq1⟩ := List.cons.inj heq
    obtain ⟨_, hinc⟩ := List.cons.inj heq1
    have ha_len : a.length = 2 := by
      simpa using (congrArg List.length hinc).symm
    rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · simp at ha_len
    · simp at ha_len
    · rw [incrementLastBy_cons_cons, incrementLastBy_singleton] at hinc
      obtain ⟨hx, hinc2⟩ := List.cons.inj hinc
      obtain ⟨hy, _⟩ := List.cons.inj hinc2
      have ht : t = 1 := by omega
      subst ht
      have hx4 : x = 4 := by omega
      have hy2 : y = 2 := by omega
      subst hx4 hy2
      rw [isStableString_iff, convergentMatrix_cons, convergentMatrix_singleton] at ha
      simp only [Matrix.of_apply, cfDigitMatrix_zero_zero, cfDigitMatrix_zero_one,
        cfDigitMatrix_one_zero, cfDigitMatrix_one_one] at ha
      omega
    · simp at ha_len
  refine ⟨haug, ?_, ?_, fun ht ↦ by simp; omega⟩
  · intro u heq
    rw [nontrivialSymmetryFamily_def] at heq
    exact haug _ (isStableString_stableFamily (by omega) _) heq
  · intro s a heq
    rw [genAugmentString_def] at heq
    have h12 := (List.cons.inj (List.cons.inj heq).2).1
    omega

/-- Exact value `f(4, 4) = 1`: the unique `4`-element subset `{1, 2, 3, 4}` has a permutation
`[2, 1, 4, 3]` possessing a nontrivial symmetry (`[3, 1, 2, 4]`). -/
@[simp]
theorem exceptionalTupleCount_four_four : exceptionalTupleCount 4 4 = 1 := by
  rw [exceptionalTupleCount_eq_ncard_hasNontrivialSymmetry]
  have hpow : (Finset.Icc 1 4).powersetCard 4 = {Finset.Icc 1 4} := by
    ext s
    rw [Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Icc]; omega)
    · rintro rfl
      exact ⟨Finset.Subset.refl _, by rw [Nat.card_Icc]⟩
  have hex : ∃ b : List ℕ, b.Perm ((Finset.Icc 1 4).sort (· ≤ ·)) ∧ HasNontrivialSymmetry b := by
    refine ⟨[2, 1, 4, 3], ?_, (hasNontrivialSymmetry_sporadic_quadruple le_rfl).2⟩
    refine (List.perm_ext_iff_of_nodup (by decide) ((Finset.Icc 1 4).sort_nodup (· ≤ ·))).mpr
      fun x ↦ ?_
    rw [Finset.mem_sort, Finset.mem_Icc]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hset : {s ∈ ((Finset.Icc 1 4).powersetCard 4 : Set (Finset ℕ)) |
      ∃ b : List ℕ, b.Perm (s.sort (· ≤ ·)) ∧ HasNontrivialSymmetry b} = {Finset.Icc 1 4} := by
    ext s
    simp only [hpow, Finset.coe_singleton, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hex⟩⟩
  rw [hset, Set.ncard_singleton]

@[simp]
theorem exceptionalTupleDensity_four_four : exceptionalTupleDensity 4 4 = 1 := by
  simp [exceptionalTupleDensity_def]

end SmallLengthsAndSporadic

end Papers.arxiv_2511_01992
