module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pintu Debnath, Sayan Goswami, Chunlin Liu, "The Interplay between Additive and Multiplicative
Central Sets Theorems", arXiv:2506.00369, https://arxiv.org/abs/2506.00369. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.CentralSet.PartialSemigroup

import Mathlib.Data.Finset.Max

/-!
# Partial Semigroups, Examples, and Stone--Čech Structure in `arXiv:2506.00369`

This module formalizes Section 2.1 (`Partial Semigroups` and `Algebra of the Stone-Čech
Compactification of Discrete Partial Semigroups`, lines 213–307) of Pintu Debnath, Sayan Goswami,
and Chunlin Liu, *The Interplay between Additive and Multiplicative Central Sets Theorems*
(`arXiv:2506.00369`):

1. **Rectangular matrix example (`Example 1(1)`)**:
   `PartialSemigroup.RectMatrix ℤ` is a partial semigroup (`PartialSemigroup`) with
   exact domain characterization `PartialSemigroup.sigma_rectMatrix_nonempty_iff`
   ($\sigma(H) \neq \emptyset$ iff all matrices in $H$ have the same number of columns) and is not
   adequate (`PartialSemigroup.not_isAdequate_rectMatrix`).
2. **Finite products example (`Example 1(2)`, lines 232–245) and Erratum 1**:
   - Without a unique-representation assumption on finite ordered products of $\langle x_n \rangle$,
     the operation $(\prod_{n \in F} x_n) \cdot (\prod_{n \in G} x_n) = \prod_{n \in F \cup G} x_n$
     for $\max F < \min G$ depends on the chosen index sets $F, G$ and therefore fails to be a
     well-defined associative partial operation on $T = FP(\langle x_n \rangle)$.
   - `Papers.arxiv_2506_00369.unrestricted_finProd_counterexample` constructs an explicit
     sequence `x : ℕ+ → ℕ+` in `(ℕ+, +)` with a collision `x 1 = x 3 + x 4` (`7 = 3 + 4`), showing
     that `FP(⟨xₙ⟩)` admits distinct representing pairs with conflicting `max F < min G` conditions
     and that existential-union partial multiplication fails associativity.
   - Under the unique-product hypothesis,
     `Papers.arxiv_2506_00369.finProdPartialSemigroup_adequate` recovers the adequate partial
     semigroup structure on `FP(⟨xₙ⟩)` via
     `Hindman.isAdequate_finProdSet`.
3. **Stone--Čech compactification of an adequate partial semigroup**: Hindman--McCutcheon
   Lemma 2.4 (`Papers.arxiv_2506_00369.partialMul_pure_eq_some`,
   `Papers.arxiv_2506_00369.partialMul_eq_some_of_mem_deltaSet`) and Theorem 2.6
   (`Papers.arxiv_2506_00369.deltaSet_compactRightTopological_exists_idempotent`).

## Main declarations

- `Papers.arxiv_2506_00369.rectIntMatrix_finsetDomain_iff`
- `Papers.arxiv_2506_00369.rectIntMatrix_not_adequate`
- `Papers.arxiv_2506_00369.counterexampleSeq`, `Papers.arxiv_2506_00369.counterexampleSeqMul`,
  `Papers.arxiv_2506_00369.unrestricted_finProd_counterexample`,
  `Papers.arxiv_2506_00369.existential_finProd_not_associative`
- `Papers.arxiv_2506_00369.finProdPartialSemigroup_adequate`
- `Papers.arxiv_2506_00369.deltaSet_eq_inter_finsetDomain`
- `Papers.arxiv_2506_00369.partialMul_pure_eq_some`
- `Papers.arxiv_2506_00369.partialMul_eq_some_of_mem_deltaSet`
- `Papers.arxiv_2506_00369.deltaSet_compactRightTopological_exists_idempotent`

## Source correspondence

- `CST_Add_Mul.tex`:
  - Partial semigroups and Definition 2.2 (`lines 213–259`): `PartialSemigroup`,
    `PartialSemigroup.phi`, `PartialSemigroup.sigma`,
    `PartialSemigroup.IsAdequate`.
  - Example 1(1) `\label{e}` and adequacy remark (`lines 218–230`, `260–266`):
    `Papers.arxiv_2506_00369.rectIntMatrix_finsetDomain_iff`,
    `Papers.arxiv_2506_00369.rectIntMatrix_not_adequate`.
  - Example 1(2) and adequacy remark (`lines 232–245`, `260`):
    `Papers.arxiv_2506_00369.unrestricted_finProd_counterexample` (Erratum 1 disproof),
    `Papers.arxiv_2506_00369.existential_finProd_not_associative` (Erratum 1 associativity
    disproof), `Papers.arxiv_2506_00369.finProdPartialSemigroup_adequate` (repaired form).
  - Definition 2.3 (`lines 274–286`): `Papers.arxiv_2506_00369.deltaSet_eq_inter_finsetDomain`,
    `PartialSemigroup.leftPreimage`.
  - Hindman--McCutcheon Lemma 2.4 and Theorem 2.6 (`lines 290–307`):
    `Papers.arxiv_2506_00369.partialMul_pure_eq_some`,
    `Papers.arxiv_2506_00369.partialMul_eq_some_of_mem_deltaSet`,
    `Papers.arxiv_2506_00369.deltaSet_compactRightTopological_exists_idempotent`.

## Formalization Notes

- Erratum 1 (`CST_Add_Mul.tex`, Example 1(2), `lines 232–245` and
  `line 260`): omitting unique finite-product representation causes the partial operation on
  `FP(⟨x_n⟩)` to be ill-defined and non-associative.
-/

@[expose] public section

namespace Papers.arxiv_2506_00369

open Filter Hindman Set Topology
open PaperLib (PartialSemigroup)
open scoped Hindman.UltrafilterPartialSemigroup

/-! ### 1. Rectangular Integer Matrices (`Example 1(1)`) -/

section RectangularMatrices

/-- Exact characterization of common right multipliers $\sigma(H) \neq \emptyset$ in
`PartialSemigroup.RectMatrix ℤ`: a finite subset `H` admits a common right multiplier iff all
matrices in `H` share the same column count `r`. -/
theorem rectIntMatrix_finsetDomain_iff (H : Finset (PartialSemigroup.RectMatrix ℤ)) :
    (PartialSemigroup.sigma H).Nonempty ↔ ∃ r : ℕ+, ∀ A ∈ H, A.cols = r :=
  PartialSemigroup.sigma_rectMatrix_nonempty_iff H

/-- `PartialSemigroup.RectMatrix ℤ` is a partial semigroup that is not adequate. -/
theorem rectIntMatrix_not_adequate :
    ¬ PartialSemigroup.IsAdequate (PartialSemigroup.RectMatrix ℤ) :=
  PartialSemigroup.not_isAdequate_rectMatrix ℤ

end RectangularMatrices

/-! ### 2. Finite Products `FP(⟨xₙ⟩)` (`Example 1(2)`): Disproof Without Uniqueness and Repair -/

section FinProdCounterexampleAndRepair

/-- Concrete sequence in the additive semigroup `(ℕ+, +)` (`x 1 = 7`, `x 2 = 100`, `x 3 = 3`,
`x 4 = 4`, `x n = n + 1000` for `n ≥ 5`) yielding `x 1 = x 3 + x 4 = 7` inside
`FinProdSet counterexampleSeqMul`. -/
def counterexampleSeq (n : ℕ+) : ℕ+ :=
  if n = 1 then 7
  else if n = 2 then 100
  else if n = 3 then 3
  else if n = 4 then 4
  else n + 1000

/-- Multiplicative envelope of `counterexampleSeq` (`ℕ+ → Multiplicative ℕ+`). -/
def counterexampleSeqMul : ℕ+ → Multiplicative ℕ+ :=
  Multiplicative.ofAdd ∘ counterexampleSeq

/-- Evaluation of `counterexampleSeqMul` on a singleton index block `{n}`. -/
theorem counterexampleSeqMul_singleton (n : ℕ+) :
    Finset.sortedSemigroupProd ({n} : Finset ℕ+) (Finset.singleton_nonempty n)
        counterexampleSeqMul =
      Multiplicative.ofAdd (counterexampleSeq n) :=
  Finset.sortedSemigroupProd_singleton n counterexampleSeqMul

private lemma cexMul_three_four :
    Finset.sortedSemigroupProd ({3, 4} : Finset ℕ+) ⟨3, by simp⟩ counterexampleSeqMul =
      Multiplicative.ofAdd (7 : ℕ+) := by
  have h34 : ∀ a ∈ ({3} : Finset ℕ+), ∀ b ∈ ({4} : Finset ℕ+), a < b := by
    intro a ha b hb; rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; decide
  have hu : ({3} : Finset ℕ+) ∪ {4} = {3, 4} := by ext x; simp
  have h := Finset.sortedSemigroupProd_union_of_lt
    (Finset.singleton_nonempty (3 : ℕ+)) (Finset.singleton_nonempty (4 : ℕ+)) h34
    counterexampleSeqMul
  simp only [hu, Finset.sortedSemigroupProd_singleton] at h
  rw [h]; rfl

private lemma counterexampleSeq_ge_of_five_le {n : ℕ+} (hn : 5 ≤ (n : ℕ)) :
    1005 ≤ (counterexampleSeq n : ℕ) := by
  have h1 : n ≠ 1 := fun h ↦ by subst h; revert hn; decide
  have h2 : n ≠ 2 := fun h ↦ by subst h; revert hn; decide
  have h3 : n ≠ 3 := fun h ↦ by subst h; revert hn; decide
  have h4 : n ≠ 4 := fun h ↦ by subst h; revert hn; decide
  have heq : counterexampleSeq n = n + 1000 := by
    dsimp only [counterexampleSeq]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  rw [heq, PNat.add_coe]
  change (n : ℕ) + 1000 ≥ 1005
  omega

/-- **Erratum 1 counterexample (`Example 1(2)`)**: for `x = counterexampleSeq` in `(ℕ+, +)`,
the element `y = 7` admits representations `{1}` (`max = 1`) and `{3, 4}` (`max = 4`). Consequently,
no representative-selection map `rep : FinProdSet counterexampleSeqMul → Finset ℕ+` can agree with
the `max F < min G` definedness condition on all pairs representing `(7, 100)`. -/
theorem unrestricted_finProd_counterexample :
    ∃ (y z : Hindman.FinProdSet counterexampleSeqMul),
      y.1 = Multiplicative.ofAdd (7 : ℕ+) ∧ z.1 = Multiplicative.ofAdd (100 : ℕ+) ∧
      Finset.sortedSemigroupProd ({1} : Finset ℕ+) (Finset.singleton_nonempty 1)
          counterexampleSeqMul = y.1 ∧
      Finset.sortedSemigroupProd ({3, 4} : Finset ℕ+) ⟨3, by simp⟩
          counterexampleSeqMul = y.1 ∧
      Finset.sortedSemigroupProd ({2} : Finset ℕ+) (Finset.singleton_nonempty 2)
          counterexampleSeqMul = z.1 ∧
      ({1} : Finset ℕ+).max' (Finset.singleton_nonempty 1) <
        ({2} : Finset ℕ+).min' (Finset.singleton_nonempty 2) ∧
      ¬ ({3, 4} : Finset ℕ+).max' ⟨3, by simp⟩ <
        ({2} : Finset ℕ+).min' (Finset.singleton_nonempty 2) ∧
      ¬ ∃ rep : Hindman.FinProdSet counterexampleSeqMul → Finset ℕ+,
          ∃ hne : ∀ u, (rep u).Nonempty,
            (∀ u, Finset.sortedSemigroupProd (rep u) (hne u) counterexampleSeqMul = u.1) ∧
            (∀ (F : Finset ℕ+) (hF : F.Nonempty) (F' : Finset ℕ+) (hF' : F'.Nonempty),
              Finset.sortedSemigroupProd F hF counterexampleSeqMul = y.1 →
              Finset.sortedSemigroupProd F' hF' counterexampleSeqMul = z.1 →
              (F.max' hF < F'.min' hF' ↔
                (rep y).max' (hne y) < (rep z).min' (hne z))) := by
  let y : Hindman.FinProdSet counterexampleSeqMul :=
    ⟨Multiplicative.ofAdd 7, {1}, Finset.singleton_nonempty 1, counterexampleSeqMul_singleton 1⟩
  let z : Hindman.FinProdSet counterexampleSeqMul :=
    ⟨Multiplicative.ofAdd 100, {2}, Finset.singleton_nonempty 2, counterexampleSeqMul_singleton 2⟩
  refine ⟨y, z, rfl, rfl, counterexampleSeqMul_singleton 1, cexMul_three_four,
    counterexampleSeqMul_singleton 2, by decide, by decide, ?_⟩
  rintro ⟨rep, hne, _, hcons⟩
  have h12 : ({1} : Finset ℕ+).max' (Finset.singleton_nonempty 1) <
        ({2} : Finset ℕ+).min' (Finset.singleton_nonempty 2) ↔
      (rep y).max' (hne y) < (rep z).min' (hne z) :=
    hcons {1} (Finset.singleton_nonempty 1) {2} (Finset.singleton_nonempty 2)
      (counterexampleSeqMul_singleton 1) (counterexampleSeqMul_singleton 2)
  have h34_2 : ({3, 4} : Finset ℕ+).max' ⟨3, by simp⟩ <
        ({2} : Finset ℕ+).min' (Finset.singleton_nonempty 2) ↔
      (rep y).max' (hne y) < (rep z).min' (hne z) :=
    hcons {3, 4} ⟨3, by simp⟩ {2} (Finset.singleton_nonempty 2)
      cexMul_three_four (counterexampleSeqMul_singleton 2)
  have hlt1 : ({1} : Finset ℕ+).max' (Finset.singleton_nonempty 1) <
      ({2} : Finset ℕ+).min' (Finset.singleton_nonempty 2) := by decide
  have hlt2 : ¬ ({3, 4} : Finset ℕ+).max' ⟨3, by simp⟩ <
      ({2} : Finset ℕ+).min' (Finset.singleton_nonempty 2) := by decide
  exact hlt2 (h34_2.mpr (h12.mp hlt1))

/-- **Existential-union partial multiplication also fails associativity without uniqueness**:
for `3 = x 3`, `4 = x 4`, `7 = x 1 = x 3 + x 4`, and `100 = x 2` in `FinProdSet`,
`3 ⋆ 4 = 7` is defined via `{3}, {4}` and `7 ⋆ 100` is defined via `{1}, {2}`, whereas `4 ⋆ 100`
has no representing pair `(F, G)` with `max F < min G`. -/
theorem existential_finProd_not_associative :
    ∃ (a₃ a₄ a₇ a₁₀₀ : Hindman.FinProdSet counterexampleSeqMul),
      a₃.1 = Multiplicative.ofAdd (3 : ℕ+) ∧
      a₄.1 = Multiplicative.ofAdd (4 : ℕ+) ∧
      a₇.1 = Multiplicative.ofAdd (7 : ℕ+) ∧
      a₁₀₀.1 = Multiplicative.ofAdd (100 : ℕ+) ∧
      (∃ (F : Finset ℕ+) (hF : F.Nonempty) (G : Finset ℕ+) (hG : G.Nonempty),
        Finset.sortedSemigroupProd F hF counterexampleSeqMul = a₃.1 ∧
        Finset.sortedSemigroupProd G hG counterexampleSeqMul = a₄.1 ∧
        F.max' hF < G.min' hG ∧
        Finset.sortedSemigroupProd (F ∪ G) (hF.mono Finset.subset_union_left)
          counterexampleSeqMul = a₇.1) ∧
      (∃ (F : Finset ℕ+) (hF : F.Nonempty) (G : Finset ℕ+) (hG : G.Nonempty),
        Finset.sortedSemigroupProd F hF counterexampleSeqMul = a₇.1 ∧
        Finset.sortedSemigroupProd G hG counterexampleSeqMul = a₁₀₀.1 ∧
        F.max' hF < G.min' hG) ∧
      (∀ (F : Finset ℕ+) (hF : F.Nonempty) (G : Finset ℕ+) (hG : G.Nonempty),
        Finset.sortedSemigroupProd F hF counterexampleSeqMul = a₄.1 →
        Finset.sortedSemigroupProd G hG counterexampleSeqMul = a₁₀₀.1 →
        ¬ F.max' hF < G.min' hG) := by
  let a₃ : Hindman.FinProdSet counterexampleSeqMul :=
    ⟨Multiplicative.ofAdd 3, {3}, Finset.singleton_nonempty 3, counterexampleSeqMul_singleton 3⟩
  let a₄ : Hindman.FinProdSet counterexampleSeqMul :=
    ⟨Multiplicative.ofAdd 4, {4}, Finset.singleton_nonempty 4, counterexampleSeqMul_singleton 4⟩
  let a₇ : Hindman.FinProdSet counterexampleSeqMul :=
    ⟨Multiplicative.ofAdd 7, {1}, Finset.singleton_nonempty 1, counterexampleSeqMul_singleton 1⟩
  let a₁₀₀ : Hindman.FinProdSet counterexampleSeqMul :=
    ⟨Multiplicative.ofAdd 100, {2}, Finset.singleton_nonempty 2, counterexampleSeqMul_singleton 2⟩
  refine ⟨a₃, a₄, a₇, a₁₀₀, rfl, rfl, rfl, rfl,
    ⟨{3}, Finset.singleton_nonempty 3, {4}, Finset.singleton_nonempty 4,
      counterexampleSeqMul_singleton 3, counterexampleSeqMul_singleton 4, by decide, ?_⟩,
    ⟨{1}, Finset.singleton_nonempty 1, {2}, Finset.singleton_nonempty 2,
      counterexampleSeqMul_singleton 1, counterexampleSeqMul_singleton 2, by decide⟩,
    fun F hF G hG hFa hGa hlt ↦ ?_⟩
  · have hlt34 : ∀ a ∈ ({3} : Finset ℕ+), ∀ b ∈ ({4} : Finset ℕ+), a < b := by
      intro a ha b hb; rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; decide
    rw [Finset.sortedSemigroupProd_union_of_lt (Finset.singleton_nonempty 3)
        (Finset.singleton_nonempty 4) hlt34,
      counterexampleSeqMul_singleton 3, counterexampleSeqMul_singleton 4]
    rfl
  · have hsorted_sum : ∀ (K : Finset ℕ+) (hK : K.Nonempty) (m : ℕ+),
        Finset.sortedSemigroupProd K hK counterexampleSeqMul = Multiplicative.ofAdd m →
        ∑ k ∈ K, (counterexampleSeq k : ℕ) = (m : ℕ) := by
      intro K hK m hm
      have hadj : ∀ (n : ℕ) (K : Finset ℕ+), K.card = n → (hK : K.Nonempty) →
          Finset.sortedSemigroupProd K hK counterexampleSeqMul =
            Multiplicative.ofAdd (Finset.sortedAddSemigroupSum K hK counterexampleSeq) := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro K hcard hK
          rcases eq_or_ne K.card 1 with h1 | hne1
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
            rw [Finset.sortedSemigroupProd_singleton, Finset.sortedAddSemigroupSum_singleton]; rfl
          · let x := K.min' hK
            let K' := K.erase x
            have hx : x ∈ K := Finset.min'_mem K hK
            have hK'_ne : K'.Nonempty := by
              by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
              exact hne1 (by
                rw [← Finset.insert_erase hx]; change (insert x K').card = 1; simp [hmt])
            have hU : ({x} : Finset ℕ+) ∪ K' = K := by
              ext y; simp only [K', Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
              refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ hx) (fun h ↦ h.2), fun hy ↦ ?_⟩
              by_cases hyx : y = x
              · exact Or.inl hyx
              · exact Or.inr ⟨hyx, hy⟩
            have hdisj : Disjoint ({x} : Finset ℕ+) K' :=
              Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x K)
            have h1 := Finset.sortedSemigroupProd_union_of_disjoint
              (Finset.singleton_nonempty x) hK'_ne hdisj counterexampleSeqMul
            have h2 := Finset.sortedAddSemigroupSum_union_of_disjoint
              (Finset.singleton_nonempty x) hK'_ne hdisj counterexampleSeq
            simp only [hU, Finset.sortedSemigroupProd_singleton,
              Finset.sortedAddSemigroupSum_singleton] at h1 h2
            rw [h1, h2, ih _ (hcard ▸ Finset.card_erase_lt_of_mem hx) _ rfl hK'_ne]; rfl
      have hadd := Multiplicative.ofAdd.injective ((hadj K.card K rfl hK).symm.trans hm)
      rw [← PNat.coe_sortedAddSemigroupSum K hK counterexampleSeq, hadd]
    have hsum4 : ∑ k ∈ F, (counterexampleSeq k : ℕ) = 4 := hsorted_sum F hF 4 hFa
    have hsum100 : ∑ k ∈ G, (counterexampleSeq k : ℕ) = 100 := hsorted_sum G hG 100 hGa
    have hF_ge4 : 4 ≤ F.max' hF := by
      have hsub : ∀ n ∈ F, (n : ℕ) ≤ 4 := fun n hn ↦ by
        by_contra hgt
        have hlt5 : 5 ≤ (n : ℕ) := Nat.lt_of_not_ge hgt
        have hge1005 := counterexampleSeq_ge_of_five_le hlt5
        have hle := Finset.single_le_sum (f := fun k ↦ (counterexampleSeq k : ℕ))
          (fun _ _ ↦ Nat.zero_le _) hn
        omega
      have h4mem : (4 : ℕ+) ∈ F := by
        by_contra h4
        have hsub3 : F ⊆ {3} := fun n hn ↦ by
          have hn4 := hsub n hn
          have hne4 : n ≠ 4 := fun h ↦ h4 (h ▸ hn)
          have h1 : n ≠ 1 := fun h1 ↦ by
            have hle := Finset.single_le_sum (f := fun k ↦ (counterexampleSeq k : ℕ))
              (fun _ _ ↦ Nat.zero_le _) hn
            have hv : (counterexampleSeq n : ℕ) = 7 := by rw [h1]; decide
            omega
          have h2 : n ≠ 2 := fun h2 ↦ by
            have hle := Finset.single_le_sum (f := fun k ↦ (counterexampleSeq k : ℕ))
              (fun _ _ ↦ Nat.zero_le _) hn
            have hv : (counterexampleSeq n : ℕ) = 100 := by rw [h2]; decide
            omega
          have h3val : ((3 : ℕ+) : ℕ) = 3 := rfl
          have h4val : ((4 : ℕ+) : ℕ) = 4 := rfl
          have h1val : ((1 : ℕ+) : ℕ) = 1 := rfl
          have h2val : ((2 : ℕ+) : ℕ) = 2 := rfl
          have hne1 : (n : ℕ) ≠ 1 := fun h ↦ h1 (PNat.coe_inj.mp (h.trans h1val.symm))
          have hne2 : (n : ℕ) ≠ 2 := fun h ↦ h2 (PNat.coe_inj.mp (h.trans h2val.symm))
          have hne4' : (n : ℕ) ≠ 4 := fun h ↦ hne4 (PNat.coe_inj.mp (h.trans h4val.symm))
          have hn3 : n = 3 := PNat.coe_inj.mp (by have := n.pos; omega)
          exact Finset.mem_singleton.mpr hn3
        have hle_sum : ∑ k ∈ F, (counterexampleSeq k : ℕ) ≤
            ∑ k ∈ ({3} : Finset ℕ+), (counterexampleSeq k : ℕ) :=
          Finset.sum_le_sum_of_subset hsub3
        have h3val : ∑ k ∈ ({3} : Finset ℕ+), (counterexampleSeq k : ℕ) = 3 := by
          rw [Finset.sum_singleton]; rfl
        omega
      exact Finset.le_max' F 4 h4mem
    have hG_min_le2 : G.min' hG ≤ 2 := by
      have h2mem : (2 : ℕ+) ∈ G := by
        by_contra h2
        have hlt5 : ∀ n ∈ G, (n : ℕ) < 5 := fun n hn ↦ by
          by_contra hge5
          have h5 : 5 ≤ (n : ℕ) := Nat.le_of_not_gt hge5
          have hge1005 := counterexampleSeq_ge_of_five_le h5
          have hle := Finset.single_le_sum (f := fun k ↦ (counterexampleSeq k : ℕ))
            (fun _ _ ↦ Nat.zero_le _) hn
          omega
        have hGsub : G ⊆ {1, 3, 4} := fun n hn ↦ by
          have := hlt5 n hn
          have hne2 : (n : ℕ) ≠ 2 := fun h ↦ by
            have hn2 : n = 2 := PNat.coe_inj.mp h
            exact h2 (hn2 ▸ hn)
          rcases (show (n : ℕ) = 1 ∨ (n : ℕ) = 3 ∨ (n : ℕ) = 4 by have := n.pos; omega)
            with h1 | h3 | h4
          · have hn1 : n = 1 := PNat.coe_inj.mp h1; rw [hn1]; decide
          · have hn3 : n = 3 := PNat.coe_inj.mp h3; rw [hn3]; decide
          · have hn4 : n = 4 := PNat.coe_inj.mp h4; rw [hn4]; decide
        have hle_sum : ∑ k ∈ G, (counterexampleSeq k : ℕ) ≤
            ∑ k ∈ ({1, 3, 4} : Finset ℕ+), (counterexampleSeq k : ℕ) :=
          Finset.sum_le_sum_of_subset hGsub
        have h134 : ∑ k ∈ ({1, 3, 4} : Finset ℕ+), (counterexampleSeq k : ℕ) = 14 := by
          calc ∑ k ∈ ({1, 3, 4} : Finset ℕ+), (counterexampleSeq k : ℕ)
            _ = ∑ k ∈ insert (1 : ℕ+) {3, 4}, (counterexampleSeq k : ℕ) := rfl
            _ = (counterexampleSeq 1 : ℕ) +
                ∑ k ∈ ({3, 4} : Finset ℕ+), (counterexampleSeq k : ℕ) :=
                Finset.sum_insert (by decide)
            _ = (counterexampleSeq 1 : ℕ) + ((counterexampleSeq 3 : ℕ) +
                ∑ k ∈ ({4} : Finset ℕ+), (counterexampleSeq k : ℕ)) := by
                rw [Finset.sum_insert (by decide)]
            _ = (counterexampleSeq 1 : ℕ) +
                ((counterexampleSeq 3 : ℕ) + (counterexampleSeq 4 : ℕ)) := by
                rw [Finset.sum_singleton]
            _ = 14 := by decide
        omega
      exact Finset.min'_le G 2 h2mem
    exact absurd (hF_ge4.trans_lt (hlt.trans_le hG_min_le2)) (by decide)

/-- **Repaired Example 1(2)**: when finite nonempty ordered products of `x : ℕ+ → S` are pairwise
distinct across distinct `F ∈ 𝒫_f(ℕ+)`, `FP(⟨xₙ⟩)` is an adequate partial semigroup. -/
theorem finProdPartialSemigroup_adequate {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (hinj : ∀ F₁ (h₁ : F₁.Nonempty) F₂ (h₂ : F₂.Nonempty),
      Finset.sortedSemigroupProd F₁ h₁ x = Finset.sortedSemigroupProd F₂ h₂ x → F₁ = F₂) :
    @PartialSemigroup.IsAdequate (Hindman.FinProdSet x)
      (Hindman.finProdPartialSemigroup x hinj) :=
  Hindman.isAdequate_finProdSet x hinj

end FinProdCounterexampleAndRepair

/-! ### 3. Stone--Čech Structure on Adequate Partial Semigroups (`Lemma 2.4` and `Theorem 2.6`) -/

section StoneCechPartialSemigroups

/-- `deltaSet S = ⋂_{H ∈ 𝒫_f(S)} closure (pure '' finsetDomain H)`. -/
theorem deltaSet_eq_inter_finsetDomain (S : Type*) [PartialSemigroup S] :
    Hindman.deltaSet S =
      ⋂ H : Finset S, closure ((pure : S → Ultrafilter S) '' PartialSemigroup.sigma H) :=
  Hindman.deltaSet_eq_iInter_closure_sigma S

/-- **Hindman--McCutcheon Lemma 2.4(a)**: for `x : S` and `q ∈ closure (pure '' domainSet x)`,
`partialMul (pure x) q` is defined and `A ∈ r ↔ leftPreimageSet x A ∈ q`. -/
theorem partialMul_pure_eq_some {S : Type*} [PartialSemigroup S]
    {x : S} {q : Ultrafilter S}
    (hq : q ∈ closure ((pure : S → Ultrafilter S) '' PartialSemigroup.phi x)) :
    ∃ r : Ultrafilter S, PartialSemigroup.pmul (pure x : Ultrafilter S) q = some r ∧
      ∀ A : Set S, A ∈ r ↔ PartialSemigroup.leftPreimage x A ∈ q := by
  have hx : PartialSemigroup.phi x ∈ q := by
    have hsub : closure ((pure : S → Ultrafilter S) '' PartialSemigroup.phi x) ⊆
        {u : Ultrafilter S | PartialSemigroup.phi x ∈ u} :=
      closure_minimal (fun _ ⟨y, hy, hp⟩ ↦ hp ▸ Ultrafilter.mem_pure.mpr hy)
        (ultrafilter_isClosed_basic _)
    exact hsub hq
  exact UltrafilterPartialSemigroup.pmul_pure_eq_some hx

/-- **Hindman--McCutcheon Lemma 2.4(b)**: for any `p : Ultrafilter S` and `q ∈ deltaSet S`,
`partialMul p q` is defined and `A ∈ r ↔ {x : S | leftPreimageSet x A ∈ q} ∈ p`. -/
theorem partialMul_eq_some_of_mem_deltaSet {S : Type*} [PartialSemigroup S]
    (p : Ultrafilter S) {q : Ultrafilter S} (hq : q ∈ Hindman.deltaSet S) :
    ∃ r : Ultrafilter S, PartialSemigroup.pmul p q = some r ∧
      ∀ A : Set S, A ∈ r ↔ {x : S | PartialSemigroup.leftPreimage x A ∈ q} ∈ p :=
  UltrafilterPartialSemigroup.pmul_eq_some_of_mem_deltaSet p hq

/-- **Hindman--McCutcheon Theorem 2.6**: if `S` is an adequate partial semigroup, then `deltaSet S`
is a nonempty compact Hausdorff right topological semigroup and contains an idempotent. -/
theorem deltaSet_compactRightTopological_exists_idempotent (S : Type*) [PartialSemigroup S]
    [PartialSemigroup.IsAdequate S] :
    CompactSpace (Hindman.deltaSet S) ∧
      IsRightTopologicalSemigroup (Hindman.deltaSet S) ∧
      ∃ p ∈ Hindman.deltaSet S,
        PartialSemigroup.pmul p p = some p :=
  ⟨inferInstance, inferInstance,
    UltrafilterPartialSemigroup.exists_isIdempotentElem_deltaSet S⟩

end StoneCechPartialSemigroups

end Papers.arxiv_2506_00369
