module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunsoo Cho, Eunmi Kim, Ae Ja Yee, "The
   Littlewood decomposition via colored Frobenius partitions", arXiv:2503.03121,
   https://arxiv.org/abs/2503.03121, DOI: https://doi.org/10.1007/s11139-025-01186-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SelfConjugate
public import Papers.arxiv_2503_03121.LittlewoodBijection
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# The Littlewood Decomposition of Self-Conjugate and Doubled Distinct Partitions

Formalizes the Frobenius-partition characterizations and Littlewood decompositions of
self-conjugate partitions (Olsson, on canonical `YoungDiagram.IsSelfConjugate` and
`Nat.Partition.IsSelfConjugate`) and doubled distinct partitions (Garvan–Kim–Stanton), together
with the partition-counting bijection for doubled distinct partitions (`distincts`), comparisons
with `YoungDiagram.pCoreQuotientEquiv` and `partitionLittlewoodEquiv`, and the two $t = 3$ worked
examples. All declarations live in `namespace Papers.arxiv_2503_03121`.

## Main declarations

- **Self-conjugate partitions** (on canonical `YoungDiagram.IsSelfConjugate`):
  `isSelfConjugate_iff_frobeniusTop_eq_frobeniusBot`,
  `youngColorSlice_selfConjugate_symm`, `isSelfConjugate_iff_youngColorSlice_symm`,
  `characteristicVector_selfConjugate_rev`, `isSelfConjugate_coreOfCharge_iff`,
  `isSelfConjugate_iff_littlewood`, `littlewood_of_isSelfConjugate`,
  `partitionLittlewoodEquiv_of_conjugate_eq`, `isSelfConjugate_iff_pCoreQuotientEquiv`,
  `exampleSC85543111`.
- **Doubled distinct partitions**: `IsDoubledDistinct`, `isDoubledDistinct_iff`,
  `instDecidableIsDoubledDistinct`, `isDoubledDistinct_bot`, `isDoubledDistinct_iff_forall`,
  `doubledDistinctOfFinset`, `isDoubledDistinct_doubledDistinctOfFinset`,
  `card_doubledDistinctOfFinset`, `doubledDistinctCount`, `doubledDistinctCount_two_mul`,
  `doubledDistinctCount_two_mul_add_one`, `ddPartner`,
  `zero_notMem_youngColorSlice_zero_fst_of_isDoubledDistinct`,
  `mem_youngColorSlice_zero_of_isDoubledDistinct`,
  `youngColorSlice_zero_snd_of_isDoubledDistinct`, `characteristicVector_zero_of_isDoubledDistinct`,
  `youngColorSlice_pos_of_isDoubledDistinct`, `characteristicVector_pos_of_isDoubledDistinct`,
  `isDoubledDistinct_iff_youngColorSlice`, `isDoubledDistinct_coreOfCharge_iff`,
  `isDoubledDistinct_iff_littlewood`, `littlewood_of_isDoubledDistinct`,
  `partitionLittlewoodEquiv_of_isDoubledDistinct`, `isDoubledDistinct_iff_pCoreQuotientEquiv`,
  `exampleDD96653111`.

## Source correspondence

Source file:
`Littlewood_decomposition_via_colored_Frobenius_partitions_re.tex`
(`arXiv:2503.03121`, Section 4 `\label{sec4}`, lines 704–893):
- Section 4.1 (`\label{sec:sc}`, lines 709–798): self-conjugate Frobenius characterization,
  Olsson's proposition (Proposition 3.5), color-slice proof, and the $t = 3$ example
  $\lambda = (8, 5, 5, 4, 3, 1, 1, 1)$ (reusing `YoungDiagram.IsSelfConjugate` from
  `PaperLib.Combinatorics.Young.SelfConjugate` and `Nat.Partition.selfConjugates` /
  `Nat.Partition.card_selfConjugates_eq_card_oddDistincts` from
  `PaperLib.Combinatorics.Young.SelfConjugateHooks`).
- Section 4.2 (`\label{sec:dd}`, lines 801–893): doubled distinct Frobenius characterization,
  $dd(n)$ bijection with distinct partitions of $n/2$, Garvan–Kim–Stanton Bijection 3, color-slice
  proof, and the $t = 3$ example $\mu = (9, 6, 6, 5, 3, 1, 1, 1)$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2503_03121

private theorem finset_val_sum_eq (S : Finset ℕ) : S.val.sum = ∑ x ∈ S, x := by
  change S.val.sum = (S.val.map id).sum; simp

/-! ### Part 1: Self-Conjugate Partitions -/

/-- A Young diagram is self-conjugate iff its Frobenius top and bottom rows coincide. -/
theorem isSelfConjugate_iff_frobeniusTop_eq_frobeniusBot (μ : YoungDiagram) :
    μ.IsSelfConjugate ↔ μ.frobeniusTop = μ.frobeniusBot := by
  refine ⟨fun h ↦ h.frobeniusBot_eq_frobeniusTop.symm,
    fun h ↦ YoungDiagram.eq_of_frobeniusTop_eq_and_frobeniusBot_eq
      (by rw [YoungDiagram.frobeniusTop_transpose, h])
      (by rw [YoungDiagram.frobeniusBot_transpose, h])⟩

/-! ### Color-slice symmetry and Olsson's theorem for self-conjugate partitions -/

/-- For a self-conjugate `μ`, the color-`j` and color-`j.rev` slices are row-swaps of each other. -/
theorem youngColorSlice_selfConjugate_symm {t : ℕ} (ht : 0 < t) {μ : YoungDiagram}
    (hμ : μ.IsSelfConjugate) (j : Fin t) :
    (youngColorSlice ht μ j).1 = (youngColorSlice ht μ j.rev).2 ∧
      (youngColorSlice ht μ j).2 = (youngColorSlice ht μ j.rev).1 := by
  rw [YoungDiagram.isSelfConjugate_iff] at hμ
  exact ⟨by conv_lhs => rw [← hμ]; exact youngColorSlice_transpose_fst ht μ j,
    by conv_lhs => rw [← hμ]; exact youngColorSlice_transpose_snd ht μ j⟩

/-- A Young diagram is self-conjugate iff its color slices satisfy the `j ↔ j.rev` swap symmetry. -/
theorem isSelfConjugate_iff_youngColorSlice_symm {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    μ.IsSelfConjugate ↔
      ∀ j : Fin t,
        (youngColorSlice ht μ j).1 = (youngColorSlice ht μ j.rev).2 ∧
          (youngColorSlice ht μ j).2 = (youngColorSlice ht μ j.rev).1 := by
  refine ⟨fun h j ↦ youngColorSlice_selfConjugate_symm ht h j, fun h ↦ ?_⟩
  rw [YoungDiagram.isSelfConjugate_iff]
  apply (youngColorSlicesEquiv ht).injective; apply Subtype.ext; funext j
  simp only [youngColorSlicesEquiv_apply]
  exact Prod.ext ((youngColorSlice_transpose_fst ht μ j).trans (h j).1.symm)
    ((youngColorSlice_transpose_snd ht μ j).trans (h j).2.symm)

/-- For a self-conjugate `μ`, reversing the color index negates the characteristic vector. -/
theorem characteristicVector_selfConjugate_rev {t : ℕ} (ht : 0 < t) {μ : YoungDiagram}
    (hμ : μ.IsSelfConjugate) (j : Fin t) :
    characteristicVector ht μ j.rev = -characteristicVector ht μ j := by
  rw [YoungDiagram.isSelfConjugate_iff] at hμ
  have h := characteristicVector_transpose ht μ j.rev; rwa [hμ, Fin.rev_rev] at h

/-- A $t$-core `coreOfCharge ht w hw` is self-conjugate iff $w_{t - 1 - j} = -w_j$ for all $j$. -/
theorem isSelfConjugate_coreOfCharge_iff {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ)
    (hw : ∑ j : Fin t, w j = 0) :
    (coreOfCharge ht w hw).IsSelfConjugate ↔ ∀ j : Fin t, w j.rev = -w j := by
  refine ⟨fun h j ↦ by
    have hv := characteristicVector_selfConjugate_rev ht h j
    rwa [characteristicVector_coreOfCharge] at hv, fun h ↦ ?_⟩
  rw [isSelfConjugate_iff_youngColorSlice_symm ht]; intro j
  simp only [youngColorSlice_coreOfCharge, coreColorSlice_def, h j]
  split_ifs with h1 h2 h2
  · have hw0 : w j = 0 := by omega
    simp [hw0]
  · simp [neg_neg]
  · simp
  · omega

/-- **Olsson's characterization of self-conjugate partitions** via the colored-Frobenius Littlewood
decomposition: `μ` is self-conjugate iff its $t$-core is self-conjugate and
$\mu_{(j)}' = \mu_{(t - 1 - j)}$ for all $j$. -/
theorem isSelfConjugate_iff_littlewood {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    μ.IsSelfConjugate ↔
      (littlewoodCore ht μ).IsSelfConjugate ∧
        ∀ j : Fin t, (littlewoodQuotient ht μ j).transpose = littlewoodQuotient ht μ j.rev := by
  constructor
  · intro hμ; refine ⟨?_, fun j ↦ ?_⟩
    · rw [littlewoodCore_def, isSelfConjugate_coreOfCharge_iff]
      exact fun j ↦ characteristicVector_selfConjugate_rev ht hμ j
    · obtain ⟨h1, h2⟩ := youngColorSlice_selfConjugate_symm ht hμ j
      rw [littlewoodQuotient_def, littlewoodQuotient_def, ← wrightPartition_swap, h1, h2]
  · rintro ⟨hcore, hquot⟩; rw [isSelfConjugate_iff_youngColorSlice_symm ht]; intro j
    have hvec : characteristicVector ht μ j.rev = -characteristicVector ht μ j := by
      have hv := characteristicVector_selfConjugate_rev ht hcore j
      rwa [characteristicVector_littlewoodCore] at hv
    have hpair : ((youngColorSlice ht μ j).2, (youngColorSlice ht μ j).1) =
        youngColorSlice ht μ j.rev := by
      apply wrightEquiv.injective; apply Prod.ext
      · dsimp only [wrightEquiv_apply]
        rw [arrayCharge_swap, ← characteristicVector_def, ← characteristicVector_def, hvec]
      · dsimp only [wrightEquiv_apply]
        rw [wrightPartition_swap, ← littlewoodQuotient_def, ← littlewoodQuotient_def, hquot j]
    exact ⟨congrArg Prod.snd hpair, congrArg Prod.fst hpair⟩

/-- Forward implication of Olsson's proposition for `littlewoodCore` and `littlewoodQuotient`. -/
theorem littlewood_of_isSelfConjugate {t : ℕ} (ht : 0 < t) {μ : YoungDiagram}
    (hμ : μ.IsSelfConjugate) :
    (littlewoodCore ht μ).IsSelfConjugate ∧
      ∀ j : Fin t, (littlewoodQuotient ht μ j).transpose = littlewoodQuotient ht μ j.rev :=
  (isSelfConjugate_iff_littlewood ht μ).mp hμ

private theorem ofPartition_partitionLittlewoodEquiv_core {t n : ℕ} (ht : 0 < t)
    (p : n.Partition) :
    YoungDiagram.ofPartition (partitionLittlewoodEquiv ht ⟨n, p⟩).1.1.2 =
      littlewoodCore ht (YoungDiagram.ofPartition p) := YoungDiagram.ofPartition_toPartition rfl

private theorem ofPartition_partitionLittlewoodEquiv_quot {t n : ℕ} (ht : 0 < t)
    (p : n.Partition) (j : Fin t) :
    YoungDiagram.ofPartition ((partitionLittlewoodEquiv ht ⟨n, p⟩).2 j).2 =
      littlewoodQuotient ht (YoungDiagram.ofPartition p) j :=
  YoungDiagram.ofPartition_toPartition rfl

private theorem sigma_partition_eq_of_ofPartition_eq {p q : Σ n : ℕ, n.Partition}
    (h : YoungDiagram.ofPartition p.2 = YoungDiagram.ofPartition q.2) : p = q := by
  rcases p with ⟨m, p⟩; rcases q with ⟨k, q⟩
  have hmk : m = k := by
    rw [← YoungDiagram.card_ofPartition p, ← YoungDiagram.card_ofPartition q, h]
  subst hmk; exact Sigma.ext rfl (heq_of_eq (YoungDiagram.ofPartition_injective h))

/-- `Nat.Partition` specialization of Olsson's proposition under `partitionLittlewoodEquiv`. -/
theorem partitionLittlewoodEquiv_of_conjugate_eq {t n : ℕ} (ht : 0 < t) {p : n.Partition}
    (hp : p.conjugate = p) :
    (partitionLittlewoodEquiv ht ⟨n, p⟩).1.1.2.conjugate =
        (partitionLittlewoodEquiv ht ⟨n, p⟩).1.1.2 ∧
      ∀ j : Fin t,
        (⟨((partitionLittlewoodEquiv ht ⟨n, p⟩).2 j).1,
            ((partitionLittlewoodEquiv ht ⟨n, p⟩).2 j).2.conjugate⟩ : Σ m : ℕ, m.Partition) =
          (partitionLittlewoodEquiv ht ⟨n, p⟩).2 j.rev := by
  have hμ := littlewood_of_isSelfConjugate ht
    (Nat.Partition.isSelfConjugate_iff_ofPartition.mp (Nat.Partition.isSelfConjugate_iff.mpr hp))
  refine ⟨?_, fun j ↦ sigma_partition_eq_of_ofPartition_eq ?_⟩
  · rw [← Nat.Partition.isSelfConjugate_iff, Nat.Partition.isSelfConjugate_iff_ofPartition,
      ofPartition_partitionLittlewoodEquiv_core]
    exact hμ.1
  · dsimp only
    rw [YoungDiagram.ofPartition_conjugate, ofPartition_partitionLittlewoodEquiv_quot,
      ofPartition_partitionLittlewoodEquiv_quot]
    exact hμ.2 j

/-- Olsson's characterization transferred to the James–Kerber abacus bijection
`YoungDiagram.pCoreQuotientEquiv`. -/
theorem isSelfConjugate_iff_pCoreQuotientEquiv {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    μ.IsSelfConjugate ↔
      (YoungDiagram.pCoreQuotientEquiv t ht μ).1.1.IsSelfConjugate ∧
        ∀ j : Fin t,
          ((YoungDiagram.pCoreQuotientEquiv t ht μ).2
            ⟨(j.1 + 1) % t, Nat.mod_lt _ ht⟩).transpose =
            (YoungDiagram.pCoreQuotientEquiv t ht μ).2
              ⟨(j.rev.1 + 1) % t, Nat.mod_lt _ ht⟩ := by
  rw [isSelfConjugate_iff_littlewood ht μ, littlewoodCore_eq_pCoreQuotientEquiv_fst ht μ]
  simp_rw [littlewoodQuotient_eq_pCoreQuotientEquiv_snd ht μ]

/-! ### Worked example: self-conjugate $\lambda = (8, 5, 5, 4, 3, 1, 1, 1)$ at $t = 3$ -/

private theorem rowLens_wrightPartition_of_shiftedBetaSet {A B : Finset ℕ} {L : List ℕ} {w : ℤ}
    (hL_pos : ∀ x ∈ L, 0 < x) (hL_sorted : L.SortedGE) (hw : arrayCharge A B = w)
    (hβ : ∀ z : ℤ,
      ((0 < z ∧ (z - 1).toNat ∈ A) ∨ (z ≤ 0 ∧ (-z).toNat ∉ B)) ↔
        z ≤ w - (L.length : ℤ) ∨ ∃ i : Fin L.length, (L[i] : ℤ) - (i.1 : ℤ) + w = z) :
    (wrightPartition A B).rowLens = L := by
  have hL := YoungDiagram.rowLens_ofRowLens_eq_self hL_pos (hw := hL_sorted)
  have heq : (wrightPartition A B).shiftedBetaSet w =
      (YoungDiagram.ofRowLens L hL_sorted).shiftedBetaSet w := by
    rw [← hw, shiftedBetaSet_wrightPartition]; ext z
    rw [Set.mem_ofPred_eq, YoungDiagram.mem_shiftedBetaSet_iff, hβ z, hw]
    have hcol : (YoungDiagram.ofRowLens L hL_sorted).colLen 0 = L.length := by
      rw [← YoungDiagram.length_rowLens, hL]
    refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases h with hle | ⟨i, hi⟩
      · exact ⟨(w - z).toNat, by
          rw [(YoungDiagram.ofRowLens L hL_sorted).intBetaNumber_eq_neg_of_colLen_le (by omega)]
          omega⟩
      · exact ⟨i.1, by
          rwa [YoungDiagram.intBetaNumber_apply, ← YoungDiagram.getD_rowLens, hL,
            List.getD_eq_getElem _ _ i.isLt]⟩
    · by_cases hlt : i < L.length
      · exact Or.inr ⟨⟨i, hlt⟩, by
          rwa [YoungDiagram.intBetaNumber_apply, ← YoungDiagram.getD_rowLens, hL,
            List.getD_eq_getElem _ _ hlt] at hi⟩
      · rw [(YoungDiagram.ofRowLens L hL_sorted).intBetaNumber_eq_neg_of_colLen_le
          (by omega)] at hi
        exact Or.inl (by omega)
  rw [(YoungDiagram.shiftedBetaSet_inj.mp heq).2, hL]

private theorem littlewoodCore_rowLens_of_vec {t : ℕ} (ht : 0 < t) {μ : YoungDiagram}
    {w : Fin t → ℤ} (hw : ∑ j : Fin t, w j = 0) (hvec : characteristicVector ht μ = w)
    {A B : Finset ℕ} (hA : (coreOfCharge ht w hw).frobeniusTop = A)
    (hB : (coreOfCharge ht w hw).frobeniusBot = B) {L : List ℕ}
    (hL : (wrightPartition A B).rowLens = L) : (littlewoodCore ht μ).rowLens = L := by
  have hcore_eq : littlewoodCore ht μ = coreOfCharge ht w hw := by
    apply (youngColorSlicesEquiv ht).injective; apply Subtype.ext; funext j
    simp [littlewoodCore_def, hvec]
  rw [hcore_eq, ← wrightPartition_frobenius (coreOfCharge ht w hw), hA, hB, hL]

private theorem frobenius_ofRowLensFin_durfee_four {v : Fin 8 → ℕ} (hv : Antitone v)
    (h3 : 3 < v 3) (h4 : v 4 ≤ 4) {A B : Finset ℕ}
    (hA : ({v 0 - 1, v 1 - 2, v 2 - 3, v 3 - 4} : Finset ℕ) = A)
    (hB : ((Finset.range 4).image fun i ↦
      (Finset.univ.filter fun r : Fin 8 ↦ i < v r).card - 1 - i) = B) :
    (YoungDiagram.ofRowLensFin v hv).frobeniusTop = A ∧
      (YoungDiagram.ofRowLensFin v hv).frobeniusBot = B := by
  have hd : (YoungDiagram.ofRowLensFin v hv).durfee = 4 := by
    have hlt : 3 < (YoungDiagram.ofRowLensFin v hv).durfee := by
      rw [YoungDiagram.lt_durfee_iff, YoungDiagram.mem_ofRowLensFin_iff]; exact ⟨by decide, h3⟩
    have hnot : ¬ 4 < (YoungDiagram.ofRowLensFin v hv).durfee := by
      rw [YoungDiagram.lt_durfee_iff, YoungDiagram.mem_ofRowLensFin_iff]
      rintro ⟨_, hlt4⟩; exact absurd hlt4 (not_lt.mpr h4)
    omega
  refine ⟨?_, ?_⟩
  · rw [YoungDiagram.frobeniusTop_def, hd, show Finset.range 4 = {0, 1, 2, 3} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, YoungDiagram.frobeniusArm_eq_rowLen_sub]
    rw [YoungDiagram.rowLen_ofRowLensFin v hv ⟨0, by decide⟩,
      YoungDiagram.rowLen_ofRowLensFin v hv ⟨1, by decide⟩,
      YoungDiagram.rowLen_ofRowLensFin v hv ⟨2, by decide⟩,
      YoungDiagram.rowLen_ofRowLensFin v hv ⟨3, by decide⟩]
    simpa [Nat.sub_sub] using hA
  · rw [YoungDiagram.frobeniusBot_def, hd]
    rw [Finset.image_congr (g := fun i ↦
      (Finset.univ.filter fun r : Fin 8 ↦ i < v r).card - 1 - i) (fun i _ ↦ by
        rw [YoungDiagram.frobeniusLeg_eq_colLen_sub, YoungDiagram.colLen_ofRowLensFin])]
    exact hB

private theorem characteristicVector_three_eq {μ : YoungDiagram} {w : Fin 3 → ℤ}
    {s₀ s₁ s₂ : Finset ℕ × Finset ℕ}
    (hs : youngColorSlice (by decide : 0 < 3) μ 0 = s₀ ∧
      youngColorSlice (by decide : 0 < 3) μ 1 = s₁ ∧
      youngColorSlice (by decide : 0 < 3) μ 2 = s₂)
    (h0 : arrayCharge s₀.1 s₀.2 = w 0) (h1 : arrayCharge s₁.1 s₁.2 = w 1)
    (h2 : arrayCharge s₂.1 s₂.2 = w 2) :
    characteristicVector (by decide : 0 < 3) μ = w := by
  funext j; fin_cases j <;> rw [characteristicVector_def]
  · simpa [hs.1] using h0
  · simpa [hs.2.1] using h1
  · simpa [hs.2.2] using h2

/-- The self-conjugate Young diagram $\lambda = (8, 5, 5, 4, 3, 1, 1, 1)$. -/
def exampleSC85543111 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![8, 5, 5, 4, 3, 1, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))

/-- Frobenius symbol of `(8, 5, 5, 4, 3, 1, 1, 1)`: top `{7, 3, 2, 0}`, bottom `{7, 3, 2, 0}`. -/
theorem exampleSC85543111_frobenius :
    exampleSC85543111.frobeniusTop = {7, 3, 2, 0} ∧
      exampleSC85543111.frobeniusBot = {7, 3, 2, 0} :=
  frobenius_ofRowLensFin_durfee_four _ (by decide) (by decide) (by decide) (by decide)

/-- `(8, 5, 5, 4, 3, 1, 1, 1)` is self-conjugate. -/
theorem exampleSC85543111_isSelfConjugate : exampleSC85543111.IsSelfConjugate := by
  rw [isSelfConjugate_iff_frobeniusTop_eq_frobeniusBot, exampleSC85543111_frobenius.1,
    exampleSC85543111_frobenius.2]

/-- Color slices of `(8, 5, 5, 4, 3, 1, 1, 1)` at $t = 3$. -/
theorem exampleSC85543111_colorSlices :
    have ht : 0 < 3 := by decide
    youngColorSlice ht exampleSC85543111 0 = ({1, 0}, {0}) ∧
      youngColorSlice ht exampleSC85543111 1 = ({2}, {2}) ∧
      youngColorSlice ht exampleSC85543111 2 = ({0}, {1, 0}) := by
  intro ht
  have htop : (kolitschMap ht exampleSC85543111).top = {⟨2, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩} := by
    rw [kolitschMap_top_eq, exampleSC85543111_frobenius.1]; decide
  have hbot : (kolitschMap ht exampleSC85543111).bot = {⟨2, 1⟩, ⟨1, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩} := by
    rw [kolitschMap_bot_eq, exampleSC85543111_frobenius.2]; decide
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [youngColorSlice_def, ColoredFrobeniusPartition.colorSlice_def,
      ColoredFrobeniusPartition.colorTopSlice_def, ColoredFrobeniusPartition.colorBotSlice_def,
      htop, hbot]; decide

/-- Worked example ($t = 3$, $\lambda = (8, 5, 5, 4, 3, 1, 1, 1)$): $3$-core `(1)` and $3$-quotient
`([1, 1], [3, 1, 1], [2])`. -/
theorem exampleSC85543111_littlewood :
    have ht : 0 < 3 := by decide
    (littlewoodCore ht exampleSC85543111).rowLens = [1] ∧
      (littlewoodQuotient ht exampleSC85543111 0).rowLens = [1, 1] ∧
      (littlewoodQuotient ht exampleSC85543111 1).rowLens = [3, 1, 1] ∧
      (littlewoodQuotient ht exampleSC85543111 2).rowLens = [2] := by
  intro ht
  have hs := exampleSC85543111_colorSlices
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hvec : characteristicVector ht exampleSC85543111 = ![1, 0, -1] :=
      characteristicVector_three_eq hs (by rw [arrayCharge_def]; decide)
        (by rw [arrayCharge_def]; decide) (by rw [arrayCharge_def]; decide)
    refine littlewoodCore_rowLens_of_vec ht (w := ![1, 0, -1]) (by decide) hvec
      (A := {0}) (B := {0})
      (by rw [coreOfCharge_def, youngColorSlicesEquiv_symm_apply, frobeniusTop_kolitschEquiv_symm]
          decide)
      (by rw [coreOfCharge_def, youngColorSlicesEquiv_symm_apply, frobeniusBot_kolitschEquiv_symm]
          decide) ?_
    refine rowLens_wrightPartition_of_shiftedBetaSet (w := 0) (by decide) (by decide)
      (by rw [arrayCharge_def]; decide) fun z ↦ ?_
    simp only [Finset.mem_singleton, Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false,
      List.length_cons, List.length_nil]
    change (0 < z ∧ (z - 1).toNat = 0) ∨ (z ≤ 0 ∧ (-z).toNat ≠ 0) ↔
      z ≤ 0 - (1 : ℤ) ∨ (1 : ℤ) - 0 + 0 = z; omega
  · rw [littlewoodQuotient_def, hs.1]
    refine rowLens_wrightPartition_of_shiftedBetaSet (w := 1) (by decide) (by decide)
      (by rw [arrayCharge_def]; decide) fun z ↦ ?_
    simp only [Finset.mem_singleton, Finset.mem_insert, Fin.exists_fin_succ, Fin.isValue,
      Fin.succ_zero_eq_one, IsEmpty.exists_iff, or_false, List.length_cons, List.length_nil]
    change (0 < z ∧ ((z - 1).toNat = 1 ∨ (z - 1).toNat = 0)) ∨ (z ≤ 0 ∧ (-z).toNat ≠ 0) ↔
      z ≤ 1 - (2 : ℤ) ∨ (1 : ℤ) - 0 + 1 = z ∨ (1 : ℤ) - 1 + 1 = z; omega
  · rw [littlewoodQuotient_def, hs.2.1]
    refine rowLens_wrightPartition_of_shiftedBetaSet (w := 0) (by decide) (by decide)
      (by rw [arrayCharge_def]; decide) fun z ↦ ?_
    simp only [Finset.mem_singleton, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, List.length_cons, List.length_nil]
    change (0 < z ∧ (z - 1).toNat = 2) ∨ (z ≤ 0 ∧ (-z).toNat ≠ 2) ↔
      z ≤ 0 - (3 : ℤ) ∨ (3 : ℤ) - 0 + 0 = z ∨ (1 : ℤ) - 1 + 0 = z ∨ (1 : ℤ) - 2 + 0 = z; omega
  · rw [littlewoodQuotient_def, hs.2.2]
    refine rowLens_wrightPartition_of_shiftedBetaSet (w := -1) (by decide) (by decide)
      (by rw [arrayCharge_def]; decide) fun z ↦ ?_
    simp only [Finset.mem_singleton, Finset.mem_insert, not_or, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, List.length_cons, List.length_nil]
    change (0 < z ∧ (z - 1).toNat = 0) ∨ (z ≤ 0 ∧ (-z).toNat ≠ 1 ∧ (-z).toNat ≠ 0) ↔
      z ≤ -1 - (1 : ℤ) ∨ (2 : ℤ) - 0 + (-1) = z; omega

/-! ### Part 2: Doubled Distinct Partitions -/

/-- A Young diagram `μ` is doubled distinct when every entry of `μ.frobeniusTop` is positive and
`μ.frobeniusBot = μ.frobeniusTop.image (· - 1)`. -/
def IsDoubledDistinct (μ : YoungDiagram) : Prop :=
  (∀ a ∈ μ.frobeniusTop, 0 < a) ∧ μ.frobeniusBot = μ.frobeniusTop.image (· - 1)

/-- Characterization of `IsDoubledDistinct` via `frobeniusTop` and `frobeniusBot`. -/
@[simp, grind =]
theorem isDoubledDistinct_iff (μ : YoungDiagram) :
    IsDoubledDistinct μ ↔
      (∀ a ∈ μ.frobeniusTop, 0 < a) ∧ μ.frobeniusBot = μ.frobeniusTop.image (· - 1) := Iff.rfl

/-- Decidability of `IsDoubledDistinct`. -/
instance instDecidableIsDoubledDistinct (μ : YoungDiagram) : Decidable (IsDoubledDistinct μ) :=
  inferInstanceAs
    (Decidable ((∀ a ∈ μ.frobeniusTop, 0 < a) ∧ μ.frobeniusBot = μ.frobeniusTop.image (· - 1)))

/-- The empty Young diagram `⊥` is doubled distinct. -/
theorem isDoubledDistinct_bot : IsDoubledDistinct ⊥ := by simp [isDoubledDistinct_iff]

/-- Pointwise membership characterization of `IsDoubledDistinct`. -/
theorem isDoubledDistinct_iff_forall (μ : YoungDiagram) :
    IsDoubledDistinct μ ↔
      0 ∉ μ.frobeniusTop ∧ ∀ b : ℕ, b ∈ μ.frobeniusBot ↔ b + 1 ∈ μ.frobeniusTop := by
  rw [isDoubledDistinct_iff]; constructor
  · rintro ⟨hpos, hbot⟩
    refine ⟨fun h0 ↦ Nat.lt_irrefl 0 (hpos 0 h0), fun b ↦ ?_⟩
    rw [hbot, Finset.mem_image]
    exact ⟨fun ⟨a, ha, hab⟩ ↦ by have := hpos a ha; rwa [← hab, Nat.sub_add_cancel this],
      fun hb ↦ ⟨b + 1, hb, Nat.add_sub_cancel b 1⟩⟩
  · rintro ⟨h0, hiff⟩
    refine ⟨fun a ha ↦ Nat.pos_of_ne_zero fun ha0 ↦ h0 (by subst ha0; exact ha), ?_⟩
    ext b; rw [hiff b, Finset.mem_image]
    exact ⟨fun hb ↦ ⟨b + 1, hb, Nat.add_sub_cancel b 1⟩, fun ⟨a, ha, hab⟩ ↦ by
      have : 0 < a := Nat.pos_of_ne_zero fun ha0 ↦ h0 (by subst ha0; exact ha)
      rwa [← hab, Nat.sub_add_cancel this]⟩

/-- Doubled distinct Young diagram $\lambda\lambda$ attached to a finite set `A` of positive
integers. -/
def doubledDistinctOfFinset (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) : YoungDiagram :=
  YoungDiagram.ofFrobeniusSets A (A.image (· - 1)) (by
    symm; refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    have := hA x hx; have := hA y hy; omega)

/-- The Frobenius top row of `doubledDistinctOfFinset A hA` is `A`. -/
@[simp, grind =]
theorem frobeniusTop_doubledDistinctOfFinset (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    (doubledDistinctOfFinset A hA).frobeniusTop = A :=
  YoungDiagram.frobeniusTop_ofFrobeniusSets _ _ _

/-- The Frobenius bottom row of `doubledDistinctOfFinset A hA` is `A.image (· - 1)`. -/
@[simp, grind =]
theorem frobeniusBot_doubledDistinctOfFinset (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    (doubledDistinctOfFinset A hA).frobeniusBot = A.image (· - 1) :=
  YoungDiagram.frobeniusBot_ofFrobeniusSets _ _ _

/-- Every diagram constructed by `doubledDistinctOfFinset` is doubled distinct. -/
theorem isDoubledDistinct_doubledDistinctOfFinset (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    IsDoubledDistinct (doubledDistinctOfFinset A hA) := ⟨by simpa using hA, by simp⟩

/-- The cell count of a doubled distinct Young diagram equals `2 * ∑ a ∈ μ.frobeniusTop, a`. -/
theorem card_eq_two_mul_sum_frobeniusTop_of_isDoubledDistinct {μ : YoungDiagram}
    (hμ : IsDoubledDistinct μ) : μ.card = 2 * ∑ a ∈ μ.frobeniusTop, a := by
  obtain ⟨hpos, hbot⟩ := hμ
  rw [YoungDiagram.card_eq_durfee_add_sum_top_bot, ← YoungDiagram.card_frobeniusTop, hbot]
  have hsum_img : ∑ b ∈ μ.frobeniusTop.image (· - 1), b = ∑ a ∈ μ.frobeniusTop, (a - 1) :=
    Finset.sum_image fun x hx y hy hxy ↦ by have := hpos x hx; have := hpos y hy; omega
  have hadd : μ.frobeniusTop.card + ∑ a ∈ μ.frobeniusTop, (a - 1) = ∑ a ∈ μ.frobeniusTop, a := by
    rw [show μ.frobeniusTop.card = ∑ _a ∈ μ.frobeniusTop, 1 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha ↦ by have := hpos a ha; omega
  rw [hsum_img]; omega

/-- The cell count of `doubledDistinctOfFinset A hA` equals `2 * ∑ a ∈ A, a`. -/
theorem card_doubledDistinctOfFinset (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    (doubledDistinctOfFinset A hA).card = 2 * ∑ a ∈ A, a := by
  simpa using card_eq_two_mul_sum_frobeniusTop_of_isDoubledDistinct
    (isDoubledDistinct_doubledDistinctOfFinset A hA)

/-- The number $dd(n)$ of doubled distinct partitions of $n$. -/
noncomputable def doubledDistinctCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : n.Partition ↦ IsDoubledDistinct (YoungDiagram.ofPartition p)).card

/-- Definitional formula for `doubledDistinctCount`. -/
theorem doubledDistinctCount_def (n : ℕ) :
    doubledDistinctCount n =
      (Finset.univ.filter fun p : n.Partition ↦
        IsDoubledDistinct (YoungDiagram.ofPartition p)).card := rfl

/-- Bijection between doubled distinct partitions of `2 * k` and distinct partitions of `k`. -/
theorem doubledDistinctCount_two_mul (k : ℕ) :
    doubledDistinctCount (2 * k) = (Nat.Partition.distincts k).card := by
  rw [doubledDistinctCount_def]
  refine Finset.card_bij
    (fun p hp ↦
      ⟨(YoungDiagram.ofPartition p).frobeniusTop.val,
        fun {a} ha ↦ ((Finset.mem_filter.mp hp).2.1 a (Finset.mem_val.mp ha)),
        by
          have hcard := card_eq_two_mul_sum_frobeniusTop_of_isDoubledDistinct
            (Finset.mem_filter.mp hp).2
          rw [YoungDiagram.card_ofPartition] at hcard; rw [finset_val_sum_eq]; omega⟩)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nodup _⟩)
    (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_)
  · have htop := Finset.val_injective (congrArg Nat.Partition.parts h)
    exact YoungDiagram.ofPartition_injective
      (YoungDiagram.eq_of_frobeniusTop_eq_and_frobeniusBot_eq htop
        (by rw [(Finset.mem_filter.mp hp₁).2.2, (Finset.mem_filter.mp hp₂).2.2, htop]))
  · rw [Nat.Partition.distincts, Finset.mem_filter] at hq
    let A : Finset ℕ := q.parts.toFinset
    have hA_val : A.val = q.parts := Multiset.dedup_eq_self.mpr hq.2
    have hA_pos : ∀ a ∈ A, 0 < a := fun a ha ↦ q.parts_pos (Multiset.mem_toFinset.mp ha)
    let μ := doubledDistinctOfFinset A hA_pos
    have hcard : μ.card = 2 * k := by
      rw [card_doubledDistinctOfFinset, ← finset_val_sum_eq, hA_val, q.parts_sum]
    refine ⟨μ.toPartition hcard, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [YoungDiagram.ofPartition_toPartition hcard]
      exact isDoubledDistinct_doubledDistinctOfFinset A hA_pos⟩, ?_⟩
    ext1; dsimp only
    rw [YoungDiagram.ofPartition_toPartition hcard, frobeniusTop_doubledDistinctOfFinset, hA_val]

/-- Every doubled distinct partition has even size, so $dd(2k + 1) = 0$. -/
theorem doubledDistinctCount_two_mul_add_one (k : ℕ) :
    doubledDistinctCount (2 * k + 1) = 0 := by
  rw [doubledDistinctCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hdd
  have hcard := card_eq_two_mul_sum_frobeniusTop_of_isDoubledDistinct hdd
  rw [YoungDiagram.card_ofPartition] at hcard; omega

/-! ### Color-slice structure and Garvan–Kim–Stanton Bijection 3 for doubled distinct partitions -/

/-- The color involution $j \mapsto (t - j) \bmod t$ on `Fin t`, fixing `0` and pairing
$j \leftrightarrow t - j$ for $1 \le j \le t - 1$. -/
def ddPartner {t : ℕ} (ht : 0 < t) (j : Fin t) : Fin t := ⟨(t - j.val) % t, Nat.mod_lt _ ht⟩

/-- `ddPartner` fixes color `0`. -/
@[simp, grind =]
theorem ddPartner_zero {t : ℕ} (ht : 0 < t) : ddPartner ht ⟨0, ht⟩ = ⟨0, ht⟩ := by
  apply Fin.ext; simp [ddPartner]

/-- For nonzero color `j` (`0 < j.val`), `ddPartner ht j = ⟨t - j.val, _⟩`. -/
@[simp, grind =]
theorem ddPartner_pos {t : ℕ} (ht : 0 < t) (j : Fin t) (hj : 0 < j.val) :
    ddPartner ht j = ⟨t - j.val, by omega⟩ := by
  apply Fin.ext; simp only [ddPartner]; exact Nat.mod_eq_of_lt (by omega)

/-- `ddPartner` is an involution on `Fin t`. -/
@[simp, grind =]
theorem ddPartner_ddPartner {t : ℕ} (ht : 0 < t) (j : Fin t) :
    ddPartner ht (ddPartner ht j) = j := by
  rcases Nat.eq_zero_or_pos j.val with hj0 | hj
  · rw [show j = ⟨0, ht⟩ from Fin.ext hj0, ddPartner_zero, ddPartner_zero]
  · rw [ddPartner_pos ht j hj, ddPartner_pos ht ⟨t - j.val, by omega⟩ (by dsimp only; omega)]
    exact Fin.ext (by dsimp only; have := j.isLt; omega)

/-- For a doubled distinct `μ`, `0` does not lie in the top row of the color-`0` slice. -/
theorem zero_notMem_youngColorSlice_zero_fst_of_isDoubledDistinct {t : ℕ} (ht : 0 < t)
    {μ : YoungDiagram} (hμ : IsDoubledDistinct μ) : 0 ∉ (youngColorSlice ht μ ⟨0, ht⟩).1 := by
  rw [mem_youngColorSlice_fst_iff, mul_zero, add_zero]
  exact ((isDoubledDistinct_iff_forall μ).mp hμ).1

/-- Column map at color `0` for doubled distinct partitions: for `0 < q`,
`q ∈ (youngColorSlice ht μ ⟨0, ht⟩).1 ↔ q - 1 ∈ (youngColorSlice ht μ ⟨0, ht⟩).2`. -/
theorem mem_youngColorSlice_zero_of_isDoubledDistinct {t : ℕ} (ht : 0 < t) {μ : YoungDiagram}
    (hμ : IsDoubledDistinct μ) {q : ℕ} (hq : 0 < q) :
    q ∈ (youngColorSlice ht μ ⟨0, ht⟩).1 ↔ q - 1 ∈ (youngColorSlice ht μ ⟨0, ht⟩).2 := by
  rw [mem_youngColorSlice_fst_iff, mem_youngColorSlice_snd_iff,
    ((isDoubledDistinct_iff_forall μ).mp hμ).2]
  have hmul : t * (q - 1) + t = t * q := by rw [← mul_add_one, show q - 1 + 1 = q by omega]
  rw [show t * (q - 1) + (t - 1 - 0) + 1 = t * q + 0 by omega]

/-- For a doubled distinct `μ`, `(youngColorSlice ht μ ⟨0, ht⟩).2` is the `· - 1` image of `.1`. -/
theorem youngColorSlice_zero_snd_of_isDoubledDistinct {t : ℕ} (ht : 0 < t) {μ : YoungDiagram}
    (hμ : IsDoubledDistinct μ) :
    (youngColorSlice ht μ ⟨0, ht⟩).2 = (youngColorSlice ht μ ⟨0, ht⟩).1.image (· - 1) := by
  have h0 := zero_notMem_youngColorSlice_zero_fst_of_isDoubledDistinct ht hμ
  ext b; rw [Finset.mem_image]; constructor
  · intro hb; refine ⟨b + 1, ?_, Nat.add_sub_cancel b 1⟩
    rw [mem_youngColorSlice_zero_of_isDoubledDistinct ht hμ (by omega : 0 < b + 1),
      Nat.add_sub_cancel]; exact hb
  · rintro ⟨q, hq, rfl⟩
    exact (mem_youngColorSlice_zero_of_isDoubledDistinct ht hμ
      (Nat.pos_of_ne_zero fun hq0 ↦ h0 (by subst hq0; exact hq))).mp hq

/-- For a doubled distinct `μ`, the color-`0` entry of the characteristic vector is `0`. -/
theorem characteristicVector_zero_of_isDoubledDistinct {t : ℕ} (ht : 0 < t) {μ : YoungDiagram}
    (hμ : IsDoubledDistinct μ) : characteristicVector ht μ ⟨0, ht⟩ = 0 := by
  have h0 := zero_notMem_youngColorSlice_zero_fst_of_isDoubledDistinct ht hμ
  rw [characteristicVector_def, arrayCharge_def,
    youngColorSlice_zero_snd_of_isDoubledDistinct ht hμ, Finset.card_image_of_injOn]
  · exact sub_self _
  · intro x hx y hy hxy
    have : 0 < x := Nat.pos_of_ne_zero fun h ↦ h0 (by subst h; exact hx)
    have : 0 < y := Nat.pos_of_ne_zero fun h ↦ h0 (by subst h; exact hy)
    dsimp only at hxy; omega

/-- Column map at nonzero color `j`: for a doubled distinct `μ` and `0 < j.val`,
the color-`j` and color-`(t - j)` slices are swaps of each other. -/
theorem youngColorSlice_pos_of_isDoubledDistinct {t : ℕ} (ht : 0 < t) {μ : YoungDiagram}
    (hμ : IsDoubledDistinct μ) (j : Fin t) (hj : 0 < j.val) :
    (youngColorSlice ht μ j).1 = (youngColorSlice ht μ ⟨t - j.val, by omega⟩).2 ∧
      (youngColorSlice ht μ j).2 = (youngColorSlice ht μ ⟨t - j.val, by omega⟩).1 := by
  have hiff := ((isDoubledDistinct_iff_forall μ).mp hμ).2
  have h1 : ∀ (k : Fin t) (hk : 0 < k.val),
      (youngColorSlice ht μ k).1 = (youngColorSlice ht μ ⟨t - k.val, by omega⟩).2 := by
    intro k hk; ext q; rw [mem_youngColorSlice_fst_iff, mem_youngColorSlice_snd_iff, hiff]
    have := k.isLt; rw [show t * q + (t - 1 - (t - k.val)) + 1 = t * q + k.val by omega]
  refine ⟨h1 j hj, ?_⟩
  have := j.isLt; have h2 := h1 ⟨t - j.val, by omega⟩ (by dsimp only; omega)
  rw [show (⟨t - (t - j.val), by omega⟩ : Fin t) = j from Fin.ext (by dsimp only; omega)] at h2
  exact h2.symm

/-- For a doubled distinct `μ` and nonzero color `j`, $w_{t - j} = -w_j$. -/
theorem characteristicVector_pos_of_isDoubledDistinct {t : ℕ} (ht : 0 < t) {μ : YoungDiagram}
    (hμ : IsDoubledDistinct μ) (j : Fin t) (hj : 0 < j.val) :
    characteristicVector ht μ ⟨t - j.val, by omega⟩ = -characteristicVector ht μ j := by
  obtain ⟨h1, h2⟩ := youngColorSlice_pos_of_isDoubledDistinct ht hμ j hj
  rw [characteristicVector_def, characteristicVector_def, ← h1, ← h2, arrayCharge_swap]

/-- Color-slice characterization of doubled distinct Young diagrams. -/
theorem isDoubledDistinct_iff_youngColorSlice {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    IsDoubledDistinct μ ↔
      (0 ∉ (youngColorSlice ht μ ⟨0, ht⟩).1 ∧
        (youngColorSlice ht μ ⟨0, ht⟩).2 = (youngColorSlice ht μ ⟨0, ht⟩).1.image (· - 1)) ∧
      ∀ (j : Fin t) (hj : 0 < j.val),
        (youngColorSlice ht μ j).1 = (youngColorSlice ht μ ⟨t - j.val, by omega⟩).2 ∧
          (youngColorSlice ht μ j).2 = (youngColorSlice ht μ ⟨t - j.val, by omega⟩).1 := by
  refine ⟨fun hμ ↦ ⟨⟨zero_notMem_youngColorSlice_zero_fst_of_isDoubledDistinct ht hμ,
      youngColorSlice_zero_snd_of_isDoubledDistinct ht hμ⟩,
    fun j hj ↦ youngColorSlice_pos_of_isDoubledDistinct ht hμ j hj⟩, ?_⟩
  rintro ⟨⟨h0, h0img⟩, hpos⟩; rw [isDoubledDistinct_iff_forall]
  refine ⟨fun hmem ↦ h0 ((mem_youngColorSlice_fst_iff ht).mpr (by simpa using hmem)), fun b ↦ ?_⟩
  let q := b / t; let r := b % t
  have hr : r < t := Nat.mod_lt b ht; have hb : b = t * q + r := (Nat.div_add_mod b t).symm
  by_cases hrt : r = t - 1
  · have hb_eq : b = t * q + (t - 1 - 0) := by omega
    have hb1_eq : b + 1 = t * (q + 1) + 0 := by rw [mul_add, mul_one, add_zero]; omega
    conv_lhs => rw [hb_eq]
    conv_rhs => rw [hb1_eq]
    rw [← mem_youngColorSlice_snd_iff ht (j := ⟨0, ht⟩), h0img, Finset.mem_image,
      ← mem_youngColorSlice_fst_iff ht (j := ⟨0, ht⟩)]
    exact ⟨fun ⟨a, ha, haq⟩ ↦ by
        have : 0 < a := Nat.pos_of_ne_zero fun h ↦ h0 (by subst h; exact ha)
        rwa [show q + 1 = a by omega],
      fun hq1 ↦ ⟨q + 1, hq1, Nat.add_sub_cancel q 1⟩⟩
  · let j : Fin t := ⟨r + 1, by omega⟩
    have hmem := congrArg (q ∈ ·) (hpos j (Nat.succ_pos r)).1
    simp only [eq_iff_iff, mem_youngColorSlice_fst_iff, mem_youngColorSlice_snd_iff] at hmem
    have hb1_eq : t * q + j.val = b + 1 := by dsimp only [j]; omega
    have hb_eq : t * q + (t - 1 - (t - j.val)) = b := by dsimp only [j]; omega
    rw [hb1_eq, hb_eq] at hmem; exact hmem.symm

/-- A $t$-core `coreOfCharge ht w hw` is doubled distinct iff $w_0 = 0$ and $w_{t - j} = -w_j$
for all $1 \le j \le t - 1$. -/
theorem isDoubledDistinct_coreOfCharge_iff {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ)
    (hw : ∑ j : Fin t, w j = 0) :
    IsDoubledDistinct (coreOfCharge ht w hw) ↔
      w ⟨0, ht⟩ = 0 ∧ ∀ (j : Fin t) (hj : 0 < j.val), w ⟨t - j.val, by omega⟩ = -w j := by
  refine ⟨fun h ↦ ⟨by
      have h0 := characteristicVector_zero_of_isDoubledDistinct ht h
      rwa [characteristicVector_coreOfCharge] at h0,
    fun j hj ↦ by
      have hp := characteristicVector_pos_of_isDoubledDistinct ht h j hj
      rwa [characteristicVector_coreOfCharge] at hp⟩, ?_⟩
  rintro ⟨h0, hpos⟩; rw [isDoubledDistinct_iff_youngColorSlice ht]
  refine ⟨by simp [youngColorSlice_coreOfCharge, coreColorSlice_def, h0], fun j hj ↦ ?_⟩
  simp only [youngColorSlice_coreOfCharge, coreColorSlice_def, hpos j hj]
  split_ifs with h1 h2 h2
  · have hw0 : w j = 0 := by omega
    simp [hw0]
  · simp [neg_neg]
  · simp
  · omega

private theorem wrightPartition_eq_ofFrobeniusSets_of_charge_zero {A B : Finset ℕ}
    (h : arrayCharge A B = 0) :
    wrightPartition A B = YoungDiagram.ofFrobeniusSets A B (by rw [arrayCharge_def] at h; omega) :=
  by
  have hAB : A.card = B.card := by rw [arrayCharge_def] at h; omega
  have hf := wrightPartition_frobenius (YoungDiagram.ofFrobeniusSets A B hAB)
  rwa [YoungDiagram.frobeniusTop_ofFrobeniusSets, YoungDiagram.frobeniusBot_ofFrobeniusSets] at hf

/-- **Garvan–Kim–Stanton Bijection 3 characterization of doubled distinct partitions** via the
colored-Frobenius Littlewood decomposition: `μ` is doubled distinct iff its $t$-core and $0$-th
$t$-quotient are doubled distinct and $\mu_{(j)}' = \mu_{(t - j)}$ for $1 \le j \le t - 1$. -/
theorem isDoubledDistinct_iff_littlewood {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    IsDoubledDistinct μ ↔
      IsDoubledDistinct (littlewoodCore ht μ) ∧
        IsDoubledDistinct (littlewoodQuotient ht μ ⟨0, ht⟩) ∧
        ∀ (j : Fin t) (hj : 0 < j.val),
          (littlewoodQuotient ht μ j).transpose = littlewoodQuotient ht μ ⟨t - j.val, by omega⟩ :=
  by
  constructor
  · intro hμ; have h0 := characteristicVector_zero_of_isDoubledDistinct ht hμ
    refine ⟨?_, ?_, fun j hj ↦ ?_⟩
    · rw [littlewoodCore_def, isDoubledDistinct_coreOfCharge_iff]
      exact ⟨h0, fun j hj ↦ characteristicVector_pos_of_isDoubledDistinct ht hμ j hj⟩
    · rw [littlewoodQuotient_def,
        wrightPartition_eq_ofFrobeniusSets_of_charge_zero (by rwa [← characteristicVector_def]),
        isDoubledDistinct_iff, YoungDiagram.frobeniusTop_ofFrobeniusSets,
        YoungDiagram.frobeniusBot_ofFrobeniusSets]
      have h0not := zero_notMem_youngColorSlice_zero_fst_of_isDoubledDistinct ht hμ
      exact ⟨fun a ha ↦ Nat.pos_of_ne_zero fun h ↦ h0not (by subst h; exact ha),
        youngColorSlice_zero_snd_of_isDoubledDistinct ht hμ⟩
    · obtain ⟨h1, h2⟩ := youngColorSlice_pos_of_isDoubledDistinct ht hμ j hj
      rw [littlewoodQuotient_def, littlewoodQuotient_def, ← wrightPartition_swap, h1, h2]
  · rintro ⟨hcore, hq0, hqpos⟩
    have h0 : characteristicVector ht μ ⟨0, ht⟩ = 0 := by
      have hv := characteristicVector_zero_of_isDoubledDistinct ht hcore
      rwa [characteristicVector_littlewoodCore] at hv
    have hvec : ∀ (j : Fin t) (hj : 0 < j.val),
        characteristicVector ht μ ⟨t - j.val, by omega⟩ = -characteristicVector ht μ j :=
      fun j hj ↦ by
        have hv := characteristicVector_pos_of_isDoubledDistinct ht hcore j hj
        rwa [characteristicVector_littlewoodCore] at hv
    rw [isDoubledDistinct_iff_youngColorSlice ht]; refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [littlewoodQuotient_def,
        wrightPartition_eq_ofFrobeniusSets_of_charge_zero (by rwa [← characteristicVector_def]),
        isDoubledDistinct_iff, YoungDiagram.frobeniusTop_ofFrobeniusSets,
        YoungDiagram.frobeniusBot_ofFrobeniusSets] at hq0
      exact ⟨fun hmem ↦ Nat.lt_irrefl 0 (hq0.1 0 hmem), hq0.2⟩
    · have hpair : ((youngColorSlice ht μ j).2, (youngColorSlice ht μ j).1) =
          youngColorSlice ht μ ⟨t - j.val, by omega⟩ := by
        apply wrightEquiv.injective; apply Prod.ext
        · dsimp only [wrightEquiv_apply]
          rw [arrayCharge_swap, ← characteristicVector_def, ← characteristicVector_def, hvec j hj]
        · dsimp only [wrightEquiv_apply]
          rw [wrightPartition_swap, ← littlewoodQuotient_def, ← littlewoodQuotient_def, hqpos j hj]
      exact ⟨congrArg Prod.snd hpair, congrArg Prod.fst hpair⟩

/-- Forward implication of Garvan–Kim–Stanton Bijection 3 for `littlewoodCore` and
`littlewoodQuotient`. -/
theorem littlewood_of_isDoubledDistinct {t : ℕ} (ht : 0 < t) {μ : YoungDiagram}
    (hμ : IsDoubledDistinct μ) :
    IsDoubledDistinct (littlewoodCore ht μ) ∧
      IsDoubledDistinct (littlewoodQuotient ht μ ⟨0, ht⟩) ∧
      ∀ (j : Fin t) (hj : 0 < j.val),
        (littlewoodQuotient ht μ j).transpose = littlewoodQuotient ht μ ⟨t - j.val, by omega⟩ :=
  (isDoubledDistinct_iff_littlewood ht μ).mp hμ

/-- `Nat.Partition` specialization of Garvan–Kim–Stanton Bijection 3 under
`partitionLittlewoodEquiv`. -/
theorem partitionLittlewoodEquiv_of_isDoubledDistinct {t n : ℕ} (ht : 0 < t) {p : n.Partition}
    (hp : IsDoubledDistinct (YoungDiagram.ofPartition p)) :
    IsDoubledDistinct (YoungDiagram.ofPartition (partitionLittlewoodEquiv ht ⟨n, p⟩).1.1.2) ∧
      IsDoubledDistinct
        (YoungDiagram.ofPartition ((partitionLittlewoodEquiv ht ⟨n, p⟩).2 ⟨0, ht⟩).2) ∧
      ∀ (j : Fin t) (hj : 0 < j.val),
        (⟨((partitionLittlewoodEquiv ht ⟨n, p⟩).2 j).1,
            ((partitionLittlewoodEquiv ht ⟨n, p⟩).2 j).2.conjugate⟩ : Σ m : ℕ, m.Partition) =
          (partitionLittlewoodEquiv ht ⟨n, p⟩).2 ⟨t - j.val, by omega⟩ := by
  have hμ := littlewood_of_isDoubledDistinct ht hp
  refine ⟨?_, ?_, fun j hj ↦ sigma_partition_eq_of_ofPartition_eq ?_⟩
  · rw [ofPartition_partitionLittlewoodEquiv_core]; exact hμ.1
  · rw [ofPartition_partitionLittlewoodEquiv_quot]; exact hμ.2.1
  · dsimp only
    rw [YoungDiagram.ofPartition_conjugate, ofPartition_partitionLittlewoodEquiv_quot,
      ofPartition_partitionLittlewoodEquiv_quot]
    exact hμ.2.2 j hj

/-- Garvan–Kim–Stanton Bijection 3 transferred to the James–Kerber abacus bijection
`YoungDiagram.pCoreQuotientEquiv`. -/
theorem isDoubledDistinct_iff_pCoreQuotientEquiv {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    IsDoubledDistinct μ ↔
      IsDoubledDistinct (YoungDiagram.pCoreQuotientEquiv t ht μ).1.1 ∧
        IsDoubledDistinct
          ((YoungDiagram.pCoreQuotientEquiv t ht μ).2 ⟨1 % t, Nat.mod_lt _ ht⟩) ∧
        ∀ (j : Fin t), 0 < j.val →
          ((YoungDiagram.pCoreQuotientEquiv t ht μ).2
            ⟨(j.1 + 1) % t, Nat.mod_lt _ ht⟩).transpose =
            (YoungDiagram.pCoreQuotientEquiv t ht μ).2
              ⟨((t - j.val) + 1) % t, Nat.mod_lt _ ht⟩ := by
  rw [isDoubledDistinct_iff_littlewood ht μ, littlewoodCore_eq_pCoreQuotientEquiv_fst ht μ]
  simp_rw [littlewoodQuotient_eq_pCoreQuotientEquiv_snd ht μ]

/-! ### Worked example: doubled distinct $\mu = (9, 6, 6, 5, 3, 1, 1, 1)$ at $t = 3$ -/

/-- The doubled distinct Young diagram $\mu = (9, 6, 6, 5, 3, 1, 1, 1)$. -/
def exampleDD96653111 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![9, 6, 6, 5, 3, 1, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))

/-- Frobenius symbol of `(9, 6, 6, 5, 3, 1, 1, 1)`: top `{8, 4, 3, 1}`, bottom `{7, 3, 2, 0}`. -/
theorem exampleDD96653111_frobenius :
    exampleDD96653111.frobeniusTop = {8, 4, 3, 1} ∧
      exampleDD96653111.frobeniusBot = {7, 3, 2, 0} :=
  frobenius_ofRowLensFin_durfee_four _ (by decide) (by decide) (by decide) (by decide)

/-- `(9, 6, 6, 5, 3, 1, 1, 1)` is doubled distinct. -/
theorem exampleDD96653111_isDoubledDistinct : IsDoubledDistinct exampleDD96653111 := by
  rw [isDoubledDistinct_iff, exampleDD96653111_frobenius.1, exampleDD96653111_frobenius.2]; decide

/-- Color slices of `(9, 6, 6, 5, 3, 1, 1, 1)` at $t = 3$. -/
theorem exampleDD96653111_colorSlices :
    have ht : 0 < 3 := by decide
    youngColorSlice ht exampleDD96653111 0 = ({1}, {0}) ∧
      youngColorSlice ht exampleDD96653111 1 = ({1, 0}, {2}) ∧
      youngColorSlice ht exampleDD96653111 2 = ({2}, {1, 0}) := by
  intro ht
  have htop : (kolitschMap ht exampleDD96653111).top = {⟨2, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩} := by
    rw [kolitschMap_top_eq, exampleDD96653111_frobenius.1]; decide
  have hbot : (kolitschMap ht exampleDD96653111).bot = {⟨2, 1⟩, ⟨1, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩} := by
    rw [kolitschMap_bot_eq, exampleDD96653111_frobenius.2]; decide
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [youngColorSlice_def, ColoredFrobeniusPartition.colorSlice_def,
      ColoredFrobeniusPartition.colorTopSlice_def, ColoredFrobeniusPartition.colorBotSlice_def,
      htop, hbot]; decide

/-- Worked example ($t = 3$, $\mu = (9, 6, 6, 5, 3, 1, 1, 1)$): $3$-core `(2)` and $3$-quotient
`([2], [1, 1, 1, 1], [4])`. -/
theorem exampleDD96653111_littlewood :
    have ht : 0 < 3 := by decide
    (littlewoodCore ht exampleDD96653111).rowLens = [2] ∧
      (littlewoodQuotient ht exampleDD96653111 0).rowLens = [2] ∧
      (littlewoodQuotient ht exampleDD96653111 1).rowLens = [1, 1, 1, 1] ∧
      (littlewoodQuotient ht exampleDD96653111 2).rowLens = [4] := by
  intro ht
  have hs := exampleDD96653111_colorSlices
  have h2 : (wrightPartition {1} {0}).rowLens = [2] := by
    refine rowLens_wrightPartition_of_shiftedBetaSet (w := 0) (by decide) (by decide)
      (by rw [arrayCharge_def]; decide) fun z ↦ ?_
    simp only [Finset.mem_singleton, Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false,
      List.length_cons, List.length_nil]
    change (0 < z ∧ (z - 1).toNat = 1) ∨ (z ≤ 0 ∧ (-z).toNat ≠ 0) ↔
      z ≤ 0 - (1 : ℤ) ∨ (2 : ℤ) - 0 + 0 = z; omega
  refine ⟨?_, by rw [littlewoodQuotient_def, hs.1]; exact h2, ?_, ?_⟩
  · have hvec : characteristicVector ht exampleDD96653111 = ![0, 1, -1] :=
      characteristicVector_three_eq hs (by rw [arrayCharge_def]; decide)
        (by rw [arrayCharge_def]; decide) (by rw [arrayCharge_def]; decide)
    exact littlewoodCore_rowLens_of_vec ht (w := ![0, 1, -1]) (by decide) hvec
      (A := {1}) (B := {0})
      (by rw [coreOfCharge_def, youngColorSlicesEquiv_symm_apply, frobeniusTop_kolitschEquiv_symm]
          decide)
      (by rw [coreOfCharge_def, youngColorSlicesEquiv_symm_apply, frobeniusBot_kolitschEquiv_symm]
          decide) h2
  · rw [littlewoodQuotient_def, hs.2.1]
    refine rowLens_wrightPartition_of_shiftedBetaSet (w := 1) (by decide) (by decide)
      (by rw [arrayCharge_def]; decide) fun z ↦ ?_
    simp only [Finset.mem_singleton, Finset.mem_insert, Fin.exists_fin_succ, Fin.isValue,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, List.length_cons,
      List.length_nil]
    change (0 < z ∧ ((z - 1).toNat = 1 ∨ (z - 1).toNat = 0)) ∨ (z ≤ 0 ∧ (-z).toNat ≠ 2) ↔
      z ≤ 1 - (4 : ℤ) ∨ (1 : ℤ) - 0 + 1 = z ∨ (1 : ℤ) - 1 + 1 = z ∨
        (1 : ℤ) - 2 + 1 = z ∨ (1 : ℤ) - 3 + 1 = z; omega
  · rw [littlewoodQuotient_def, hs.2.2]
    refine rowLens_wrightPartition_of_shiftedBetaSet (w := -1) (by decide) (by decide)
      (by rw [arrayCharge_def]; decide) fun z ↦ ?_
    simp only [Finset.mem_singleton, Finset.mem_insert, not_or, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, List.length_cons, List.length_nil]
    change (0 < z ∧ (z - 1).toNat = 2) ∨ (z ≤ 0 ∧ (-z).toNat ≠ 1 ∧ (-z).toNat ≠ 0) ↔
      z ≤ -1 - (1 : ℤ) ∨ (4 : ℤ) - 0 + (-1) = z; omega

end Papers.arxiv_2503_03121
