module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altaf Alshuhail, Rowena Alma Betty, Lucky
   Galvez, "Duality of Codes over Non-unital Rings of Order Six", arXiv:2502.18069 (v1),
   https://arxiv.org/abs/2502.18069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18069.SmallRREF
public import Papers.arxiv_2502_18069.SmallFieldCodes
public import Papers.arxiv_2502_18069.CyclicAndLCD
public import Papers.arxiv_2502_18069.ClassificationH23

/-!
# Explicit Small-Length QSD Code Classifications over $H_{23}$

This module formalizes the explicit small-length quasi self-dual (QSD) code classifications over
$H_{23}$ from Section 6.1 of Altaf Alshuhail, Rowena Alma Betty, and Lucky Galvez,
*Duality of Codes over Non-unital Rings of Order Six* (`arXiv:2502.18069v1`), under standard Lean
axioms, together with concrete non-degenerate witnesses of QSD, self-dual, nice, and cyclic LCD
$H_{23}$-codes.

## Main declarations

* **Length $n = 2$ QSD $H_{23}$-codes & cyclicity erratum**: `qsdH23Len2`, `isQSD_qsdH23Len2`,
  `not_isPermutationEquivalent_qsdH23Len2`, `existsUnique_isPermutationEquivalent_qsdH23Len2`,
  `natCard_permClasses_isQSD_H23_len2`, `not_isCyclic_qsdH23Len2_zero`,
  `not_exists_isCyclic_permEquiv_qsdH23Len2_zero`, `not_forall_isQSD_isCyclic_H23_len2`,
  `isCyclic_qsdH23Len2_one`, `isCyclic_qsdH23Len2_two`, `isCyclic_iff_qsdH23Len2`, and
  `natCard_permClasses_isQSD_and_isCyclic_H23_len2`.
* **Length $n = 4$ QSD $H_{23}$-codes**: `qsdH23Len4Mat`, `qsdH23Len4Code`,
  `isQSD_qsdH23Len4Code`, `not_isPermutationEquivalent_qsdH23Len4Code`,
  `existsUnique_isPermutationEquivalent_qsdH23Len4Code`, `natCard_permClasses_isQSD_H23_len4`,
  and `isCyclic_qsdH23Len4Code_cyclic`.
* **Length $n = 6$ QSD reduction & witnesses**:
  `exists_isPermutationEquivalent_fromParts_binSD6`, `natCard_permClasses_isQSD_H23_len6`,
  `qsdH23Len6Witness`, `sdH23Len4Witness`, `niceH23Len4Witness`, and `cyclicLCDH23Len3Witness`.

## Source correspondence

* Section 6.1 ($n = 2$, lines 851–864): length-$2$ QSD classification and cyclicity erratum.
* Section 6.1 ($n = 4$, lines 867–899): exact $30$-matrix classification and cyclic witness.
* Section 6.1 ($n = 6$, line 902): binary-part reduction, single-sum double-coset formula, and
  concrete QSD witness.

## Formalization Notes

* In Section 6.1 (`arXiv:2502.18069v1`, lines 851 and 857), the source states that all $3$
  inequivalent QSD $H_{23}$-codes of length $2$ are cyclic and marks $[1, 0]$ as cyclic. The code
  $a\langle(1, 1)\rangle \oplus b\langle(1, 0)\rangle$ is not cyclic (nor permutation equivalent
  to any cyclic code), since the cyclic shift maps $(1, 0)$ to $(0, 1) \notin \langle(1, 0)\rangle$.
  Exactly $2$ of the $3$ length-$2$ QSD $H_{23}$-codes are cyclic (ternary parts $[1, 1]$ and
  $[1, 2]$).
-/

@[expose] public section

namespace Papers.arxiv_2502_18069

open Matrix

/-! ### Common counting helper for finite representative lists -/

private theorem natCard_permClasses_of_existsUnique {n m : ℕ} {P : H23Code n → Prop}
    (f : Fin m → H23Code n) (hfP : ∀ i, P (f i))
    (huniq : ∀ C : H23Code n, P C → ∃! i : Fin m, H23Code.IsPermutationEquivalent C (f i)) :
    Nat.card (H23Code.PermClasses P) = m := by
  let g : Fin m → H23Code.PermClasses P :=
    fun i ↦ Quotient.mk (H23Code.permEquivSubSetoid P) ⟨f i, hfP i⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun i j hij ↦ ?_, fun q ↦ Quotient.inductionOn q fun C ↦ ?_⟩
    · obtain ⟨_, _, h⟩ := huniq (f i) (hfP i)
      exact (h i (H23Code.IsPermutationEquivalent.refl _)).trans (h j (Quotient.exact hij)).symm
    · obtain ⟨i, hi, _⟩ := huniq C.1 C.2
      exact ⟨i, Quotient.sound hi.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Part 1: Length $n = 2$ QSD $H_{23}$-codes and cyclicity erratum -/

private theorem perm_fin2_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  match h0 : σ 0, h1 : σ 1 with
  | ⟨0, _⟩, ⟨0, _⟩ => exact (hne (h0.trans h1.symm)).elim
  | ⟨0, _⟩, ⟨1, _⟩ => left; exact Equiv.ext fun i ↦ by fin_cases i <;> assumption
  | ⟨1, _⟩, ⟨0, _⟩ => right; exact Equiv.ext fun i ↦ by fin_cases i <;> assumption
  | ⟨1, _⟩, ⟨1, _⟩ => exact (hne (h0.trans h1.symm)).elim

private theorem permActLinear_binSD2 (σ : Equiv.Perm (Fin 2)) :
    permActLinear σ binSD2 = binSD2 := by
  rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
  · exact permActLinear_one binSD2
  · ext v
    rw [mem_permActLinear, mem_binSD2_iff, mem_binSD2_iff]
    exact eq_comm

private theorem permAct_eq_self_of_isCyclic_len2 {C : H23Code 2} (hC : C.IsCyclic)
    (σ : Equiv.Perm (Fin 2)) : H23Code.permAct σ C = C := by
  rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
  · exact H23Code.permAct_one C
  · have hswap : ∀ u : Fin 2 → H23, u ∘ Equiv.swap 0 1 = cyclicShiftWord 2 u := fun u ↦ by
      funext i; fin_cases i <;> rfl
    ext u
    rw [H23Code.mem_permAct, hswap]
    refine ⟨fun h ↦ ?_, fun h ↦ hC u h⟩
    have h2 := hC _ h
    rw [← hswap, ← hswap] at h2
    exact (show (u ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = u by funext i; simp) ▸ h2

/-- The three canonical QSD $H_{23}$-codes of length $2$, pairing `binSD2` with the three ternary
$[2, 1]$ codes `ter2_10`, `ter2_11`, and `ter2_12`. -/
def qsdH23Len2 (i : Fin 3) : H23Code 2 :=
  match i.1 with
  | 0 => H23Code.fromParts binSD2 ter2_10
  | 1 => H23Code.fromParts binSD2 ter2_11
  | _ => H23Code.fromParts binSD2 ter2_12

/-- Every code in `qsdH23Len2` is a QSD $H_{23}$-code of length $2$. -/
theorem isQSD_qsdH23Len2 (i : Fin 3) : (qsdH23Len2 i).IsQSD := by
  fin_cases i
  · exact (H23Code.isQSD_iff (H23Code.fromParts binSD2 ter2_10)).mpr
      ⟨by rw [H23Code.binaryPart_fromParts]; exact isSelfDual_binSD2,
       by rw [H23Code.ternaryPart_fromParts]; exact finrank_ter2_10⟩
  · exact (H23Code.isQSD_iff (H23Code.fromParts binSD2 ter2_11)).mpr
      ⟨by rw [H23Code.binaryPart_fromParts]; exact isSelfDual_binSD2,
       by rw [H23Code.ternaryPart_fromParts]; exact finrank_ter2_11⟩
  · exact (H23Code.isQSD_iff (H23Code.fromParts binSD2 ter2_12)).mpr
      ⟨by rw [H23Code.binaryPart_fromParts]; exact isSelfDual_binSD2,
       by rw [H23Code.ternaryPart_fromParts]; exact finrank_ter2_12⟩

/-- Distinct codes in `qsdH23Len2` are not permutation equivalent. -/
theorem not_isPermutationEquivalent_qsdH23Len2 {i j : Fin 3} (hij : i ≠ j) :
    ¬ H23Code.IsPermutationEquivalent (qsdH23Len2 i) (qsdH23Len2 j) := by
  intro h
  have ht := h.ternaryPart
  fin_cases i <;> fin_cases j <;> simp only [qsdH23Len2, H23Code.ternaryPart_fromParts] at ht
  · exact hij rfl
  · exact not_isPermutationEquivalent_ter2_10_ter2_11 ht
  · exact not_isPermutationEquivalent_ter2_10_ter2_12 ht
  · exact not_isPermutationEquivalent_ter2_10_ter2_11 ht.symm
  · exact hij rfl
  · exact not_isPermutationEquivalent_ter2_11_ter2_12 ht
  · exact not_isPermutationEquivalent_ter2_10_ter2_12 ht.symm
  · exact not_isPermutationEquivalent_ter2_11_ter2_12 ht.symm
  · exact hij rfl

/-- Every QSD $H_{23}$-code of length $2$ is permutation equivalent to a unique code in
`qsdH23Len2`. -/
theorem existsUnique_isPermutationEquivalent_qsdH23Len2 (C : H23Code 2) (hC : C.IsQSD) :
    ∃! i : Fin 3, H23Code.IsPermutationEquivalent C (qsdH23Len2 i) := by
  obtain ⟨hCa, hCb⟩ := (H23Code.isQSD_iff C).mp hC
  have hbin : C.binaryPart = binSD2 := eq_binSD2_of_isSelfDual C.binaryPart hCa
  have hbuild : ∀ (i : Fin 3), TauCeti.IsPermutationEquivalent C.ternaryPart
      (qsdH23Len2 i).ternaryPart → H23Code.IsPermutationEquivalent C (qsdH23Len2 i) := by
    intro i ht
    obtain ⟨σ, hσ⟩ := isPermutationEquivalent_iff_exists_permActLinear.mp ht
    rw [H23Code.isPermutationEquivalent_iff_exists_permAct]
    refine ⟨σ, ?_⟩
    rw [← H23Code.fromParts_binaryPart_ternaryPart (H23Code.permAct σ C),
      H23Code.binaryPart_permAct, H23Code.ternaryPart_permAct, hbin, permActLinear_binSD2, hσ]
    fin_cases i <;> simp [qsdH23Len2]
  have hex : ∃ i : Fin 3, H23Code.IsPermutationEquivalent C (qsdH23Len2 i) := by
    rcases isPermutationEquivalent_ter2_of_finrank_eq_one C.ternaryPart hCb with h0 | h1 | h2
    · exact ⟨0, hbuild 0 (by simpa [qsdH23Len2] using h0)⟩
    · exact ⟨1, hbuild 1 (by simpa [qsdH23Len2] using h1)⟩
    · exact ⟨2, hbuild 2 (by simpa [qsdH23Len2] using h2)⟩
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, hi, fun j hj ↦ by_contra fun hne ↦
    not_isPermutationEquivalent_qsdH23Len2 hne (hj.symm.trans hi)⟩

/-- There are exactly $3$ permutation-equivalence classes of QSD $H_{23}$-codes of length $2$. -/
theorem natCard_permClasses_isQSD_H23_len2 :
    Nat.card (H23Code.PermClasses fun C : H23Code 2 ↦ C.IsQSD) = 3 :=
  natCard_permClasses_of_existsUnique qsdH23Len2 isQSD_qsdH23Len2
    existsUnique_isPermutationEquivalent_qsdH23Len2

/-- Counterexample: the length-$2$ QSD $H_{23}$-code
$a\langle(1, 1)\rangle \oplus b\langle(1, 0)\rangle$ is not cyclic. -/
theorem not_isCyclic_qsdH23Len2_zero : ¬ (qsdH23Len2 0).IsCyclic := by
  change ¬ (H23Code.fromParts binSD2 ter2_10).IsCyclic
  rw [H23Code.isCyclic_fromParts_iff]
  exact fun h ↦ not_isCyclicCode_ter2_10 h.2

/-- No $H_{23}$-code permutation equivalent to `qsdH23Len2 0` is cyclic. -/
theorem not_exists_isCyclic_permEquiv_qsdH23Len2_zero :
    ¬ ∃ D : H23Code 2, H23Code.IsPermutationEquivalent (qsdH23Len2 0) D ∧ D.IsCyclic := by
  rintro ⟨D, hpe, hcyc⟩
  obtain ⟨σ, hσ⟩ := H23Code.isPermutationEquivalent_iff_exists_permAct.mp hpe.symm
  rw [permAct_eq_self_of_isCyclic_len2 hcyc σ] at hσ
  exact not_isCyclic_qsdH23Len2_zero (hσ ▸ hcyc)

/-- Not every QSD $H_{23}$-code of length $2$ is cyclic. -/
theorem not_forall_isQSD_isCyclic_H23_len2 :
    ¬ ∀ C : H23Code 2, C.IsQSD → C.IsCyclic := fun h ↦
  not_isCyclic_qsdH23Len2_zero (h (qsdH23Len2 0) (isQSD_qsdH23Len2 0))

/-- The length-$2$ QSD $H_{23}$-code `qsdH23Len2 1` (ternary part $[1, 1]$) is cyclic. -/
theorem isCyclic_qsdH23Len2_one : (qsdH23Len2 1).IsCyclic :=
  (H23Code.isCyclic_fromParts_iff (Ca := binSD2) (Cb := ter2_11)).mpr
    ⟨isCyclicCode_binSD2, isCyclicCode_ter2_11⟩

/-- The length-$2$ QSD $H_{23}$-code `qsdH23Len2 2` (ternary part $[1, 2]$) is cyclic. -/
theorem isCyclic_qsdH23Len2_two : (qsdH23Len2 2).IsCyclic :=
  (H23Code.isCyclic_fromParts_iff (Ca := binSD2) (Cb := ter2_12)).mpr
    ⟨isCyclicCode_binSD2, isCyclicCode_ter2_12⟩

/-- Repaired cyclicity classification for length-$2$ QSD $H_{23}$-codes: a length-$2$ QSD
$H_{23}$-code is cyclic if and only if it equals `qsdH23Len2 1` or `qsdH23Len2 2`. -/
theorem isCyclic_iff_qsdH23Len2 (C : H23Code 2) (hC : C.IsQSD) :
    C.IsCyclic ↔ C = qsdH23Len2 1 ∨ C = qsdH23Len2 2 := by
  refine ⟨fun hcyc ↦ ?_, fun h ↦ h.elim (· ▸ isCyclic_qsdH23Len2_one) (· ▸ isCyclic_qsdH23Len2_two)⟩
  obtain ⟨i, hi, _⟩ := existsUnique_isPermutationEquivalent_qsdH23Len2 C hC
  obtain ⟨σ, hσ⟩ := H23Code.isPermutationEquivalent_iff_exists_permAct.mp hi
  rw [permAct_eq_self_of_isCyclic_len2 hcyc σ] at hσ
  fin_cases i
  · exact (not_isCyclic_qsdH23Len2_zero (hσ ▸ hcyc)).elim
  · exact Or.inl hσ
  · exact Or.inr hσ

/-- There are exactly $2$ permutation-equivalence classes of cyclic QSD $H_{23}$-codes of length
$2$. -/
theorem natCard_permClasses_isQSD_and_isCyclic_H23_len2 :
    Nat.card (H23Code.PermClasses fun C : H23Code 2 ↦ C.IsQSD ∧ C.IsCyclic) = 2 := by
  let f : Fin 2 → H23Code 2 := fun i ↦ if i.1 = 0 then qsdH23Len2 1 else qsdH23Len2 2
  refine natCard_permClasses_of_existsUnique f ?_ ?_
  · intro i; fin_cases i
    · exact ⟨isQSD_qsdH23Len2 1, isCyclic_qsdH23Len2_one⟩
    · exact ⟨isQSD_qsdH23Len2 2, isCyclic_qsdH23Len2_two⟩
  · intro C ⟨hQ, hcyc⟩
    rcases (isCyclic_iff_qsdH23Len2 C hQ).mp hcyc with rfl | rfl
    · refine ⟨0, H23Code.IsPermutationEquivalent.refl _, fun j hj ↦ ?_⟩
      fin_cases j
      · rfl
      · exact (not_isPermutationEquivalent_qsdH23Len2 (by decide : (1 : Fin 3) ≠ 2) hj).elim
    · refine ⟨1, H23Code.IsPermutationEquivalent.refl _, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (not_isPermutationEquivalent_qsdH23Len2 (by decide : (2 : Fin 3) ≠ 1) hj).elim
      · rfl

/-! ### Part 2: Length $n = 4$ QSD $H_{23}$-codes (30 explicit matrices) -/

/-- The exact list of $30$ ternary $[4, 2]$ generator matrices in reduced row echelon form
classifying all QSD $H_{23}$-codes of length $4$ up to permutation equivalence. -/
def qsdH23Len4Mat (i : Fin 30) : RREF2x4 (ZMod 3) :=
  match i.1 with
  | 0  => .p03 2 2     | 1  => .p03 2 1     | 2  => .p02 2 0 2
  | 3  => .p01 2 0 0 2 | 4  => .p01 0 2 0 2 | 5  => .p01 2 0 0 0
  | 6  => .p01 0 0 2 0 | 7  => .p01 2 2 0 1 | 8  => .p01 0 1 2 2
  | 9  => .p01 1 2 1 0 | 10 => .p02 2 1 2   | 11 => .p01 2 0 2 2
  | 12 => .p01 1 1 0 0 | 13 => .p01 1 0 0 1 | 14 => .p01 0 1 1 0
  | 15 => .p02 0 2 1   | 16 => .p12 2 1     | 17 => .p01 2 0 0 1
  | 18 => .p01 0 1 2 0 | 19 => .p01 1 1 2 0 | 20 => .p01 2 0 1 1
  | 21 => .p02 0 0 1   | 22 => .p03 0 1     | 23 => .p01 1 0 2 1
  | 24 => .p01 2 1 1 0 | 25 => .p01 2 1 2 0 | 26 => .p01 2 0 2 1
  | 27 => .p01 2 2 1 2 | 28 => .p01 0 0 0 0 | _  => .p13 0

/-- The $30$ explicit QSD $H_{23}$-codes of length $4$, pairing `binSD4` with each ternary $[4, 2]$
code in `qsdH23Len4Mat`. -/
def qsdH23Len4Code (i : Fin 30) : H23Code 4 :=
  H23Code.fromParts binSD4 (qsdH23Len4Mat i).toSubmodule

/-- Every code in `qsdH23Len4Code` is a QSD $H_{23}$-code of length $4$. -/
theorem isQSD_qsdH23Len4Code (i : Fin 30) : (qsdH23Len4Code i).IsQSD := by
  rw [qsdH23Len4Code, H23Code.isQSD_iff, H23Code.binaryPart_fromParts,
    H23Code.ternaryPart_fromParts]
  exact ⟨isSelfDual_binSD4, (qsdH23Len4Mat i).finrank_toSubmodule⟩

/-! #### Fast tuple-based `Aut(binSD4)` orbit verification for the 130 ternary $[4, 2]$ codes -/

private theorem forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private def pivPair {F : Type*} : RREF2x4 F → Fin 4 × Fin 4
  | .p01 _ _ _ _ => (0, 1) | .p02 _ _ _ => (0, 2) | .p03 _ _ => (0, 3)
  | .p12 _ _     => (1, 2) | .p13 _     => (1, 3) | .p23     => (2, 3)

private theorem pivPair_eq {F : Type*} (M : RREF2x4 F) : pivPair M = (M.piv1, M.piv2) := by
  cases M <;> rfl

private theorem piv1_lt_rows_zero {F : Type*} [Field F] (M : RREF2x4 F) (i : Fin 4)
    (hi : i < M.piv1) : M.row1 i = 0 ∧ M.row2 i = 0 := by
  have hp : (pivPair M).1 = M.piv1 := congrArg Prod.fst (pivPair_eq M)
  rw [← hp] at hi
  cases M <;> fin_cases i <;> dsimp only [pivPair] at hi
  all_goals first | exact ⟨rfl, rfl⟩ | exact absurd hi (by decide)

private theorem piv2_lt_row2_zero {F : Type*} [Field F] (M : RREF2x4 F) (i : Fin 4)
    (hi : i < M.piv2) : M.row2 i = 0 := by
  have hp : (pivPair M).2 = M.piv2 := congrArg Prod.snd (pivPair_eq M)
  rw [← hp] at hi
  cases M <;> fin_cases i <;> dsimp only [pivPair] at hi
  all_goals first | rfl | exact absurd hi (by decide)

private theorem rref2x4_toSubmodule_injective {F : Type*} [Field F] {M₁ M₂ : RREF2x4 F}
    (h : M₁.toSubmodule = M₂.toSubmodule) : M₁ = M₂ := by
  have hlt1 : ∀ (M : RREF2x4 F) (i : Fin 4), i < M.piv1 → ∀ v ∈ M.toSubmodule, v i = 0 := by
    intro M i hi v hv
    have ⟨h1, h2⟩ := piv1_lt_rows_zero M i hi
    rw [(M.mem_toSubmodule_iff v).mp hv i, h1, h2, mul_zero, mul_zero, add_zero]
  have hlt2 : ∀ (M : RREF2x4 F) (i : Fin 4), i < M.piv2 →
      ∀ v ∈ M.toSubmodule, v M.piv1 = 0 → v i = 0 := by
    intro M i hi v hv hv1
    rw [(M.mem_toSubmodule_iff v).mp hv i, hv1, piv2_lt_row2_zero M i hi, zero_mul, mul_zero,
      add_zero]
  have hr1m : ∀ M : RREF2x4 F, M.row1 ∈ M.toSubmodule := fun _ ↦
    Submodule.subset_span (Set.mem_insert _ _)
  have hr2m : ∀ M : RREF2x4 F, M.row2 ∈ M.toSubmodule := fun _ ↦
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hp1 : M₁.piv1 = M₂.piv1 := le_antisymm
    (le_of_not_gt fun hlt ↦ one_ne_zero (M₂.row1_piv1.symm.trans
      (hlt1 M₁ M₂.piv1 hlt M₂.row1 (h ▸ hr1m M₂))))
    (le_of_not_gt fun hlt ↦ one_ne_zero (M₁.row1_piv1.symm.trans
      (hlt1 M₂ M₁.piv1 hlt M₁.row1 (h.symm ▸ hr1m M₁))))
  have hp2 : M₁.piv2 = M₂.piv2 := le_antisymm
    (le_of_not_gt fun hlt ↦ one_ne_zero (M₂.row2_piv2.symm.trans
      (hlt2 M₁ M₂.piv2 hlt M₂.row2 (h ▸ hr2m M₂) (hp1 ▸ M₂.row2_piv1))))
    (le_of_not_gt fun hlt ↦ one_ne_zero (M₁.row2_piv2.symm.trans
      (hlt2 M₂ M₁.piv2 hlt M₁.row2 (h.symm ▸ hr2m M₁) (hp1.symm ▸ M₁.row2_piv1))))
  have hp : pivPair M₁ = pivPair M₂ := by rw [pivPair_eq, pivPair_eq, hp1, hp2]
  have hr1 : M₁.row1 = M₂.row1 := funext fun i ↦ by
    simpa [hp1.symm, hp2.symm] using (M₂.mem_toSubmodule_iff M₁.row1).mp (h ▸ hr1m M₁) i
  have hr2 : M₁.row2 = M₂.row2 := funext fun i ↦ by
    simpa [hp1.symm, hp2.symm] using (M₂.mem_toSubmodule_iff M₁.row2).mp (h ▸ hr2m M₁) i
  cases M₁ <;> cases M₂ <;> dsimp only [pivPair] at hp
  all_goals try exact absurd hp (by decide)
  · exact congr (congr (congr (congrArg RREF2x4.p01 (congrFun hr1 2)) (congrFun hr1 3))
      (congrFun hr2 2)) (congrFun hr2 3)
  · exact congr (congr (congrArg RREF2x4.p02 (congrFun hr1 1)) (congrFun hr1 3)) (congrFun hr2 3)
  · exact congr (congrArg RREF2x4.p03 (congrFun hr1 1)) (congrFun hr1 2)
  · exact congr (congrArg RREF2x4.p12 (congrFun hr1 3)) (congrFun hr2 3)
  · exact congrArg RREF2x4.p13 (congrFun hr1 2)
  · rfl

private abbrev Vec4T := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

private def row1T : RREF2x4 (ZMod 3) → Vec4T
  | .p01 a b _ _ => (1, 0, a, b) | .p02 a b _ => (1, a, 0, b) | .p03 a b => (1, a, b, 0)
  | .p12 a _     => (0, 1, 0, a) | .p13 a     => (0, 1, a, 0) | .p23     => (0, 0, 1, 0)

private def row2T : RREF2x4 (ZMod 3) → Vec4T
  | .p01 _ _ c d => (0, 1, c, d) | .p02 _ _ c => (0, 0, 1, c) | .p03 _ _ => (0, 0, 0, 1)
  | .p12 _ b     => (0, 0, 1, b) | .p13 _     => (0, 0, 0, 1) | .p23     => (0, 0, 0, 1)

private def permT (ab : Fin 4 × Bool) (v : Vec4T) : Vec4T :=
  let (x0, x1, x2, x3) := v
  match ab with
  | (⟨0, _⟩, true)  => (x0, x1, x2, x3) | (⟨1, _⟩, true)  => (x3, x0, x1, x2)
  | (⟨2, _⟩, true)  => (x2, x3, x0, x1) | (⟨3, _⟩, true)  => (x1, x2, x3, x0)
  | (⟨0, _⟩, false) => (x0, x3, x2, x1) | (⟨1, _⟩, false) => (x1, x0, x3, x2)
  | (⟨2, _⟩, false) => (x2, x1, x0, x3) | (⟨3, _⟩, false) => (x3, x2, x1, x0)

private def smulT (c : ZMod 3) (v : Vec4T) : Vec4T :=
  (c * v.1, c * v.2.1, c * v.2.2.1, c * v.2.2.2)

private def subSmulT (u : Vec4T) (c : ZMod 3) (v : Vec4T) : Vec4T :=
  (u.1 - c * v.1, u.2.1 - c * v.2.1, u.2.2.1 - c * v.2.2.1, u.2.2.2 - c * v.2.2.2)

private def pivotPair (p1 p2 : ZMod 3) (u v : Vec4T) : Vec4T × Vec4T :=
  if p1 != 0 then let r1 := smulT p1 u; (r1, subSmulT v p2 r1) else (smulT p2 v, u)

private def rrefT (u v : Vec4T) : RREF2x4 (ZMod 3) :=
  if u.1 != 0 || v.1 != 0 then
    let (r1, w) := pivotPair u.1 v.1 u v
    if w.2.1 != 0 then
      let r2 := smulT w.2.1 w; let r1' := subSmulT r1 r1.2.1 r2
      .p01 r1'.2.2.1 r1'.2.2.2 r2.2.2.1 r2.2.2.2
    else if w.2.2.1 != 0 then
      let r2 := smulT w.2.2.1 w; let r1' := subSmulT r1 r1.2.2.1 r2
      .p02 r1'.2.1 r1'.2.2.2 r2.2.2.2
    else
      let r2 := smulT w.2.2.2 w; let r1' := subSmulT r1 r1.2.2.2 r2
      .p03 r1'.2.1 r1'.2.2.1
  else if u.2.1 != 0 || v.2.1 != 0 then
    let (r1, w) := pivotPair u.2.1 v.2.1 u v
    if w.2.2.1 != 0 then
      let r2 := smulT w.2.2.1 w; let r1' := subSmulT r1 r1.2.2.1 r2
      .p12 r1'.2.2.2 r2.2.2.2
    else
      let r2 := smulT w.2.2.2 w; let r1' := subSmulT r1 r1.2.2.2 r2
      .p13 r1'.2.2.1
  else .p23

private def actRREF (ab : Fin 4 × Bool) (M : RREF2x4 (ZMod 3)) : RREF2x4 (ZMod 3) :=
  rrefT (permT ab (row1T M)) (permT ab (row2T M))

private def memCheckT (M : RREF2x4 (ZMod 3)) (v : Vec4T) : Bool :=
  match M with
  | .p01 a b c d => (v.2.2.1 == v.1 * a + v.2.1 * c) && (v.2.2.2 == v.1 * b + v.2.1 * d)
  | .p02 a b c   => (v.2.1 == v.1 * a) && (v.2.2.2 == v.1 * b + v.2.2.1 * c)
  | .p03 a b     => (v.2.1 == v.1 * a) && (v.2.2.1 == v.1 * b)
  | .p12 a b     => (v.1 == 0) && (v.2.2.2 == v.2.1 * a + v.2.2.1 * b)
  | .p13 a       => (v.1 == 0) && (v.2.2.1 == v.2.1 * a)
  | .p23         => (v.1 == 0) && (v.2.1 == 0)

private def matToIdx : RREF2x4 (ZMod 3) → Option (Fin 30)
  | .p01 a b c d =>
    match a.val, b.val, c.val, d.val with
    | 2, 0, 0, 2 => some ⟨3, by decide⟩  | 0, 2, 0, 2 => some ⟨4, by decide⟩
    | 2, 0, 0, 0 => some ⟨5, by decide⟩  | 0, 0, 2, 0 => some ⟨6, by decide⟩
    | 2, 2, 0, 1 => some ⟨7, by decide⟩  | 0, 1, 2, 2 => some ⟨8, by decide⟩
    | 1, 2, 1, 0 => some ⟨9, by decide⟩  | 2, 0, 2, 2 => some ⟨11, by decide⟩
    | 1, 1, 0, 0 => some ⟨12, by decide⟩ | 1, 0, 0, 1 => some ⟨13, by decide⟩
    | 0, 1, 1, 0 => some ⟨14, by decide⟩ | 2, 0, 0, 1 => some ⟨17, by decide⟩
    | 0, 1, 2, 0 => some ⟨18, by decide⟩ | 1, 1, 2, 0 => some ⟨19, by decide⟩
    | 2, 0, 1, 1 => some ⟨20, by decide⟩ | 1, 0, 2, 1 => some ⟨23, by decide⟩
    | 2, 1, 1, 0 => some ⟨24, by decide⟩ | 2, 1, 2, 0 => some ⟨25, by decide⟩
    | 2, 0, 2, 1 => some ⟨26, by decide⟩ | 2, 2, 1, 2 => some ⟨27, by decide⟩
    | 0, 0, 0, 0 => some ⟨28, by decide⟩ | _, _, _, _ => none
  | .p02 a b c =>
    match a.val, b.val, c.val with
    | 2, 0, 2 => some ⟨2, by decide⟩  | 2, 1, 2 => some ⟨10, by decide⟩
    | 0, 2, 1 => some ⟨15, by decide⟩ | 0, 0, 1 => some ⟨21, by decide⟩
    | _, _, _ => none
  | .p03 a b =>
    match a.val, b.val with
    | 2, 2 => some ⟨0, by decide⟩ | 2, 1 => some ⟨1, by decide⟩
    | 0, 1 => some ⟨22, by decide⟩ | _, _ => none
  | .p12 a b => match a.val, b.val with | 2, 1 => some ⟨16, by decide⟩ | _, _ => none
  | .p13 a   => match a.val with | 0 => some ⟨29, by decide⟩ | _ => none
  | .p23     => none

private theorem row1T_eq (M : RREF2x4 (ZMod 3)) :
    row1T M = (M.row1 0, M.row1 1, M.row1 2, M.row1 3) := by cases M <;> rfl

private theorem row2T_eq (M : RREF2x4 (ZMod 3)) :
    row2T M = (M.row2 0, M.row2 1, M.row2 2, M.row2 3) := by cases M <;> rfl

private theorem permT_eq (ab : Fin 4 × Bool) (v : Fin 4 → ZMod 3) :
    permT ab (v 0, v 1, v 2, v 3) =
      ((v ∘ (permutationAutBinSD4Equiv ab).1.symm) 0,
       (v ∘ (permutationAutBinSD4Equiv ab).1.symm) 1,
       (v ∘ (permutationAutBinSD4Equiv ab).1.symm) 2,
       (v ∘ (permutationAutBinSD4Equiv ab).1.symm) 3) := by
  rcases ab with ⟨a, b⟩; fin_cases a <;> cases b <;> rfl

private theorem memCheckT_iff (M : RREF2x4 (ZMod 3)) (v : Fin 4 → ZMod 3) :
    memCheckT M (v 0, v 1, v 2, v 3) = true ↔ M.memCheck v := by
  change _ ↔ ∀ i : Fin 4, v i = v M.piv1 * M.row1 i + v M.piv2 * M.row2 i
  rw [forall_fin_four]
  cases M with
  | p01 a b c d =>
    change (_ && _) = true ↔ v 0 = v 0 * 1 + v 1 * 0 ∧ v 1 = v 0 * 0 + v 1 * 1 ∧
      v 2 = v 0 * a + v 1 * c ∧ v 3 = v 0 * b + v 1 * d; simp
  | p02 a b c =>
    change (_ && _) = true ↔ v 0 = v 0 * 1 + v 2 * 0 ∧ v 1 = v 0 * a + v 2 * 0 ∧
      v 2 = v 0 * 0 + v 2 * 1 ∧ v 3 = v 0 * b + v 2 * c; simp
  | p03 a b =>
    change (_ && _) = true ↔ v 0 = v 0 * 1 + v 3 * 0 ∧ v 1 = v 0 * a + v 3 * 0 ∧
      v 2 = v 0 * b + v 3 * 0 ∧ v 3 = v 0 * 0 + v 3 * 1; simp
  | p12 a b =>
    change (_ && _) = true ↔ v 0 = v 1 * 0 + v 2 * 0 ∧ v 1 = v 1 * 1 + v 2 * 0 ∧
      v 2 = v 1 * 0 + v 2 * 1 ∧ v 3 = v 1 * a + v 2 * b; simp
  | p13 a =>
    change (_ && _) = true ↔ v 0 = v 1 * 0 + v 3 * 0 ∧ v 1 = v 1 * 1 + v 3 * 0 ∧
      v 2 = v 1 * a + v 3 * 0 ∧ v 3 = v 1 * 0 + v 3 * 1; simp
  | p23 =>
    change (_ && _) = true ↔ v 0 = v 2 * 0 + v 3 * 0 ∧ v 1 = v 2 * 0 + v 3 * 0 ∧
      v 2 = v 2 * 1 + v 3 * 0 ∧ v 3 = v 2 * 0 + v 3 * 1; simp

private theorem permActLinear_eq_of_memCheckT (ab : Fin 4 × Bool) (M₁ M₂ : RREF2x4 (ZMod 3))
    (h : (memCheckT M₂ (permT ab (row1T M₁)) && memCheckT M₂ (permT ab (row2T M₁))) = true) :
    permActLinear (permutationAutBinSD4Equiv ab).1 M₁.toSubmodule = M₂.toSubmodule := by
  rw [RREF2x4.permActLinear_toSubmodule_eq_iff]
  rw [Bool.and_eq_true, row1T_eq, permT_eq, memCheckT_iff, row2T_eq, permT_eq, memCheckT_iff] at h
  exact h

private theorem actRREF_check_all :
    ∀ (i : Fin 30) (ab : Fin 4 × Bool),
      (memCheckT (actRREF ab (qsdH23Len4Mat i)) (permT ab (row1T (qsdH23Len4Mat i))) &&
        memCheckT (actRREF ab (qsdH23Len4Mat i)) (permT ab (row2T (qsdH23Len4Mat i)))) = true := by
  decide

private theorem matToIdx_qsdH23Len4Mat :
    ∀ i : Fin 30, matToIdx (qsdH23Len4Mat i) = some i := by decide

private theorem matToIdx_actRREF_eq_none_or_self :
    ∀ (i : Fin 30) (ab : Fin 4 × Bool),
      (match matToIdx (actRREF ab (qsdH23Len4Mat i)) with
       | none => true | some j => j == i) = true := by decide

private def allAutBinSD4 : List (Fin 4 × Bool) :=
  [(0, true), (1, true), (2, true), (3, true), (0, false), (1, false), (2, false), (3, false)]

private def findRep (M : RREF2x4 (ZMod 3)) : Option (Fin 30 × (Fin 4 × Bool)) :=
  allAutBinSD4.findSome? fun ab ↦ (matToIdx (actRREF ab M)).map (·, ab)

private def checkRep (M : RREF2x4 (ZMod 3)) : Bool :=
  match findRep M with
  | none => false
  | some (i, ab) =>
    memCheckT (qsdH23Len4Mat i) (permT ab (row1T M)) &&
      memCheckT (qsdH23Len4Mat i) (permT ab (row2T M))

private theorem checkRep_p01 : ∀ a b c d : ZMod 3, checkRep (.p01 a b c d) = true := by decide
private theorem checkRep_p02 : ∀ a b c : ZMod 3, checkRep (.p02 a b c) = true := by decide
private theorem checkRep_p03 : ∀ a b : ZMod 3, checkRep (.p03 a b) = true := by decide
private theorem checkRep_p12 : ∀ a b : ZMod 3, checkRep (.p12 a b) = true := by decide
private theorem checkRep_p13 : ∀ a : ZMod 3, checkRep (.p13 a) = true := by decide
private theorem checkRep_p23 : checkRep .p23 = true := by decide

private theorem checkRep_all (M : RREF2x4 (ZMod 3)) : checkRep M = true := by
  cases M with
  | p01 a b c d => exact checkRep_p01 a b c d | p02 a b c => exact checkRep_p02 a b c
  | p03 a b => exact checkRep_p03 a b | p12 a b => exact checkRep_p12 a b
  | p13 a => exact checkRep_p13 a | p23 => exact checkRep_p23

/-- Distinct codes among the $30$ length-$4$ QSD $H_{23}$-codes in `qsdH23Len4Code` are pairwise
permutation inequivalent. -/
theorem not_isPermutationEquivalent_qsdH23Len4Code {i j : Fin 30} (hij : i ≠ j) :
    ¬ H23Code.IsPermutationEquivalent (qsdH23Len4Code i) (qsdH23Len4Code j) := by
  intro hpe
  rw [qsdH23Len4Code, qsdH23Len4Code, H23Code.isPermutationEquivalent_fromParts_iff] at hpe
  obtain ⟨σ, hbin, hter⟩ := hpe
  have hσ_aut : σ ∈ TauCeti.AdditiveCode.permutationAut binSD4.toAddSubgroup :=
    mem_permAut.mpr hbin
  let ab : Fin 4 × Bool := permutationAutBinSD4Equiv.symm ⟨σ, hσ_aut⟩
  have hσ_eq : (permutationAutBinSD4Equiv ab).1 = σ :=
    congrArg Subtype.val (permutationAutBinSD4Equiv.apply_symm_apply ⟨σ, hσ_aut⟩)
  have hact_eq : actRREF ab (qsdH23Len4Mat i) = qsdH23Len4Mat j := by
    apply rref2x4_toSubmodule_injective
    rw [← permActLinear_eq_of_memCheckT ab (qsdH23Len4Mat i) _ (actRREF_check_all i ab),
      hσ_eq, hter]
  have hchk := matToIdx_actRREF_eq_none_or_self i ab
  rw [hact_eq, matToIdx_qsdH23Len4Mat j] at hchk
  exact hij (beq_iff_eq.mp hchk).symm

/-- Every QSD $H_{23}$-code of length $4$ is permutation equivalent to a unique code among the $30$
explicit representatives in `qsdH23Len4Code`. -/
theorem existsUnique_isPermutationEquivalent_qsdH23Len4Code (C : H23Code 4) (hC : C.IsQSD) :
    ∃! i : Fin 30, H23Code.IsPermutationEquivalent C (qsdH23Len4Code i) := by
  obtain ⟨hCa, hCb⟩ := (H23Code.isQSD_iff C).mp hC
  obtain ⟨τ, hτ⟩ := isPermutationEquivalent_iff_exists_permActLinear.mp
    (isPermutationEquivalent_binSD4_of_isSelfDual C.binaryPart hCa)
  have hdim_ter : Module.finrank (ZMod 3) (permActLinear τ C.ternaryPart) = 2 := by
    rw [finrank_permActLinear, hCb]
  obtain ⟨M, hM⟩ := exists_rref2x4_eq (permActLinear τ C.ternaryPart) hdim_ter
  have hchk := checkRep_all M
  dsimp only [checkRep] at hchk
  cases hfind : findRep M with
  | none => rw [hfind] at hchk; contradiction
  | some p =>
    rcases p with ⟨i, ab⟩
    rw [hfind] at hchk
    let σ : Equiv.Perm (Fin 4) := (permutationAutBinSD4Equiv ab).1
    have hσ_bin : permActLinear σ binSD4 = binSD4 :=
      mem_permAut.mp (permutationAutBinSD4Equiv ab).2
    have hσ_ter : permActLinear σ M.toSubmodule = (qsdH23Len4Mat i).toSubmodule :=
      permActLinear_eq_of_memCheckT ab M (qsdH23Len4Mat i) hchk
    have hpe : H23Code.IsPermutationEquivalent C (qsdH23Len4Code i) := by
      rw [H23Code.isPermutationEquivalent_iff_exists_permAct]
      refine ⟨σ * τ, ?_⟩
      rw [← H23Code.fromParts_binaryPart_ternaryPart (H23Code.permAct (σ * τ) C),
        H23Code.binaryPart_permAct, H23Code.ternaryPart_permAct, permActLinear_mul,
        permActLinear_mul, hτ, hM, hσ_bin, hσ_ter, qsdH23Len4Code]
    exact ⟨i, hpe, fun j hj ↦ by_contra fun hne ↦
      not_isPermutationEquivalent_qsdH23Len4Code hne (hj.symm.trans hpe)⟩

/-- There are exactly $30$ permutation-equivalence classes of QSD $H_{23}$-codes of length $4$. -/
theorem natCard_permClasses_isQSD_H23_len4 :
    Nat.card (H23Code.PermClasses fun C : H23Code 4 ↦ C.IsQSD) = 30 :=
  natCard_permClasses_of_existsUnique qsdH23Len4Code isQSD_qsdH23Len4Code
    existsUnique_isPermutationEquivalent_qsdH23Len4Code

/-- The length-$4$ QSD $H_{23}$-code at index $13$ (with ternary generator matrix
$G_a = \begin{bmatrix} 1 & 0 & 1 & 0 \\ 0 & 1 & 0 & 1 \end{bmatrix}$) is cyclic. -/
theorem isCyclic_qsdH23Len4Code_cyclic :
    (qsdH23Len4Code ⟨13, by decide⟩).IsCyclic := by
  rw [qsdH23Len4Code, H23Code.isCyclic_fromParts_iff]
  refine ⟨isCyclicCode_binSD4, TauCeti.isCyclicCode_iff.mpr fun v hv ↦ ?_⟩
  have hmem : ∀ u : Fin 4 → ZMod 3, u ∈ (qsdH23Len4Mat ⟨13, by decide⟩).toSubmodule ↔
      u 2 = u 0 ∧ u 3 = u 1 := fun u ↦ by
    rw [RREF2x4.mem_toSubmodule_iff, ← memCheckT_iff]
    change (u 2 == u 0 * 1 + u 1 * 0 && u 3 == u 0 * 0 + u 1 * 1) = true ↔ _
    simp
  rw [hmem] at hv ⊢
  have h0 : TauCeti.cyclicShift (ZMod 3) 4 v 0 = v 3 := TauCeti.cyclicShift_apply_zero v
  have h1 : TauCeti.cyclicShift (ZMod 3) 4 v 1 = v 0 := TauCeti.cyclicShift_apply_succ v 0
  have h2 : TauCeti.cyclicShift (ZMod 3) 4 v 2 = v 1 := TauCeti.cyclicShift_apply_succ v 1
  have h3 : TauCeti.cyclicShift (ZMod 3) 4 v 3 = v 2 := TauCeti.cyclicShift_apply_succ v 2
  rw [h0, h1, h2, h3]
  exact ⟨hv.2.symm, hv.1⟩

/-! ### Part 3: Length $n = 6$ QSD $H_{23}$-code reduction and non-degenerate witnesses -/

/-- Every QSD $H_{23}$-code of length $6$ is permutation equivalent to `fromParts binSD6 Cb` for
some $3$-dimensional ternary code `Cb` of length $6$. -/
theorem exists_isPermutationEquivalent_fromParts_binSD6 (C : H23Code 6) (hC : C.IsQSD) :
    ∃ Cb : TernaryCode 6, Module.finrank (ZMod 3) Cb = 3 ∧
      H23Code.IsPermutationEquivalent C (H23Code.fromParts binSD6 Cb) := by
  obtain ⟨hCa, hCb⟩ := (H23Code.isQSD_iff C).mp hC
  obtain ⟨σ, hσ⟩ := isPermutationEquivalent_iff_exists_permActLinear.mp
    (isPermutationEquivalent_binSD6_of_isSelfDual C.binaryPart hCa)
  refine ⟨permActLinear σ C.ternaryPart, by rw [finrank_permActLinear, hCb], ?_⟩
  rw [H23Code.isPermutationEquivalent_iff_exists_permAct]
  refine ⟨σ, ?_⟩
  rw [← H23Code.fromParts_binaryPart_ternaryPart (H23Code.permAct σ C),
    H23Code.binaryPart_permAct, H23Code.ternaryPart_permAct, hσ]

/-- Reduced single-sum double-coset counting formula for length-$6$ QSD $H_{23}$-codes, using the
uniqueness of the binary self-dual code `binSD6` up to permutation equivalence. -/
theorem natCard_permClasses_isQSD_H23_len6 {Lb : Set (TernaryCode 6)} [Fintype Lb]
    (hLb : IsPermRepSet (fun Cb : TernaryCode 6 ↦ Module.finrank (ZMod 3) Cb = 3) Lb) :
    Nat.card (H23Code.PermClasses fun C : H23Code 6 ↦ C.IsQSD) =
      ∑ Cb : Lb, Nat.card (DoubleCoset.Quotient
        (permAut binSD6 : Set (Equiv.Perm (Fin 6))) (permAut Cb.1)) := by
  have hLa : IsPermRepSet Submodule.IsSelfDual ({binSD6} : Set (BinaryCode 6)) :=
    ⟨by rintro _ rfl; exact isSelfDual_binSD6, Set.pairwise_singleton _ _,
     fun D hD ↦ ⟨binSD6, rfl, (isPermutationEquivalent_binSD6_of_isSelfDual D hD).symm⟩⟩
  rw [H23Code.natCard_permClasses_isQSD hLa hLb]
  exact Fintype.sum_unique _

/-- Concrete ternary $[6, 3]$ linear code spanned by $(1, 0, 0, 0, 0, 1)$, $(0, 1, 0, 0, 1, 0)$,
and $(0, 0, 1, 1, 0, 0)$ over $\mathbb{F}_3$. -/
def ter6Mirror : TernaryCode 6 :=
  Submodule.span (ZMod 3) {![1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0], ![0, 0, 1, 1, 0, 0]}

/-- Unfolding lemma for `ter6Mirror`. -/
theorem ter6Mirror_def :
    ter6Mirror =
      Submodule.span (ZMod 3) {![1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0], ![0, 0, 1, 1, 0, 0]} :=
  rfl

/-- `ter6Mirror` has dimension $3$ over $\mathbb{F}_3$. -/
theorem finrank_ter6Mirror : Module.finrank (ZMod 3) ter6Mirror = 3 := by
  let rows : Fin 3 → Fin 6 → ZMod 3 := fun i ↦
    match i.1 with
    | 0 => ![1, 0, 0, 0, 0, 1] | 1 => ![0, 1, 0, 0, 1, 0] | _ => ![0, 0, 1, 1, 0, 0]
  have hli : LinearIndependent (ZMod 3) rows := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 = 0 := by simpa [Fin.sum_univ_three, rows] using congrFun hg 0
    have h1 : g 1 = 0 := by simpa [Fin.sum_univ_three, rows] using congrFun hg 1
    have h2 : g 2 = 0 := by simpa [Fin.sum_univ_three, rows] using congrFun hg 2
    fin_cases i <;> assumption
  have hrange : Set.range rows =
      {![1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0], ![0, 0, 1, 1, 0, 0]} := by
    ext x
    refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp [rows], ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  rw [ter6Mirror_def, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Concrete non-degenerate length-$6$ QSD $H_{23}$-code witness pairing `binSD6` with
`ter6Mirror`. -/
def qsdH23Len6Witness : H23Code 6 := H23Code.fromParts binSD6 ter6Mirror

/-- `qsdH23Len6Witness` is a QSD $H_{23}$-code of length $6$ with cardinality $216$. -/
theorem isQSD_qsdH23Len6Witness : qsdH23Len6Witness.IsQSD := by
  rw [qsdH23Len6Witness, H23Code.isQSD_iff, H23Code.binaryPart_fromParts,
    H23Code.ternaryPart_fromParts]
  exact ⟨isSelfDual_binSD6, finrank_ter6Mirror⟩

/-- `qsdH23Len6Witness` has cardinality $6^3 = 216$. -/
theorem natCard_qsdH23Len6Witness : Nat.card qsdH23Len6Witness = 216 := by
  rw [qsdH23Len6Witness, H23Code.natCard_eq_pow_finrank, H23Code.binaryPart_fromParts,
    H23Code.ternaryPart_fromParts, finrank_binSD6, finrank_ter6Mirror]
  decide

/-- Concrete non-degenerate self-dual $H_{23}$-code witness of length $4$:
$a\,\mathrm{binSD4} \oplus b\,\mathbb{F}_3^4$. -/
def sdH23Len4Witness : H23Code 4 := H23Code.fromParts binSD4 ⊤

/-- `sdH23Len4Witness` is self-dual over $H_{23}$ with proper nontrivial binary part. -/
theorem isSelfDual_sdH23Len4Witness :
    sdH23Len4Witness.IsSelfDual ∧ sdH23Len4Witness.binaryPart ≠ ⊥ ∧
      sdH23Len4Witness.binaryPart ≠ ⊤ := by
  rw [sdH23Len4Witness, H23Code.isSelfDual_iff, H23Code.binaryPart_fromParts,
    H23Code.ternaryPart_fromParts]
  refine ⟨⟨isSelfDual_binSD4, rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := finrank_binSD4; rw [h, finrank_bot] at this; omega
  · have := finrank_binSD4
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this; omega

/-- Concrete non-degenerate nice (and self-orthogonal, cyclic) $H_{23}$-code witness of length $4$:
$a\,\mathrm{binSD4} \oplus b\{\mathbf{0}\}$. -/
def niceH23Len4Witness : H23Code 4 := H23Code.fromParts binSD4 ⊥

/-- `niceH23Len4Witness` is nice, self-orthogonal, and cyclic over $H_{23}$. -/
theorem isNice_and_isSelfOrthogonal_niceH23Len4Witness :
    niceH23Len4Witness.IsNice ∧ niceH23Len4Witness.IsSelfOrthogonal ∧
      niceH23Len4Witness.IsCyclic := by
  rw [niceH23Len4Witness, H23Code.isNice_iff, H23Code.isSelfOrthogonal_iff,
    H23Code.isCyclic_fromParts_iff, H23Code.binaryPart_fromParts, H23Code.ternaryPart_fromParts]
  exact ⟨rfl, isSelfDual_binSD4.isSelfOrthogonal, isCyclicCode_binSD4, TauCeti.isCyclicCode_bot 4⟩

/-- The binary $[3, 1]$ repetition code spanned by $(1, 1, 1)$ over $\mathbb{F}_2$. -/
def binRep3 : BinaryCode 3 := Submodule.span (ZMod 2) {![1, 1, 1]}

/-- Unfolding lemma for `binRep3`. -/
theorem binRep3_def : binRep3 = Submodule.span (ZMod 2) {![1, 1, 1]} := rfl

/-- Membership characterization for `binRep3`: $v \in \mathrm{binRep3}$ iff $v_0 = v_1 = v_2$. -/
@[simp]
theorem mem_binRep3_iff (v : Fin 3 → ZMod 2) : v ∈ binRep3 ↔ v 0 = v 1 ∧ v 1 = v 2 := by
  rw [binRep3_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp, fun ⟨h01, h12⟩ ↦ ⟨v 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [h01, h12]

/-- `binRep3` has dimension $1$ over $\mathbb{F}_2$. -/
theorem finrank_binRep3 : Module.finrank (ZMod 2) binRep3 = 1 :=
  finrank_span_singleton (by decide)

/-- `binRep3` is a cyclic binary code. -/
theorem isCyclicCode_binRep3 : TauCeti.IsCyclicCode binRep3 := by
  rw [TauCeti.isCyclicCode_iff]
  intro v hv
  rw [mem_binRep3_iff] at hv ⊢
  have h0 : TauCeti.cyclicShift (ZMod 2) 3 v 0 = v 2 := TauCeti.cyclicShift_apply_zero v
  have h1 : TauCeti.cyclicShift (ZMod 2) 3 v 1 = v 0 := TauCeti.cyclicShift_apply_succ v 0
  have h2 : TauCeti.cyclicShift (ZMod 2) 3 v 2 = v 1 := TauCeti.cyclicShift_apply_succ v 1
  rw [h0, h1, h2]
  exact ⟨hv.2.symm.trans hv.1.symm, hv.1⟩

/-- `binRep3` is a binary LCD code ($\mathrm{binRep3} \cap \mathrm{binRep3}^\perp = \{0\}$). -/
theorem isLCD_binRep3 : binRep3.IsLCD := by
  rw [Submodule.isLCD_iff_inf_eq_bot, eq_bot_iff]
  intro v ⟨hv, hdual⟩
  change v ∈ binRep3 at hv; change v ∈ Submodule.euclideanDual binRep3 at hdual
  rw [mem_binRep3_iff] at hv
  rw [binRep3_def, Submodule.mem_euclideanDual_span] at hdual
  have hdot : (![1, 1, 1] : Fin 3 → ZMod 2) ⬝ᵥ v = 0 := hdual rfl
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, one_mul, hv.1, hv.2] at hdot
  have hv2 : v 2 = 0 := by generalize v 2 = a at hdot ⊢; revert a hdot; decide
  rw [Submodule.mem_bot]
  ext i; fin_cases i
  · exact hv.1.trans (hv.2.trans hv2)
  · exact hv.2.trans hv2
  · exact hv2

/-- Concrete non-degenerate cyclic LCD (and hence nice) $H_{23}$-code witness of length $3$:
$a\,\mathrm{binRep3} \oplus b\{\mathbf{0}\}$. -/
def cyclicLCDH23Len3Witness : H23Code 3 := H23Code.fromParts binRep3 ⊥

/-- `cyclicLCDH23Len3Witness` is cyclic, LCD, nice, and has proper nontrivial binary part. -/
theorem isCyclic_and_isLCD_cyclicLCDH23Len3Witness :
    cyclicLCDH23Len3Witness.IsCyclic ∧ cyclicLCDH23Len3Witness.IsLCD ∧
      cyclicLCDH23Len3Witness.IsNice ∧ cyclicLCDH23Len3Witness.binaryPart ≠ ⊥ ∧
      cyclicLCDH23Len3Witness.binaryPart ≠ ⊤ := by
  have hcl : cyclicLCDH23Len3Witness.IsCyclic ∧ cyclicLCDH23Len3Witness.IsLCD := by
    rw [H23Code.isCyclic_and_isLCD_iff, cyclicLCDH23Len3Witness, H23Code.binaryPart_fromParts,
      H23Code.ternaryPart_fromParts]
    exact ⟨⟨isLCD_binRep3, isCyclicCode_binRep3⟩, rfl⟩
  refine ⟨hcl.1, hcl.2, hcl.2.isNice, ?_, ?_⟩
  · rw [cyclicLCDH23Len3Witness, H23Code.binaryPart_fromParts]
    intro h; have := finrank_binRep3; rw [h, finrank_bot] at this; omega
  · rw [cyclicLCDH23Len3Witness, H23Code.binaryPart_fromParts]
    intro h; have := finrank_binRep3
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this; omega

end Papers.arxiv_2502_18069
