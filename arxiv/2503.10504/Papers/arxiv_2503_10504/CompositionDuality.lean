module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Amadou Keita, Brett Stevens,
   "Myrvold's Results on Orthogonal Triples of 10 × 10 Latin Squares: A SAT Investigation",
   arXiv:2503.10504v2, https://arxiv.org/abs/2503.10504, DOI: https://doi.org/10.37236/13960.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10504.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Transversal-Orthogonality Duality, Column-Latin Composition, and the Egan–Wanless Graph

Formalization of Sections 2.1, 2.4, 3.1, 3.2, 4.6, and 5 of `arXiv:2503.10504v2` under standard
Lean axioms: (1) order-`4` TRP examples, Costas Latin squares, and Definitions 1–2; (2) columnwise
composition, `(3, 2, 1)`-parastrophe bridges, Lemmas 2–3, and Proposition 1; (3) orthogonal/TRP
duality (Lemmas 4–5, Proposition 2), order-`3` counterexamples and sharp repairs for Theorem 3.1,
and `LatinSquare (Fin n)` family duality; (4) common transversal row representations (`≥ n` for
extendable TRPs), strength-`2` orthogonal arrays, and the coloured Egan–Wanless graph.

## Main declarations

- Order-`4`, Costas & Definitions 1–2 (`§2.1, §2.4`): `fig1SquareD`, `fig1SquareDPrime`,
  `fig2ColSquareD1`, `fig2ColSquareD1Prime`, `IsCostasArray`, `IsCostasLatinSquare`,
  `fig4CostasSquare`, `def1_isTransversalRepRow_iff`, `def1_isTRP_iff`, `def1_isTRP_symm_iff`,
  `def2_orthogonal_iff_col_eq`
- Composition & duality (`§3.1, §3.2`): `comp_apply`, `identity_apply`, `colInv_apply_eq_iff`,
  `lemma2_orthogonal_identity_iff`, `lemma3_orthogonal_comp_right`,
  `prop1_orthogonal_pair_result`, `lemma4_isTRP_identity_iff`,
  `lemma5_isTRP_comp_left`, `prop2_transversal_pair_result`
- Theorem 3.1 counterexamples & sharp repairs (`§3.2`): `thm1_counterexample_fin3_indexed`,
  `thm1_counterexample_fin3_finset`, `thm1a_ortho_to_mutualTRP`, `thm1b_mutualTRP_to_ortho`,
  `molsEquivMutualTRP`, `thm1_latinSquare_duality`
- Extendability & Egan–Wanless graph (`§4.6, §5`): `IsCommonTransversalRow`,
  `commonTransversalRowSet`, `card_le_commonTransversalRowSet_of_extendable`,
  `IsOrthogonalArray`, `orthogonalArrayOfPair`, `EganWanlessVertex`, `eganWanlessGraph`,
  `eganWanlessGraphIso`

## Source correspondence

- `main-arxiv.tex` (`arXiv:2503.10504v2`):
  - Sections 2.1 & 2.4 (Figures 1, 2, 4; Definitions 1–2):
    `fig1SquareD`–`def2_col_eq_iff_cell_eq` (including `def1_isTransversalRepRow_iff`,
    `def1_isTRP_iff`, `def1_isTRP_symm_iff`, `def2_orthogonal_iff_col_eq`),
    `colInv_toColLatinSquare_eq_parastrophy`, `jin_orthogonality_encoding_iff`,
    `huang_transversal_matrix_iff`.
  - Section 3.1 (Lemmas 2–3, Proposition 1): `comp_apply`, `identity_apply`, `colInv_apply_eq_iff`,
    `lemma2_orthogonal_identity_iff`–`prop1_mul_inv_isLatin_and_isTRP`.
  - Section 3.2 (Lemmas 4–5, Proposition 2, Theorem 3.1):
    `lemma4_isTRP_identity_iff`–`thm1_latinSquare_duality`.
  - Sections 4.6 & 5 (lines 1332–1340):
    `IsCommonTransversalRow`–`eganWanlessGraphIso_colour`.

## Formalization notes

- **Theorem 3.1 (`main-arxiv.tex`, lines 760–777, `arXiv:2503.10504v2`)**:
  For order-`n` column-Latin squares `{C_1, ..., C_r}`, Theorem 3.1 states (a) mutual orthogonality
  implies `{Z_1 = C_1, Z_t = C_1 C_t⁻¹ (t ≥ 2)}` consists of mutual TRPs, and (b) mutual TRPs
  imply `{Y_1 = C_1, Y_t = C_t⁻¹ C_1 (t ≥ 2)}` is mutually orthogonal. Deducing `(Z_1, Z_t)` is a
  TRP from `Z_t C_t = C_1` via Proposition 1 (line 774) and `(Y_t, Y_1)` is orthogonal from
  `C_t Y_t = C_1` via Proposition 2 (line 776) each require `C_t` (`t ≥ 2`) to be Latin. At
  `n = 3, r = 2`, `C_0(i, j) = i + j` and `C_1(i, j) = 2i` on `Fin 3`
  (`thm1_counterexample_fin3_indexed`, `thm1_counterexample_fin3_finset`) give a `2`-element
  family and `Finset` that is both mutually orthogonal and a TRP, while `{Z_0, Z_1}` and
  `{Y_0, Y_1}` each consist of `2` distinct Latin squares yet fail `IsTRP` and `Orthogonal`.
  Non-base pairs `t ≠ s` (`t, s ≠ 0`) hold unconditionally, and full `AreMutualTRP` /
  `AreMutuallyOrthogonal` hold iff `(C_t).IsLatin` for all `t ≠ 0` (`thm1a_ortho_to_mutualTRP`,
  `thm1b_mutualTRP_to_ortho`), hence unconditionally on `LatinSquare (Fin n)` families
  (`molsEquivMutualTRP`, `thm1_latinSquare_duality`).
-/

public section

namespace Papers.arxiv_2503_10504

open LatinSquare

/-! ### Order-4 TRP examples, Costas Latin squares, and four-quantifier criteria -/

/-- Explicit `4 × 4` Latin square `D` with rows `[1,2,0,3], [0,3,1,2], [2,1,3,0], [3,0,2,1]`. -/
def fig1SquareD : LatinSquare (Fin 4) :=
  ⟨![![1, 2, 0, 3], ![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1]], by decide, by decide⟩
@[simp] lemma fig1SquareD_apply (i j : Fin 4) :
    fig1SquareD i j = ![![1, 2, 0, 3], ![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1]] i j := by rfl
/-- Explicit `4 × 4` Latin square `D'` with rows `[0,1,2,3], [1,0,3,2], [2,3,0,1], [3,2,1,0]`,
forming a transversal representation of `fig1SquareD`. -/
def fig1SquareDPrime : LatinSquare (Fin 4) :=
  ⟨![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]], by decide, by decide⟩
@[simp] lemma fig1SquareDPrime_apply (i j : Fin 4) : fig1SquareDPrime i j =
    ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] i j := by rfl
/-- `(fig1SquareD, fig1SquareDPrime)` is a TRP of `4 × 4` Latin squares and every row `i` of
`fig1SquareDPrime` selects a transversal `j ↦ fig1SquareD.rdiv (fig1SquareDPrime i j) j` of
`fig1SquareD.transpose`. -/
theorem fig1_isTRP_and_transversals :
    fig1SquareD.toColLatinSquare.IsTRP fig1SquareDPrime.toColLatinSquare ∧ ∀ i : Fin 4,
      fig1SquareD.transpose.IsTransversal
        (fun j ↦ fig1SquareD.rdiv (fig1SquareDPrime i j) j) := by
  have htrp : fig1SquareD.toColLatinSquare.IsTRP fig1SquareDPrime.toColLatinSquare := by
    rw [ColLatinSquare.isTRP_iff]; decide
  exact ⟨htrp, ColLatinSquare.isTRP_toColLatinSquare_iff_isTransversal_transpose.mp htrp.symm⟩

/-- Explicit `4 × 4` non-Latin column-Latin square `D₁` with rows
`[0,1,3,2], [1,3,2,0], [3,2,1,1], [2,0,0,3]`. -/
def fig2ColSquareD1 : ColLatinSquare (Fin 4) :=
  ⟨![![0, 1, 3, 2], ![1, 3, 2, 0], ![3, 2, 1, 1], ![2, 0, 0, 3]], by decide⟩
@[simp] lemma fig2ColSquareD1_apply (i j : Fin 4) : fig2ColSquareD1 i j =
    ![![0, 1, 3, 2], ![1, 3, 2, 0], ![3, 2, 1, 1], ![2, 0, 0, 3]] i j := by rfl
/-- Explicit `4 × 4` non-Latin column-Latin square `D'₁` with rows
`[0,0,2,1], [1,1,1,3], [2,2,3,0], [3,3,0,2]`. -/
def fig2ColSquareD1Prime : ColLatinSquare (Fin 4) :=
  ⟨![![0, 0, 2, 1], ![1, 1, 1, 3], ![2, 2, 3, 0], ![3, 3, 0, 2]], by decide⟩
@[simp] lemma fig2ColSquareD1Prime_apply (i j : Fin 4) : fig2ColSquareD1Prime i j =
    ![![0, 0, 2, 1], ![1, 1, 1, 3], ![2, 2, 3, 0], ![3, 3, 0, 2]] i j := by rfl
/-- `(fig2ColSquareD1, fig2ColSquareD1Prime)` is a TRP of column-Latin squares, neither is Latin,
and no row of `fig2ColSquareD1Prime` is injective. -/
theorem fig2_isTRP_and_nonLatin :
    fig2ColSquareD1.IsTRP fig2ColSquareD1Prime ∧ ¬ fig2ColSquareD1.IsLatin ∧
      ¬ fig2ColSquareD1Prime.IsLatin ∧
      ∀ i : Fin 4, ¬ Function.Injective (fig2ColSquareD1Prime i) :=
  ⟨by rw [ColLatinSquare.isTRP_iff]; decide,
    by rw [ColLatinSquare.isLatin_iff_row_injective]; decide,
    by rw [ColLatinSquare.isLatin_iff_row_injective]; decide, by decide⟩

/-- A bijection `r : Fin n → Fin n` is a Costas array of order `n` when distinct column pairs
`(j₁ < j₂)` and `(k₁ < k₂)` never share the same `(Δrow, Δcol)` displacement in `ℤ × ℤ`. -/
def IsCostasArray {n : ℕ} (r : Fin n → Fin n) : Prop :=
  Function.Bijective r ∧ ∀ j₁ j₂ k₁ k₂ : Fin n, j₁ < j₂ → k₁ < k₂ →
    (j₂.val : ℤ) - j₁.val = (k₂.val : ℤ) - k₁.val →
    ((r j₂).val : ℤ) - (r j₁).val = ((r k₂).val : ℤ) - (r k₁).val → j₁ = k₁
@[simp] lemma isCostasArray_iff {n : ℕ} {r : Fin n → Fin n} :
    IsCostasArray r ↔ Function.Bijective r ∧ ∀ j₁ j₂ k₁ k₂ : Fin n, j₁ < j₂ → k₁ < k₂ →
      (j₂.val : ℤ) - j₁.val = (k₂.val : ℤ) - k₁.val →
      ((r j₂).val : ℤ) - (r j₁).val = ((r k₂).val : ℤ) - (r k₁).val → j₁ = k₁ := by rfl
private lemma isCostasArray_symm_of {n : ℕ} {e : Equiv.Perm (Fin n)}
    (he : IsCostasArray e) : IsCostasArray e.symm := by
  obtain ⟨-, hdisp⟩ := isCostasArray_iff.mp he
  refine isCostasArray_iff.mpr ⟨e.symm.bijective, fun i₁ i₂ i₁' i₂' hi hi' hdi hdc ↦ ?_⟩
  rcases lt_trichotomy (e.symm i₁) (e.symm i₂) with hlt | heq | hgt
  · have hlt' : e.symm i₁' < e.symm i₂' := by rw [Fin.lt_def] at hlt ⊢; omega
    exact e.symm.injective <| hdisp _ _ _ _ hlt hlt' hdc
      (by simpa only [Equiv.apply_symm_apply] using hdi)
  · exact absurd (e.symm.injective heq) (ne_of_lt hi)
  · have hgt' : e.symm i₂' < e.symm i₁' := by rw [Fin.lt_def] at hgt ⊢; omega
    have hi₂ : i₂ = i₂' := e.symm.injective <| hdisp _ _ _ _ hgt hgt' (by omega)
      (by simp only [Equiv.apply_symm_apply]; omega)
    exact Fin.ext (by subst hi₂; omega)
/-- Reflecting a permutation across the main diagonal (`e ↦ e.symm`) preserves `IsCostasArray`. -/
theorem isCostasArray_symm_iff {n : ℕ} (e : Equiv.Perm (Fin n)) :
    IsCostasArray e.symm ↔ IsCostasArray e :=
  ⟨fun h ↦ isCostasArray_symm_of (e := e.symm) h, isCostasArray_symm_of⟩

/-- `L : LatinSquare (Fin n)` is a Costas Latin square when for every symbol `s : Fin n`, the
row-location map `j ↦ L.rdiv s j` is a Costas array. -/
def IsCostasLatinSquare {n : ℕ} (L : LatinSquare (Fin n)) : Prop :=
  ∀ s : Fin n, IsCostasArray (fun j ↦ L.rdiv s j)
@[simp] lemma isCostasLatinSquare_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    IsCostasLatinSquare L ↔ ∀ s : Fin n, IsCostasArray (fun j ↦ L.rdiv s j) := by rfl
private noncomputable def symbolColRowPerm {n : ℕ} (L : LatinSquare (Fin n)) (s : Fin n) :
    Equiv.Perm (Fin n) :=
  ⟨fun j ↦ L.rdiv s j, fun i ↦ L.ldiv i s,
    fun j ↦ L.ldiv_eq_iff.mpr (L.apply_rdiv s j), fun i ↦ L.rdiv_eq_iff.mpr (L.apply_ldiv i s)⟩
/-- Equivalence of the column-indexed (`L.rdiv`) and row-indexed (`L.ldiv`) Costas conditions. -/
theorem isCostasLatinSquare_iff_ldiv {n : ℕ} (L : LatinSquare (Fin n)) :
    IsCostasLatinSquare L ↔ ∀ s : Fin n, IsCostasArray (fun i ↦ L.ldiv i s) :=
  isCostasLatinSquare_iff.trans <|
    forall_congr' fun s ↦ (isCostasArray_symm_iff (symbolColRowPerm L s)).symm
private lemma isCostasLatinSquare_iff_entries {n : ℕ} (L : LatinSquare (Fin n)) :
    IsCostasLatinSquare L ↔ ∀ j₁ j₂ : Fin n, j₁ < j₂ → ∀ k₁ k₂ : Fin n, k₁ < k₂ →
      (j₂.val : ℤ) - j₁.val = (k₂.val : ℤ) - k₁.val → ∀ i₁ i₂ : Fin n, L i₁ j₁ = L i₂ j₂ →
      ∀ i₁' i₂' : Fin n, L i₁ j₁ = L i₁' k₁ → L i₁ j₁ = L i₂' k₂ →
        (i₂.val : ℤ) - i₁.val = (i₂'.val : ℤ) - i₁'.val → j₁ = k₁ := by
  rw [isCostasLatinSquare_iff]
  refine ⟨fun h j₁ j₂ hj k₁ k₂ hk hdj i₁ i₂ hs₂ i₁' i₂' hs₁' hs₂' hdi ↦ ?_,
    fun hent s ↦ isCostasArray_iff.mpr ⟨(symbolColRowPerm L s).bijective,
      fun j₁ j₂ k₁ k₂ hj hk hdj hdi ↦ hent j₁ j₂ hj k₁ k₂ hk hdj _ _
        ((L.apply_rdiv s j₁).trans (L.apply_rdiv s j₂).symm) _ _
        ((L.apply_rdiv s j₁).trans (L.apply_rdiv s k₁).symm)
        ((L.apply_rdiv s j₁).trans (L.apply_rdiv s k₂).symm) hdi⟩⟩
  set s := L i₁ j₁
  rw [← L.rdiv_eq_iff.mpr (rfl : L i₁ j₁ = s), ← L.rdiv_eq_iff.mpr hs₂.symm,
    ← L.rdiv_eq_iff.mpr hs₁'.symm, ← L.rdiv_eq_iff.mpr hs₂'.symm] at hdi
  exact (isCostasArray_iff.mp (h s)).2 j₁ j₂ k₁ k₂ hj hk hdj hdi
/-- Explicit `4 × 4` Costas Latin square with rows `[0,1,2,3], [1,0,3,2], [3,2,1,0], [2,3,0,1]`. -/
def fig4CostasSquare : LatinSquare (Fin 4) :=
  ⟨![![0, 1, 2, 3], ![1, 0, 3, 2], ![3, 2, 1, 0], ![2, 3, 0, 1]], by decide, by decide⟩
@[simp] lemma fig4CostasSquare_apply (i j : Fin 4) : fig4CostasSquare i j =
    ![![0, 1, 2, 3], ![1, 0, 3, 2], ![3, 2, 1, 0], ![2, 3, 0, 1]] i j := by rfl
/-- The `4 × 4` Latin square `fig4CostasSquare` satisfies `IsCostasLatinSquare`. -/
theorem fig4CostasSquare_isCostasLatinSquare : IsCostasLatinSquare fig4CostasSquare := by
  rw [isCostasLatinSquare_iff_entries]; decide

/-- Row `i` of `A` is a generalized transversal representation of `B` iff equal column entries
`A i j = B i' j` and `A i j' = B i' j'` force `j = j'`. -/
theorem def1_isTransversalRepRow_iff {n : ℕ} (A B : ColLatinSquare (Fin n)) (i : Fin n) :
    A.IsTransversalRepRow B i ↔ ∀ i' j j' : Fin n, A i j = B i' j → A i j' = B i' j' → j = j' :=
  ColLatinSquare.isTransversalRepRow_iff
/-- Two column-Latin squares `A, B : ColLatinSquare (Fin n)` satisfy `A.IsTRP B` iff for all
`i i' j j' : Fin n`, `A i j = B i' j` and `A i j' = B i' j'` imply `j = j'`. -/
theorem def1_isTRP_iff {n : ℕ} (A B : ColLatinSquare (Fin n)) :
    A.IsTRP B ↔ ∀ i i' j j' : Fin n, A i j = B i' j → A i j' = B i' j' → j = j' :=
  ColLatinSquare.isTRP_iff
/-- Symmetry of the transversal representation pair relation on `ColLatinSquare (Fin n)`. -/
theorem def1_isTRP_symm_iff {n : ℕ} (A B : ColLatinSquare (Fin n)) : A.IsTRP B ↔ B.IsTRP A :=
  ColLatinSquare.isTRP_comm
/-- Two column-Latin squares `A, B : ColLatinSquare (Fin n)` are orthogonal iff for all
`i i' j j' : Fin n`, `A i j = A i' j'` and `B i j = B i' j'` imply `j = j'`. -/
theorem def2_orthogonal_iff_col_eq {n : ℕ} (A B : ColLatinSquare (Fin n)) :
    A.Orthogonal B ↔ ∀ i i' j j' : Fin n, A i j = A i' j' → B i j = B i' j' → j = j' :=
  ColLatinSquare.orthogonal_iff_col_eq
/-- For any `A, B : ColLatinSquare (Fin n)`, column agreement `j = j'` whenever `A i j = A i' j'`
and `B i j = B i' j'` is equivalent to full cell equality `(i, j) = (i', j')`. -/
theorem def2_col_eq_iff_cell_eq {n : ℕ} (A B : ColLatinSquare (Fin n)) :
    (∀ i i' j j' : Fin n, A i j = A i' j' → B i j = B i' j' → j = j') ↔
      (∀ i i' j j' : Fin n, A i j = A i' j' → B i j = B i' j' → (i, j) = (i', j')) :=
  ⟨fun h i i' j j' hA hB ↦ by
    obtain rfl := h i i' j j' hA hB; exact Prod.ext (A.col_injective j hA) rfl,
    fun h i i' j j' hA hB ↦ (Prod.mk.inj (h i i' j j' hA hB)).2⟩

/-! ### Composition of column-Latin squares and orthogonal/TRP duality -/

/-- Entrywise formula `(F * G) i j = F (G i j) j` for columnwise composition on `Fin n`. -/
theorem comp_apply {n : ℕ} (F G : ColLatinSquare (Fin n)) (i j : Fin n) :
    (F * G) i j = F (G i j) j := ColLatinSquare.mul_apply F G i j
/-- Entrywise formula `(1 : ColLatinSquare (Fin n)) i j = i` for the identity square. -/
theorem identity_apply {n : ℕ} (i j : Fin n) : (1 : ColLatinSquare (Fin n)) i j = i :=
  ColLatinSquare.one_apply i j
/-- Column-inverse characterization `F⁻¹ k j = i ↔ F i j = k` on `ColLatinSquare (Fin n)`. -/
theorem colInv_apply_eq_iff {n : ℕ} (F : ColLatinSquare (Fin n)) (k j i : Fin n) :
    F⁻¹ k j = i ↔ F i j = k := ColLatinSquare.inv_apply_eq_iff
/-- The column inverse `(A.toColLatinSquare)⁻¹` equals the `(0 2)`-swap parastrophe of `A`. -/
theorem colInv_toColLatinSquare_eq_parastrophy {n : ℕ} (A : LatinSquare (Fin n)) :
    (A.toColLatinSquare)⁻¹ = (A.parastrophy (Equiv.swap 0 2)).toColLatinSquare :=
  ColLatinSquare.inv_toColLatinSquare A

/-- Parastrophe-inverse characterization of orthogonality: `A.Orthogonal B` iff for all `x ≠ y`
and `u, v : Fin n`, `(A.toColLatinSquare)⁻¹ u x ≠ (B.toColLatinSquare)⁻¹ v x` or
`(A.toColLatinSquare)⁻¹ u y ≠ (B.toColLatinSquare)⁻¹ v y`. -/
theorem jin_orthogonality_encoding_iff {n : ℕ} (A B : LatinSquare (Fin n)) :
    A.Orthogonal B ↔ ∀ x y u v : Fin n, x ≠ y →
      (A.toColLatinSquare)⁻¹ u x ≠ (B.toColLatinSquare)⁻¹ v x ∨
        (A.toColLatinSquare)⁻¹ u y ≠ (B.toColLatinSquare)⁻¹ v y := by
  rw [← ColLatinSquare.orthogonal_toColLatinSquare_iff, ColLatinSquare.orthogonal_iff_col_eq]
  refine ⟨fun horth x y u v hxy ↦ ?_, fun henc i i' j j' hA hB ↦ by_contra fun hne ↦ ?_⟩
  · by_contra! h
    have hA' := (ColLatinSquare.inv_apply_eq_iff.mp h.1).trans
      (ColLatinSquare.inv_apply_eq_iff.mp h.2).symm
    have hB' := (ColLatinSquare.inv_apply_eq_iff.mp (rfl : (B.toColLatinSquare)⁻¹ v x = _)).trans
      (ColLatinSquare.inv_apply_eq_iff.mp (rfl : (B.toColLatinSquare)⁻¹ v y = _)).symm
    exact hxy (horth _ _ x y hA' hB')
  · change A i j = A i' j' at hA; change B i j = B i' j' at hB
    exact (henc j j' (A i j) (B i j) hne).elim (fun h1 ↦ h1 (by simp))
      (fun h2 ↦ by rw [hA, hB] at h2; exact h2 (by simp))

/-- Transversal-matrix characterization of row-injectivity of
`L.toColLatinSquare * M.toColLatinSquare` on `LatinSquare (Fin n)`. -/
theorem huang_transversal_matrix_iff {n : ℕ} (L M : LatinSquare (Fin n)) :
    (∀ x y₁ y₂ : Fin n, y₁ = y₂ ∨ L (M x y₁) y₁ ≠ L (M x y₂) y₂) ↔
      (L.toColLatinSquare * M.toColLatinSquare).IsLatin := by
  rw [ColLatinSquare.isLatin_iff_row_injective]
  exact forall_congr' fun x ↦ ⟨fun h y₁ y₂ heq ↦ (h y₁ y₂).resolve_right (not_not.mpr heq),
    fun hinj y₁ y₂ ↦ or_iff_not_imp_left.mpr fun hne heq ↦ hne (hinj heq)⟩

/-- A column-Latin square `C : ColLatinSquare (Fin n)` is orthogonal to `1` iff `C.IsLatin`. -/
theorem lemma2_orthogonal_identity_iff {n : ℕ} (C : ColLatinSquare (Fin n)) :
    C.Orthogonal 1 ↔ C.IsLatin := ColLatinSquare.orthogonal_one_right

/-- Right multiplication by `G : ColLatinSquare (Fin n)` preserves `AreMutuallyOrthogonal` on
indexed families `C : Fin m → ColLatinSquare (Fin n)`. -/
theorem lemma3_orthogonal_comp_right {m n : ℕ} {C : Fin m → ColLatinSquare (Fin n)}
    (hC : ColLatinSquare.AreMutuallyOrthogonal C) (G : ColLatinSquare (Fin n)) :
    ColLatinSquare.AreMutuallyOrthogonal (fun t ↦ C t * G) := hC.mul_right G
/-- Right multiplication by `G : ColLatinSquare (Fin n)` preserves pairwise orthogonality on sets
of column-Latin squares. -/
theorem lemma3_orthogonal_comp_right_set {n : ℕ} {𝒮 : Set (ColLatinSquare (Fin n))}
    (h𝒮 : 𝒮.Pairwise ColLatinSquare.Orthogonal) (G : ColLatinSquare (Fin n)) :
    ((· * G) '' 𝒮).Pairwise ColLatinSquare.Orthogonal := by
  rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
  exact (h𝒮 hC₁ hC₂ (fun hEq ↦ hne (congrArg (· * G) hEq))).mul_right G
/-- Right multiplication by `G : ColLatinSquare (Fin n)` on a `Finset` of mutually orthogonal
column-Latin squares preserves pairwise orthogonality and preserves cardinality. -/
theorem lemma3_orthogonal_comp_right_finset {n : ℕ} (𝒮 : Finset (ColLatinSquare (Fin n)))
    (h𝒮 : (↑𝒮 : Set (ColLatinSquare (Fin n))).Pairwise ColLatinSquare.Orthogonal)
    (G : ColLatinSquare (Fin n)) :
    let 𝒮' := 𝒮.map ⟨(· * G), mul_left_injective G⟩
    (↑𝒮' : Set (ColLatinSquare (Fin n))).Pairwise ColLatinSquare.Orthogonal ∧ 𝒮'.card = 𝒮.card :=
  ⟨by rw [Finset.coe_map]; exact lemma3_orthogonal_comp_right_set h𝒮 G, Finset.card_map _⟩

/-- Two column-Latin squares `C, F : ColLatinSquare (Fin n)` are orthogonal iff `Z * C = F` for
some `Z : LatinSquare (Fin n)`; moreover, if `C.IsLatin` and `Z * C = F`, then `(Z, F)` is a TRP.
-/
theorem prop1_orthogonal_pair_result {n : ℕ} (C F : ColLatinSquare (Fin n)) :
    (C.Orthogonal F ↔ ∃ Z : LatinSquare (Fin n), Z.toColLatinSquare * C = F) ∧
      (C.IsLatin → ∀ Z : LatinSquare (Fin n),
        Z.toColLatinSquare * C = F → Z.toColLatinSquare.IsTRP F) := by
  refine ⟨⟨fun h ↦ ?_, fun ⟨Z, hZC⟩ ↦ ColLatinSquare.orthogonal_iff_exists_isLatin_mul.mpr
    ⟨Z.toColLatinSquare, ColLatinSquare.isLatin_toColLatinSquare Z, hZC⟩⟩,
    fun hC Z hZC ↦ hZC ▸ hC.isTRP_mul_right Z.toColLatinSquare⟩
  obtain ⟨Z, hZ, hZC⟩ := ColLatinSquare.orthogonal_iff_exists_isLatin_mul.mp h
  exact ⟨hZ.toLatinSquare, by rwa [hZ.toColLatinSquare_toLatinSquare]⟩

/-- When `C.Orthogonal F`, `F * C⁻¹` is Latin and satisfies `(F * C⁻¹) * C = F`, and if `C.IsLatin`
then `(F * C⁻¹).IsTRP F`. -/
theorem prop1_mul_inv_isLatin_and_isTRP {n : ℕ} {C F : ColLatinSquare (Fin n)}
    (hCF : C.Orthogonal F) :
    (F * C⁻¹).IsLatin ∧ (F * C⁻¹) * C = F ∧ (C.IsLatin → (F * C⁻¹).IsTRP F) :=
  ⟨ColLatinSquare.isLatin_mul_inv_iff_orthogonal.mpr hCF, inv_mul_cancel_right F C,
    fun hC ↦ (hCF.isLatin_and_isTRP_mul_inv hC).2⟩

/-! ### Dual TRP factorization, order-3 sharpness counterexamples, and family duality -/

/-- A column-Latin square `C : ColLatinSquare (Fin n)` satisfies `C.IsTRP 1` iff `C.IsLatin`. -/
theorem lemma4_isTRP_identity_iff {n : ℕ} (C : ColLatinSquare (Fin n)) :
    C.IsTRP 1 ↔ C.IsLatin := ColLatinSquare.isTRP_one_right

/-- Left multiplication by `G : ColLatinSquare (Fin n)` preserves `AreMutualTRP` on indexed
families `C : Fin m → ColLatinSquare (Fin n)`. -/
theorem lemma5_isTRP_comp_left {m n : ℕ} {C : Fin m → ColLatinSquare (Fin n)}
    (hC : ColLatinSquare.AreMutualTRP C) (G : ColLatinSquare (Fin n)) :
    ColLatinSquare.AreMutualTRP (fun t ↦ G * C t) := hC.mul_left G
/-- Left multiplication by `G : ColLatinSquare (Fin n)` preserves pairwise `IsTRP` on sets of
column-Latin squares. -/
theorem lemma5_isTRP_comp_left_set {n : ℕ} {𝒮 : Set (ColLatinSquare (Fin n))}
    (h𝒮 : 𝒮.Pairwise ColLatinSquare.IsTRP) (G : ColLatinSquare (Fin n)) :
    ((G * ·) '' 𝒮).Pairwise ColLatinSquare.IsTRP := by
  rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
  exact (h𝒮 hC₁ hC₂ (fun hEq ↦ hne (congrArg (G * ·) hEq))).mul_left G
/-- Left multiplication by `G : ColLatinSquare (Fin n)` on a `Finset` of mutual TRPs preserves
pairwise `IsTRP` and preserves cardinality. -/
theorem lemma5_isTRP_comp_left_finset {n : ℕ} (𝒮 : Finset (ColLatinSquare (Fin n)))
    (h𝒮 : (↑𝒮 : Set (ColLatinSquare (Fin n))).Pairwise ColLatinSquare.IsTRP)
    (G : ColLatinSquare (Fin n)) :
    let 𝒮' := 𝒮.map ⟨(G * ·), mul_right_injective G⟩
    (↑𝒮' : Set (ColLatinSquare (Fin n))).Pairwise ColLatinSquare.IsTRP ∧ 𝒮'.card = 𝒮.card :=
  ⟨by rw [Finset.coe_map]; exact lemma5_isTRP_comp_left_set h𝒮 G, Finset.card_map _⟩

/-- Two column-Latin squares `C, F : ColLatinSquare (Fin n)` satisfy `C.IsTRP F` iff
`C * Z = F` for some `Z : LatinSquare (Fin n)`; moreover, if `C.IsLatin` and `C * Z = F`, then
`Z` is orthogonal to `F`. -/
theorem prop2_transversal_pair_result {n : ℕ} (C F : ColLatinSquare (Fin n)) :
    (C.IsTRP F ↔ ∃ Z : LatinSquare (Fin n), C * Z.toColLatinSquare = F) ∧
      (C.IsLatin → ∀ Z : LatinSquare (Fin n),
        C * Z.toColLatinSquare = F → Z.toColLatinSquare.Orthogonal F) := by
  refine ⟨⟨fun h ↦ ?_, fun ⟨Z, hCZ⟩ ↦ ColLatinSquare.isTRP_iff_exists_isLatin_mul.mpr
    ⟨Z.toColLatinSquare, ColLatinSquare.isLatin_toColLatinSquare Z, hCZ⟩⟩,
    fun hC Z hCZ ↦ hCZ ▸ hC.orthogonal_of_mul Z.toColLatinSquare⟩
  obtain ⟨Z, hZ, hCZ⟩ := ColLatinSquare.isTRP_iff_exists_isLatin_mul.mp h
  exact ⟨hZ.toLatinSquare, by rwa [hZ.toColLatinSquare_toLatinSquare]⟩

/-- When `C.IsTRP F` on `Fin n`, `C⁻¹ * F` is Latin and satisfies `C * (C⁻¹ * F) = F`, and if
`C.IsLatin` then `(C⁻¹ * F).Orthogonal F`. -/
theorem prop2_inv_mul_isLatin_and_orthogonal {n : ℕ} {C F : ColLatinSquare (Fin n)}
    (hCF : C.IsTRP F) :
    (C⁻¹ * F).IsLatin ∧ C * (C⁻¹ * F) = F ∧ (C.IsLatin → (C⁻¹ * F).Orthogonal F) :=
  ⟨ColLatinSquare.isLatin_inv_mul_iff_isTRP.mpr hCF, mul_inv_cancel_left C F,
    fun hC ↦ (hCF.isLatin_and_orthogonal_inv_mul hC).2⟩

/-- Explicit indexed `2`-element family `C = ColLatinSquare.finThreeSharpnessPair` on `Fin 3`
that is both `AreMutuallyOrthogonal` and `AreMutualTRP` (`C 0` Latin, `C 1` non-Latin), while
`Z = toMutualTRPFamily C 0` consists of distinct Latin squares failing `AreMutualTRP` and
`Y = toMutuallyOrthogonalFamily C 0` consists of distinct Latin squares failing
`AreMutuallyOrthogonal`. -/
theorem thm1_counterexample_fin3_indexed :
    let C := ColLatinSquare.finThreeSharpnessPair
    let Z := ColLatinSquare.toMutualTRPFamily C 0
    let Y := ColLatinSquare.toMutuallyOrthogonalFamily C 0
    C 0 ≠ C 1 ∧ (C 0).IsLatin ∧ ¬ (C 1).IsLatin ∧
      ColLatinSquare.AreMutuallyOrthogonal C ∧ ColLatinSquare.AreMutualTRP C ∧
      (∀ t, (Z t).IsLatin) ∧ Z 0 ≠ Z 1 ∧ ¬ ColLatinSquare.AreMutualTRP Z ∧
      (∀ t, (Y t).IsLatin) ∧ Y 0 ≠ Y 1 ∧ ¬ ColLatinSquare.AreMutuallyOrthogonal Y := by
  obtain ⟨hlat0, hnlat1, horth, htrp, hZlat, hZne, hnZ, hYlat, hYne, hnY⟩ :=
    ColLatinSquare.finThreeSharpnessPair_counterexample
  exact ⟨fun hEq ↦ hnlat1 (hEq ▸ hlat0), hlat0, hnlat1, horth, htrp,
    hZlat, hZne, hnZ, hYlat, hYne, hnY⟩

private def pairFinset {α : Type*} (a b : α) (hne : a ≠ b) : Finset α :=
  Finset.cons a {b} (Finset.notMem_singleton.mpr hne)

private lemma pairwise_pairFinset_iff {α : Type*} {r : α → α → Prop}
    (hr : ∀ ⦃x y⦄, r x y → r y x) {f : Fin 2 → α} (hne : f 0 ≠ f 1) :
    (↑(pairFinset (f 0) (f 1) hne) : Set α).Pairwise r ↔ Pairwise (fun s t ↦ r (f s) (f t)) := by
  refine ⟨fun h s t hst ↦ h (by match s with | 0 | 1 => simp [pairFinset])
    (by match t with | 0 | 1 => simp [pairFinset]) ?_, fun hp x hx y hy hxy ↦ ?_⟩
  · match s, t with
    | 0, 0 | 1, 1 => exact absurd rfl hst | 0, 1 => exact hne | 1, 0 => exact hne.symm
  · simp only [pairFinset, Finset.coe_cons, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [absurd rfl hxy, hp (by decide), hr (hp (by decide)), absurd rfl hxy]

/-- Explicit `2`-element `Finset` `{C 0, C 1}` on `Fin 3` (`C = finThreeSharpnessPair`) whose
derived `2`-element sets `{Z 0, Z 1}` and `{Y 0, Y 1}` consist of Latin squares of cardinality `2`,
yet fail pairwise `IsTRP` and pairwise `Orthogonal` respectively. -/
theorem thm1_counterexample_fin3_finset :
    ∃ 𝒞 Zset Yset : Finset (ColLatinSquare (Fin 3)),
      let C := ColLatinSquare.finThreeSharpnessPair
      let Z := ColLatinSquare.toMutualTRPFamily C 0
      let Y := ColLatinSquare.toMutuallyOrthogonalFamily C 0
      𝒞.card = 2 ∧ (∀ x, x ∈ 𝒞 ↔ x = C 0 ∨ x = C 1) ∧
        (↑𝒞 : Set (ColLatinSquare (Fin 3))).Pairwise ColLatinSquare.Orthogonal ∧
        (↑𝒞 : Set (ColLatinSquare (Fin 3))).Pairwise ColLatinSquare.IsTRP ∧
        Zset.card = 2 ∧ (∀ x, x ∈ Zset ↔ x = Z 0 ∨ x = Z 1) ∧ (∀ x ∈ Zset, x.IsLatin) ∧
        ¬ (↑Zset : Set (ColLatinSquare (Fin 3))).Pairwise ColLatinSquare.IsTRP ∧
        Yset.card = 2 ∧ (∀ x, x ∈ Yset ↔ x = Y 0 ∨ x = Y 1) ∧ (∀ x ∈ Yset, x.IsLatin) ∧
        ¬ (↑Yset : Set (ColLatinSquare (Fin 3))).Pairwise ColLatinSquare.Orthogonal := by
  obtain ⟨hCne, -, -, horth, htrp, hZlat, hZne, hnZ, hYlat, hYne, hnY⟩ :=
    thm1_counterexample_fin3_indexed
  have hmem : ∀ {a b : ColLatinSquare (Fin 3)} (h : a ≠ b) (x),
      x ∈ pairFinset a b h ↔ x = a ∨ x = b := fun _ _ ↦ by simp [pairFinset]
  exact ⟨pairFinset _ _ hCne, pairFinset _ _ hZne, pairFinset _ _ hYne,
    by simp [pairFinset], hmem hCne,
    (pairwise_pairFinset_iff (fun _ _ ↦ ColLatinSquare.Orthogonal.symm) hCne).mpr horth,
    (pairwise_pairFinset_iff (fun _ _ ↦ ColLatinSquare.IsTRP.symm) hCne).mpr htrp,
    by simp [pairFinset], hmem hZne,
    fun x hx ↦ ((hmem hZne x).mp hx).elim (fun h ↦ h ▸ hZlat 0) (fun h ↦ h ▸ hZlat 1),
    mt (pairwise_pairFinset_iff (fun _ _ ↦ ColLatinSquare.IsTRP.symm) hZne).mp hnZ,
    by simp [pairFinset], hmem hYne,
    fun x hx ↦ ((hmem hYne x).mp hx).elim (fun h ↦ h ▸ hYlat 0) (fun h ↦ h ▸ hYlat 1),
    mt (pairwise_pairFinset_iff (fun _ _ ↦ ColLatinSquare.Orthogonal.symm) hYne).mp hnY⟩

/-- For any mutually orthogonal family `C : Fin r → ColLatinSquare (Fin n)`, setting
`Z = toMutualTRPFamily C 0` makes every `Z t` (`t ≠ 0`) Latin and every non-base pair `(Z t, Z s)`
(`t, s ≠ 0, t ≠ s`) a TRP unconditionally, while `AreMutualTRP Z ↔ ∀ t ≠ 0, (C t).IsLatin`. -/
theorem thm1a_ortho_to_mutualTRP {r n : ℕ} [NeZero r] {C : Fin r → ColLatinSquare (Fin n)}
    (horth : ColLatinSquare.AreMutuallyOrthogonal C) :
    let Z := ColLatinSquare.toMutualTRPFamily C 0
    (∀ t : Fin r, t ≠ 0 → (Z t).IsLatin) ∧
      (∀ t s : Fin r, t ≠ 0 → s ≠ 0 → t ≠ s → (Z t).IsTRP (Z s)) ∧
      (ColLatinSquare.AreMutualTRP Z ↔ ∀ t : Fin r, t ≠ 0 → (C t).IsLatin) :=
  ⟨fun _ ht ↦ horth.isLatin_toMutualTRPFamily_of_ne ht,
    fun _ _ ht hs hts ↦ horth.isTRP_toMutualTRPFamily_of_ne ht hs hts,
    horth.areMutualTRP_toMutualTRPFamily_iff 0⟩

/-- For any mutual TRP family `C : Fin r → ColLatinSquare (Fin n)`, setting
`Y = toMutuallyOrthogonalFamily C 0` makes every `Y t` (`t ≠ 0`) Latin and every non-base pair
`(Y t, Y s)` (`t, s ≠ 0, t ≠ s`) orthogonal unconditionally, while
`AreMutuallyOrthogonal Y ↔ ∀ t ≠ 0, (C t).IsLatin`. -/
theorem thm1b_mutualTRP_to_ortho {r n : ℕ} [NeZero r] {C : Fin r → ColLatinSquare (Fin n)}
    (htrp : ColLatinSquare.AreMutualTRP C) :
    let Y := ColLatinSquare.toMutuallyOrthogonalFamily C 0
    (∀ t : Fin r, t ≠ 0 → (Y t).IsLatin) ∧
      (∀ t s : Fin r, t ≠ 0 → s ≠ 0 → t ≠ s → (Y t).Orthogonal (Y s)) ∧
      (ColLatinSquare.AreMutuallyOrthogonal Y ↔ ∀ t : Fin r, t ≠ 0 → (C t).IsLatin) :=
  ⟨fun _ ht ↦ htrp.isLatin_toMutuallyOrthogonalFamily_of_ne ht,
    fun _ _ ht hs hts ↦ htrp.orthogonal_toMutuallyOrthogonalFamily_of_ne ht hs hts,
    htrp.areMutuallyOrthogonal_toMutuallyOrthogonalFamily_iff 0⟩

private lemma isLatin_toMutualTRP_of_latin {r n : ℕ} [NeZero r] {L : Fin r → LatinSquare (Fin n)}
    (hL : LatinSquare.AreMutuallyOrthogonal L) (t : Fin r) :
    (ColLatinSquare.toMutualTRPFamily (fun s ↦ (L s).toColLatinSquare) 0 t).IsLatin :=
  if ht : t = 0 then by subst ht; simp
  else (ColLatinSquare.areMutuallyOrthogonal_toColLatinSquare_iff.mpr hL)
    |>.isLatin_toMutualTRPFamily_of_ne ht

private lemma isLatin_toMutuallyOrthogonal_of_latin {r n : ℕ} [NeZero r]
    {P : Fin r → LatinSquare (Fin n)}
    (hP : ColLatinSquare.AreMutualTRP (fun s ↦ (P s).toColLatinSquare)) (t : Fin r) :
    (ColLatinSquare.toMutuallyOrthogonalFamily (fun s ↦ (P s).toColLatinSquare) 0 t).IsLatin :=
  if ht : t = 0 then by subst ht; simp else hP.isLatin_toMutuallyOrthogonalFamily_of_ne ht

/-- Canonical bijection on `LatinSquare (Fin n)` between `r`-tuples of mutually orthogonal Latin
squares and `r`-tuples of mutual TRPs of Latin squares (`r ≥ 1`). -/
noncomputable def molsEquivMutualTRP (r n : ℕ) [NeZero r] :
    {L : Fin r → LatinSquare (Fin n) // LatinSquare.AreMutuallyOrthogonal L} ≃
      {P : Fin r → LatinSquare (Fin n) //
        ColLatinSquare.AreMutualTRP (fun t ↦ (P t).toColLatinSquare)} where
  toFun := fun ⟨L, hL⟩ ↦ ⟨fun t ↦ (isLatin_toMutualTRP_of_latin hL t).toLatinSquare, by
    simp_rw [ColLatinSquare.IsLatin.toColLatinSquare_toLatinSquare]
    exact (ColLatinSquare.areMutuallyOrthogonal_toColLatinSquare_iff.mpr hL)
      |>.areMutualTRP_toMutualTRPFamily 0 fun t _ ↦ ColLatinSquare.isLatin_toColLatinSquare (L t)⟩
  invFun := fun ⟨P, hP⟩ ↦ ⟨fun t ↦ (isLatin_toMutuallyOrthogonal_of_latin hP t).toLatinSquare, by
    rw [← ColLatinSquare.areMutuallyOrthogonal_toColLatinSquare_iff]
    simp_rw [ColLatinSquare.IsLatin.toColLatinSquare_toLatinSquare]
    exact hP.areMutuallyOrthogonal_toMutuallyOrthogonalFamily 0
      fun t _ ↦ ColLatinSquare.isLatin_toColLatinSquare (P t)⟩
  left_inv := fun ⟨_, _⟩ ↦
    Subtype.ext <| funext fun t ↦ LatinSquare.toColLatinSquare_injective <| by
      simp only [ColLatinSquare.IsLatin.toColLatinSquare_toLatinSquare]
      exact congrFun (ColLatinSquare.toMutuallyOrthogonalFamily_toMutualTRPFamily _ 0) t
  right_inv := fun ⟨_, _⟩ ↦
    Subtype.ext <| funext fun t ↦ LatinSquare.toColLatinSquare_injective <| by
      simp only [ColLatinSquare.IsLatin.toColLatinSquare_toLatinSquare]
      exact congrFun (ColLatinSquare.toMutualTRPFamily_toMutuallyOrthogonalFamily _ 0) t

/-- Unconditional orthogonality–TRP duality on `r`-tuples `L : Fin r → LatinSquare (Fin n)`
(`r ≥ 1`), preserving pairwise distinctness (`Function.Injective`) whenever `2 ≤ n`. -/
theorem thm1_latinSquare_duality {r n : ℕ} [NeZero r] (L : Fin r → LatinSquare (Fin n))
    (hL : LatinSquare.AreMutuallyOrthogonal L) :
    let P := (molsEquivMutualTRP r n ⟨L, hL⟩).val
    P 0 = L 0 ∧ (∀ t : Fin r, t ≠ 0 →
      (P t).toColLatinSquare = (L 0).toColLatinSquare * ((L t).toColLatinSquare)⁻¹) ∧
      ColLatinSquare.AreMutualTRP (fun t ↦ (P t).toColLatinSquare) ∧
      (2 ≤ n → Function.Injective L ∧ Function.Injective P) := by
  set P := (molsEquivMutualTRP r n ⟨L, hL⟩).val
  have hP_trp : ColLatinSquare.AreMutualTRP (fun t ↦ (P t).toColLatinSquare) :=
    (molsEquivMutualTRP r n ⟨L, hL⟩).property
  have hP_col : ∀ t : Fin r, (P t).toColLatinSquare =
      ColLatinSquare.toMutualTRPFamily (fun s ↦ (L s).toColLatinSquare) 0 t := fun t ↦
    (isLatin_toMutualTRP_of_latin hL t).toColLatinSquare_toLatinSquare
  refine ⟨LatinSquare.toColLatinSquare_injective
      (by rw [hP_col 0, ColLatinSquare.toMutualTRPFamily_self]),
    fun t ht ↦ by rw [hP_col t, ColLatinSquare.toMutualTRPFamily_of_ne _ ht], hP_trp, fun hn ↦ ?_⟩
  have : Nontrivial (Fin n) :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simpa using congrArg Fin.val h⟩
  refine ⟨fun s t hEq ↦ by_contra fun hst ↦ ?_, fun s t hEq ↦ by_contra fun hst ↦ ?_⟩
  · have horth : (L s).Orthogonal (L t) := hL hst
    exact LatinSquare.not_orthogonal_self (L s) (by rwa [← hEq] at horth)
  · have htrp : (P s).toColLatinSquare.IsTRP (P t).toColLatinSquare := hP_trp hst
    exact ColLatinSquare.not_isTRP_self (P s).toColLatinSquare
      (by rwa [← congrArg LatinSquare.toColLatinSquare hEq] at htrp)

/-! ### Common transversals, orthogonal arrays, and Egan–Wanless graph -/

/-- `row : Fin n → Fin n` is a common transversal row representation of `P` and `Q` when `row` is
bijective and selects distinct rows in `P` and in `Q`. -/
def IsCommonTransversalRow {n : ℕ} (P Q : LatinSquare (Fin n)) (row : Fin n → Fin n) : Prop :=
  Function.Bijective row ∧
    (∀ c₁ c₂ : Fin n, P.rdiv (row c₁) c₁ = P.rdiv (row c₂) c₂ → c₁ = c₂) ∧
    (∀ c₁ c₂ : Fin n, Q.rdiv (row c₁) c₁ = Q.rdiv (row c₂) c₂ → c₁ = c₂)
@[simp] lemma isCommonTransversalRow_iff {n : ℕ} {P Q : LatinSquare (Fin n)}
    {row : Fin n → Fin n} :
    IsCommonTransversalRow P Q row ↔ Function.Bijective row ∧
      (∀ c₁ c₂ : Fin n, P.rdiv (row c₁) c₁ = P.rdiv (row c₂) c₂ → c₁ = c₂) ∧
      (∀ c₁ c₂ : Fin n, Q.rdiv (row c₁) c₁ = Q.rdiv (row c₂) c₂ → c₁ = c₂) := by rfl

/-- `IsCommonTransversalRow P Q row` iff `row` induces transversals of `P.transpose` and
`Q.transpose`. -/
theorem isCommonTransversalRow_iff_isTransversal_transpose {n : ℕ}
    (P Q : LatinSquare (Fin n)) (row : Fin n → Fin n) :
    IsCommonTransversalRow P Q row ↔
      P.transpose.IsTransversal (fun c ↦ P.rdiv (row c) c) ∧
        Q.transpose.IsTransversal (fun c ↦ Q.rdiv (row c) c) := by
  have hdiag : ∀ S : LatinSquare (Fin n),
      (fun c ↦ S.transpose c (S.rdiv (row c) c)) = row := fun S ↦ by
    ext c; rw [LatinSquare.transpose_apply, S.apply_rdiv]
  rw [isCommonTransversalRow_iff, LatinSquare.isTransversal_iff, LatinSquare.isTransversal_iff,
    hdiag P, hdiag Q, ← Finite.injective_iff_bijective (f := fun c ↦ P.rdiv (row c) c),
    ← Finite.injective_iff_bijective (f := fun c ↦ Q.rdiv (row c) c)]
  exact ⟨fun ⟨hb, hP, hQ⟩ ↦ ⟨⟨fun _ _ h ↦ hP _ _ h, hb⟩, ⟨fun _ _ h ↦ hQ _ _ h, hb⟩⟩,
    fun ⟨⟨hP, hb⟩, ⟨hQ, _⟩⟩ ↦ ⟨hb, fun _ _ h ↦ hP h, fun _ _ h ↦ hQ h⟩⟩

/-- Finite set of all common transversal row representations of `P` and `Q`. -/
noncomputable def commonTransversalRowSet {n : ℕ} (P Q : LatinSquare (Fin n)) :
    Finset (Fin n → Fin n) := by classical exact Finset.univ.filter (IsCommonTransversalRow P Q)
@[simp] lemma mem_commonTransversalRowSet_iff {n : ℕ} {P Q : LatinSquare (Fin n)}
    {row : Fin n → Fin n} :
    row ∈ commonTransversalRowSet P Q ↔ IsCommonTransversalRow P Q row := by
  classical simp [commonTransversalRowSet]

/-- If `L : LatinSquare (Fin n)` forms a TRP with both `P` and `Q`, then the `n` rows of `L` are
pairwise distinct elements of `commonTransversalRowSet P Q`, so
`n ≤ (commonTransversalRowSet P Q).card`. -/
theorem card_le_commonTransversalRowSet_of_extendable {n : ℕ} (P Q L : LatinSquare (Fin n))
    (hLP : L.toColLatinSquare.IsTRP P.toColLatinSquare)
    (hLQ : L.toColLatinSquare.IsTRP Q.toColLatinSquare) :
    Function.Injective (fun i : Fin n ↦ L i) ∧ (∀ i : Fin n, IsCommonTransversalRow P Q (L i)) ∧
      n ≤ (commonTransversalRowSet P Q).card := by
  have hinj : Function.Injective (fun i : Fin n ↦ L i) := by
    cases n with | zero => exact fun i ↦ Fin.elim0 i
                 | succ _ => exact fun _ _ h ↦ L.col_injective 0 (congrFun h 0)
  have hmem : ∀ i : Fin n, IsCommonTransversalRow P Q (L i) := fun i ↦
    (isCommonTransversalRow_iff_isTransversal_transpose P Q (L i)).mpr
      ⟨ColLatinSquare.isTRP_toColLatinSquare_iff_isTransversal_transpose.mp hLP i,
        ColLatinSquare.isTRP_toColLatinSquare_iff_isTransversal_transpose.mp hLQ i⟩
  refine ⟨hinj, hmem, ?_⟩
  simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n))) (fun i ↦ L i)
    (fun i _ ↦ mem_commonTransversalRowSet_iff.mpr (hmem i)) (fun _ _ _ _ h ↦ hinj h)

/-- Strength-`2` orthogonal array predicate on `(n * n) × k` arrays
`O : Fin (n * n) → Fin k → Fin n`. -/
def IsOrthogonalArray (n k : ℕ) (O : Fin (n * n) → Fin k → Fin n) : Prop :=
  ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Function.Bijective (fun r : Fin (n * n) ↦ (O r c₁, O r c₂))
@[simp] lemma isOrthogonalArray_iff {n k : ℕ} {O : Fin (n * n) → Fin k → Fin n} :
    IsOrthogonalArray n k O ↔ ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ →
      Function.Bijective (fun r : Fin (n * n) ↦ (O r c₁, O r c₂)) := by rfl

/-- Canonical `(n^2) × 4` array `(i, j, A[i, j], B[i, j])` of `(A, B)` via `finProdFinEquiv.symm`.
-/
def orthogonalArrayOfPair {n : ℕ} (A B : LatinSquare (Fin n))
    (r : Fin (n * n)) (c : Fin 4) : Fin n :=
  let p := finProdFinEquiv.symm r
  match c with | 0 => p.1 | 1 => p.2 | 2 => A p.1 p.2 | 3 => B p.1 p.2
@[simp] lemma orthogonalArrayOfPair_finProdFinEquiv {n : ℕ} (A B : LatinSquare (Fin n))
    (p : Fin n × Fin n) (c : Fin 4) : orthogonalArrayOfPair A B (finProdFinEquiv p) c =
      match c with | 0 => p.1 | 1 => p.2 | 2 => A p.1 p.2 | 3 => B p.1 p.2 := by
  dsimp only [orthogonalArrayOfPair]; rw [finProdFinEquiv.symm_apply_apply]
  match c with | 0 | 1 | 2 | 3 => rfl

private lemma row_entry_bijective {n : ℕ} (L : LatinSquare (Fin n)) :
    Function.Bijective (fun p : Fin n × Fin n ↦ (p.1, L p.1 p.2)) :=
  Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ (q.1, L.ldiv q.1 q.2),
    fun ⟨i, j⟩ ↦ Prod.ext rfl (L.ldiv_apply i j), fun ⟨i, u⟩ ↦ Prod.ext rfl (L.apply_ldiv i u)⟩
private lemma col_entry_bijective {n : ℕ} (L : LatinSquare (Fin n)) :
    Function.Bijective (fun p : Fin n × Fin n ↦ (p.2, L p.1 p.2)) :=
  Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ (L.rdiv q.2 q.1, q.1),
    fun ⟨i, j⟩ ↦ Prod.ext (L.rdiv_apply i j) rfl, fun ⟨j, u⟩ ↦ Prod.ext rfl (L.apply_rdiv u j)⟩
private lemma bijective_iff_comp_equiv {α β γ : Type*} (e : α ≃ β) (g : β → γ) :
    Function.Bijective g ↔ Function.Bijective (fun a ↦ g (e a)) :=
  ⟨fun hg ↦ hg.comp e.bijective, fun hge ↦
    (funext fun b ↦ congrArg g (e.apply_symm_apply b).symm : g = (fun a ↦ g (e a)) ∘ e.symm) ▸
      hge.comp e.symm.bijective⟩

/-- `A` and `B` are orthogonal iff `orthogonalArrayOfPair A B` is a strength-`2` orthogonal array.
-/
theorem orthogonal_iff_isOrthogonalArray_ofPair {n : ℕ} (A B : LatinSquare (Fin n)) :
    A.Orthogonal B ↔ IsOrthogonalArray n 4 (orthogonalArrayOfPair A B) := by
  rw [LatinSquare.orthogonal_iff, isOrthogonalArray_iff]
  refine ⟨fun horth c₁ c₂ hne ↦ (bijective_iff_comp_equiv finProdFinEquiv _).mpr ?_, fun hoa ↦
    by simpa using (bijective_iff_comp_equiv finProdFinEquiv _).mp (hoa 2 3 (by decide))⟩
  have hlt : ∀ a b : Fin 4, a < b → Function.Bijective (fun p : Fin n × Fin n ↦
      (orthogonalArrayOfPair A B (finProdFinEquiv p) a,
        orthogonalArrayOfPair A B (finProdFinEquiv p) b)) := fun a b hab ↦ by
    simp only [orthogonalArrayOfPair_finProdFinEquiv]
    match a, b with
    | 0, 1 => exact Function.bijective_id | 0, 2 => exact row_entry_bijective A
    | 0, 3 => exact row_entry_bijective B | 1, 2 => exact col_entry_bijective A
    | 1, 3 => exact col_entry_bijective B | 2, 3 => exact horth
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, _ => omega
  exact (lt_trichotomy c₁ c₂).elim (hlt c₁ c₂) fun h ↦ h.elim (fun hEq ↦ absurd hEq hne)
    fun hgt ↦ (Equiv.prodComm (Fin n) (Fin n)).bijective.comp (hlt c₂ c₁ hgt)

/-- Bundled Latin square `P⁻¹ * Q` associated to a TRP `(P, Q)` of `LatinSquare (Fin n)`s. -/
noncomputable def trpMate {n : ℕ} {P Q : LatinSquare (Fin n)}
    (htrp : P.toColLatinSquare.IsTRP Q.toColLatinSquare) : LatinSquare (Fin n) :=
  (ColLatinSquare.isLatin_inv_mul_iff_isTRP.mpr htrp).toLatinSquare
@[simp] lemma trpMate_apply {n : ℕ} {P Q : LatinSquare (Fin n)}
    (htrp : P.toColLatinSquare.IsTRP Q.toColLatinSquare) (i j : Fin n) :
    trpMate htrp i j = P.rdiv (Q i j) j := by
  change ((P.toColLatinSquare)⁻¹ * Q.toColLatinSquare) i j = P.rdiv (Q i j) j; simp

/-- Converting a TRP `(P, Q)` to `(P⁻¹ * Q, Q)` yields an orthogonal pair and `k = 4` OA. -/
theorem isOrthogonalArray_ofPair_trpMate {n : ℕ} {P Q : LatinSquare (Fin n)}
    (htrp : P.toColLatinSquare.IsTRP Q.toColLatinSquare) :
    (trpMate htrp).Orthogonal Q ∧
      IsOrthogonalArray n 4 (orthogonalArrayOfPair (trpMate htrp) Q) := by
  have horth : (trpMate htrp).Orthogonal Q := by
    rw [← ColLatinSquare.orthogonal_toColLatinSquare_iff]
    change ((ColLatinSquare.isLatin_inv_mul_iff_isTRP.mpr htrp).toLatinSquare).toColLatinSquare
      |>.Orthogonal Q.toColLatinSquare
    rw [ColLatinSquare.IsLatin.toColLatinSquare_toLatinSquare]
    exact (htrp.isLatin_and_orthogonal_inv_mul (ColLatinSquare.isLatin_toColLatinSquare P)).2
  exact ⟨horth, (orthogonal_iff_isOrthogonalArray_ofPair (trpMate htrp) Q).mp horth⟩

/-- Vertex carrier `Fin k ⊕ (Fin k × Fin n) ⊕ Fin (n * n)` of the Egan–Wanless graph `G_O`. -/
abbrev EganWanlessVertex (n k : ℕ) : Type := Fin k ⊕ (Fin k × Fin n) ⊕ Fin (n * n)
/-- Exact vertex count `k + k * n + n * n` of `EganWanlessVertex n k`. -/
theorem card_eganWanlessVertex (n k : ℕ) :
    Fintype.card (EganWanlessVertex n k) = k + k * n + n * n := by
  simp [EganWanlessVertex, Nat.add_assoc]

/-- Vertex type colouring `0, 1, 2 : Fin 3` on `EganWanlessVertex n k`. -/
def eganWanlessColour {n k : ℕ} : EganWanlessVertex n k → Fin 3
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2
@[simp] lemma eganWanlessColour_col {n k : ℕ} (c : Fin k) :
    eganWanlessColour (n := n) (.inl c) = 0 := by rfl
@[simp] lemma eganWanlessColour_sym {n k : ℕ} (cs : Fin k × Fin n) :
    eganWanlessColour (n := n) (.inr (.inl cs)) = 1 := by rfl
@[simp] lemma eganWanlessColour_row {n k : ℕ} (r : Fin (n * n)) :
    eganWanlessColour (k := k) (.inr (.inr r)) = 2 := by rfl

/-- Adjacency predicate of `eganWanlessGraph O`, connecting column `c` to symbol `(c, s)` and row
`r` to symbol `(c, O r c)`. -/
def eganWanlessAdj {n k : ℕ} (O : Fin (n * n) → Fin k → Fin n) :
    EganWanlessVertex n k → EganWanlessVertex n k → Prop
  | .inl c, .inr (.inl (c', _)) | .inr (.inl (c', _)), .inl c => c = c'
  | .inr (.inr r), .inr (.inl (c, s)) | .inr (.inl (c, s)), .inr (.inr r) => O r c = s
  | _, _ => False

/-- Undirected, loopless `SimpleGraph` associated to an `(n * n) × k` array `O` on `Fin n`, with
column vertices, per-column symbol vertices, and row vertices. -/
def eganWanlessGraph {n k : ℕ} (O : Fin (n * n) → Fin k → Fin n) :
    SimpleGraph (EganWanlessVertex n k) where
  Adj := eganWanlessAdj O
  symm := ⟨fun u v h ↦ by
    match u, v with
    | .inl _, .inr (.inl _) | .inr (.inl _), .inl _
    | .inr (.inr _), .inr (.inl _) | .inr (.inl _), .inr (.inr _) => exact h⟩
  loopless := ⟨fun v h ↦ by match v with | .inl _ | .inr (.inl _) | .inr (.inr _) => exact h⟩
@[simp] lemma eganWanlessGraph_adj_col_sym {n k : ℕ} (O : Fin (n * n) → Fin k → Fin n)
    (c c' : Fin k) (s : Fin n) :
    (eganWanlessGraph O).Adj (.inl c) (.inr (.inl (c', s))) ↔ c = c' := by rfl
@[simp] lemma eganWanlessGraph_adj_row_sym {n k : ℕ} (O : Fin (n * n) → Fin k → Fin n)
    (r : Fin (n * n)) (c : Fin k) (s : Fin n) :
    (eganWanlessGraph O).Adj (.inr (.inr r)) (.inr (.inl (c, s))) ↔ O r c = s := by rfl

/-- Adjacent vertices in `eganWanlessGraph O` always have distinct vertex colours. -/
theorem eganWanlessColour_ne_of_adj {n k : ℕ} {O : Fin (n * n) → Fin k → Fin n}
    {u v : EganWanlessVertex n k} (hadj : (eganWanlessGraph O).Adj u v) :
    eganWanlessColour u ≠ eganWanlessColour v := by
  match u, v with
  | .inl _, .inr (.inl _) | .inr (.inl _), .inl _
  | .inr (.inr _), .inr (.inl _) | .inr (.inl _), .inr (.inr _) => simp
/-- Each colour class `{v | eganWanlessColour v = col}` is an independent set in `G_O`. -/
theorem eganWanlessColour_indep {n k : ℕ} (O : Fin (n * n) → Fin k → Fin n) (col : Fin 3) :
    {v : EganWanlessVertex n k | eganWanlessColour v = col}.Pairwise
      (fun u v ↦ ¬ (eganWanlessGraph O).Adj u v) :=
  fun _ hu _ hv _ hadj ↦ eganWanlessColour_ne_of_adj hadj (hu.trans hv.symm)

/-- Action of row, column, and per-column symbol permutations `(σR, σC, σS)` on `O`. -/
def permuteOrthogonalArray {n k : ℕ} (σR : Equiv.Perm (Fin (n * n))) (σC : Equiv.Perm (Fin k))
    (σS : Fin k → Equiv.Perm (Fin n)) (O : Fin (n * n) → Fin k → Fin n) :
    Fin (n * n) → Fin k → Fin n := fun r' c' ↦ σS (σC.symm c') (O (σR.symm r') (σC.symm c'))
@[simp] lemma permuteOrthogonalArray_apply {n k : ℕ} (σR : Equiv.Perm (Fin (n * n)))
    (σC : Equiv.Perm (Fin k)) (σS : Fin k → Equiv.Perm (Fin n))
    (O : Fin (n * n) → Fin k → Fin n) (r : Fin (n * n)) (c : Fin k) :
    permuteOrthogonalArray σR σC σS O (σR r) (σC c) = σS c (O r c) := by
  simp [permuteOrthogonalArray]
/-- Permuting rows, columns, and column symbols preserves `IsOrthogonalArray`. -/
theorem isOrthogonalArray_permute {n k : ℕ} (σR : Equiv.Perm (Fin (n * n)))
    (σC : Equiv.Perm (Fin k)) (σS : Fin k → Equiv.Perm (Fin n))
    {O : Fin (n * n) → Fin k → Fin n} (hO : IsOrthogonalArray n k O) :
    IsOrthogonalArray n k (permuteOrthogonalArray σR σC σS O) := by
  rw [isOrthogonalArray_iff] at hO ⊢
  exact fun c₁ c₂ hne ↦ (Equiv.prodCongr (σS (σC.symm c₁)) (σS (σC.symm c₂))).bijective.comp
    ((hO _ _ fun h ↦ hne (σC.symm.injective h)).comp σR.symm.bijective)

private def eganWanlessVertexEquiv {n k : ℕ} (σR : Equiv.Perm (Fin (n * n)))
    (σC : Equiv.Perm (Fin k)) (σS : Fin k → Equiv.Perm (Fin n)) :
    EganWanlessVertex n k ≃ EganWanlessVertex n k where
  toFun | .inl c => .inl (σC c) | .inr (.inl (c, s)) => .inr (.inl (σC c, σS c s))
        | .inr (.inr r) => .inr (.inr (σR r))
  invFun | .inl c' => .inl (σC.symm c') | .inr (.inr r') => .inr (.inr (σR.symm r'))
         | .inr (.inl (c', s')) => .inr (.inl (σC.symm c', (σS (σC.symm c')).symm s'))
  left_inv | .inl _ | .inr (.inr _) => by simp
           | .inr (.inl (c, _)) => by
             dsimp only; congr 2; exact Prod.ext (σC.symm_apply_apply c) (by simp)
  right_inv | .inl _ | .inr (.inr _) => by simp
            | .inr (.inl (c', _)) => by
              dsimp only; congr 2; exact Prod.ext (σC.apply_symm_apply c') (by simp)

/-- Graph isomorphism `eganWanlessGraph O ≃g eganWanlessGraph O'` induced by `(σR, σC, σS)`. -/
def eganWanlessGraphIso {n k : ℕ} {O O' : Fin (n * n) → Fin k → Fin n}
    (σR : Equiv.Perm (Fin (n * n))) (σC : Equiv.Perm (Fin k)) (σS : Fin k → Equiv.Perm (Fin n))
    (hO' : ∀ (r : Fin (n * n)) (c : Fin k), O' (σR r) (σC c) = σS c (O r c)) :
    eganWanlessGraph O ≃g eganWanlessGraph O' where
  toEquiv := eganWanlessVertexEquiv σR σC σS
  map_rel_iff' {u v} := by
    match u, v with
    | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ => exact σC.injective.eq_iff
    | .inr (.inr r), .inr (.inl (c, s)) | .inr (.inl (c, s)), .inr (.inr r) =>
      change O' (σR r) (σC c) = σS c s ↔ O r c = s; rw [hO' r c, (σS c).injective.eq_iff]
    | .inl _, .inl _ | .inl _, .inr (.inr _) | .inr (.inr _), .inl _
    | .inr (.inl _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) => exact Iff.rfl
/-- `eganWanlessGraphIso` preserves vertex colours (`eganWanlessColour`). -/
@[simp] theorem eganWanlessGraphIso_colour {n k : ℕ} {O O' : Fin (n * n) → Fin k → Fin n}
    (σR : Equiv.Perm (Fin (n * n))) (σC : Equiv.Perm (Fin k)) (σS : Fin k → Equiv.Perm (Fin n))
    (hO' : ∀ (r : Fin (n * n)) (c : Fin k), O' (σR r) (σC c) = σS c (O r c))
    (v : EganWanlessVertex n k) :
    eganWanlessColour (eganWanlessGraphIso σR σC σS hO' v) = eganWanlessColour v := by
  match v with | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl

attribute [nolint defsWithUnderscore]
  eganWanlessColour IsCostasLatinSquare eganWanlessAdj EganWanlessVertex trpMate
  fig2ColSquareD1Prime fig1SquareDPrime eganWanlessGraph IsOrthogonalArray IsCostasArray fig1SquareD
  orthogonalArrayOfPair fig4CostasSquare eganWanlessGraphIso commonTransversalRowSet
  IsCommonTransversalRow permuteOrthogonalArray molsEquivMutualTRP fig2ColSquareD1

end Papers.arxiv_2503_10504
