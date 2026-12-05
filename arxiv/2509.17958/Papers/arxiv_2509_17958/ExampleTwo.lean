module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edyta Bartnicka, "Tops of graphs of
   projective codes", arXiv:2509.17958 (v1), https://arxiv.org/abs/2509.17958v1. Original paper
   copyright (c) 2025 Edyta Bartnicka, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2509_17958.Connectedness
public import Papers.arxiv_2509_17958.ProjectiveTops

/-!
# Coincident Star-Top Binary `[6, 4]_2` Code and Rank-Zero Witness

This module formalizes the binary projective code $[6, 4]_2$ whose restricted projective top
$\langle U]_3^\Pi$ coincides with the restricted star $[C(y_1) \cap C(y_2)\rangle_3^\Pi$ and is
therefore simultaneously a top and a star of $\Pi[6, 3]_2$, together with a concrete $[4, 3]_2$
even-weight projective code realizing the empty-top regime
$\dim_{\mathbb{F}_2} \langle Y \rangle = 0$ and a concrete connectedness witness for
`projCodeGraph`, under standard Lean axioms.

## Main declarations

* **Coincident top and star (`[6, 4]_2`)**: `example2Matrix`, `example2Code`, `example2Y1`,
  `example2Y2`, `example2Subcode1`, `example2Subcode2`, `example2InterMatrix`,
  `projDualSet_example2Matrix`, `finrank_span_projDualSet_example2Matrix`,
  `projTopSet_example2Code`, `isGeneratorMatrix_biInf_example2Matrix`,
  `biInf_codeHyperplane_example2Matrix_eq_span`, `example2InterMatrix_col_pairs`,
  `setOf_col_pair_ne_eq_union_diff_example2`, `natCard_union_diff_codeHyperplane_example2`,
  `example2_le_of_inter_le_of_mem_projCodes`, `projTopSet_example2Code_eq_projStarSet`,
  `isLine_and_projTopSet_example2Code_iff`, `isProjTop_and_isProjStar_example2Code`.
* **Empty-top witness (`[4, 3]_2`, $\dim \langle Y \rangle = 0$) and connectedness witness**:
  `rankZeroMatrix`, `rankZeroCode`, `rankZeroCode_mem_projCodes`,
  `projDualSet_rankZeroMatrix_eq_empty`, `finrank_span_projDualSet_rankZeroMatrix`,
  `projTopSet_rankZeroCode_eq_empty`, `forall_isLine_projTopSet_rankZeroCode_subset`,
  `not_isProjTop_rankZeroCode`, `connected_projCodeGraph_zmod_two`.

## Source correspondence

Formalizes Example 2 in Section 3 (lines 352–376) of Edyta Bartnicka, *Tops of graphs of
projective codes*, `Tops_of_graphs_of_projective_codes.tex` (`arXiv:2509.17958v1`), and provides
explicit intended-domain witnesses for Theorem 1(a) (`\label{dim0}`, line 188), Corollary 1
(lines 348–351), and the connectedness statement in Section 2 (line 79).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17958

open Grassmannian Matrix TauCeti TauCeti.LinearCode

section BinaryHelpers

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
private lemma zmod2_add_eq_one_of_ne : ∀ {a b : ZMod 2}, a ≠ b → a + b = 1 := by decide

private lemma li_of_vecMul {r n : ℕ} {G : Matrix (Fin r) (Fin n) (ZMod 2)}
    (h : ∀ a : Fin r → ZMod 2, a ᵥ* G = 0 → a = 0) : LinearIndependent (ZMod 2) G.row :=
  Fintype.linearIndependent_iff.mpr fun a ha ↦ congr_fun (h a (by rwa [Matrix.vecMul_eq_sum]))

private noncomputable def mkBinaryCode {r n : ℕ} (G : Matrix (Fin r) (Fin n) (ZMod 2))
    (hli : LinearIndependent (ZMod 2) G.row) : Grassmannian (ZMod 2) r (Fin n → ZMod 2) :=
  ⟨G.generatedBy, inferInstance, (card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy G) hli).symm.trans (Fintype.card_fin r)⟩

private lemma isProjective_of_cols {r n : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {G : Matrix (Fin r) (Fin n) (ZMod 2)} (hG : IsGeneratorMatrix C G)
    (h0 : ∀ j : Fin n, G.col j ≠ 0) (hne : ∀ i j : Fin n, i ≠ j → G.col i ≠ G.col j) :
    IsProjective C := by
  rw [isProjective_iff_col_ne_zero hG]
  refine ⟨h0, fun i j hij a hcol ↦ ?_⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · exact h0 i (by simpa using hcol)
  · exact hne i j hij (by simpa using hcol)

private def vecEqBool {m : ℕ} (u v : Fin m → ZMod 2) : Bool :=
  (List.finRange m).all fun r ↦ u r == v r

private def findDualWitness {k n : ℕ} (M : Matrix (Fin (k + 1)) (Fin n) (ZMod 2))
    (w : Fin (k + 1) → ZMod 2) : Option (Fin n ⊕ (Fin n × Fin n)) :=
  match (List.finRange n).find? (fun j ↦ vecEqBool w (M.col j)) with
  | some j => some (Sum.inl j)
  | none =>
    ((List.finRange n).flatMap fun i ↦ (List.finRange n).filterMap fun j ↦
      if i < j && vecEqBool w (M.col i + M.col j) then some (Sum.inr (i, j)) else none).head?

private def matchesDualWitness {k n : ℕ} (M : Matrix (Fin (k + 1)) (Fin n) (ZMod 2))
    (w : Fin (k + 1) → ZMod 2) : Option (Fin n ⊕ (Fin n × Fin n)) → Prop
  | none => False
  | some (Sum.inl j) => w = M.col j
  | some (Sum.inr p) => w = M.col p.1 + M.col p.2

private instance instDecidableMatchesDualWitness {k n : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin n) (ZMod 2)) (w : Fin (k + 1) → ZMod 2) :
    ∀ o : Option (Fin n ⊕ (Fin n × Fin n)), Decidable (matchesDualWitness M w o)
  | none => isFalse not_false
  | some (Sum.inl j) => inferInstanceAs (Decidable (w = M.col j))
  | some (Sum.inr p) => inferInstanceAs (Decidable (w = M.col p.1 + M.col p.2))

private lemma projDualSet_zmod2_eq_of_witness {k n : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin n) (ZMod 2)) (S : Set (Fin (k + 1) → ZMod 2))
    (h0 : (0 : Fin (k + 1) → ZMod 2) ∉ S) (hcol : ∀ y ∈ S, ∀ j : Fin n, y ≠ M.col j)
    (hpair : ∀ y ∈ S, ∀ i j : Fin n, y ≠ M.col i + M.col j)
    (hwit : ∀ w : Fin (k + 1) → ZMod 2,
      w = 0 ∨ w ∈ S ∨ matchesDualWitness M w (findDualWitness M w)) :
    projDualSet M = S := by
  ext w; rw [mem_projDualSet_iff, mem_nondegenDualSet_iff]
  refine ⟨fun ⟨⟨hw0, hwc⟩, hwp⟩ ↦ ?_, fun hwS ↦ ?_⟩
  · rcases hwit w with rfl | hwS | hm
    · exact False.elim (hw0 rfl)
    · exact hwS
    · cases hfw : findDualWitness M w with
      | none => rw [hfw] at hm; exact False.elim hm
      | some s =>
        rw [hfw] at hm; rcases s with j | ⟨i, j⟩
        · exact False.elim (hwc j ⟨1, hm.trans (one_smul (ZMod 2) (M.col j)).symm⟩)
        · have hm' : w = M.col i + M.col j := hm
          exact False.elim (hwp i j 1 1 one_ne_zero one_ne_zero (by simpa using hm'))
  · have hw0 : w ≠ 0 := fun h ↦ h0 (h ▸ hwS)
    refine ⟨⟨hw0, fun j ⟨a, ha⟩ ↦ ?_⟩, fun i j a b ha hb hsum ↦ ?_⟩
    · rcases zmod2_eq_zero_or_one a with h | h
      · exact hw0 (by simpa [h] using ha)
      · exact hcol w hwS j (by simpa [h] using ha)
    · rcases zmod2_eq_zero_or_one a with ha0 | ha1
      · exact ha ha0
      · rcases zmod2_eq_zero_or_one b with hb0 | hb1
        · exact hb hb0
        · exact hpair w hwS i j (by simpa [ha1, hb1] using hsum)

private lemma linearIndependent_row_mul {r m n : ℕ}
    {A : Matrix (Fin r) (Fin m) (ZMod 2)} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hliA : LinearIndependent (ZMod 2) A.row) (hliM : LinearIndependent (ZMod 2) M.row) :
    LinearIndependent (ZMod 2) (A * M).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hcm : (c ᵥ* A) ᵥ* M = 0 := by rwa [Matrix.vecMul_vecMul, Matrix.vecMul_eq_sum]
  have hcA : c ᵥ* A = 0 := by
    rw [Matrix.vecMul_eq_sum] at hcm
    exact funext (Fintype.linearIndependent_iff.mp hliM (c ᵥ* A) hcm)
  rw [Matrix.vecMul_eq_sum] at hcA
  exact Fintype.linearIndependent_iff.mp hliA c hcA

private lemma isGeneratorMatrix_of_le_of_finrank_eq {r n : ℕ}
    {W : LinearCode (ZMod 2) (Fin n)} {G : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) G.row) (hle : G.generatedBy ≤ W)
    (hdim : Module.finrank (ZMod 2) W = r) : IsGeneratorMatrix W G :=
  (isGeneratorMatrix_def W G).mpr <| Submodule.eq_of_le_of_finrank_eq hle <|
    ((card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli).symm.trans (Fintype.card_fin r)).trans hdim.symm

private lemma isGeneratorMatrix_codeHyperplane_mul {k n : ℕ}
    {M : Matrix (Fin (k + 1)) (Fin n) (ZMod 2)} (hliM : LinearIndependent (ZMod 2) M.row)
    {y : Fin (k + 1) → ZMod 2} (hy : y ≠ 0) {A : Matrix (Fin k) (Fin (k + 1)) (ZMod 2)}
    (hliA : LinearIndependent (ZMod 2) A.row) (hdot : ∀ r : Fin k, A.row r ⬝ᵥ y = 0) :
    IsGeneratorMatrix (codeHyperplane M y) (A * M) :=
  isGeneratorMatrix_of_le_of_finrank_eq (linearIndependent_row_mul hliA hliM)
    (Matrix.generatedBy_le_iff.mpr fun r ↦ mem_codeHyperplane_iff.mpr ⟨A.row r, hdot r, rfl⟩)
    (finrank_codeHyperplane hliM hy)

private lemma isGeneratorMatrix_biInf_mul {r k n : ℕ}
    {M : Matrix (Fin (k + 1)) (Fin n) (ZMod 2)} (hliM : LinearIndependent (ZMod 2) M.row)
    {A : Matrix (Fin r) (Fin (k + 1)) (ZMod 2)} (hliA : LinearIndependent (ZMod 2) A.row)
    (hdim : Module.finrank (ZMod 2) ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) = r)
    (hdot : ∀ y ∈ projDualSet M, ∀ i : Fin r, A.row i ⬝ᵥ y = 0) :
    IsGeneratorMatrix (⨅ y ∈ projDualSet M, codeHyperplane M y) (A * M) := by
  refine isGeneratorMatrix_of_le_of_finrank_eq (linearIndependent_row_mul hliA hliM) ?_ hdim
  rw [Matrix.generatedBy_le_iff]; intro i; rw [Submodule.mem_iInf]; intro y
  rw [Submodule.mem_iInf]; exact fun hy ↦ mem_codeHyperplane_iff.mpr ⟨A.row i, hdot y hy i, rfl⟩

private lemma finrank_biInf_of_finrank_span {k n : ℕ} {U : Grassmannian (ZMod 2) (k + 1)
    (Fin n → ZMod 2)} {M : Matrix (Fin (k + 1)) (Fin n) (ZMod 2)}
    (hM : IsGeneratorMatrix U.submodule M) (hne : (projDualSet M).Nonempty)
    {d : ℕ} (hd : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (projDualSet M)) = d) :
    Module.finrank (ZMod 2) ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) = k + 1 - d := by
  have hsum := finrank_biInf_codeHyperplane_add_finrank_span U.finrank_submodule hM hne
  rw [hd] at hsum; omega

private lemma codeHyperplane_zmod2_injOn {k n : ℕ} {M : Matrix (Fin (k + 1)) (Fin n) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) M.row) : Set.InjOn (codeHyperplane M) {w | w ≠ 0} := by
  intro w₁ hw₁ w₂ hw₂ heq
  obtain ⟨c, hc0, rfl⟩ := (codeHyperplane_eq_codeHyperplane_iff hli hw₁ hw₂).mp heq
  rcases zmod2_eq_zero_or_one c with h0 | h1
  · exact False.elim (hc0 h0)
  · simp [h1]

private noncomputable def mkHyperplaneSubcode {k n : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin n) (ZMod 2)) (hli : LinearIndependent (ZMod 2) M.row)
    (y : Fin (k + 1) → ZMod 2) (hy : y ≠ 0) : Grassmannian (ZMod 2) k (Fin n → ZMod 2) :=
  ⟨codeHyperplane M y, inferInstance, finrank_codeHyperplane hli hy⟩

private lemma vecMul_fin4 {n : ℕ} (a : Fin 4 → ZMod 2) (M : Matrix (Fin 4) (Fin n) (ZMod 2)) :
    a ᵥ* M = a 0 • M.row 0 + a 1 • M.row 1 + a 2 • M.row 2 + a 3 • M.row 3 := by
  rw [Matrix.vecMul_eq_sum, Fin.sum_univ_four]; rfl

private lemma range_fin_two {α : Type*} (f : Fin 2 → α) : Set.range f = {f 0, f 1} := by
  ext x; refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, ?_⟩
  rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

private lemma range_fin_three {α : Type*} (f : Fin 3 → α) : Set.range f = {f 0, f 1, f 2} := by
  ext x; refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, ?_⟩
  rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private lemma codeHyperplane_eq_span_three {n : ℕ} {M : Matrix (Fin 4) (Fin n) (ZMod 2)}
    (hliM : LinearIndependent (ZMod 2) M.row) {y : Fin 4 → ZMod 2} (hy : y ≠ 0)
    (A : Matrix (Fin 3) (Fin 4) (ZMod 2)) (hliA : LinearIndependent (ZMod 2) A.row)
    (hdot : ∀ r : Fin 3, A.row r ⬝ᵥ y = 0) :
    codeHyperplane M y = Submodule.span (ZMod 2) {A.row 0 ᵥ* M, A.row 1 ᵥ* M, A.row 2 ᵥ* M} := by
  rw [← (isGeneratorMatrix_def _ _).mp (isGeneratorMatrix_codeHyperplane_mul hliM hy hliA hdot),
    Matrix.generatedBy_eq_span_rows, range_fin_three]; rfl

private lemma finrank_span_pair_zmod2 {m : ℕ} (y₁ y₂ : Fin m → ZMod 2)
    (h : ∀ a : Fin 2 → ZMod 2, a ᵥ* Matrix.of ![y₁, y₂] = 0 → a = 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({y₁, y₂} : Set (Fin m → ZMod 2))) = 2 := by
  let B : Matrix (Fin 2) (Fin m) (ZMod 2) := Matrix.of ![y₁, y₂]
  have hrange : Set.range B.row = {y₁, y₂} := range_fin_two B.row
  rw [← hrange, finrank_span_eq_card (li_of_vecMul h), Fintype.card_fin]

end BinaryHelpers

/-! ### 1. Example 2: `[6, 4]_2` projective code whose top coincides with a star -/

section Example2

/-- The $4 \times 6$ binary generator matrix for the `[6, 4]_2` projective code whose restricted
top coincides with a restricted star. -/
def example2Matrix : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 1, 1], ![0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 1, 1, 1]]

private lemma hli_2 : LinearIndependent (ZMod 2) example2Matrix.row := li_of_vecMul (by decide)

/-- The $4$-dimensional binary linear code `[6, 4]_2` generated by `example2Matrix`. -/
noncomputable def example2Code : Grassmannian (ZMod 2) 4 (Fin 6 → ZMod 2) :=
  mkBinaryCode example2Matrix hli_2

@[simp, grind =]
theorem submodule_example2Code : example2Code.submodule = example2Matrix.generatedBy := by rfl

/-- `example2Matrix` is a generator matrix for `example2Code`. -/
theorem isGeneratorMatrix_example2Code :
    IsGeneratorMatrix example2Code.submodule example2Matrix :=
  Matrix.isGeneratorMatrix_generatedBy example2Matrix

/-- The `[6, 4]_2` code `example2Code` belongs to `projCodes (ZMod 2) 6 4`. -/
theorem example2Code_mem_projCodes : example2Code ∈ projCodes (ZMod 2) 6 4 :=
  mem_projCodes_iff.mpr
    (isProjective_of_cols isGeneratorMatrix_example2Code (by decide) (by decide))

/-- The first dual exclusion vector `![0, 1, 1, 1]` in `projDualSet example2Matrix`. -/
def example2Y1 : Fin 4 → ZMod 2 := ![0, 1, 1, 1]
private lemma hy1_2 : example2Y1 ≠ 0 := by decide

/-- The second dual exclusion vector `![1, 1, 1, 0]` in `projDualSet example2Matrix`. -/
def example2Y2 : Fin 4 → ZMod 2 := ![1, 1, 1, 0]
private lemma hy2_2 : example2Y2 ≠ 0 := by decide

/-- The two dual vectors `example2Y1` and `example2Y2` are distinct. -/
theorem example2Y1_ne_example2Y2 : example2Y1 ≠ example2Y2 := by decide

/-- For `example2Matrix`, `projDualSet example2Matrix` equals `{example2Y1, example2Y2}`. -/
theorem projDualSet_example2Matrix :
    projDualSet example2Matrix = {example2Y1, example2Y2} := by
  refine projDualSet_zmod2_eq_of_witness example2Matrix {example2Y1, example2Y2}
    (by simp [hy1_2.symm, hy2_2.symm]) ?_ ?_ fun w ↦
    (by decide : ∀ w : Fin 4 → ZMod 2, w = 0 ∨ (w = example2Y1 ∨ w = example2Y2) ∨
      matchesDualWitness example2Matrix w (findDualWitness example2Matrix w)) w
  · rintro y (rfl | rfl) <;> decide
  · rintro y (rfl | rfl) <;> decide

/-- The span of `projDualSet example2Matrix` over `ZMod 2` has dimension $2$. -/
theorem finrank_span_projDualSet_example2Matrix :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (projDualSet example2Matrix)) = 2 := by
  rw [projDualSet_example2Matrix]
  exact finrank_span_pair_zmod2 example2Y1 example2Y2 (by decide)

/-- Explicit row-span presentation of `codeHyperplane example2Matrix example2Y1` as
`⟨v_1 + v_2 + v_4, v_2 + v_3, v_1⟩`. -/
theorem codeHyperplane_example2Matrix_example2Y1 :
    codeHyperplane example2Matrix example2Y1 =
      Submodule.span (ZMod 2) {example2Matrix.row 0 + example2Matrix.row 1 + example2Matrix.row 3,
        example2Matrix.row 1 + example2Matrix.row 2, example2Matrix.row 0} := by
  let A : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
    Matrix.of ![![1, 1, 0, 1], ![0, 1, 1, 0], ![1, 0, 0, 0]]
  rw [codeHyperplane_eq_span_three hli_2 hy1_2 A (li_of_vecMul (by decide)) (by decide)]
  simp [A, vecMul_fin4]

/-- Explicit row-span presentation of `codeHyperplane example2Matrix example2Y2` as
`⟨v_1 + v_2 + v_4, v_2 + v_3, v_4⟩`. -/
theorem codeHyperplane_example2Matrix_example2Y2 :
    codeHyperplane example2Matrix example2Y2 =
      Submodule.span (ZMod 2) {example2Matrix.row 0 + example2Matrix.row 1 + example2Matrix.row 3,
        example2Matrix.row 1 + example2Matrix.row 2, example2Matrix.row 3} := by
  let A : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
    Matrix.of ![![1, 1, 0, 1], ![0, 1, 1, 0], ![0, 0, 0, 1]]
  rw [codeHyperplane_eq_span_three hli_2 hy2_2 A (li_of_vecMul (by decide)) (by decide)]
  simp [A, vecMul_fin4]

/-- The first $3$-dimensional projective hyperplane subcode of `example2Code`. -/
noncomputable def example2Subcode1 : Grassmannian (ZMod 2) 3 (Fin 6 → ZMod 2) :=
  mkHyperplaneSubcode example2Matrix hli_2 example2Y1 hy1_2

/-- The second $3$-dimensional projective hyperplane subcode of `example2Code`. -/
noncomputable def example2Subcode2 : Grassmannian (ZMod 2) 3 (Fin 6 → ZMod 2) :=
  mkHyperplaneSubcode example2Matrix hli_2 example2Y2 hy2_2

@[simp, grind =]
theorem submodule_example2Subcode1 :
    example2Subcode1.submodule = codeHyperplane example2Matrix example2Y1 := by rfl

@[simp, grind =]
theorem submodule_example2Subcode2 :
    example2Subcode2.submodule = codeHyperplane example2Matrix example2Y2 := by rfl

/-- The two hyperplane subcodes `example2Subcode1` and `example2Subcode2` are distinct. -/
theorem example2Subcode1_ne_example2Subcode2 : example2Subcode1 ≠ example2Subcode2 := fun h ↦
  example2Y1_ne_example2Y2
    (codeHyperplane_zmod2_injOn hli_2 hy1_2 hy2_2 (congr_arg Grassmannian.submodule h))

/-- The restricted projective top `projTopSet (ZMod 2) 6 3 example2Code.submodule` consists of
`example2Subcode1` and `example2Subcode2`. -/
theorem projTopSet_example2Code :
    projTopSet (ZMod 2) 6 3 example2Code.submodule = {example2Subcode1, example2Subcode2} := by
  ext K
  rw [mem_projTopSet_iff_exists_codeHyperplane example2Code_mem_projCodes
    isGeneratorMatrix_example2Code, projDualSet_example2Matrix]
  simp [Grassmannian.ext_iff]

/-- The binary intersection of `C(y_1)` and `C(y_2)` for `example2Matrix` coincides with the
indexed intersection over `projDualSet example2Matrix`. -/
theorem codeHyperplane_example2Y1_inf_example2Y2 :
    codeHyperplane example2Matrix example2Y1 ⊓ codeHyperplane example2Matrix example2Y2 =
      ⨅ y ∈ projDualSet example2Matrix, codeHyperplane example2Matrix y := by
  rw [projDualSet_example2Matrix, iInf_insert, iInf_singleton]

/-- The common intersection over `projDualSet example2Matrix` has dimension $2$. -/
theorem finrank_biInf_codeHyperplane_example2Matrix :
    Module.finrank (ZMod 2)
      ↥(⨅ y ∈ projDualSet example2Matrix, codeHyperplane example2Matrix y) = 2 :=
  finrank_biInf_of_finrank_span isGeneratorMatrix_example2Code
    (by rw [projDualSet_example2Matrix]; exact ⟨example2Y1, by simp⟩)
    finrank_span_projDualSet_example2Matrix

/-- The $2 \times 6$ binary generator matrix $M_S$ for the intersection of the two hyperplane
subcodes of `example2Code`. -/
def example2InterMatrix : Matrix (Fin 2) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 1, 1, 0], ![0, 1, 1, 0, 1, 1]]

/-- `example2InterMatrix` generates `⨅ y ∈ projDualSet example2Matrix, codeHyperplane ...`. -/
theorem isGeneratorMatrix_biInf_example2Matrix :
    IsGeneratorMatrix (⨅ y ∈ projDualSet example2Matrix, codeHyperplane example2Matrix y)
      example2InterMatrix := by
  let A : Matrix (Fin 2) (Fin 4) (ZMod 2) := Matrix.of ![![1, 1, 0, 1], ![0, 1, 1, 0]]
  have hmul : A * example2Matrix = example2InterMatrix := by decide
  refine hmul ▸ isGeneratorMatrix_biInf_mul hli_2 (li_of_vecMul (by decide))
    finrank_biInf_codeHyperplane_example2Matrix ?_
  rw [projDualSet_example2Matrix]; rintro y (rfl | rfl) <;> decide

/-- Explicit row-span presentation of `⨅ y ∈ projDualSet example2Matrix, codeHyperplane ...` as
`⟨v_1 + v_2 + v_4, v_2 + v_3⟩`. -/
theorem biInf_codeHyperplane_example2Matrix_eq_span :
    (⨅ y ∈ projDualSet example2Matrix, codeHyperplane example2Matrix y) =
      Submodule.span (ZMod 2) {example2Matrix.row 0 + example2Matrix.row 1 + example2Matrix.row 3,
        example2Matrix.row 1 + example2Matrix.row 2} := by
  let A : Matrix (Fin 2) (Fin 4) (ZMod 2) := Matrix.of ![![1, 1, 0, 1], ![0, 1, 1, 0]]
  have hmul : A * example2Matrix = example2InterMatrix := by decide
  rw [← (isGeneratorMatrix_def _ _).mp isGeneratorMatrix_biInf_example2Matrix, ← hmul,
    Matrix.generatedBy_eq_span_rows, range_fin_two]
  simp [A, vecMul_fin4]

/-- The $2 \times 6$ intersection generator matrix `example2InterMatrix` consists of three distinct
pairs of identical columns `(0, 3)`, `(1, 4)`, and `(2, 5)`. -/
theorem example2InterMatrix_col_pairs :
    example2InterMatrix.col 0 = example2InterMatrix.col 3 ∧
      example2InterMatrix.col 1 = example2InterMatrix.col 4 ∧
      example2InterMatrix.col 2 = example2InterMatrix.col 5 ∧
      example2InterMatrix.col 0 ≠ example2InterMatrix.col 1 ∧
      example2InterMatrix.col 0 ≠ example2InterMatrix.col 2 ∧
      example2InterMatrix.col 1 ≠ example2InterMatrix.col 2 := by decide

private lemma coords_eq_of_mem_example2Inter {s : Fin 6 → ZMod 2}
    (hs : s ∈ example2InterMatrix.generatedBy) : s 0 = s 3 ∧ s 1 = s 4 ∧ s 2 = s 5 := by
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hs
  exact (by decide : ∀ a : Fin 2 → ZMod 2,
    (a ᵥ* example2InterMatrix) 0 = (a ᵥ* example2InterMatrix) 3 ∧
      (a ᵥ* example2InterMatrix) 1 = (a ᵥ* example2InterMatrix) 4 ∧
      (a ᵥ* example2InterMatrix) 2 = (a ᵥ* example2InterMatrix) 5) a

private lemma mem_example2Code_of_add_eq_one {v : Fin 6 → ZMod 2}
    (h03 : v 0 + v 3 = 1) (h14 : v 1 + v 4 = 1) (h25 : v 2 + v 5 = 1) :
    v ∈ example2Code.submodule := by
  rw [submodule_example2Code, Matrix.mem_generatedBy_iff]
  exact ⟨![v 0, v 1, v 2, v 3], (by decide : ∀ v : Fin 6 → ZMod 2,
    v 0 + v 3 = 1 → v 1 + v 4 = 1 → v 2 + v 5 = 1 →
      ![v 0, v 1, v 2, v 3] ᵥ* example2Matrix = v) v h03 h14 h25⟩

/-- The set of vectors in $\mathbb{F}_2^6$ separating all three equal-column pairs `(0, 3)`,
`(1, 4)`, `(2, 5)` of `example2InterMatrix` coincides with the set of vectors in
`C(y_1) ∪ C(y_2)` outside `C(y_1) ∩ C(y_2)`. -/
theorem setOf_col_pair_ne_eq_union_diff_example2 :
    {v : Fin 6 → ZMod 2 | v 0 ≠ v 3 ∧ v 1 ≠ v 4 ∧ v 2 ≠ v 5} =
      ((codeHyperplane example2Matrix example2Y1 : Set (Fin 6 → ZMod 2)) ∪
        (codeHyperplane example2Matrix example2Y2 : Set (Fin 6 → ZMod 2))) \
        (codeHyperplane example2Matrix example2Y1 ⊓
          codeHyperplane example2Matrix example2Y2 : Set (Fin 6 → ZMod 2)) := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, SetLike.mem_coe,
    mem_codeHyperplane_iff]
  exact (by decide : ∀ v : Fin 6 → ZMod 2,
    (v 0 ≠ v 3 ∧ v 1 ≠ v 4 ∧ v 2 ≠ v 5) ↔
      (((∃ a : Fin 4 → ZMod 2, a ⬝ᵥ example2Y1 = 0 ∧ a ᵥ* example2Matrix = v) ∨
          ∃ a : Fin 4 → ZMod 2, a ⬝ᵥ example2Y2 = 0 ∧ a ᵥ* example2Matrix = v) ∧
        ¬ ((∃ a : Fin 4 → ZMod 2, a ⬝ᵥ example2Y1 = 0 ∧ a ᵥ* example2Matrix = v) ∧
          ∃ a : Fin 4 → ZMod 2, a ⬝ᵥ example2Y2 = 0 ∧ a ᵥ* example2Matrix = v))) v

/-- There are precisely $2^3 = 8$ vectors in `C(y_1) ∪ C(y_2)` outside `C(y_1) ∩ C(y_2)`, matching
the $2^3$ row vectors that separate all three equal-column pairs of `example2InterMatrix`. -/
theorem natCard_union_diff_codeHyperplane_example2 :
    Nat.card ↑(((codeHyperplane example2Matrix example2Y1 : Set (Fin 6 → ZMod 2)) ∪
        (codeHyperplane example2Matrix example2Y2 : Set (Fin 6 → ZMod 2))) \
      (codeHyperplane example2Matrix example2Y1 ⊓
        codeHyperplane example2Matrix example2Y2 : Set (Fin 6 → ZMod 2))) = 2 ^ 3 := by
  rw [← setOf_col_pair_ne_eq_union_diff_example2]
  let P := {v : Fin 6 → ZMod 2 // v 0 ≠ v 3 ∧ v 1 ≠ v 4 ∧ v 2 ≠ v 5}
  let e : P ≃ (Fin 3 → ZMod 2) :=
    { toFun := fun v ↦ ![v.1 0, v.1 1, v.1 2]
      invFun := fun b ↦ ⟨![b 0, b 1, b 2, b 0 + 1, b 1 + 1, b 2 + 1],
        (by decide : ∀ b : Fin 3 → ZMod 2,
          (![b 0, b 1, b 2, b 0 + 1, b 1 + 1, b 2 + 1] : Fin 6 → ZMod 2) 0 ≠
              (![b 0, b 1, b 2, b 0 + 1, b 1 + 1, b 2 + 1] : Fin 6 → ZMod 2) 3 ∧
            (![b 0, b 1, b 2, b 0 + 1, b 1 + 1, b 2 + 1] : Fin 6 → ZMod 2) 1 ≠
              (![b 0, b 1, b 2, b 0 + 1, b 1 + 1, b 2 + 1] : Fin 6 → ZMod 2) 4 ∧
            (![b 0, b 1, b 2, b 0 + 1, b 1 + 1, b 2 + 1] : Fin 6 → ZMod 2) 2 ≠
              (![b 0, b 1, b 2, b 0 + 1, b 1 + 1, b 2 + 1] : Fin 6 → ZMod 2) 5) b⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext ((by decide : ∀ v : Fin 6 → ZMod 2,
        v 0 ≠ v 3 ∧ v 1 ≠ v 4 ∧ v 2 ≠ v 5 →
          ![v 0, v 1, v 2, v 0 + 1, v 1 + 1, v 2 + 1] = v) v hv)
      right_inv := fun b ↦ (by decide : ∀ b : Fin 3 → ZMod 2, ![b 0, b 1, b 2] = b) b }
  rw [Set.coe_ofPred, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

/-- Every $3$-dimensional projective binary linear code `K ∈ projCodes (ZMod 2) 6 3` containing
`⨅ y ∈ projDualSet example2Matrix, codeHyperplane example2Matrix y` is contained in
`example2Code`. -/
theorem example2_le_of_inter_le_of_mem_projCodes
    {K : Grassmannian (ZMod 2) 3 (Fin 6 → ZMod 2)}
    (hS : (⨅ y ∈ projDualSet example2Matrix, codeHyperplane example2Matrix y) ≤ K.submodule)
    (hK : K ∈ projCodes (ZMod 2) 6 3) :
    K.submodule ≤ example2Code.submodule := by
  let S := ⨅ y ∈ projDualSet example2Matrix, codeHyperplane example2Matrix y
  have hS_gen : S = example2InterMatrix.generatedBy :=
    ((isGeneratorMatrix_def S example2InterMatrix).mp isGeneratorMatrix_biInf_example2Matrix).symm
  have hS_dim : Module.finrank (ZMod 2) S = 2 := finrank_biInf_codeHyperplane_example2Matrix
  have hlt : S < K.submodule := lt_of_le_of_ne hS fun heq ↦ by
    have hdim := congr_arg (fun W : LinearCode (ZMod 2) (Fin 6) ↦ Module.finrank (ZMod 2) W) heq
    rw [hS_dim, K.finrank_submodule] at hdim; omega
  obtain ⟨v, hvK, hvS⟩ := IsConcreteLE.exists_of_lt hlt
  have hsup_le : S ⊔ Submodule.span (ZMod 2) {v} ≤ K.submodule :=
    sup_le hS (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvK))
  have hlt_sup : S < S ⊔ Submodule.span (ZMod 2) {v} := lt_of_le_of_ne le_sup_left fun heq ↦
    hvS (heq.symm ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v)))
  have hlt_rk : Module.finrank (ZMod 2) S <
      Module.finrank (ZMod 2) ↥(S ⊔ Submodule.span (ZMod 2) {v}) :=
    Submodule.finrank_lt_finrank_of_lt hlt_sup
  have hdim_le : Module.finrank (ZMod 2) ↥(S ⊔ Submodule.span (ZMod 2) {v}) ≤ 3 :=
    (Submodule.finrank_mono hsup_le).trans_eq K.finrank_submodule
  have hK_eq : S ⊔ Submodule.span (ZMod 2) {v} = K.submodule :=
    Submodule.eq_of_le_of_finrank_eq hsup_le (by have hk := K.finrank_submodule; omega)
  have ⟨_, hsep⟩ := isProjective_binary_iff.mp (mem_projCodes_iff.mp hK)
  have hv_pair (i j : Fin 6) (hij : i ≠ j) (hs_eq : ∀ s ∈ S, s i = s j) : v i + v j = 1 := by
    obtain ⟨c, hcK, hcij⟩ := hsep i j hij; rw [← hK_eq] at hcK
    obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.mp hcK
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact zmod2_add_eq_one_of_ne fun hvij ↦ hcij (by simp [hs_eq s hs, hvij])
  have hv_mem : v ∈ example2Code.submodule :=
    mem_example2Code_of_add_eq_one
      (hv_pair 0 3 (by decide) fun s hs ↦ (coords_eq_of_mem_example2Inter (hS_gen ▸ hs)).1)
      (hv_pair 1 4 (by decide) fun s hs ↦ (coords_eq_of_mem_example2Inter (hS_gen ▸ hs)).2.1)
      (hv_pair 2 5 (by decide) fun s hs ↦ (coords_eq_of_mem_example2Inter (hS_gen ▸ hs)).2.2)
  have hS_le : S ≤ example2Code.submodule := biInf_codeHyperplane_le isGeneratorMatrix_example2Code
    (by rw [projDualSet_example2Matrix]; exact ⟨example2Y1, by simp⟩)
  rw [← hK_eq]; exact sup_le hS_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))

/-- The restricted projective top `projTopSet (ZMod 2) 6 3 example2Code.submodule` coincides with
the restricted star `projStarSet (ZMod 2) 6 3 (⨅ y ∈ projDualSet example2Matrix, ...)`. -/
theorem projTopSet_example2Code_eq_projStarSet :
    projTopSet (ZMod 2) 6 3 example2Code.submodule =
      projStarSet (ZMod 2) 6 3
        (⨅ y ∈ projDualSet example2Matrix, codeHyperplane example2Matrix y) := by
  ext K
  rw [mem_projTopSet_iff, mem_projStarSet_iff]
  refine ⟨fun ⟨hKU, hKP⟩ ↦ ⟨?_, hKP⟩,
    fun ⟨hSK, hKP⟩ ↦ ⟨example2_le_of_inter_le_of_mem_projCodes hSK hKP, hKP⟩⟩
  obtain ⟨y, hy, hy_eq⟩ := (mem_projTopSet_iff_exists_codeHyperplane example2Code_mem_projCodes
    isGeneratorMatrix_example2Code).mp (mem_projTopSet_iff.mpr ⟨hKU, hKP⟩)
  exact hy_eq ▸ biInf_le (fun z ↦ codeHyperplane example2Matrix z) hy

/-- The unique Grassmann line of $\mathrm{Gr}_{\mathbb{F}_2}(3, \mathbb{F}_2^6)$ containing
`projTopSet (ZMod 2) 6 3 example2Code.submodule` is the subspace interval
`[⨅ y ∈ projDualSet example2Matrix, codeHyperplane example2Matrix y, example2Code.submodule]_3`. -/
theorem isLine_and_projTopSet_example2Code_iff :
    ∀ L : Set (Grassmannian (ZMod 2) 3 (Fin 6 → ZMod 2)),
      (IsLine L ∧ projTopSet (ZMod 2) 6 3 example2Code.submodule ⊆ L) ↔
        L = interval 3 (⨅ y ∈ projDualSet example2Matrix, codeHyperplane example2Matrix y)
              example2Code.submodule :=
  (isLine_and_projTopSet_subset_iff_eq_interval (by decide : 1 < 3) example2Code_mem_projCodes
    isGeneratorMatrix_example2Code finrank_span_projDualSet_example2Matrix).2

/-- The restricted top `projTopSet (ZMod 2) 6 3 example2Code.submodule` is simultaneously a top and
a star of $\Pi[6, 3]_2$. -/
theorem isProjTop_and_isProjStar_example2Code :
    IsProjTop (ZMod 2) 6 3 (projTopSet (ZMod 2) 6 3 example2Code.submodule) ∧
      IsProjStar (ZMod 2) 6 3 (projTopSet (ZMod 2) 6 3 example2Code.submodule) :=
  (isProjTop_and_isProjStar_projTopSet_iff (by decide : 1 < 3) (by decide : 3 < 6 - 1)
    example2Code_mem_projCodes isGeneratorMatrix_example2Code).mpr
    ⟨isLine_and_projTopSet_example2Code_iff, projTopSet_example2Code_eq_projStarSet⟩

end Example2

/-! ### 2. Empty-top `[4, 3]_2` witness (`dim ⟨Y⟩ = 0`) and connectedness witness -/

section RankZeroAndConnectednessWitnesses

/-- The $3 \times 4$ binary generator matrix of the `[4, 3]_2` even-weight projective code. -/
def rankZeroMatrix : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]

private lemma hli_rankZero : LinearIndependent (ZMod 2) rankZeroMatrix.row :=
  li_of_vecMul (by decide)

/-- The $3$-dimensional binary even-weight code `[4, 3]_2` generated by `rankZeroMatrix`. -/
noncomputable def rankZeroCode : Grassmannian (ZMod 2) 3 (Fin 4 → ZMod 2) :=
  mkBinaryCode rankZeroMatrix hli_rankZero

@[simp, grind =]
theorem submodule_rankZeroCode : rankZeroCode.submodule = rankZeroMatrix.generatedBy := by rfl

/-- `rankZeroMatrix` is a generator matrix for `rankZeroCode`. -/
theorem isGeneratorMatrix_rankZeroCode :
    IsGeneratorMatrix rankZeroCode.submodule rankZeroMatrix :=
  Matrix.isGeneratorMatrix_generatedBy rankZeroMatrix

/-- The `[4, 3]_2` even-weight code `rankZeroCode` belongs to `projCodes (ZMod 2) 4 3`. -/
theorem rankZeroCode_mem_projCodes : rankZeroCode ∈ projCodes (ZMod 2) 4 3 :=
  mem_projCodes_iff.mpr
    (isProjective_of_cols isGeneratorMatrix_rankZeroCode (by decide) (by decide))

/-- Every nonzero vector in $\mathbb{F}_2^3$ is either a column of `rankZeroMatrix` or a sum of two
columns, so `projDualSet rankZeroMatrix` is empty. -/
theorem projDualSet_rankZeroMatrix_eq_empty : projDualSet rankZeroMatrix = ∅ :=
  projDualSet_zmod2_eq_of_witness rankZeroMatrix ∅ (by simp) (by simp) (by simp) fun w ↦ by
    rcases (by decide : ∀ w : Fin 3 → ZMod 2,
      w = 0 ∨ matchesDualWitness rankZeroMatrix w (findDualWitness rankZeroMatrix w)) w with
        rfl | hm
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hm)

/-- The span of `projDualSet rankZeroMatrix` over `ZMod 2` has dimension $0$. -/
theorem finrank_span_projDualSet_rankZeroMatrix :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (projDualSet rankZeroMatrix)) = 0 :=
  finrank_span_projDualSet_eq_zero_iff.mpr projDualSet_rankZeroMatrix_eq_empty

/-- In the non-degenerate range `1 < 2 < 4 - 1`, the restricted projective top
`projTopSet (ZMod 2) 4 2 rankZeroCode.submodule` is empty. -/
theorem projTopSet_rankZeroCode_eq_empty :
    projTopSet (ZMod 2) 4 2 rankZeroCode.submodule = ∅ :=
  (projTopSet_eq_empty_iff_finrank_span_eq_zero rankZeroCode_mem_projCodes
    isGeneratorMatrix_rankZeroCode).mpr finrank_span_projDualSet_rankZeroMatrix

/-- The empty restricted top of `rankZeroCode` (`1 < 2 < 4 - 1`) is contained in every Grassmann
line of $\mathrm{Gr}_{\mathbb{F}_2}(2, \mathbb{F}_2^4)$. -/
theorem forall_isLine_projTopSet_rankZeroCode_subset :
    ∀ L : Set (Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2)),
      IsLine L → projTopSet (ZMod 2) 4 2 rankZeroCode.submodule ⊆ L :=
  (forall_isLine_projTopSet_subset_iff (by decide : 1 < 2) (by decide : 2 < 4 - 1)
    rankZeroCode_mem_projCodes isGeneratorMatrix_rankZeroCode).mpr
    finrank_span_projDualSet_rankZeroMatrix

/-- The empty restricted top of `rankZeroCode` is not a top of $\Pi[4, 2]_2$. -/
theorem not_isProjTop_rankZeroCode :
    ¬ IsProjTop (ZMod 2) 4 2 (projTopSet (ZMod 2) 4 2 rankZeroCode.submodule) := by
  rw [isProjTop_projTopSet_iff, isMaximalProjClique_def]
  intro hmax
  have hne := (isProjClique_iff.mp hmax.prop).1
  rw [projTopSet_rankZeroCode_eq_empty] at hne
  exact hne.ne_empty rfl

/-- Concrete witness for connectedness of `projCodeGraph` over `ZMod 2` at `n = 2, k = 2`. -/
theorem connected_projCodeGraph_zmod_two : (projCodeGraph (ZMod 2) 2 2).Connected :=
  connected_projCodeGraph (by decide : 2 ≤ 2) (by decide : 2 ≤ 2)
    (by rw [ZMod.card]; decide)

end RankZeroAndConnectednessWitnesses

end Papers.arxiv_2509_17958
