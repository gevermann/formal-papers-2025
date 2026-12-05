module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edyta Bartnicka, "Tops of graphs of
   projective codes", arXiv:2509.17958 (v1), https://arxiv.org/abs/2509.17958v1. Original paper
   copyright (c) 2025 Edyta Bartnicka, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2509_17958.ProjectiveTops

/-!
# Three Binary `[10, 5]_2` Projective Codes and Their Restricted Tops

This module formalizes the three $5$-dimensional binary projective codes $[10, 5]_2$ whose
generator matrices differ in a single column and realize the three dual-rank regimes
$\dim_{\mathbb{F}_2} \langle Y \rangle \in \{1, 2, 3\}$ for the restricted projective top
$\langle U]_4^\Pi \subseteq \Pi(10, 4)_2$, under standard Lean axioms.

## Main declarations

* **Singleton dual set ($\dim \langle Y \rangle = 1$)**: `example1aMatrix`, `example1aCode`,
  `example1aY`, `example1aSubcodeMatrix`, `example1aSubcode`, `example1aExtMatrix`,
  `example1aExtCode`, `projDualSet_example1aMatrix`, `finrank_span_projDualSet_example1aMatrix`,
  `isGeneratorMatrix_codeHyperplane_example1aMatrix`, `codeHyperplane_example1aMatrix_example1aY`,
  `projTopSet_example1aCode`, `natCard_isLine_projTopSet_example1aCode`,
  `finrank_example1aExtCode_inf_codeHyperplane`, `not_isProjTop_example1aCode`.
* **Two-element dual set ($\dim \langle Y \rangle = 2$, star-extensible)**: `example1bMatrix`,
  `example1bCode`, `example1bY1`, `example1bY2`, `example1bSubcode1`, `example1bSubcode2`,
  `example1bInterMatrix`, `example1bExtMatrix`, `example1bExtCode`, `projDualSet_example1bMatrix`,
  `finrank_span_projDualSet_example1bMatrix`, `projTopSet_example1bCode`,
  `biInf_codeHyperplane_example1bMatrix_eq_span`, `isGeneratorMatrix_biInf_example1bMatrix`,
  `projTopSet_example1bCode_ssubset_projStarSet`, `not_isMaximalProjClique_example1bCode`,
  `not_isProjTop_example1bCode`, `example1b_counterexample_abstract_converse`.
* **Four-element dual set ($\dim \langle Y \rangle = 3$, maximal top)**:
  `example1_col_eq_of_ne_nine`, `example1_col_nine_pairwise_ne`, `existsUnique_col_ne_example1`,
  `natCard_projDualSet_example1`, `example1cMatrix`, `example1cCode`, `example1cY1`–`example1cY4`,
  `example1cSubcode1`–`example1cSubcode4`, `projDualSet_example1cMatrix`,
  `finrank_span_projDualSet_example1cMatrix`, `pairwise_ne_codeHyperplane_example1cMatrix`,
  `codeHyperplane_example1cY4_notMem_three`, `projTopSet_example1cCode`,
  `natCard_projTopSet_example1cCode`, `biInf_codeHyperplane_example1cMatrix`,
  `not_projTopSet_example1cCode_subset_projTopSet_of_ne`,
  `not_projTopSet_example1cCode_subset_projStarSet`, `isProjTop_example1cCode`,
  `not_isProjStar_example1cCode`.

## Source correspondence

Formalizes Example 1(a, b, c) in Section 3 (lines 231–346) of Edyta Bartnicka, *Tops of graphs of
projective codes*, `Tops_of_graphs_of_projective_codes.tex` (`arXiv:2509.17958v1`).

## Formalization Notes

* **Abstract converse (`arXiv:2509.17958v1`, lines 25–26)**: The Abstract summarizes the main
  result by stating that $\langle U]_k^\Pi$ is a maximal clique of $\Pi[n, k]_q$ "exactly if it is
  contained in at most one line of $\mathcal{G}_k(V)$". Example 1(b) itself provides a $[10, 5]_2$
  projective code (`1 < 4 < 10 - 1`) whose restricted top $\langle U]_4^\Pi$ is contained in a
  unique Grassmann line yet strictly contained in the restricted star
  $[C(y_1) \cap C(y_2)\rangle_4^\Pi$, and therefore not a maximal clique
  (`example1b_counterexample_abstract_converse`). Theorem 2 (`\label{projective top}`,
  lines 206–209) states the sharp characterization.
* **Example 1(c) (`arXiv:2509.17958v1`, Section 3, line 344)**: Over $\mathbb{F}_2$, the four
  distinct nonzero vectors $y_1, y_2, y_3, y_4 \in Y$ (`projDualSet example1cMatrix`) satisfying
  $y_1 + y_2 + y_3 = y_4$ and $\dim \langle Y \rangle = 3$ determine four pairwise distinct
  projective hyperplane subcodes $C(y_1), C(y_2), C(y_3), C(y_4)$ in $\langle U]_4^\Pi$ rather than
  only the three listed on line 344 (`pairwise_ne_codeHyperplane_example1cMatrix`,
  `codeHyperplane_example1cY4_notMem_three`, `projTopSet_example1cCode`,
  `natCard_projTopSet_example1cCode`). Because $y_4 = y_1 + y_2 + y_3$, their common intersection
  $\bigcap_{y \in Y} C(y) = \langle v_2 + v_5, v_3 + v_5 \rangle$ still has dimension $2$
  (`biInf_codeHyperplane_example1cMatrix`, `finrank_biInf_codeHyperplane_example1cMatrix`), so
  $\langle U]_4^\Pi$ remains a top of $\Pi[10, 4]_2$ (`isProjTop_example1cCode`).
-/

public section

namespace Papers.arxiv_2509_17958

open Grassmannian Matrix TauCeti TauCeti.LinearCode

section BinaryHelpers

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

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

private lemma vecMul_fin5 {n : ℕ} (a : Fin 5 → ZMod 2) (M : Matrix (Fin 5) (Fin n) (ZMod 2)) :
    a ᵥ* M = a 0 • M.row 0 + a 1 • M.row 1 + a 2 • M.row 2 + a 3 • M.row 3 + a 4 • M.row 4 := by
  rw [Matrix.vecMul_eq_sum, Fin.sum_univ_five]; rfl

private lemma range_fin_two {α : Type*} (f : Fin 2 → α) : Set.range f = {f 0, f 1} := by
  ext x; refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, ?_⟩
  rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

private lemma range_fin_three {α : Type*} (f : Fin 3 → α) : Set.range f = {f 0, f 1, f 2} := by
  ext x; refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, ?_⟩
  rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private lemma range_fin_four {α : Type*} (f : Fin 4 → α) :
    Set.range f = {f 0, f 1, f 2, f 3} := by
  ext x; refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, ?_⟩
  rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

private lemma codeHyperplane_eq_span_four {n : ℕ} {M : Matrix (Fin 5) (Fin n) (ZMod 2)}
    (hliM : LinearIndependent (ZMod 2) M.row) {y : Fin 5 → ZMod 2} (hy : y ≠ 0)
    (A : Matrix (Fin 4) (Fin 5) (ZMod 2)) (hliA : LinearIndependent (ZMod 2) A.row)
    (hdot : ∀ r : Fin 4, A.row r ⬝ᵥ y = 0) :
    codeHyperplane M y =
      Submodule.span (ZMod 2) {A.row 0 ᵥ* M, A.row 1 ᵥ* M, A.row 2 ᵥ* M, A.row 3 ᵥ* M} := by
  rw [← (isGeneratorMatrix_def _ _).mp (isGeneratorMatrix_codeHyperplane_mul hliM hy hliA hdot),
    Matrix.generatedBy_eq_span_rows, range_fin_four]; rfl

private lemma finrank_span_pair_zmod2 {m : ℕ} (y₁ y₂ : Fin m → ZMod 2)
    (h : ∀ a : Fin 2 → ZMod 2, a ᵥ* Matrix.of ![y₁, y₂] = 0 → a = 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({y₁, y₂} : Set (Fin m → ZMod 2))) = 2 := by
  let B : Matrix (Fin 2) (Fin m) (ZMod 2) := Matrix.of ![y₁, y₂]
  have hrange : Set.range B.row = {y₁, y₂} := range_fin_two B.row
  rw [← hrange, finrank_span_eq_card (li_of_vecMul h), Fintype.card_fin]

private lemma not_generatedBy_le_of_forall_vecMul_ne {r₁ r₂ n : ℕ}
    {G₁ : Matrix (Fin r₁) (Fin n) (ZMod 2)} {G₂ : Matrix (Fin r₂) (Fin n) (ZMod 2)}
    (i : Fin r₁) (hne : ∀ a : Fin r₂ → ZMod 2, a ᵥ* G₂ ≠ G₁.row i) :
    ¬ (G₁.generatedBy ≤ G₂.generatedBy) :=
  fun hle ↦ let ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp (hle (G₁.row_mem_generatedBy i))
    hne a ha

end BinaryHelpers

/-! ### 1. Example 1(a): `[10, 5]_2` projective code with singleton `Y` (`dim ⟨Y⟩ = 1`) -/

section Example1a

/-- The $5 \times 10$ binary generator matrix with singleton dual exclusion set
`{![1, 1, 1, 1, 1]}`. -/
def example1aMatrix : Matrix (Fin 5) (Fin 10) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 0, 1, 0, 1, 1, 0], ![0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 1, 1]]

private lemma hli_1a : LinearIndependent (ZMod 2) example1aMatrix.row := li_of_vecMul (by decide)

/-- The $5$-dimensional binary linear code `[10, 5]_2` generated by `example1aMatrix`. -/
noncomputable def example1aCode : Grassmannian (ZMod 2) 5 (Fin 10 → ZMod 2) :=
  mkBinaryCode example1aMatrix hli_1a

@[simp, grind =]
theorem submodule_example1aCode : example1aCode.submodule = example1aMatrix.generatedBy := by rfl

/-- `example1aMatrix` is a generator matrix for `example1aCode`. -/
theorem isGeneratorMatrix_example1aCode :
    IsGeneratorMatrix example1aCode.submodule example1aMatrix :=
  Matrix.isGeneratorMatrix_generatedBy example1aMatrix

/-- The `[10, 5]_2` code `example1aCode` belongs to `projCodes (ZMod 2) 10 5`. -/
theorem example1aCode_mem_projCodes : example1aCode ∈ projCodes (ZMod 2) 10 5 :=
  mem_projCodes_iff.mpr
    (isProjective_of_cols isGeneratorMatrix_example1aCode (by decide) (by decide))

/-- The all-ones vector `![1, 1, 1, 1, 1]` forming `projDualSet example1aMatrix`. -/
def example1aY : Fin 5 → ZMod 2 := ![1, 1, 1, 1, 1]
private lemma hy_1a : example1aY ≠ 0 := by decide

/-- For `example1aMatrix`, `projDualSet example1aMatrix` equals `{example1aY}`. -/
theorem projDualSet_example1aMatrix : projDualSet example1aMatrix = {example1aY} := by
  refine projDualSet_zmod2_eq_of_witness example1aMatrix {example1aY} (by simp [hy_1a.symm]) ?_ ?_
    fun w ↦ (by decide : ∀ w : Fin 5 → ZMod 2, w = 0 ∨ w = example1aY ∨
      matchesDualWitness example1aMatrix w (findDualWitness example1aMatrix w)) w
  · intro y hy; rw [Set.mem_singleton_iff.mp hy]; decide
  · intro y hy; rw [Set.mem_singleton_iff.mp hy]; decide

/-- The span of `projDualSet example1aMatrix` over `ZMod 2` has dimension $1$. -/
theorem finrank_span_projDualSet_example1aMatrix :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (projDualSet example1aMatrix)) = 1 := by
  rw [projDualSet_example1aMatrix]; exact finrank_span_singleton hy_1a

/-- The $4 \times 10$ binary generator matrix for `codeHyperplane example1aMatrix example1aY`. -/
def example1aSubcodeMatrix : Matrix (Fin 4) (Fin 10) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 0, 0, 0, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 1, 0, 1],
    ![0, 0, 1, 1, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0, 1, 0, 0, 1]]

private def example1aCoeffMatrix : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 0], ![0, 1, 1, 0, 0], ![0, 0, 1, 1, 0], ![0, 0, 0, 1, 1]]

/-- `example1aSubcodeMatrix` generates `codeHyperplane example1aMatrix example1aY`. -/
theorem isGeneratorMatrix_codeHyperplane_example1aMatrix :
    IsGeneratorMatrix (codeHyperplane example1aMatrix example1aY) example1aSubcodeMatrix := by
  have hmul : example1aCoeffMatrix * example1aMatrix = example1aSubcodeMatrix := by decide
  exact hmul ▸ isGeneratorMatrix_codeHyperplane_mul hli_1a hy_1a (li_of_vecMul (by decide))
    (by decide)

/-- `codeHyperplane example1aMatrix example1aY` is spanned by the four consecutive row sums
`v_1 + v_2, v_2 + v_3, v_3 + v_4, v_4 + v_5`. -/
theorem codeHyperplane_example1aMatrix_example1aY :
    codeHyperplane example1aMatrix example1aY =
      Submodule.span (ZMod 2) {example1aMatrix.row 0 + example1aMatrix.row 1,
        example1aMatrix.row 1 + example1aMatrix.row 2,
        example1aMatrix.row 2 + example1aMatrix.row 3,
        example1aMatrix.row 3 + example1aMatrix.row 4} := by
  rw [codeHyperplane_eq_span_four hli_1a hy_1a example1aCoeffMatrix (li_of_vecMul (by decide))
    (by decide)]; simp [example1aCoeffMatrix, vecMul_fin5]

/-- The unique $4$-dimensional projective hyperplane subcode of `example1aCode`, viewed in
`Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2)`. -/
noncomputable def example1aSubcode : Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2) :=
  mkHyperplaneSubcode example1aMatrix hli_1a example1aY hy_1a

@[simp, grind =]
theorem submodule_example1aSubcode :
    example1aSubcode.submodule = codeHyperplane example1aMatrix example1aY := by rfl

/-- The restricted projective top `projTopSet (ZMod 2) 10 4 example1aCode.submodule` equals the
singleton `{example1aSubcode}`. -/
theorem projTopSet_example1aCode :
    projTopSet (ZMod 2) 10 4 example1aCode.submodule = {example1aSubcode} := by
  ext K
  rw [mem_projTopSet_iff_exists_codeHyperplane example1aCode_mem_projCodes
    isGeneratorMatrix_example1aCode, projDualSet_example1aMatrix]
  simp [Grassmannian.ext_iff]

/-- The singleton restricted top of `example1aCode` is contained in precisely $[4]_2 [6]_2$
Grassmann lines of $\mathrm{Gr}_{\mathbb{F}_2}(4, \mathbb{F}_2^{10})$. -/
theorem natCard_isLine_projTopSet_example1aCode :
    Nat.card {L : Set (Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2)) //
        IsLine L ∧ projTopSet (ZMod 2) 10 4 example1aCode.submodule ⊆ L} =
      qBinom 2 4 1 * qBinom 2 6 1 := by
  have h := (natCard_isLine_projTopSet_subset_eq_qBinom_iff (by decide : 1 < 4)
    (by decide : 4 < 10 - 1) example1aCode_mem_projCodes isGeneratorMatrix_example1aCode).mpr
    finrank_span_projDualSet_example1aMatrix
  simpa [ZMod.card] using h

/-- The $4 \times 10$ binary generator matrix for the projective `[10, 4]_2` witness code outside
`example1aCode` that intersects `codeHyperplane example1aMatrix example1aY` in dimension $3$. -/
def example1aExtMatrix : Matrix (Fin 4) (Fin 10) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 0, 0, 0, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 1, 0, 1],
    ![0, 0, 1, 1, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0, 1, 1, 1, 1]]

private lemma hli_1aExt : LinearIndependent (ZMod 2) example1aExtMatrix.row :=
  li_of_vecMul (by decide)

/-- The $4$-dimensional binary linear code `[10, 4]_2` generated by `example1aExtMatrix`. -/
noncomputable def example1aExtCode : Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2) :=
  mkBinaryCode example1aExtMatrix hli_1aExt

@[simp, grind =]
theorem submodule_example1aExtCode :
    example1aExtCode.submodule = example1aExtMatrix.generatedBy := by rfl

/-- `example1aExtMatrix` is a generator matrix for `example1aExtCode`. -/
theorem isGeneratorMatrix_example1aExtCode :
    IsGeneratorMatrix example1aExtCode.submodule example1aExtMatrix :=
  Matrix.isGeneratorMatrix_generatedBy example1aExtMatrix

/-- The witness code `example1aExtCode` belongs to `projCodes (ZMod 2) 10 4`. -/
theorem example1aExtCode_mem_projCodes :
    example1aExtCode ∈ projCodes (ZMod 2) 10 4 :=
  mem_projCodes_iff.mpr
    (isProjective_of_cols isGeneratorMatrix_example1aExtCode (by decide) (by decide))

/-- The witness code `example1aExtCode` is not contained in `example1aCode`. -/
theorem not_example1aExtCode_le_example1aCode :
    ¬ (example1aExtCode.submodule ≤ example1aCode.submodule) :=
  not_generatedBy_le_of_forall_vecMul_ne 3 (by decide)

/-- The witness code `example1aExtCode` intersects `codeHyperplane example1aMatrix example1aY` in a
$3$-dimensional subspace. -/
theorem finrank_example1aExtCode_inf_codeHyperplane :
    Module.finrank (ZMod 2)
      ↥(example1aExtCode.submodule ⊓ codeHyperplane example1aMatrix example1aY) = 3 := by
  let G₃ : Matrix (Fin 3) (Fin 10) (ZMod 2) := example1aExtMatrix.submatrix Fin.castSucc id
  have hli₃ : LinearIndependent (ZMod 2) G₃.row :=
    hli_1aExt.comp Fin.castSucc (Fin.castSucc_injective 3)
  have hdim₃ : Module.finrank (ZMod 2) G₃.generatedBy = 3 :=
    (card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G₃) hli₃).symm.trans (Fintype.card_fin 3)
  have hrows_eq : ∀ r : Fin 3, G₃.row r = example1aSubcodeMatrix.row r.castSucc := by decide
  have hle_inf : G₃.generatedBy ≤
      example1aExtCode.submodule ⊓ codeHyperplane example1aMatrix example1aY := by
    refine le_inf ?_ (Matrix.generatedBy_le_iff.mpr fun r ↦ ?_)
    · rw [submodule_example1aExtCode, Matrix.generatedBy_le_iff]
      exact fun r ↦ example1aExtMatrix.row_mem_generatedBy r.castSucc
    · rw [hrows_eq r,
        ← (isGeneratorMatrix_def _ _).mp isGeneratorMatrix_codeHyperplane_example1aMatrix]
      exact example1aSubcodeMatrix.row_mem_generatedBy r.castSucc
  have h3_le : 3 ≤ Module.finrank (ZMod 2)
      ↥(example1aExtCode.submodule ⊓ codeHyperplane example1aMatrix example1aY) := by
    simpa [hdim₃] using Submodule.finrank_mono hle_inf
  have hle_4 : Module.finrank (ZMod 2)
      ↥(example1aExtCode.submodule ⊓ codeHyperplane example1aMatrix example1aY) ≤ 4 :=
    (Submodule.finrank_mono inf_le_left).trans_eq example1aExtCode.finrank_submodule
  have hne_4 : Module.finrank (ZMod 2)
      ↥(example1aExtCode.submodule ⊓ codeHyperplane example1aMatrix example1aY) ≠ 4 := fun h4 ↦ by
    have heq := Submodule.eq_of_le_of_finrank_eq inf_le_left
      (h4.trans example1aExtCode.finrank_submodule.symm)
    exact not_example1aExtCode_le_example1aCode ((heq ▸ inf_le_right).trans
      (codeHyperplane_le_generatedBy example1aMatrix example1aY))
  omega

/-- Because `example1aExtCode` lies outside `example1aCode` and meets `example1aSubcode` in
dimension $3$, the restricted top `projTopSet (ZMod 2) 10 4 example1aCode.submodule` is not a top
of $\Pi[10, 4]_2$. -/
theorem not_isProjTop_example1aCode :
    ¬ IsProjTop (ZMod 2) 10 4 (projTopSet (ZMod 2) 10 4 example1aCode.submodule) := by
  rw [isProjTop_projTopSet_iff, isMaximalProjClique_def]
  intro hmax
  have hsub_in : example1aSubcode ∈ projTopSet (ZMod 2) 10 4 example1aCode.submodule := by
    rw [projTopSet_example1aCode]; exact Set.mem_singleton _
  have hadj : (grassmannGraph (ZMod 2) 4 (Fin 10 → ZMod 2)).Adj
      example1aExtCode example1aSubcode := by
    rw [grassmannGraph_adj, submodule_example1aSubcode, finrank_example1aExtCode_inf_codeHyperplane]
  let C : Set (Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2)) := {example1aSubcode, example1aExtCode}
  have hC : IsProjClique (ZMod 2) 10 4 C := by
    refine isProjClique_iff.mpr ⟨⟨example1aSubcode, by simp [C]⟩, ?_, ?_⟩
    · rintro K (rfl | rfl)
      · exact (mem_projTopSet_iff.mp hsub_in).2
      · exact example1aExtCode_mem_projCodes
    · rintro K₁ (rfl | rfl) K₂ (rfl | rfl) hK
      · exact (hK rfl).elim
      · exact hadj.symm
      · exact hadj
      · exact (hK rfl).elim
  have hsubC : projTopSet (ZMod 2) 10 4 example1aCode.submodule ⊆ C := by
    rw [projTopSet_example1aCode]; intro K hK; simp [C, Set.mem_singleton_iff.mp hK]
  have heq := hmax.eq_of_subset hC hsubC
  have hmem : example1aExtCode ∈ projTopSet (ZMod 2) 10 4 example1aCode.submodule := by
    rw [heq]; simp [C]
  exact not_example1aExtCode_le_example1aCode (mem_projTopSet_iff.mp hmem).1

end Example1a

/-! ### 2. Example 1(b): `[10, 5]_2` projective code with two-element `Y` (`dim ⟨Y⟩ = 2`) -/

section Example1b

/-- The $5 \times 10$ binary generator matrix with two-element dual exclusion set. -/
def example1bMatrix : Matrix (Fin 5) (Fin 10) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 0, 1, 0, 1, 1, 0], ![0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 1, 1, 0, 1], ![0, 0, 0, 1, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0]]

private lemma hli_1b : LinearIndependent (ZMod 2) example1bMatrix.row := li_of_vecMul (by decide)

/-- The $5$-dimensional binary linear code `[10, 5]_2` generated by `example1bMatrix`. -/
noncomputable def example1bCode : Grassmannian (ZMod 2) 5 (Fin 10 → ZMod 2) :=
  mkBinaryCode example1bMatrix hli_1b

@[simp, grind =]
theorem submodule_example1bCode : example1bCode.submodule = example1bMatrix.generatedBy := by rfl

/-- `example1bMatrix` is a generator matrix for `example1bCode`. -/
theorem isGeneratorMatrix_example1bCode :
    IsGeneratorMatrix example1bCode.submodule example1bMatrix :=
  Matrix.isGeneratorMatrix_generatedBy example1bMatrix

/-- The `[10, 5]_2` code `example1bCode` belongs to `projCodes (ZMod 2) 10 5`. -/
theorem example1bCode_mem_projCodes : example1bCode ∈ projCodes (ZMod 2) 10 5 :=
  mem_projCodes_iff.mpr
    (isProjective_of_cols isGeneratorMatrix_example1bCode (by decide) (by decide))

/-- The first dual exclusion vector `![0, 1, 1, 1, 1]` in `projDualSet example1bMatrix`. -/
def example1bY1 : Fin 5 → ZMod 2 := ![0, 1, 1, 1, 1]
private lemma hy1_1b : example1bY1 ≠ 0 := by decide

/-- The second dual exclusion vector `![1, 1, 1, 0, 1]` in `projDualSet example1bMatrix`. -/
def example1bY2 : Fin 5 → ZMod 2 := ![1, 1, 1, 0, 1]
private lemma hy2_1b : example1bY2 ≠ 0 := by decide

/-- The two dual vectors `example1bY1` and `example1bY2` are distinct. -/
theorem example1bY1_ne_example1bY2 : example1bY1 ≠ example1bY2 := by decide

/-- For `example1bMatrix`, `projDualSet example1bMatrix` equals `{example1bY1, example1bY2}`. -/
theorem projDualSet_example1bMatrix :
    projDualSet example1bMatrix = {example1bY1, example1bY2} := by
  refine projDualSet_zmod2_eq_of_witness example1bMatrix {example1bY1, example1bY2}
    (by simp [hy1_1b.symm, hy2_1b.symm]) ?_ ?_ fun w ↦
    (by decide : ∀ w : Fin 5 → ZMod 2, w = 0 ∨ (w = example1bY1 ∨ w = example1bY2) ∨
      matchesDualWitness example1bMatrix w (findDualWitness example1bMatrix w)) w
  · rintro y (rfl | rfl) <;> decide
  · rintro y (rfl | rfl) <;> decide

/-- The span of `projDualSet example1bMatrix` over `ZMod 2` has dimension $2$. -/
theorem finrank_span_projDualSet_example1bMatrix :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (projDualSet example1bMatrix)) = 2 := by
  rw [projDualSet_example1bMatrix]
  exact finrank_span_pair_zmod2 example1bY1 example1bY2 (by decide)

/-- Explicit row-span presentation of `codeHyperplane example1bMatrix example1bY1` as
`⟨v_2 + v_3, v_2 + v_5, v_1 + v_2 + v_4, v_1⟩`. -/
theorem codeHyperplane_example1bMatrix_example1bY1 :
    codeHyperplane example1bMatrix example1bY1 =
      Submodule.span (ZMod 2) {example1bMatrix.row 1 + example1bMatrix.row 2,
        example1bMatrix.row 1 + example1bMatrix.row 4,
        example1bMatrix.row 0 + example1bMatrix.row 1 + example1bMatrix.row 3,
        example1bMatrix.row 0} := by
  let A : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
    Matrix.of ![![0, 1, 1, 0, 0], ![0, 1, 0, 0, 1], ![1, 1, 0, 1, 0], ![1, 0, 0, 0, 0]]
  rw [codeHyperplane_eq_span_four hli_1b hy1_1b A (li_of_vecMul (by decide)) (by decide)]
  simp [A, vecMul_fin5]

/-- Explicit row-span presentation of `codeHyperplane example1bMatrix example1bY2` as
`⟨v_2 + v_3, v_2 + v_5, v_1 + v_2 + v_4, v_4⟩`. -/
theorem codeHyperplane_example1bMatrix_example1bY2 :
    codeHyperplane example1bMatrix example1bY2 =
      Submodule.span (ZMod 2) {example1bMatrix.row 1 + example1bMatrix.row 2,
        example1bMatrix.row 1 + example1bMatrix.row 4,
        example1bMatrix.row 0 + example1bMatrix.row 1 + example1bMatrix.row 3,
        example1bMatrix.row 3} := by
  let A : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
    Matrix.of ![![0, 1, 1, 0, 0], ![0, 1, 0, 0, 1], ![1, 1, 0, 1, 0], ![0, 0, 0, 1, 0]]
  rw [codeHyperplane_eq_span_four hli_1b hy2_1b A (li_of_vecMul (by decide)) (by decide)]
  simp [A, vecMul_fin5]

/-- The first $4$-dimensional projective hyperplane subcode of `example1bCode`. -/
noncomputable def example1bSubcode1 : Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2) :=
  mkHyperplaneSubcode example1bMatrix hli_1b example1bY1 hy1_1b

/-- The second $4$-dimensional projective hyperplane subcode of `example1bCode`. -/
noncomputable def example1bSubcode2 : Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2) :=
  mkHyperplaneSubcode example1bMatrix hli_1b example1bY2 hy2_1b

@[simp, grind =]
theorem submodule_example1bSubcode1 :
    example1bSubcode1.submodule = codeHyperplane example1bMatrix example1bY1 := by rfl

@[simp, grind =]
theorem submodule_example1bSubcode2 :
    example1bSubcode2.submodule = codeHyperplane example1bMatrix example1bY2 := by rfl

/-- The two hyperplane subcodes `example1bSubcode1` and `example1bSubcode2` are distinct. -/
theorem example1bSubcode1_ne_example1bSubcode2 : example1bSubcode1 ≠ example1bSubcode2 := fun h ↦
  example1bY1_ne_example1bY2
    (codeHyperplane_zmod2_injOn hli_1b hy1_1b hy2_1b (congr_arg Grassmannian.submodule h))

/-- The restricted projective top `projTopSet (ZMod 2) 10 4 example1bCode.submodule` consists of
`example1bSubcode1` and `example1bSubcode2`. -/
theorem projTopSet_example1bCode :
    projTopSet (ZMod 2) 10 4 example1bCode.submodule = {example1bSubcode1, example1bSubcode2} := by
  ext K
  rw [mem_projTopSet_iff_exists_codeHyperplane example1bCode_mem_projCodes
    isGeneratorMatrix_example1bCode, projDualSet_example1bMatrix]
  simp [Grassmannian.ext_iff]

/-- The binary intersection of `C(y_1)` and `C(y_2)` for `example1bMatrix` coincides with the
indexed intersection over `projDualSet example1bMatrix`. -/
theorem codeHyperplane_example1bY1_inf_example1bY2 :
    codeHyperplane example1bMatrix example1bY1 ⊓ codeHyperplane example1bMatrix example1bY2 =
      ⨅ y ∈ projDualSet example1bMatrix, codeHyperplane example1bMatrix y := by
  rw [projDualSet_example1bMatrix, iInf_insert, iInf_singleton]

/-- The common intersection over `projDualSet example1bMatrix` has dimension $3$. -/
theorem finrank_biInf_codeHyperplane_example1bMatrix :
    Module.finrank (ZMod 2)
      ↥(⨅ y ∈ projDualSet example1bMatrix, codeHyperplane example1bMatrix y) = 3 :=
  finrank_biInf_of_finrank_span isGeneratorMatrix_example1bCode
    (by rw [projDualSet_example1bMatrix]; exact ⟨example1bY1, by simp⟩)
    finrank_span_projDualSet_example1bMatrix

/-- The $3 \times 10$ binary generator matrix for the intersection of the hyperplane subcodes of
`example1bCode`. -/
def example1bInterMatrix : Matrix (Fin 3) (Fin 10) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 0, 1, 1, 1, 0, 0], ![0, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![1, 1, 0, 1, 0, 0, 1, 1, 0, 1]]

/-- `example1bInterMatrix` generates `⨅ y ∈ projDualSet example1bMatrix, codeHyperplane ...`. -/
theorem isGeneratorMatrix_biInf_example1bMatrix :
    IsGeneratorMatrix (⨅ y ∈ projDualSet example1bMatrix, codeHyperplane example1bMatrix y)
      example1bInterMatrix := by
  let A : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
    Matrix.of ![![0, 1, 1, 0, 0], ![0, 1, 0, 0, 1], ![1, 1, 0, 1, 0]]
  have hmul : A * example1bMatrix = example1bInterMatrix := by decide
  refine hmul ▸ isGeneratorMatrix_biInf_mul hli_1b (li_of_vecMul (by decide))
    finrank_biInf_codeHyperplane_example1bMatrix ?_
  rw [projDualSet_example1bMatrix]; rintro y (rfl | rfl) <;> decide

/-- Explicit row-span presentation of `⨅ y ∈ projDualSet example1bMatrix, codeHyperplane ...` as
`⟨v_2 + v_3, v_2 + v_5, v_1 + v_2 + v_4⟩`. -/
theorem biInf_codeHyperplane_example1bMatrix_eq_span :
    (⨅ y ∈ projDualSet example1bMatrix, codeHyperplane example1bMatrix y) =
      Submodule.span (ZMod 2) {example1bMatrix.row 1 + example1bMatrix.row 2,
        example1bMatrix.row 1 + example1bMatrix.row 4,
        example1bMatrix.row 0 + example1bMatrix.row 1 + example1bMatrix.row 3} := by
  let A : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
    Matrix.of ![![0, 1, 1, 0, 0], ![0, 1, 0, 0, 1], ![1, 1, 0, 1, 0]]
  have hmul : A * example1bMatrix = example1bInterMatrix := by decide
  rw [← (isGeneratorMatrix_def _ _).mp isGeneratorMatrix_biInf_example1bMatrix, ← hmul,
    Matrix.generatedBy_eq_span_rows, range_fin_three]
  simp [A, vecMul_fin5]

/-- The $4 \times 10$ binary generator matrix for the projective `[10, 4]_2` witness code
containing `example1bInterMatrix.generatedBy` and not contained in `example1bCode`. -/
def example1bExtMatrix : Matrix (Fin 4) (Fin 10) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 0, 1, 1, 1, 0, 0], ![0, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![1, 1, 0, 1, 0, 0, 1, 1, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 1, 1, 0]]

private lemma hli_1bExt : LinearIndependent (ZMod 2) example1bExtMatrix.row :=
  li_of_vecMul (by decide)

/-- The $4$-dimensional binary linear code `[10, 4]_2` generated by `example1bExtMatrix`. -/
noncomputable def example1bExtCode : Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2) :=
  mkBinaryCode example1bExtMatrix hli_1bExt

@[simp, grind =]
theorem submodule_example1bExtCode :
    example1bExtCode.submodule = example1bExtMatrix.generatedBy := by rfl

/-- `example1bExtMatrix` is a generator matrix for `example1bExtCode`. -/
theorem isGeneratorMatrix_example1bExtCode :
    IsGeneratorMatrix example1bExtCode.submodule example1bExtMatrix :=
  Matrix.isGeneratorMatrix_generatedBy example1bExtMatrix

/-- The witness code `example1bExtCode` belongs to `projCodes (ZMod 2) 10 4`. -/
theorem example1bExtCode_mem_projCodes :
    example1bExtCode ∈ projCodes (ZMod 2) 10 4 :=
  mem_projCodes_iff.mpr
    (isProjective_of_cols isGeneratorMatrix_example1bExtCode (by decide) (by decide))

/-- The $3$-dimensional intersection `⨅ y ∈ projDualSet example1bMatrix, codeHyperplane ...` is
contained in `example1bExtCode`. -/
theorem biInf_codeHyperplane_example1bMatrix_le_example1bExtCode :
    (⨅ y ∈ projDualSet example1bMatrix, codeHyperplane example1bMatrix y) ≤
      example1bExtCode.submodule := by
  rw [← (isGeneratorMatrix_def _ _).mp isGeneratorMatrix_biInf_example1bMatrix,
    submodule_example1bExtCode, Matrix.generatedBy_le_iff]
  have hrows : ∀ r : Fin 3, example1bInterMatrix.row r = example1bExtMatrix.row r.castSucc := by
    decide
  exact fun r ↦ hrows r ▸ example1bExtMatrix.row_mem_generatedBy r.castSucc

/-- The witness code `example1bExtCode` is not contained in `example1bCode`. -/
theorem not_example1bExtCode_le_example1bCode :
    ¬ (example1bExtCode.submodule ≤ example1bCode.submodule) :=
  not_generatedBy_le_of_forall_vecMul_ne 3 (by decide)

/-- The restricted projective top `projTopSet (ZMod 2) 10 4 example1bCode.submodule` is a strict
subset of the restricted star above `⨅ y ∈ projDualSet example1bMatrix, codeHyperplane ...`. -/
theorem projTopSet_example1bCode_ssubset_projStarSet :
    projTopSet (ZMod 2) 10 4 example1bCode.submodule ⊂
      projStarSet (ZMod 2) 10 4
        (⨅ y ∈ projDualSet example1bMatrix, codeHyperplane example1bMatrix y) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun K hK ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨y, hy, hy_eq⟩ := (mem_projTopSet_iff_exists_codeHyperplane example1bCode_mem_projCodes
      isGeneratorMatrix_example1bCode).mp hK
    exact mem_projStarSet_iff.mpr
      ⟨hy_eq ▸ biInf_le (fun z ↦ codeHyperplane example1bMatrix z) hy, (mem_projTopSet_iff.mp hK).2⟩
  · have hmem : example1bExtCode ∈ projTopSet (ZMod 2) 10 4 example1bCode.submodule :=
      heq.symm ▸ mem_projStarSet_iff.mpr
        ⟨biInf_codeHyperplane_example1bMatrix_le_example1bExtCode, example1bExtCode_mem_projCodes⟩
    exact not_example1bExtCode_le_example1bCode (mem_projTopSet_iff.mp hmem).1

/-- The restricted top `projTopSet (ZMod 2) 10 4 example1bCode.submodule` is not a maximal clique
of $\Pi[10, 4]_2$. -/
theorem not_isMaximalProjClique_example1bCode :
    ¬ IsMaximalProjClique (ZMod 2) 10 4 (projTopSet (ZMod 2) 10 4 example1bCode.submodule) := by
  rw [isMaximalProjClique_def]
  intro hmax
  have hYne : (projDualSet example1bMatrix).Nonempty := by
    rw [projDualSet_example1bMatrix]; exact ⟨example1bY1, by simp⟩
  let S : Grassmannian (ZMod 2) 3 (Fin 10 → ZMod 2) :=
    ⟨⨅ y ∈ projDualSet example1bMatrix, codeHyperplane example1bMatrix y,
      Submodule.finiteDimensional_of_le
        (biInf_codeHyperplane_le isGeneratorMatrix_example1bCode hYne),
      finrank_biInf_codeHyperplane_example1bMatrix⟩
  have hssub : projTopSet (ZMod 2) 10 4 example1bCode.submodule ⊂
      projStarSet (ZMod 2) 10 4 S.submodule := projTopSet_example1bCode_ssubset_projStarSet
  have hcl : IsProjClique (ZMod 2) 10 4 (projStarSet (ZMod 2) 10 4 S.submodule) :=
    isProjClique_projStarSet (by decide) S ⟨example1bExtCode, (mem_projStarSet_iff
      (S := S.submodule)).mpr ⟨biInf_codeHyperplane_example1bMatrix_le_example1bExtCode,
        example1bExtCode_mem_projCodes⟩⟩
  exact hssub.ne (hmax.eq_of_subset hcl hssub.subset)

/-- The restricted top `projTopSet (ZMod 2) 10 4 example1bCode.submodule` is not a top of
$\Pi[10, 4]_2$. -/
theorem not_isProjTop_example1bCode :
    ¬ IsProjTop (ZMod 2) 10 4 (projTopSet (ZMod 2) 10 4 example1bCode.submodule) := by
  rw [isProjTop_projTopSet_iff]
  exact not_isMaximalProjClique_example1bCode

/-- Concrete `[10, 5]_2` witness in the non-degenerate range `1 < 4 < 10 - 1` whose restricted top
`projTopSet (ZMod 2) 10 4 example1bCode.submodule` is contained in a unique Grassmann line (hence
at most one line) yet is neither a maximal clique nor a top of $\Pi[10, 4]_2$. -/
theorem example1b_counterexample_abstract_converse :
    1 < 4 ∧ 4 < 10 - 1 ∧ example1bCode ∈ projCodes (ZMod 2) 10 5 ∧
      Nat.card {L : Set (Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2)) //
        IsLine L ∧ projTopSet (ZMod 2) 10 4 example1bCode.submodule ⊆ L} = 1 ∧
      ¬ IsMaximalProjClique (ZMod 2) 10 4 (projTopSet (ZMod 2) 10 4 example1bCode.submodule) ∧
      ¬ IsProjTop (ZMod 2) 10 4 (projTopSet (ZMod 2) 10 4 example1bCode.submodule) :=
  ⟨by decide, by decide, example1bCode_mem_projCodes,
    (natCard_isLine_projTopSet_subset_eq_one_iff (by decide : 1 < 4) (by decide : 4 < 10 - 1)
      example1bCode_mem_projCodes isGeneratorMatrix_example1bCode).mpr
      finrank_span_projDualSet_example1bMatrix,
    not_isMaximalProjClique_example1bCode, not_isProjTop_example1bCode⟩

end Example1b

/-! ### 3. Example 1(c): `[10, 5]_2` projective code with four-element `Y` (`dim ⟨Y⟩ = 3`) -/

section Example1c

/-- The $5 \times 10$ binary generator matrix with four-element dual exclusion set. -/
def example1cMatrix : Matrix (Fin 5) (Fin 10) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 0, 1, 0, 1, 1, 0], ![0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 1, 0, 1, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0]]

/-- All columns other than column $9$ coincide across `example1aMatrix`, `example1bMatrix`, and
`example1cMatrix`. -/
theorem example1_col_eq_of_ne_nine :
    ∀ j : Fin 10, j ≠ 9 → example1aMatrix.col j = example1bMatrix.col j ∧
      example1bMatrix.col j = example1cMatrix.col j := by decide

/-- The final columns (`col 9`) of `example1aMatrix`, `example1bMatrix`, and `example1cMatrix` are
pairwise distinct. -/
theorem example1_col_nine_pairwise_ne :
    example1aMatrix.col 9 ≠ example1bMatrix.col 9 ∧
      example1aMatrix.col 9 ≠ example1cMatrix.col 9 ∧
      example1bMatrix.col 9 ≠ example1cMatrix.col 9 := by decide

/-- Each pair among `example1aMatrix`, `example1bMatrix`, and `example1cMatrix` differs in a
unique column, namely column $9$. -/
theorem existsUnique_col_ne_example1 :
    (∃! j : Fin 10, example1aMatrix.col j ≠ example1bMatrix.col j) ∧
      (∃! j : Fin 10, example1aMatrix.col j ≠ example1cMatrix.col j) ∧
      (∃! j : Fin 10, example1bMatrix.col j ≠ example1cMatrix.col j) := by
  refine ⟨⟨9, example1_col_nine_pairwise_ne.1, fun j hj ↦ ?_⟩,
    ⟨9, example1_col_nine_pairwise_ne.2.1, fun j hj ↦ ?_⟩,
    ⟨9, example1_col_nine_pairwise_ne.2.2, fun j hj ↦ ?_⟩⟩
  · by_contra h9; exact hj (example1_col_eq_of_ne_nine j h9).1
  · by_contra h9
    exact hj ((example1_col_eq_of_ne_nine j h9).1.trans (example1_col_eq_of_ne_nine j h9).2)
  · by_contra h9; exact hj (example1_col_eq_of_ne_nine j h9).2

private lemma hli_1c : LinearIndependent (ZMod 2) example1cMatrix.row := li_of_vecMul (by decide)

/-- The $5$-dimensional binary linear code `[10, 5]_2` generated by `example1cMatrix`. -/
noncomputable def example1cCode : Grassmannian (ZMod 2) 5 (Fin 10 → ZMod 2) :=
  mkBinaryCode example1cMatrix hli_1c

@[simp, grind =]
theorem submodule_example1cCode : example1cCode.submodule = example1cMatrix.generatedBy := by rfl

/-- `example1cMatrix` is a generator matrix for `example1cCode`. -/
theorem isGeneratorMatrix_example1cCode :
    IsGeneratorMatrix example1cCode.submodule example1cMatrix :=
  Matrix.isGeneratorMatrix_generatedBy example1cMatrix

/-- The `[10, 5]_2` code `example1cCode` belongs to `projCodes (ZMod 2) 10 5`. -/
theorem example1cCode_mem_projCodes : example1cCode ∈ projCodes (ZMod 2) 10 5 :=
  mem_projCodes_iff.mpr
    (isProjective_of_cols isGeneratorMatrix_example1cCode (by decide) (by decide))

/-- First dual exclusion vector `![0, 1, 1, 0, 1]` in `projDualSet example1cMatrix`. -/
def example1cY1 : Fin 5 → ZMod 2 := ![0, 1, 1, 0, 1]
private lemma hy1_1c : example1cY1 ≠ 0 := by decide

/-- Second dual exclusion vector `![0, 1, 1, 1, 1]` in `projDualSet example1cMatrix`. -/
def example1cY2 : Fin 5 → ZMod 2 := ![0, 1, 1, 1, 1]
private lemma hy2_1c : example1cY2 ≠ 0 := by decide

/-- Third dual exclusion vector `![1, 1, 1, 0, 1]` in `projDualSet example1cMatrix`. -/
def example1cY3 : Fin 5 → ZMod 2 := ![1, 1, 1, 0, 1]
private lemma hy3_1c : example1cY3 ≠ 0 := by decide

/-- Fourth dual exclusion vector `![1, 1, 1, 1, 1]` in `projDualSet example1cMatrix`. -/
def example1cY4 : Fin 5 → ZMod 2 := ![1, 1, 1, 1, 1]
private lemma hy4_1c : example1cY4 ≠ 0 := by decide

/-- Linear dependence relation `y_1 + y_2 + y_3 = y_4` among the four dual exclusion vectors of
`example1cMatrix`. -/
theorem example1cY1_add_example1cY2_add_example1cY3 :
    example1cY1 + example1cY2 + example1cY3 = example1cY4 := by decide

/-- For `example1cMatrix`, `projDualSet example1cMatrix` consists of `example1cY1`–`example1cY4`. -/
theorem projDualSet_example1cMatrix :
    projDualSet example1cMatrix = {example1cY1, example1cY2, example1cY3, example1cY4} := by
  refine projDualSet_zmod2_eq_of_witness example1cMatrix
    {example1cY1, example1cY2, example1cY3, example1cY4}
    (by simp [hy1_1c.symm, hy2_1c.symm, hy3_1c.symm, hy4_1c.symm]) ?_ ?_ fun w ↦
    (by decide : ∀ w : Fin 5 → ZMod 2,
      w = 0 ∨ (w = example1cY1 ∨ w = example1cY2 ∨ w = example1cY3 ∨ w = example1cY4) ∨
        matchesDualWitness example1cMatrix w (findDualWitness example1cMatrix w)) w
  · rintro y (rfl | rfl | rfl | rfl) <;> decide
  · rintro y (rfl | rfl | rfl | rfl) <;> decide

/-- The dual exclusion sets of `example1aMatrix`, `example1bMatrix`, and `example1cMatrix` have
pairwise distinct cardinalities $1$, $2$, and $4$. -/
theorem natCard_projDualSet_example1 :
    Nat.card (projDualSet example1aMatrix) = 1 ∧
      Nat.card (projDualSet example1bMatrix) = 2 ∧
      Nat.card (projDualSet example1cMatrix) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [projDualSet_example1aMatrix]; exact Nat.card_unique
  · rw [projDualSet_example1bMatrix]
    let g₂ : Fin 2 → ({example1bY1, example1bY2} : Set (Fin 5 → ZMod 2)) :=
      fun i ↦ ⟨![example1bY1, example1bY2] i, by fin_cases i <;> simp⟩
    have hbij₂ : Function.Bijective g₂ :=
      ⟨fun i j hij ↦ (by decide : Function.Injective ![example1bY1, example1bY2])
          (congr_arg Subtype.val hij),
       fun ⟨y, hy⟩ ↦ by
        rcases hy with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective g₂ hbij₂), Nat.card_fin]
  · rw [projDualSet_example1cMatrix]
    let g₄ : Fin 4 → ({example1cY1, example1cY2, example1cY3, example1cY4} :
        Set (Fin 5 → ZMod 2)) :=
      fun i ↦ ⟨![example1cY1, example1cY2, example1cY3, example1cY4] i, by fin_cases i <;> simp⟩
    have hbij₄ : Function.Bijective g₄ :=
      ⟨fun i j hij ↦ (by decide : Function.Injective
          ![example1cY1, example1cY2, example1cY3, example1cY4]) (congr_arg Subtype.val hij),
       fun ⟨y, hy⟩ ↦ by
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective g₄ hbij₄), Nat.card_fin]

/-- The span of `projDualSet example1cMatrix` over `ZMod 2` has dimension $3$. -/
theorem finrank_span_projDualSet_example1cMatrix :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (projDualSet example1cMatrix)) = 3 := by
  let B : Matrix (Fin 3) (Fin 5) (ZMod 2) := Matrix.of ![example1cY1, example1cY2, example1cY3]
  have hspan : Submodule.span (ZMod 2) {example1cY1, example1cY2, example1cY3, example1cY4} =
      Submodule.span (ZMod 2) {example1cY1, example1cY2, example1cY3} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono fun x hx ↦ ?_)
    · rintro x (rfl | rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · rw [← example1cY1_add_example1cY2_add_example1cY3]
        exact add_mem (add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
          (Submodule.subset_span (by simp))
    · rcases hx with rfl | rfl | rfl <;> simp
  have hrange : Set.range B.row = {example1cY1, example1cY2, example1cY3} := range_fin_three B.row
  rw [projDualSet_example1cMatrix, hspan, ← hrange,
    finrank_span_eq_card (li_of_vecMul (G := B) (by decide)), Fintype.card_fin]

/-- Explicit row-span presentation of `codeHyperplane example1cMatrix example1cY1` as
`⟨v_2 + v_5, v_3 + v_5, v_1, v_4⟩`. -/
theorem codeHyperplane_example1cMatrix_example1cY1 :
    codeHyperplane example1cMatrix example1cY1 =
      Submodule.span (ZMod 2) {example1cMatrix.row 1 + example1cMatrix.row 4,
        example1cMatrix.row 2 + example1cMatrix.row 4,
        example1cMatrix.row 0, example1cMatrix.row 3} := by
  let A : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
    Matrix.of ![![0, 1, 0, 0, 1], ![0, 0, 1, 0, 1], ![1, 0, 0, 0, 0], ![0, 0, 0, 1, 0]]
  rw [codeHyperplane_eq_span_four hli_1c hy1_1c A (li_of_vecMul (by decide)) (by decide)]
  simp [A, vecMul_fin5]

/-- Explicit row-span presentation of `codeHyperplane example1cMatrix example1cY2` as
`⟨v_2 + v_5, v_3 + v_5, v_1, v_1 + v_2 + v_4⟩`. -/
theorem codeHyperplane_example1cMatrix_example1cY2 :
    codeHyperplane example1cMatrix example1cY2 =
      Submodule.span (ZMod 2) {example1cMatrix.row 1 + example1cMatrix.row 4,
        example1cMatrix.row 2 + example1cMatrix.row 4, example1cMatrix.row 0,
        example1cMatrix.row 0 + example1cMatrix.row 1 + example1cMatrix.row 3} := by
  let A : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
    Matrix.of ![![0, 1, 0, 0, 1], ![0, 0, 1, 0, 1], ![1, 0, 0, 0, 0], ![1, 1, 0, 1, 0]]
  rw [codeHyperplane_eq_span_four hli_1c hy2_1c A (li_of_vecMul (by decide)) (by decide)]
  simp [A, vecMul_fin5]

/-- Explicit row-span presentation of `codeHyperplane example1cMatrix example1cY3` as
`⟨v_2 + v_5, v_3 + v_5, v_4, v_1 + v_2 + v_4⟩`. -/
theorem codeHyperplane_example1cMatrix_example1cY3 :
    codeHyperplane example1cMatrix example1cY3 =
      Submodule.span (ZMod 2) {example1cMatrix.row 1 + example1cMatrix.row 4,
        example1cMatrix.row 2 + example1cMatrix.row 4, example1cMatrix.row 3,
        example1cMatrix.row 0 + example1cMatrix.row 1 + example1cMatrix.row 3} := by
  let A : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
    Matrix.of ![![0, 1, 0, 0, 1], ![0, 0, 1, 0, 1], ![0, 0, 0, 1, 0], ![1, 1, 0, 1, 0]]
  rw [codeHyperplane_eq_span_four hli_1c hy3_1c A (li_of_vecMul (by decide)) (by decide)]
  simp [A, vecMul_fin5]

/-- Explicit row-span presentation of `codeHyperplane example1cMatrix example1cY4` as
`⟨v_2 + v_5, v_3 + v_5, v_1 + v_5, v_4 + v_5⟩`. -/
theorem codeHyperplane_example1cMatrix_example1cY4 :
    codeHyperplane example1cMatrix example1cY4 =
      Submodule.span (ZMod 2) {example1cMatrix.row 1 + example1cMatrix.row 4,
        example1cMatrix.row 2 + example1cMatrix.row 4,
        example1cMatrix.row 0 + example1cMatrix.row 4,
        example1cMatrix.row 3 + example1cMatrix.row 4} := by
  let A : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
    Matrix.of ![![0, 1, 0, 0, 1], ![0, 0, 1, 0, 1], ![1, 0, 0, 0, 1], ![0, 0, 0, 1, 1]]
  rw [codeHyperplane_eq_span_four hli_1c hy4_1c A (li_of_vecMul (by decide)) (by decide)]
  simp [A, vecMul_fin5]

/-- First $4$-dimensional projective hyperplane subcode of `example1cCode`. -/
noncomputable def example1cSubcode1 : Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2) :=
  mkHyperplaneSubcode example1cMatrix hli_1c example1cY1 hy1_1c

/-- Second $4$-dimensional projective hyperplane subcode of `example1cCode`. -/
noncomputable def example1cSubcode2 : Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2) :=
  mkHyperplaneSubcode example1cMatrix hli_1c example1cY2 hy2_1c

/-- Third $4$-dimensional projective hyperplane subcode of `example1cCode`. -/
noncomputable def example1cSubcode3 : Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2) :=
  mkHyperplaneSubcode example1cMatrix hli_1c example1cY3 hy3_1c

/-- Fourth $4$-dimensional projective hyperplane subcode of `example1cCode`. -/
noncomputable def example1cSubcode4 : Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2) :=
  mkHyperplaneSubcode example1cMatrix hli_1c example1cY4 hy4_1c

@[simp, grind =]
theorem submodule_example1cSubcode1 :
    example1cSubcode1.submodule = codeHyperplane example1cMatrix example1cY1 := by rfl

@[simp, grind =]
theorem submodule_example1cSubcode2 :
    example1cSubcode2.submodule = codeHyperplane example1cMatrix example1cY2 := by rfl

@[simp, grind =]
theorem submodule_example1cSubcode3 :
    example1cSubcode3.submodule = codeHyperplane example1cMatrix example1cY3 := by rfl

@[simp, grind =]
theorem submodule_example1cSubcode4 :
    example1cSubcode4.submodule = codeHyperplane example1cMatrix example1cY4 := by rfl

private lemma codeHyperplane_example1c_ne {y₁ y₂ : Fin 5 → ZMod 2}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hne : y₁ ≠ y₂) :
    codeHyperplane example1cMatrix y₁ ≠ codeHyperplane example1cMatrix y₂ :=
  fun h ↦ hne (codeHyperplane_zmod2_injOn hli_1c hy₁ hy₂ h)

/-- Over $\mathbb{F}_2$, the four distinct dual vectors `example1cY1`–`example1cY4` determine four
pairwise distinct $4$-dimensional projective hyperplane subcodes of `example1cCode`. -/
theorem pairwise_ne_codeHyperplane_example1cMatrix :
    List.Pairwise (· ≠ ·)
      [codeHyperplane example1cMatrix example1cY1, codeHyperplane example1cMatrix example1cY2,
        codeHyperplane example1cMatrix example1cY3,
        codeHyperplane example1cMatrix example1cY4] := by
  have hmem : ∀ y ∈ [example1cY1, example1cY2, example1cY3, example1cY4], y ≠ 0 := by decide
  have hpair : List.Pairwise (· ≠ ·) [example1cY1, example1cY2, example1cY3, example1cY4] := by
    decide
  have hsub : List.Pairwise (fun a b ↦ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b)
      [example1cY1, example1cY2, example1cY3, example1cY4] :=
    List.pairwise_iff_forall_sublist.mpr fun {a b} hsubl ↦
      ⟨hmem a (hsubl.subset (by simp)), hmem b (hsubl.subset (by simp)),
        List.pairwise_iff_forall_sublist.mp hpair hsubl⟩
  exact hsub.map (codeHyperplane example1cMatrix) fun {a b} ⟨ha, hb, hab⟩ ↦
    codeHyperplane_example1c_ne ha hb hab

/-- The fourth projective hyperplane subcode `codeHyperplane example1cMatrix example1cY4` is
distinct from each of `C(y_1)`, `C(y_2)`, and `C(y_3)`. -/
theorem codeHyperplane_example1cY4_notMem_three :
    codeHyperplane example1cMatrix example1cY4 ∉
      ({codeHyperplane example1cMatrix example1cY1, codeHyperplane example1cMatrix example1cY2,
        codeHyperplane example1cMatrix example1cY3} : Set (LinearCode (ZMod 2) (Fin 10))) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨codeHyperplane_example1c_ne hy4_1c hy1_1c (by decide),
    codeHyperplane_example1c_ne hy4_1c hy2_1c (by decide),
    codeHyperplane_example1c_ne hy4_1c hy3_1c (by decide)⟩

/-- The restricted projective top `projTopSet (ZMod 2) 10 4 example1cCode.submodule` consists of
the four hyperplane subcodes `example1cSubcode1`–`example1cSubcode4`. -/
theorem projTopSet_example1cCode :
    projTopSet (ZMod 2) 10 4 example1cCode.submodule =
      {example1cSubcode1, example1cSubcode2, example1cSubcode3, example1cSubcode4} := by
  ext K
  rw [mem_projTopSet_iff_exists_codeHyperplane example1cCode_mem_projCodes
    isGeneratorMatrix_example1cCode, projDualSet_example1cMatrix]
  simp [Grassmannian.ext_iff]

/-- The fourth hyperplane subcode `example1cSubcode4` belongs to
`projTopSet (ZMod 2) 10 4 example1cCode.submodule` and is distinct from `example1cSubcode1`,
`example1cSubcode2`, and `example1cSubcode3`. -/
theorem example1cSubcode4_mem_projTopSet_and_notMem_three :
    example1cSubcode4 ∈ projTopSet (ZMod 2) 10 4 example1cCode.submodule ∧
      example1cSubcode4 ∉ ({example1cSubcode1, example1cSubcode2, example1cSubcode3} :
        Set (Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2))) := by
  refine ⟨by rw [projTopSet_example1cCode]; simp,
    fun h ↦ codeHyperplane_example1cY4_notMem_three ?_⟩
  rcases h with h | h | h
  · exact Set.mem_insert_iff.mpr (Or.inl (by simpa using congr_arg Grassmannian.submodule h))
  · exact Set.mem_insert_of_mem _
      (Set.mem_insert_iff.mpr (Or.inl (by simpa using congr_arg Grassmannian.submodule h)))
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_singleton_iff.mpr (by simpa using congr_arg Grassmannian.submodule h)))

/-- The restricted projective top `projTopSet (ZMod 2) 10 4 example1cCode.submodule` has
cardinality $4$. -/
theorem natCard_projTopSet_example1cCode :
    Nat.card (projTopSet (ZMod 2) 10 4 example1cCode.submodule) = 4 := by
  rw [projTopSet_example1cCode]
  let g : Fin 4 → ({example1cSubcode1, example1cSubcode2, example1cSubcode3, example1cSubcode4} :
      Set (Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2))) :=
    fun i ↦ ⟨![example1cSubcode1, example1cSubcode2, example1cSubcode3, example1cSubcode4] i,
      by fin_cases i <;> simp⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hsub := congr_arg (fun z ↦ z.1.submodule) hij
    let sc := ![example1cSubcode1, example1cSubcode2, example1cSubcode3, example1cSubcode4]
    let yv := ![example1cY1, example1cY2, example1cY3, example1cY4]
    have hys : ∀ r : Fin 4, (sc r).submodule = codeHyperplane example1cMatrix (yv r) :=
      fun r ↦ by fin_cases r <;> rfl
    have hynz : ∀ r : Fin 4, yv r ≠ 0 := by decide
    have hy_eq := codeHyperplane_zmod2_injOn hli_1c (hynz i) (hynz j)
      ((hys i).symm.trans (hsub.trans (hys j)))
    exact (by decide : Function.Injective yv) hy_eq
  have hbij : Function.Bijective g := ⟨hinj, fun ⟨K, hK⟩ ↦ by
    rcases hK with rfl | rfl | rfl | rfl <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_fin]

/-- For every $5$-dimensional subspace `U' ≠ example1cCode`, the restricted top of `example1cCode`
is not contained in `projTopSet (ZMod 2) 10 4 U'.submodule`. -/
theorem not_projTopSet_example1cCode_subset_projTopSet_of_ne
    {U' : Grassmannian (ZMod 2) 5 (Fin 10 → ZMod 2)} (hne : example1cCode ≠ U') :
    ¬ (projTopSet (ZMod 2) 10 4 example1cCode.submodule ⊆
        projTopSet (ZMod 2) 10 4 U'.submodule) := by
  intro hsub
  have h1 : example1cSubcode1 ∈ projTopSet (ZMod 2) 10 4 example1cCode.submodule := by
    rw [projTopSet_example1cCode]; simp
  have h2 : example1cSubcode2 ∈ projTopSet (ZMod 2) 10 4 example1cCode.submodule := by
    rw [projTopSet_example1cCode]; simp
  have hne12 : example1cSubcode1 ≠ example1cSubcode2 := fun h ↦
    codeHyperplane_example1c_ne hy1_1c hy2_1c (by decide) (congr_arg Grassmannian.submodule h)
  exact hne12 ((subsingleton_topSet_inter_topSet hne)
    ⟨projTopSet_subset_topSet h1, projTopSet_subset_topSet (hsub h1)⟩
    ⟨projTopSet_subset_topSet h2, projTopSet_subset_topSet (hsub h2)⟩)

/-- The common intersection over `projDualSet example1cMatrix` has dimension $2$. -/
theorem finrank_biInf_codeHyperplane_example1cMatrix :
    Module.finrank (ZMod 2)
      ↥(⨅ y ∈ projDualSet example1cMatrix, codeHyperplane example1cMatrix y) = 2 :=
  finrank_biInf_of_finrank_span isGeneratorMatrix_example1cCode
    (by rw [projDualSet_example1cMatrix]; exact ⟨example1cY1, by simp⟩)
    finrank_span_projDualSet_example1cMatrix

/-- The common intersection over `projDualSet example1cMatrix` equals `⟨v_2 + v_5, v_3 + v_5⟩`. -/
theorem biInf_codeHyperplane_example1cMatrix :
    (⨅ y ∈ projDualSet example1cMatrix, codeHyperplane example1cMatrix y) =
      Submodule.span (ZMod 2) {example1cMatrix.row 1 + example1cMatrix.row 4,
        example1cMatrix.row 2 + example1cMatrix.row 4} := by
  let A : Matrix (Fin 2) (Fin 5) (ZMod 2) := Matrix.of ![![0, 1, 0, 0, 1], ![0, 0, 1, 0, 1]]
  have hgen : IsGeneratorMatrix
      (⨅ y ∈ projDualSet example1cMatrix, codeHyperplane example1cMatrix y)
      (A * example1cMatrix) := by
    refine isGeneratorMatrix_biInf_mul hli_1c (li_of_vecMul (by decide))
      finrank_biInf_codeHyperplane_example1cMatrix ?_
    rw [projDualSet_example1cMatrix]; rintro y (rfl | rfl | rfl | rfl) <;> decide
  rw [← (isGeneratorMatrix_def _ _).mp hgen, Matrix.generatedBy_eq_span_rows, range_fin_two]
  simp [A, vecMul_fin5]

/-- Because `⨅ y ∈ projDualSet example1cMatrix, codeHyperplane ...` has dimension $2$, no
$3$-dimensional subspace `S` has `projTopSet (ZMod 2) 10 4 example1cCode.submodule` contained in
`projStarSet (ZMod 2) 10 4 S.submodule`. -/
theorem not_projTopSet_example1cCode_subset_projStarSet
    (S : Grassmannian (ZMod 2) 3 (Fin 10 → ZMod 2)) :
    ¬ (projTopSet (ZMod 2) 10 4 example1cCode.submodule ⊆
        projStarSet (ZMod 2) 10 4 S.submodule) := by
  intro hsub
  have hYne : (projDualSet example1cMatrix).Nonempty := by
    rw [projDualSet_example1cMatrix]; exact ⟨example1cY1, by simp⟩
  have hfdI : FiniteDimensional (ZMod 2)
      ↥(⨅ y ∈ projDualSet example1cMatrix, codeHyperplane example1cMatrix y) :=
    Submodule.finiteDimensional_of_le (biInf_codeHyperplane_le isGeneratorMatrix_example1cCode hYne)
  have hS_le :
      S.submodule ≤ ⨅ y ∈ projDualSet example1cMatrix, codeHyperplane example1cMatrix y := by
    rw [iInf_codeHyperplane_eq_iInf_projTopSet example1cCode_mem_projCodes
      isGeneratorMatrix_example1cCode]
    exact le_iInf₂ fun K hK ↦ (mem_projStarSet_iff.mp (hsub hK)).1
  have hle := Submodule.finrank_mono hS_le
  rw [S.finrank_submodule, finrank_biInf_codeHyperplane_example1cMatrix] at hle
  omega

/-- The restricted top `projTopSet (ZMod 2) 10 4 example1cCode.submodule` is not contained in any
Grassmann line of $\mathrm{Gr}_{\mathbb{F}_2}(4, \mathbb{F}_2^{10})$. -/
theorem not_exists_isLine_projTopSet_example1cCode :
    ¬ ∃ L : Set (Grassmannian (ZMod 2) 4 (Fin 10 → ZMod 2)),
        IsLine L ∧ projTopSet (ZMod 2) 10 4 example1cCode.submodule ⊆ L := by
  rw [exists_isLine_projTopSet_subset_iff (by decide : 1 < 4) example1cCode_mem_projCodes
    isGeneratorMatrix_example1cCode, finrank_span_projDualSet_example1cMatrix]
  omega

/-- The restricted top `projTopSet (ZMod 2) 10 4 example1cCode.submodule` is a top of
$\Pi[10, 4]_2$. -/
theorem isProjTop_example1cCode :
    IsProjTop (ZMod 2) 10 4 (projTopSet (ZMod 2) 10 4 example1cCode.submodule) :=
  (isProjTop_projTopSet_iff_not_exists_isLine_or (by decide : 1 < 4) (by decide : 4 < 10 - 1)
    example1cCode_mem_projCodes isGeneratorMatrix_example1cCode).mpr
    (Or.inl not_exists_isLine_projTopSet_example1cCode)

/-- The restricted top `projTopSet (ZMod 2) 10 4 example1cCode.submodule` is not a star of
$\Pi[10, 4]_2$. -/
theorem not_isProjStar_example1cCode :
    ¬ IsProjStar (ZMod 2) 10 4 (projTopSet (ZMod 2) 10 4 example1cCode.submodule) := by
  intro hstar
  obtain ⟨⟨S, hS⟩, -⟩ := isProjStar_iff.mp hstar
  exact not_projTopSet_example1cCode_subset_projStarSet S hS.le

end Example1c

end Papers.arxiv_2509_17958
