module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Jianzhou Liu, Wenlong Zeng, "The
   Schur complements for $SDD_{1}$ matrices and their application to linear complementarity
   problems", arXiv:2504.14308, https://arxiv.org/abs/2504.14308. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14308.SchurComplement

/-!
# Determinant Bounds for $\mathrm{SDD}_1$ Matrices

This module formalizes Section 6 (`\label{section.6}`) of Yang Hu, Jianzhou Liu, and Wenlong Zeng,
*The Schur complements for $SDD_1$ matrices and their application to linear complementarity
problems* (`arXiv:2504.14308v1`), establishing determinant upper and lower bounds for
$\mathrm{SDD}_1$ matrices and proving that the Schur-complement bounds in $D_1$-ordering refine
the classical Huang–Liu bounds:

1. **Huang–Liu determinant bounds**: `huangTheta`, `huangWeight`, `huangLowerFactor`,
   `huangUpperFactor`, and `prod_huangLowerFactor_le_norm_det_le_prod_huangUpperFactor`
   (Lemma 6.1, `\label{Lemma 4.1}`).
2. **$D_1$-ordering of row indices**: `IsD1Ordering` (`\label{eq 4.2}`) and
   `exists_perm_isD1Ordering`.
3. **Schur-complement determinant bounds in $D_1$-ordering**: `sdd1DetWeight`,
   `sdd1DetLowerFactor`, `sdd1DetUpperFactor`,
   `prod_sdd1DetLowerFactor_le_norm_det_le_prod_sdd1DetUpperFactor` (Theorem 6.1,
   `\label{Theorem modify1}`), and strict positivity of every lower-bound factor
   `sdd1DomMargin_le_sdd1DetLowerFactor` and `prod_sdd1DetLowerFactor_pos` (Remark 7).
4. **Comparison with Huang–Liu bounds and numerical illustrations**:
   `huangLowerFactor_le_sdd1DetLowerFactor`, `sdd1DetUpperFactor_le_huangUpperFactor`,
   `prod_huangLowerFactor_le_prod_sdd1DetLowerFactor`,
   `prod_sdd1DetUpperFactor_le_prod_huangUpperFactor`, and
   `sdd1Det_bounds_refines_huang_bounds` (Theorem 6.2), together with strict two-sided refinement
   on `section6DecimalExampleMatrix` (`section6DecimalExample_bounds`, Example 5) and positivity
   vs. vanishing lower bound plus exact upper bounds on `example4Matrix`
   (`example4_huang_vanishes_sdd1Det_pos` and `example4_upper_bounds`, Example 6,
   `\label{example4}`).

## Main declarations

* `huangTheta`, `huangTheta_pos`, `huangTheta_le_one`, `huangWeight`, `huangWeight_pos`,
  `huangLowerFactor`, `huangUpperFactor`,
  `prod_huangLowerFactor_le_norm_det_le_prod_huangUpperFactor`.
* `IsD1Ordering`, `isD1Ordering_def`, `exists_perm_isD1Ordering`.
* `sdd1DetWeight`, `sdd1DetLowerFactor`, `sdd1DetUpperFactor`,
  `prod_sdd1DetLowerFactor_le_norm_det_le_prod_sdd1DetUpperFactor`,
  `sdd1DomMargin_le_sdd1DetLowerFactor`, `prod_sdd1DetLowerFactor_pos`.
* `huangLowerFactor_le_sdd1DetLowerFactor`, `sdd1DetUpperFactor_le_huangUpperFactor`,
  `prod_huangLowerFactor_le_prod_sdd1DetLowerFactor`,
  `prod_sdd1DetUpperFactor_le_prod_huangUpperFactor`,
  `sdd1Det_bounds_refines_huang_bounds`.
* `section6DecimalExampleMatrix`, `section6DecimalExample_bounds`,
  `example4Matrix`, `example4_huang_vanishes_sdd1Det_pos`, `example4_upper_bounds`.

## Source correspondence

Corresponds to `SDD1_matrices_and_prior_construction_of_Schur_complements.tex`
(`arXiv:2504.14308v1`), Section 6 (`\label{section.6}`, lines 1536–1786):
* Lemma 6.1 (`\label{Lemma 4.1}`, `\label{eq 4.1}`, lines 1546–1563): `huangTheta`,
  `huangTheta_pos`, `huangWeight`, `huangLowerFactor`, `huangUpperFactor`,
  `prod_huangLowerFactor_le_norm_det_le_prod_huangUpperFactor`.
* `\label{eq 4.2}` (lines 1567–1571): `IsD1Ordering`, `exists_perm_isD1Ordering`.
* Theorem 6.1 (`\label{Theorem modify1}`, `\label{eq 4.3}`, lines 1583–1642): `sdd1DetWeight`,
  `sdd1DetLowerFactor`, `sdd1DetUpperFactor`,
  `prod_sdd1DetLowerFactor_le_norm_det_le_prod_sdd1DetUpperFactor`.
* Theorem 6.2 (lines 1668–1693): `huangLowerFactor_le_sdd1DetLowerFactor`,
  `sdd1DetUpperFactor_le_huangUpperFactor`,
  `prod_huangLowerFactor_le_prod_sdd1DetLowerFactor`,
  `prod_sdd1DetUpperFactor_le_prod_huangUpperFactor`,
  `sdd1Det_bounds_refines_huang_bounds`.
* Example 5 (lines 1698–1720):
  `section6DecimalExampleMatrix` and `section6DecimalExample_bounds` (under `\ref{eq 4.1}` with
  $\theta = 9 / 20$, the exact Huang–Liu products evaluate to $19683 / 265625 \approx 0.0741$ and
  $299306259 / 2125000 \approx 140.8500$, while the Schur-complement bounds evaluate to
  $5924583 / 781250 \approx 7.5835$ and $78877071 / 1562500 \approx 50.4813$).
* Example 6 (`\label{example4}`, lines 1726–1757): `example4Matrix`,
  `example4_huang_vanishes_sdd1Det_pos`, and `example4_upper_bounds` (under `\ref{eq 4.1}` with
  $\theta = 1 / 6$, the exact Huang–Liu upper product evaluates to $1350$, while the
  Schur-complement bounds evaluate to $200 / 3 \approx 66.7$ and $2450 / 3 \approx 816.7$).
* Remark 7 (lines 1779–1785): `sdd1DomMargin_le_sdd1DetLowerFactor`,
  `prod_sdd1DetLowerFactor_pos`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2504_14308

/-! ### 1. Backward Schur elimination helpers -/

section BackwardSchur

private def tailSet {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ i < j

private lemma mem_tailSet {n : ℕ} {i j : Fin n} : j ∈ tailSet i ↔ i < j := by
  simp [tailSet]

private lemma notMem_tailSet_self {n : ℕ} (i : Fin n) : i ∉ tailSet i := by
  simp [tailSet]

private lemma tailSet_subset_erase {n : ℕ} (i : Fin n) : tailSet i ⊆ Finset.univ.erase i := by
  intro j hj
  exact Finset.mem_erase.mpr ⟨(mem_tailSet.mp hj).ne', Finset.mem_univ j⟩

private lemma tailSet_zero_compl (n : ℕ) :
    (tailSet (0 : Fin (n + 1)))ᶜ = {(0 : Fin (n + 1))} := by
  ext j
  simp [tailSet, Fin.pos_iff_ne_zero]

private def tailZeroEquiv (n : ℕ) : Fin n ≃ ↥(tailSet (0 : Fin (n + 1))) where
  toFun k := ⟨k.succ, mem_tailSet.mpr (Fin.succ_pos k)⟩
  invFun u := u.1.pred (Fin.ne_of_gt (mem_tailSet.mp u.2))
  left_inv k := Fin.pred_succ k
  right_inv u := Subtype.ext (Fin.succ_pred u.1 (Fin.ne_of_gt (mem_tailSet.mp u.2)))

private lemma map_succ_tailSet {n : ℕ} (k : Fin n) :
    (tailSet k).map ⟨Fin.succ, Fin.succ_injective n⟩ = tailSet k.succ := by
  ext j
  simp only [mem_tailSet, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, hka, rfl⟩
    exact Fin.succ_lt_succ_iff.mpr hka
  · intro hj
    have hj0 : j ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le k.succ) hj)
    refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
    rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
    exact hj

private noncomputable def subtypeMapEquiv {ι κ : Type*}
    (f : κ ↪ ι) (S : Finset κ) : ↥S ≃ ↥(S.map f) where
  toFun u := ⟨f u.1, Finset.mem_map_of_mem f u.2⟩
  invFun v := ⟨(Finset.mem_map.mp v.2).choose, (Finset.mem_map.mp v.2).choose_spec.1⟩
  left_inv u := by
    apply Subtype.ext
    exact f.injective (Finset.mem_map.mp (Finset.mem_map_of_mem f u.2)).choose_spec.2
  right_inv v := by
    apply Subtype.ext
    exact (Finset.mem_map.mp v.2).choose_spec.2

private lemma subsetSchur_submatrix_emb {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommRing R] (A : Matrix ι ι R) (f : κ ↪ ι)
    (S : Finset κ) (k : κ) (hk : k ∉ S) :
    (subsetSchur (A.submatrix f f) S)
        ⟨k, Finset.mem_compl.mpr hk⟩ ⟨k, Finset.mem_compl.mpr hk⟩ =
      (subsetSchur A (S.map f))
        ⟨f k, Finset.mem_compl.mpr (by simpa using hk)⟩
        ⟨f k, Finset.mem_compl.mpr (by simpa using hk)⟩ := by
  let eS := subtypeMapEquiv f S
  have hB : submatrixBlock (A.submatrix f f) S S =
      (submatrixBlock A (S.map f) (S.map f)).submatrix eS eS := by
    ext i j
    rfl
  have hBinv : (submatrixBlock (A.submatrix f f) S S)⁻¹ =
      ((submatrixBlock A (S.map f) (S.map f))⁻¹).submatrix eS eS := by
    rw [hB, inv_submatrix_equiv]
  simp only [subsetSchur_apply, submatrix_apply, submatrixBlock_apply, hBinv,
    Matrix.mul_apply, Finset.sum_mul]
  congr 1
  rw [← eS.sum_comp]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← eS.sum_comp]
  rfl

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hta0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hta0 ((hf0 a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma subsetSchur_apply_of_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) {S₁ S₂ : Finset ι} (hS : S₁ = S₂) (x : ι) (hx₁ : x ∉ S₁) (hx₂ : x ∉ S₂) :
    subsetSchur A S₁ ⟨x, Finset.mem_compl.mpr hx₁⟩ ⟨x, Finset.mem_compl.mpr hx₁⟩ =
      subsetSchur A S₂ ⟨x, Finset.mem_compl.mpr hx₂⟩ ⟨x, Finset.mem_compl.mpr hx₂⟩ := by
  subst hS
  rfl

private theorem det_eq_prod_subsetSchur_tailSet {n : ℕ} {K : Type*} [NormedField K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsHMatrix) :
    A.det = ∏ i : Fin n,
      subsetSchur A (tailSet i)
        ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
        ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩ := by
  induction n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n ih =>
    let α₀ : Finset (Fin (n + 1)) := tailSet 0
    have hα₀ : IsUnit (submatrixBlock A α₀ α₀) :=
      (hA.submatrix_of_injective Subtype.val_injective).isUnit
    have hdet_split : A.det = (submatrixBlock A α₀ α₀).det * (subsetSchur A α₀).det :=
      det_eq_det_submatrixBlock_mul_det_subsetSchur hα₀
    have hsub_eq : (submatrixBlock A α₀ α₀).submatrix (tailZeroEquiv n) (tailZeroEquiv n) =
        A.submatrix Fin.succ Fin.succ := by
      ext i j
      simp [submatrixBlock_apply, tailZeroEquiv]
    have hsub_det : (submatrixBlock A α₀ α₀).det = (A.submatrix Fin.succ Fin.succ).det := by
      rw [← hsub_eq, det_submatrix_equiv_self]
    let t₀ : ↥(α₀ᶜ) := ⟨0, Finset.mem_compl.mpr (notMem_tailSet_self 0)⟩
    have hunique : ∀ u : ↥(α₀ᶜ), u = t₀ := fun u ↦ by
      have hu : u.1 ∈ ({(0 : Fin (n + 1))} : Finset (Fin (n + 1))) :=
        tailSet_zero_compl n ▸ u.2
      exact Subtype.ext (Finset.mem_singleton.mp hu)
    have instUniq : Unique ↥(α₀ᶜ) := ⟨⟨t₀⟩, hunique⟩
    have hschur_det : (subsetSchur A α₀).det = subsetSchur A α₀ t₀ t₀ := by
      rw [@Matrix.det_unique _ _ _ instUniq]
      exact congrArg₂ (subsetSchur A α₀) (hunique default) (hunique default)
    have hH_succ : (A.submatrix Fin.succ Fin.succ).IsHMatrix :=
      hA.submatrix_of_injective (Fin.succ_injective n)
    rw [hdet_split, hsub_det, hschur_det, ih hH_succ, mul_comm, Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hstep := subsetSchur_submatrix_emb A ⟨Fin.succ, Fin.succ_injective n⟩
      (tailSet k) k (notMem_tailSet_self k)
    simp only [Function.Embedding.coeFn_mk] at hstep
    exact hstep.trans (subsetSchur_apply_of_eq A (map_succ_tailSet k) k.succ
      ((map_succ_tailSet k) ▸ (notMem_tailSet_self k.succ))
      (notMem_tailSet_self k.succ))

private lemma norm_sub_entry_le_subsetOffDiagRowSum {n : ℕ} {K : Type*}
    [SeminormedAddCommGroup K] (A : Matrix (Fin n) (Fin n) K) (i : Fin n)
    (w : ↥(tailSet i)) :
    ‖A w.1 i‖ ≤ subsetOffDiagRowSum A ((tailSet i)ᶜ) w.1 := by
  rw [subsetOffDiagRowSum_def]
  have hi_mem : i ∈ ((tailSet i)ᶜ).erase w.1 :=
    Finset.mem_erase.mpr ⟨(mem_tailSet.mp w.2).ne,
      Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hi_mem

private lemma schurDelta_tailSet_diag_le {n : ℕ} {K : Type*} [SeminormedAddCommGroup K]
    (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (c : Fin n → ℝ)
    (hc : ∀ v : ↥(tailSet i),
      (((submatrixBlock A (tailSet i) (tailSet i)).comparisonMatrix)⁻¹ *ᵥ
        fun w : ↥(tailSet i) ↦ ‖A w.1 i‖) v ≤ c v.1) :
    schurDelta A (tailSet i)
      ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
      ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩ ≤
    ∑ j ∈ tailSet i, ‖A i j‖ * c j := by
  rw [schurDelta_apply, ← Finset.sum_coe_sort (tailSet i) (fun j ↦ ‖A i j‖ * c j)]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hmv : (((submatrixBlock A (tailSet i) (tailSet i)).comparisonMatrix)⁻¹ *ᵥ
      fun w : ↥(tailSet i) ↦ ‖A w.1 i‖) v =
      ∑ w : ↥(tailSet i),
        ((submatrixBlock A (tailSet i) (tailSet i)).comparisonMatrix)⁻¹ v w * ‖A w.1 i‖ := rfl
  rw [← Finset.mul_sum, ← hmv]
  exact mul_le_mul_of_nonneg_left (hc v) (norm_nonneg (A i v.1))

private lemma norm_subsetSchur_tailSet_diag_between {n : ℕ} {K : Type*} [NormedField K]
    {A : Matrix (Fin n) (Fin n) K} (hH : A.IsHMatrix) (i : Fin n) {B : ℝ}
    (hdelta : schurDelta A (tailSet i)
      ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
      ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩ ≤ B) :
    ‖A i i‖ - B ≤
      ‖subsetSchur A (tailSet i)
        ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
        ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩‖ ∧
    ‖subsetSchur A (tailSet i)
        ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
        ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩‖ ≤
      ‖A i i‖ + B := by
  have hH_tail : (submatrixBlock A (tailSet i) (tailSet i)).IsHMatrix :=
    hH.submatrix_of_injective Subtype.val_injective
  let t : ↥((tailSet i)ᶜ) := ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
  refine ⟨?_, ?_⟩
  · linarith [sub_schurDelta_le_norm_subsetSchur hH_tail t t]
  · linarith [norm_subsetSchur_le_add_schurDelta hH_tail t t]

end BackwardSchur

/-! ### 2. Lemma 6.1: Huang–Liu determinant bounds for $\mathrm{SDD}_1$ matrices -/

section HuangBounds

variable {n : ℕ} {K : Type*}

/-- The Huang–Liu scaling parameter
$\theta = \min_{j \in N_1(A)} (|a_{jj}| - P_j(A)) / R^{N_2(A)}_j(A)$
(defaulting to `1` when $N_1(A) = \emptyset$). -/
noncomputable def huangTheta [Norm K] (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  if hN1 : (nondomRowSet A).Nonempty then
    (nondomRowSet A).inf' hN1 fun j ↦
      sdd1DomMargin A j / subsetOffDiagRowSum A (domRowSet A) j
  else 1

/-- Definitional expansion of `huangTheta`. -/
theorem huangTheta_def [Norm K] (A : Matrix (Fin n) (Fin n) K) :
    huangTheta A =
      if hN1 : (nondomRowSet A).Nonempty then
        (nondomRowSet A).inf' hN1 fun j ↦
          sdd1DomMargin A j / subsetOffDiagRowSum A (domRowSet A) j
      else 1 := rfl

/-- For every $\mathrm{SDD}_1$ matrix `A`, `0 < huangTheta A`. -/
theorem huangTheta_pos [SeminormedAddCommGroup K] {A : Matrix (Fin n) (Fin n) K}
    (hA : IsSDD1 A) : 0 < huangTheta A := by
  rw [huangTheta_def]
  split_ifs with hN1
  · exact (Finset.lt_inf'_iff hN1).mpr fun j hj ↦
      sdd1DomMargin_div_subsetOffDiagRowSum_domRowSet_pos_of_isSDD1 hA hj
  · exact zero_lt_one

/-- For every $\mathrm{SDD}_1$ matrix `A`, `huangTheta A ≤ 1`. -/
theorem huangTheta_le_one [SeminormedAddCommGroup K] {A : Matrix (Fin n) (Fin n) K}
    (hA : IsSDD1 A) : huangTheta A ≤ 1 := by
  rw [huangTheta_def]
  split_ifs with hN1
  · obtain ⟨j₀, hj₀⟩ := hN1
    exact (Finset.inf'_le _ hj₀).trans
      (sdd1DomMargin_div_subsetOffDiagRowSum_domRowSet_le_one_of_isSDD1 hA hj₀)
  · exact le_rfl

/-- The Huang–Liu row weight $x_i$: `1` for $i \in N_1(A)$ and
$\theta + R_i(A) / \|A_{ii}\|$ for $i \in N_2(A)$. -/
noncomputable def huangWeight [Norm K] (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : ℝ :=
  if i ∈ nondomRowSet A then 1 else huangTheta A + A.offDiagRowSum i / ‖A i i‖

/-- Definitional expansion of `huangWeight`. -/
theorem huangWeight_def [Norm K] (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    huangWeight A i =
      if i ∈ nondomRowSet A then 1 else huangTheta A + A.offDiagRowSum i / ‖A i i‖ := rfl

/-- Every Huang–Liu weight `huangWeight A i` of an $\mathrm{SDD}_1$ matrix is strictly
positive. -/
theorem huangWeight_pos [SeminormedAddCommGroup K] {A : Matrix (Fin n) (Fin n) K}
    (hA : IsSDD1 A) (i : Fin n) : 0 < huangWeight A i := by
  rw [huangWeight_def]
  split_ifs with hi
  · exact zero_lt_one
  · exact add_pos_of_pos_of_nonneg (huangTheta_pos hA) (offDiagRowSum_div_norm_diag_nonneg A i)

/-- The $i$-th Huang–Liu lower determinant factor
$l_i = \|A_{ii}\| - \frac{1}{x_i} \sum_{j > i} \|A_{ij}\| x_j$. -/
noncomputable def huangLowerFactor [Norm K] (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : ℝ :=
  ‖A i i‖ - (1 / huangWeight A i) *
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖A i j‖ * huangWeight A j

/-- The $i$-th Huang–Liu upper determinant factor
$u_i = \|A_{ii}\| + \frac{1}{x_i} \sum_{j > i} \|A_{ij}\| x_j$. -/
noncomputable def huangUpperFactor [Norm K] (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : ℝ :=
  ‖A i i‖ + (1 / huangWeight A i) *
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖A i j‖ * huangWeight A j

private lemma huangWeight_le_one_add_huangTheta [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) (j : Fin n) :
    huangWeight A j ≤ 1 + huangTheta A := by
  rw [huangWeight_def]
  split_ifs with hj
  · linarith [huangTheta_pos hA]
  · have hj_dom : j ∈ domRowSet A := notMem_nondomRowSet_iff.mp hj
    linarith [offDiagRowSum_div_norm_diag_lt_one_of_mem_domRowSet hj_dom]

private lemma sum_mul_huangWeight_le_diag_mul [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) (k : Fin n) :
    (∑ j ∈ Finset.univ.erase k, ‖A k j‖ * huangWeight A j) ≤
      ‖A k k‖ * huangWeight A k := by
  by_cases hk : k ∈ nondomRowSet A
  · have hwk : huangWeight A k = 1 := by simp [huangWeight_def, hk]
    have huniv : Finset.univ.erase k =
        (nondomRowSet A).erase k ∪ (domRowSet A).erase k := by
      rw [← Finset.erase_union_distrib, nondomRowSet_union_domRowSet]
    have hdisj : Disjoint ((nondomRowSet A).erase k) ((domRowSet A).erase k) :=
      (disjoint_nondomRowSet_domRowSet A).mono (Finset.erase_subset k _) (Finset.erase_subset k _)
    have hsum1 : (∑ j ∈ (nondomRowSet A).erase k, ‖A k j‖ * huangWeight A j) =
        subsetOffDiagRowSum A (nondomRowSet A) k := by
      rw [subsetOffDiagRowSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [huangWeight_def, (Finset.mem_erase.mp hj).2]
    have hsum2 : (∑ j ∈ (domRowSet A).erase k, ‖A k j‖ * huangWeight A j) =
        huangTheta A * subsetOffDiagRowSum A (domRowSet A) k +
          subsetScaledRowSum A (domRowSet A) k := by
      have hcongr : (∑ j ∈ (domRowSet A).erase k, ‖A k j‖ * huangWeight A j) =
          ∑ j ∈ (domRowSet A).erase k,
            (huangTheta A * ‖A k j‖ + ‖A k j‖ * (A.offDiagRowSum j / ‖A j j‖)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_not : j ∉ nondomRowSet A :=
          Finset.disjoint_left.mp (disjoint_domRowSet_nondomRowSet A)
            (Finset.mem_of_mem_erase hj)
        simp only [huangWeight_def, hj_not, ↓reduceIte]
        ring
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, subsetOffDiagRowSum_def,
        subsetScaledRowSum_def]
    have hr_pos : 0 < subsetOffDiagRowSum A (domRowSet A) k :=
      subsetOffDiagRowSum_domRowSet_pos_of_isSDD1_of_mem_nondomRowSet hA hk
    have htheta_le : huangTheta A * subsetOffDiagRowSum A (domRowSet A) k ≤
        sdd1DomMargin A k := by
      have hle : huangTheta A ≤
          sdd1DomMargin A k / subsetOffDiagRowSum A (domRowSet A) k := by
        have hN1 : (nondomRowSet A).Nonempty := ⟨k, hk⟩
        rw [huangTheta_def, dite_eq_left hN1]
        exact Finset.inf'_le _ hk
      rwa [le_div_iff₀ hr_pos] at hle
    rw [hwk, mul_one, huniv, Finset.sum_union hdisj, hsum1, hsum2]
    have hm := sdd1DomMargin_def A k
    have hp := sdd1RowSum_def A k
    linarith
  · have hk_dom : k ∈ domRowSet A := notMem_nondomRowSet_iff.mp hk
    have hwk : huangWeight A k = huangTheta A + A.offDiagRowSum k / ‖A k k‖ := by
      simp [huangWeight_def, hk]
    have hsum_le : (∑ j ∈ Finset.univ.erase k, ‖A k j‖ * huangWeight A j) ≤
        A.offDiagRowSum k * (1 + huangTheta A) := by
      rw [offDiagRowSum_def, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (huangWeight_le_one_add_huangTheta hA j) (norm_nonneg _)
    have hdiag_pos : 0 < ‖A k k‖ := norm_diag_pos_of_mem_domRowSet hk_dom
    have hdiag_mul : ‖A k k‖ * huangWeight A k =
        ‖A k k‖ * huangTheta A + A.offDiagRowSum k := by
      rw [hwk, mul_add, mul_div_cancel₀ _ hdiag_pos.ne']
    have hoff_lt : A.offDiagRowSum k * huangTheta A ≤ ‖A k k‖ * huangTheta A :=
      mul_le_mul_of_nonneg_right (mem_domRowSet.mp hk_dom).le (huangTheta_pos hA).le
    linarith

private lemma comparisonMatrix_submatrixBlock_mulVec_apply {ι K : Type*} [DecidableEq ι]
    [SeminormedAddCommGroup K] (A : Matrix ι ι K) (α : Finset ι) (y : ↥α → ℝ) (t : ↥α) :
    ((submatrixBlock A α α).comparisonMatrix *ᵥ y) t =
      ‖A t.1 t.1‖ * y t - ∑ u ∈ Finset.univ.erase t, ‖A t.1 u.1‖ * y u := by
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun u ↦ (submatrixBlock A α α).comparisonMatrix t u * y u) (Finset.mem_univ t)).symm
  have herase : (∑ u ∈ Finset.univ.erase t, (submatrixBlock A α α).comparisonMatrix t u * y u) =
      -∑ u ∈ Finset.univ.erase t, ‖A t.1 u.1‖ * y u := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u hu ↦ by
      rw [comparisonMatrix_apply_ne _ (Finset.mem_erase.mp hu).1.symm, submatrixBlock_apply,
        neg_mul]
  change ∑ u, (submatrixBlock A α α).comparisonMatrix t u * y u = _
  rw [hsplit, comparisonMatrix_apply_self, submatrixBlock_apply, herase, sub_eq_add_neg]

private lemma huangLowerFactor_nonneg [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) (i : Fin n) :
    0 ≤ huangLowerFactor A i := by
  have hwi : 0 < huangWeight A i := huangWeight_pos hA i
  have hsub : (∑ j ∈ tailSet i, ‖A i j‖ * huangWeight A j) ≤
      ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * huangWeight A j :=
    Finset.sum_le_sum_of_subset_of_nonneg (tailSet_subset_erase i) fun j _ _ ↦
      mul_nonneg (norm_nonneg _) (huangWeight_pos hA j).le
  have hle : (1 / huangWeight A i) * (∑ j ∈ tailSet i, ‖A i j‖ * huangWeight A j) ≤ ‖A i i‖ := by
    rw [one_div, inv_mul_le_iff₀ hwi, mul_comm]
    exact hsub.trans (sum_mul_huangWeight_le_diag_mul hA i)
  change 0 ≤ ‖A i i‖ - (1 / huangWeight A i) * ∑ j ∈ tailSet i, ‖A i j‖ * huangWeight A j
  linarith

private lemma comparisonMatrix_tailSet_inv_mulVec_le_huangWeight [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) (i : Fin n) (v : ↥(tailSet i)) :
    (((submatrixBlock A (tailSet i) (tailSet i)).comparisonMatrix)⁻¹ *ᵥ
      fun w : ↥(tailSet i) ↦ ‖A w.1 i‖) v ≤
    huangWeight A v.1 / huangWeight A i := by
  let α := tailSet i
  have hH_tail : (submatrixBlock A α α).IsHMatrix :=
    (isHMatrix_of_isSDD1 hA).submatrix_of_injective Subtype.val_injective
  have hwi : 0 < huangWeight A i := huangWeight_pos hA i
  let x : ↥α → ℝ := fun w ↦ ‖A w.1 i‖
  let y : ↥α → ℝ := fun u ↦ huangWeight A u.1 / huangWeight A i
  refine inv_mulVec_le_of_isNonsingularMMatrix_of_le_mulVec hH_tail.isNonsingularMMatrix
    (x := x) (y := y) (fun u ↦ ?_) v
  rw [comparisonMatrix_submatrixBlock_mulVec_apply]
  have hu_ne_i : u.1 ≠ i := (mem_tailSet.mp u.2).ne'
  have hrow_sum : ‖A u.1 i‖ * huangWeight A i +
      ∑ w ∈ Finset.univ.erase u, ‖A u.1 w.1‖ * huangWeight A w.1 ≤
      ‖A u.1 u.1‖ * huangWeight A u.1 := by
    let S : Finset (Fin n) := insert i ((Finset.univ.erase u).image Subtype.val)
    have hS_sub : S ⊆ Finset.univ.erase u.1 := by
      intro k hk
      rcases Finset.mem_insert.mp hk with hki | hk'
      · subst hki
        exact Finset.mem_erase.mpr ⟨hu_ne_i.symm, Finset.mem_univ _⟩
      · rcases Finset.mem_image.mp hk' with ⟨w, hw, rfl⟩
        exact Finset.mem_erase.mpr
          ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hw).1, Finset.mem_univ w.1⟩
    have hi_not_img : i ∉ (Finset.univ.erase u).image Subtype.val := by
      rw [Finset.mem_image]
      rintro ⟨w, _, hwi_eq⟩
      have hw_tail : w.1 ∈ tailSet i := w.2
      rw [hwi_eq] at hw_tail
      exact notMem_tailSet_self i hw_tail
    have hS_sum : (∑ k ∈ S, ‖A u.1 k‖ * huangWeight A k) =
        ‖A u.1 i‖ * huangWeight A i +
          ∑ w ∈ Finset.univ.erase u, ‖A u.1 w.1‖ * huangWeight A w.1 := by
      rw [Finset.sum_insert hi_not_img,
        Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    have hle_full : (∑ k ∈ S, ‖A u.1 k‖ * huangWeight A k) ≤
        ∑ k ∈ Finset.univ.erase u.1, ‖A u.1 k‖ * huangWeight A k :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦
        mul_nonneg (norm_nonneg _) (huangWeight_pos hA k).le
    linarith [sum_mul_huangWeight_le_diag_mul hA u.1]
  have hdiv : x u + ∑ w ∈ Finset.univ.erase u, ‖A u.1 w.1‖ * y w ≤ ‖A u.1 u.1‖ * y u := by
    have h1 : (‖A u.1 i‖ * huangWeight A i +
        ∑ w ∈ Finset.univ.erase u, ‖A u.1 w.1‖ * huangWeight A w.1) / huangWeight A i ≤
        (‖A u.1 u.1‖ * huangWeight A u.1) / huangWeight A i :=
      div_le_div_of_nonneg_right hrow_sum hwi.le
    have h2 : (‖A u.1 i‖ * huangWeight A i +
        ∑ w ∈ Finset.univ.erase u, ‖A u.1 w.1‖ * huangWeight A w.1) / huangWeight A i =
        x u + ∑ w ∈ Finset.univ.erase u, ‖A u.1 w.1‖ * y w := by
      rw [add_div, mul_div_cancel_right₀ _ hwi.ne', Finset.sum_div]
      refine congrArg (x u + ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
      dsimp only [y]
      ring
    have h3 : (‖A u.1 u.1‖ * huangWeight A u.1) / huangWeight A i = ‖A u.1 u.1‖ * y u := by
      dsimp only [y]
      ring
    linarith
  linarith

/-- Huang–Liu determinant bounds for $\mathrm{SDD}_1$ matrices: for any $\mathrm{SDD}_1$ matrix
`A : Matrix (Fin n) (Fin n) K`,
`∏ i, huangLowerFactor A i ≤ ‖A.det‖ ∧ ‖A.det‖ ≤ ∏ i, huangUpperFactor A i`. -/
theorem prod_huangLowerFactor_le_norm_det_le_prod_huangUpperFactor [NormedField K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) :
    (∏ i : Fin n, huangLowerFactor A i) ≤ ‖A.det‖ ∧
      ‖A.det‖ ≤ ∏ i : Fin n, huangUpperFactor A i := by
  have hH : A.IsHMatrix := isHMatrix_of_isSDD1 hA
  have hdet_norm : ‖A.det‖ = ∏ i : Fin n,
      ‖subsetSchur A (tailSet i)
        ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
        ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩‖ := by
    rw [det_eq_prod_subsetSchur_tailSet hH, norm_prod]
  have hfactor : ∀ i : Fin n,
      huangLowerFactor A i ≤
        ‖subsetSchur A (tailSet i)
          ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
          ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩‖ ∧
      ‖subsetSchur A (tailSet i)
          ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
          ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩‖ ≤
        huangUpperFactor A i := fun i ↦ by
    have hdelta := schurDelta_tailSet_diag_le A i (fun j ↦ huangWeight A j / huangWeight A i)
      (comparisonMatrix_tailSet_inv_mulVec_le_huangWeight hA i)
    have hsum_eq : (∑ j ∈ tailSet i, ‖A i j‖ * (huangWeight A j / huangWeight A i)) =
        (1 / huangWeight A i) * ∑ j ∈ tailSet i, ‖A i j‖ * huangWeight A j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum_eq] at hdelta
    exact norm_subsetSchur_tailSet_diag_between hH i hdelta
  rw [hdet_norm]
  refine ⟨?_, ?_⟩
  · exact finset_prod_le_prod_of_nonneg Finset.univ
      (fun i _ ↦ huangLowerFactor_nonneg hA i) fun i _ ↦ (hfactor i).1
  · exact finset_prod_le_prod_of_nonneg Finset.univ
      (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (hfactor i).2

end HuangBounds

/-! ### 3. $D_1$-ordering of row indices -/

section D1Ordering

variable {n : ℕ} {K : Type*}

/-- A matrix `A : Matrix (Fin n) (Fin n) K` admits a **$D_1$-ordering** at split index `s` if
`0 < s < n`, $N_1(A) = \{0, \dots, s - 1\}$, and $N_2(A) = \{s, \dots, n - 1\}$. -/
def IsD1Ordering [Norm K] (A : Matrix (Fin n) (Fin n) K) (s : ℕ) : Prop :=
  0 < s ∧ s < n ∧ ∀ i : Fin n, i.val < s ↔ i ∈ nondomRowSet A

/-- Definitional expansion of `IsD1Ordering`. -/
theorem isD1Ordering_def [Norm K] (A : Matrix (Fin n) (Fin n) K) (s : ℕ) :
    IsD1Ordering A s ↔ 0 < s ∧ s < n ∧ ∀ i : Fin n, i.val < s ↔ i ∈ nondomRowSet A := Iff.rfl

private lemma isD1Ordering_mem_domRowSet_iff [Norm K] {A : Matrix (Fin n) (Fin n) K} {s : ℕ}
    (hs : IsD1Ordering A s) (i : Fin n) : s ≤ i.val ↔ i ∈ domRowSet A := by
  rw [← notMem_nondomRowSet_iff, ← hs.2.2 i, not_lt]

/-- Whenever both $N_1(A)$ and $N_2(A)$ are nonempty, there exists a permutation $\sigma$ of
`Fin n` such that `A.submatrix σ σ` admits a $D_1$-ordering at $s = |N_1(A)|$. -/
theorem exists_perm_isD1Ordering [Norm K] (A : Matrix (Fin n) (Fin n) K)
    (hN1 : (nondomRowSet A).Nonempty) (hN2 : (domRowSet A).Nonempty) :
    ∃ σ : Equiv.Perm (Fin n), IsD1Ordering (A.submatrix σ σ) (nondomRowSet A).card := by
  let N1 := nondomRowSet A
  let N2 := domRowSet A
  have hcard : N1.card + N2.card = n := by
    simpa [N1, N2] using card_nondomRowSet_add_card_domRowSet A
  have hs_pos : 0 < N1.card := Finset.card_pos.mpr hN1
  have hs_lt : N1.card < n := by
    have h2 : 0 < N2.card := Finset.card_pos.mpr hN2
    omega
  let eCompl : ↥(N1ᶜ) ≃ ↥N2 :=
    Equiv.subtypeEquivRight fun x ↦ by simp [N1, N2]
  let eSum : ↥N1 ⊕ ↥(N1ᶜ) ≃ Fin n :=
    ((N1.equivFin.sumCongr (eCompl.trans N2.equivFin)).trans finSumFinEquiv).trans
      (finCongr hcard)
  let σ : Equiv.Perm (Fin n) := eSum.symm.trans (finsetSumComplEquiv N1)
  refine ⟨σ, hs_pos, hs_lt, fun i ↦ ?_⟩
  rw [mem_nondomRowSet_submatrix_equiv]
  change i.val < N1.card ↔ σ i ∈ N1
  constructor
  · intro hi
    let k : Fin N1.card := ⟨i.val, hi⟩
    have hi_eq : i = eSum (Sum.inl (N1.equivFin.symm k)) := by
      ext
      simp [eSum, k]
    have hσ_eq : σ i = (N1.equivFin.symm k).1 := by
      calc σ i = finsetSumComplEquiv N1 (eSum.symm (eSum (Sum.inl (N1.equivFin.symm k)))) := by
            rw [← hi_eq]; rfl
        _ = (N1.equivFin.symm k).1 := by simp
    rw [hσ_eq]
    exact (N1.equivFin.symm k).2
  · intro hσ
    by_contra hnot
    have hge : N1.card ≤ i.val := Nat.le_of_not_lt hnot
    let k : Fin N2.card := ⟨i.val - N1.card, by omega⟩
    have hi_eq : i = eSum (Sum.inr ((eCompl.trans N2.equivFin).symm k)) := by
      ext
      simp [eSum, k]
      omega
    have hσ_eq : σ i = ((eCompl.trans N2.equivFin).symm k).1 := by
      calc σ i = finsetSumComplEquiv N1
            (eSum.symm (eSum (Sum.inr ((eCompl.trans N2.equivFin).symm k)))) := by
              rw [← hi_eq]; rfl
        _ = ((eCompl.trans N2.equivFin).symm k).1 := by simp
    have hmem_compl : σ i ∈ N1ᶜ := hσ_eq ▸ ((eCompl.trans N2.equivFin).symm k).2
    exact (Finset.mem_compl.mp hmem_compl) hσ

end D1Ordering

/-! ### 4. Theorem 6.1 & Remark 7: Schur-complement determinant bounds -/

section SDD1DetBounds

variable {n : ℕ} {K : Type*}

/-- The Schur-complement row weight $y_i$ in $D_1$-ordering: $P_i(A) / \|A_{ii}\|$ for
$i < s$ and $R_i(A) / \|A_{ii}\|$ for $s \le i$. -/
noncomputable def sdd1DetWeight [Norm K] (A : Matrix (Fin n) (Fin n) K) (s : ℕ)
    (i : Fin n) : ℝ :=
  if i.val < s then sdd1RowSum A i / ‖A i i‖ else A.offDiagRowSum i / ‖A i i‖

/-- Definitional expansion of `sdd1DetWeight`. -/
theorem sdd1DetWeight_def [Norm K] (A : Matrix (Fin n) (Fin n) K) (s : ℕ) (i : Fin n) :
    sdd1DetWeight A s i =
      if i.val < s then sdd1RowSum A i / ‖A i i‖ else A.offDiagRowSum i / ‖A i i‖ := rfl

/-- The $i$-th Schur-complement lower determinant factor
$f_i = \|A_{ii}\| - \sum_{j > i} \|A_{ij}\| y_j$. -/
noncomputable def sdd1DetLowerFactor [Norm K] (A : Matrix (Fin n) (Fin n) K) (s : ℕ)
    (i : Fin n) : ℝ :=
  ‖A i i‖ - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖A i j‖ * sdd1DetWeight A s j

/-- The $i$-th Schur-complement upper determinant factor
$g_i = \|A_{ii}\| + \sum_{j > i} \|A_{ij}\| y_j$. -/
noncomputable def sdd1DetUpperFactor [Norm K] (A : Matrix (Fin n) (Fin n) K) (s : ℕ)
    (i : Fin n) : ℝ :=
  ‖A i i‖ + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖A i j‖ * sdd1DetWeight A s j

private lemma sdd1DetWeight_nonneg [SeminormedAddCommGroup K]
    (A : Matrix (Fin n) (Fin n) K) (s : ℕ) (i : Fin n) :
    0 ≤ sdd1DetWeight A s i := by
  rw [sdd1DetWeight_def]
  split_ifs
  · exact div_nonneg (sdd1RowSum_nonneg A i) (norm_nonneg _)
  · exact offDiagRowSum_div_norm_diag_nonneg A i

private lemma sum_mul_sdd1DetWeight_le_sdd1RowSum [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s)
    (i : Fin n) :
    (∑ j ∈ tailSet i, ‖A i j‖ * sdd1DetWeight A s j) ≤ sdd1RowSum A i := by
  have hsub : (∑ j ∈ tailSet i, ‖A i j‖ * sdd1DetWeight A s j) ≤
      ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * sdd1DetWeight A s j :=
    Finset.sum_le_sum_of_subset_of_nonneg (tailSet_subset_erase i) fun j _ _ ↦
      mul_nonneg (norm_nonneg _) (sdd1DetWeight_nonneg A s j)
  have huniv : Finset.univ.erase i =
      (nondomRowSet A).erase i ∪ (domRowSet A).erase i := by
    rw [← Finset.erase_union_distrib, nondomRowSet_union_domRowSet]
  have hdisj : Disjoint ((nondomRowSet A).erase i) ((domRowSet A).erase i) :=
    (disjoint_nondomRowSet_domRowSet A).mono (Finset.erase_subset i _) (Finset.erase_subset i _)
  have hsum1 : (∑ j ∈ (nondomRowSet A).erase i, ‖A i j‖ * sdd1DetWeight A s j) ≤
      subsetOffDiagRowSum A (nondomRowSet A) i := by
    rw [subsetOffDiagRowSum_def]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j.val < s := (hs.2.2 j).mpr (Finset.mem_of_mem_erase hj)
    have hw_le : sdd1DetWeight A s j ≤ 1 := by
      rw [sdd1DetWeight_def, ite_eq_left hj_lt]
      exact (sdd1RowSum_div_norm_diag_lt_one_of_isSDD1 hA j).le
    exact mul_le_of_le_one_right (norm_nonneg _) hw_le
  have hsum2 : (∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * sdd1DetWeight A s j) =
      subsetScaledRowSum A (domRowSet A) i := by
    rw [subsetScaledRowSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_not : ¬ j.val < s := fun hlt ↦
      Finset.disjoint_left.mp (disjoint_domRowSet_nondomRowSet A)
        (Finset.mem_of_mem_erase hj) ((hs.2.2 j).mp hlt)
    rw [sdd1DetWeight_def, ite_eq_right hj_not]
  rw [huniv, Finset.sum_union hdisj] at hsub
  rw [sdd1RowSum_def]
  linarith

/-- For every $\mathrm{SDD}_1$ matrix `A` in $D_1$-ordering at `s`, each lower determinant factor
dominates the row's $D_1$-dominance margin:
`0 < sdd1DomMargin A i ≤ sdd1DetLowerFactor A s i`. -/
theorem sdd1DomMargin_le_sdd1DetLowerFactor [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s)
    (i : Fin n) :
    sdd1DomMargin A i ≤ sdd1DetLowerFactor A s i := by
  have hle := sum_mul_sdd1DetWeight_le_sdd1RowSum hA hs i
  rw [sdd1DomMargin_def]
  change ‖A i i‖ - sdd1RowSum A i ≤ ‖A i i‖ - ∑ j ∈ tailSet i, ‖A i j‖ * sdd1DetWeight A s j
  linarith

/-- For every $\mathrm{SDD}_1$ matrix `A` in $D_1$-ordering at `s`, the Schur-complement
determinant lower bound `∏ i, sdd1DetLowerFactor A s i` is strictly positive. -/
theorem prod_sdd1DetLowerFactor_pos [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s) :
    0 < ∏ i : Fin n, sdd1DetLowerFactor A s i :=
  Finset.prod_pos fun i _ ↦
    (sdd1DomMargin_pos_of_isSDD1 hA i).trans_le (sdd1DomMargin_le_sdd1DetLowerFactor hA hs i)

private lemma comparisonMatrix_submatrixBlock_inv_mulVec_le_sdd1_ratio {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup R] {A : Matrix ι ι R}
    (hA : IsSDD1 A) {α : Finset ι} (hα : domRowSet A ⊆ α) {z : ↥α → ℝ}
    (hz : ∀ w : ↥α, z w ≤ subsetOffDiagRowSum A (αᶜ) w.1) (v : ↥α) :
    (((submatrixBlock A α α).comparisonMatrix)⁻¹ *ᵥ z) v ≤
      sdd1RowSum A v.1 / ‖A v.1 v.1‖ := by
  have hH : (submatrixBlock A α α).IsHMatrix :=
    (isHMatrix_of_isSDD1 hA).submatrix_of_injective Subtype.val_injective
  let y : ↥α → ℝ := fun u ↦ sdd1RowSum A u.1 / ‖A u.1 u.1‖
  have hy_le_one : ∀ u : ↥α, y u ≤ 1 := fun u ↦
    (sdd1RowSum_div_norm_diag_lt_one_of_isSDD1 hA u.1).le
  refine inv_mulVec_le_of_isNonsingularMMatrix_of_le_mulVec hH.isNonsingularMMatrix
    (x := z) (y := y) (fun u ↦ ?_) v
  rw [comparisonMatrix_submatrixBlock_mulVec_apply]
  have hu_pos : 0 < ‖A u.1 u.1‖ := norm_diag_pos_of_isSDD1 hA u.1
  have hdiag : ‖A u.1 u.1‖ * y u = sdd1RowSum A u.1 := mul_div_cancel₀ _ hu_pos.ne'
  have hsum_split :
      (∑ w ∈ Finset.univ.erase u, ‖A u.1 w.1‖ * y w) =
      (∑ w ∈ Finset.univ.erase u with w.1 ∈ domRowSet A, ‖A u.1 w.1‖ * y w) +
      (∑ w ∈ Finset.univ.erase u with w.1 ∉ domRowSet A, ‖A u.1 w.1‖ * y w) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase u)
      (fun w ↦ w.1 ∈ domRowSet A) _).symm
  have hpart1 :
      (∑ w ∈ Finset.univ.erase u with w.1 ∈ domRowSet A, ‖A u.1 w.1‖ * y w) ≤
      subsetScaledRowSum A (domRowSet A) u.1 := by
    rw [subsetScaledRowSum_def]
    have hbij : (∑ w ∈ Finset.univ.erase u with w.1 ∈ domRowSet A,
          ‖A u.1 w.1‖ * (A.offDiagRowSum w.1 / ‖A w.1 w.1‖)) =
        ∑ j ∈ (domRowSet A).erase u.1, ‖A u.1 j‖ * (A.offDiagRowSum j / ‖A j j‖) := by
      refine Finset.sum_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwu, hw_dom⟩
        exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hwu).1, hw_dom⟩
      · intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hju, hj_dom⟩
        exact ⟨⟨j, hα hj_dom⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ hju (congrArg Subtype.val h), Finset.mem_univ _⟩, hj_dom⟩, rfl⟩
    rw [← hbij]
    refine Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hw_dom : w.1 ∈ domRowSet A := (Finset.mem_filter.mp hw).2
    exact div_le_div_of_nonneg_right (sdd1RowSum_le_offDiagRowSum A w.1)
      (norm_diag_pos_of_mem_domRowSet hw_dom).le
  have hpart2 :
      (∑ w ∈ Finset.univ.erase u with w.1 ∉ domRowSet A, ‖A u.1 w.1‖ * y w) ≤
      subsetOffDiagRowSum A (α \ domRowSet A) u.1 := by
    rw [subsetOffDiagRowSum_def]
    have hbij : (∑ w ∈ Finset.univ.erase u with w.1 ∉ domRowSet A, ‖A u.1 w.1‖) =
        ∑ j ∈ (α \ domRowSet A).erase u.1, ‖A u.1 j‖ := by
      refine Finset.sum_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwu, hw_not⟩
        exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hwu).1,
          Finset.mem_sdiff.mpr ⟨w.2, hw_not⟩⟩
      · intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hju, hj_sdiff⟩
        rcases Finset.mem_sdiff.mp hj_sdiff with ⟨hjα, hj_not⟩
        exact ⟨⟨j, hjα⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ hju (congrArg Subtype.val h), Finset.mem_univ _⟩, hj_not⟩, rfl⟩
    rw [← hbij]
    exact Finset.sum_le_sum fun w _ ↦ mul_le_of_le_one_right (norm_nonneg _) (hy_le_one w)
  have hn1_split : subsetOffDiagRowSum A (nondomRowSet A) u.1 =
      subsetOffDiagRowSum A (α \ domRowSet A) u.1 + subsetOffDiagRowSum A (αᶜ) u.1 := by
    have hunion : (α \ domRowSet A) ∪ αᶜ = nondomRowSet A := by
      ext j
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, notMem_domRowSet_iff]
      constructor
      · rintro (⟨_, hj1⟩ | hjc)
        · exact hj1
        · exact notMem_domRowSet_iff.mp fun hj2 ↦ hjc (hα hj2)
      · intro hj1
        by_cases hjα : j ∈ α
        · exact Or.inl ⟨hjα, hj1⟩
        · exact Or.inr hjα
    have hdisj : Disjoint (α \ domRowSet A) αᶜ :=
      Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
        (Finset.mem_compl.mp hj2) (Finset.mem_sdiff.mp hj1).1
    rw [← hunion, subsetOffDiagRowSum_union_disjoint A hdisj u.1]
  have hp := sdd1RowSum_def A u.1
  linarith [hz u]

private lemma comparisonMatrix_tailSet_inv_mulVec_le_sdd1DetWeight [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s)
    (i : Fin n) (v : ↥(tailSet i)) :
    (((submatrixBlock A (tailSet i) (tailSet i)).comparisonMatrix)⁻¹ *ᵥ
      fun w : ↥(tailSet i) ↦ ‖A w.1 i‖) v ≤
    sdd1DetWeight A s v.1 := by
  by_cases hi : i.val < s
  · have hdom_sub : domRowSet A ⊆ tailSet i := fun j hj ↦ by
      rw [mem_tailSet]
      have hsj : s ≤ j.val := (isD1Ordering_mem_domRowSet_iff hs j).mpr hj
      exact Nat.lt_of_lt_of_le hi hsj
    have hle := comparisonMatrix_submatrixBlock_inv_mulVec_le_sdd1_ratio hA hdom_sub
      (norm_sub_entry_le_subsetOffDiagRowSum A i) v
    refine hle.trans ?_
    rw [sdd1DetWeight_def]
    split_ifs with hv
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (sdd1RowSum_le_offDiagRowSum A v.1)
        (norm_diag_pos_of_isSDD1 hA v.1).le
  · have hsi : s ≤ i.val := Nat.le_of_not_lt hi
    have htail_sub : tailSet i ⊆ domRowSet A := fun j hj ↦ by
      rw [← isD1Ordering_mem_domRowSet_iff hs j]
      exact le_trans hsi (le_of_lt (mem_tailSet.mp hj))
    have hle := comparisonMatrix_submatrixBlock_inv_mulVec_le_ratio htail_sub
      (norm_sub_entry_le_subsetOffDiagRowSum A i) v
    have hsv : ¬ v.1.val < s := not_lt.mpr (le_trans hsi (le_of_lt (mem_tailSet.mp v.2)))
    rwa [sdd1DetWeight_def, ite_eq_right hsv]

/-- Schur-complement determinant bounds in $D_1$-ordering: for any $\mathrm{SDD}_1$ matrix
`A : Matrix (Fin n) (Fin n) K` admitting a $D_1$-ordering at `s`,
`∏ i, sdd1DetLowerFactor A s i ≤ ‖A.det‖ ∧ ‖A.det‖ ≤ ∏ i, sdd1DetUpperFactor A s i`. -/
theorem prod_sdd1DetLowerFactor_le_norm_det_le_prod_sdd1DetUpperFactor [NormedField K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s) :
    (∏ i : Fin n, sdd1DetLowerFactor A s i) ≤ ‖A.det‖ ∧
      ‖A.det‖ ≤ ∏ i : Fin n, sdd1DetUpperFactor A s i := by
  have hH : A.IsHMatrix := isHMatrix_of_isSDD1 hA
  have hdet_norm : ‖A.det‖ = ∏ i : Fin n,
      ‖subsetSchur A (tailSet i)
        ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
        ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩‖ := by
    rw [det_eq_prod_subsetSchur_tailSet hH, norm_prod]
  have hfactor : ∀ i : Fin n,
      sdd1DetLowerFactor A s i ≤
        ‖subsetSchur A (tailSet i)
          ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
          ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩‖ ∧
      ‖subsetSchur A (tailSet i)
          ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩
          ⟨i, Finset.mem_compl.mpr (notMem_tailSet_self i)⟩‖ ≤
        sdd1DetUpperFactor A s i := fun i ↦
    norm_subsetSchur_tailSet_diag_between hH i
      (schurDelta_tailSet_diag_le A i (sdd1DetWeight A s)
        (comparisonMatrix_tailSet_inv_mulVec_le_sdd1DetWeight hA hs i))
  rw [hdet_norm]
  refine ⟨?_, ?_⟩
  · exact finset_prod_le_prod_of_nonneg Finset.univ
      (fun i _ ↦ ((sdd1DomMargin_pos_of_isSDD1 hA i).trans_le
        (sdd1DomMargin_le_sdd1DetLowerFactor hA hs i)).le)
      fun i _ ↦ (hfactor i).1
  · exact finset_prod_le_prod_of_nonneg Finset.univ
      (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (hfactor i).2

end SDD1DetBounds

/-! ### 5. Theorem 6.2 & Examples 5 and 6: Comparison with Huang–Liu bounds -/

section ComparisonAndExample4

variable {n : ℕ} {K : Type*}

private lemma sdd1DetWeight_le_huangWeight_div [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s)
    {i j : Fin n} (hij : i < j) :
    sdd1DetWeight A s j ≤ huangWeight A j / huangWeight A i := by
  by_cases hi : i.val < s
  · have hi_nondom : i ∈ nondomRowSet A := (hs.2.2 i).mp hi
    have hwi : huangWeight A i = 1 := by simp [huangWeight_def, hi_nondom]
    rw [hwi, div_one, sdd1DetWeight_def, huangWeight_def]
    by_cases hj : j.val < s
    · have hj_nondom : j ∈ nondomRowSet A := (hs.2.2 j).mp hj
      rw [ite_eq_left hj, ite_eq_left hj_nondom]
      exact (sdd1RowSum_div_norm_diag_lt_one_of_isSDD1 hA j).le
    · have hj_not : j ∉ nondomRowSet A := fun hm ↦ hj ((hs.2.2 j).mpr hm)
      rw [ite_eq_right hj, ite_eq_right hj_not]
      linarith [huangTheta_pos hA]
  · have hsi : s ≤ i.val := Nat.le_of_not_lt hi
    have hsj : s ≤ j.val := le_trans hsi (le_of_lt hij)
    have hi_not : i ∉ nondomRowSet A := fun hm ↦ hi ((hs.2.2 i).mpr hm)
    have hj_not : j ∉ nondomRowSet A := fun hm ↦ (not_lt.mpr hsj) ((hs.2.2 j).mpr hm)
    have hi_dom : i ∈ domRowSet A := notMem_nondomRowSet_iff.mp hi_not
    have hj_dom : j ∈ domRowSet A := notMem_nondomRowSet_iff.mp hj_not
    rw [sdd1DetWeight_def, ite_eq_right (not_lt.mpr hsj),
      huangWeight_def, ite_eq_right hj_not,
      huangWeight_def, ite_eq_right hi_not]
    set ri : ℝ := A.offDiagRowSum i / ‖A i i‖
    set rj : ℝ := A.offDiagRowSum j / ‖A j j‖
    set θ : ℝ := huangTheta A
    have hri_nonneg : 0 ≤ ri := offDiagRowSum_div_norm_diag_nonneg A i
    have hri_lt_one : ri < 1 := offDiagRowSum_div_norm_diag_lt_one_of_mem_domRowSet hi_dom
    have hrj_nonneg : 0 ≤ rj := offDiagRowSum_div_norm_diag_nonneg A j
    have hrj_lt_one : rj < 1 := offDiagRowSum_div_norm_diag_lt_one_of_mem_domRowSet hj_dom
    have hθ_pos : 0 < θ := huangTheta_pos hA
    rcases lt_or_ge rj ri with hrj_lt | hri_le
    · have hri_pos : 0 < ri := hrj_nonneg.trans_lt hrj_lt
      have hdiv1 : rj ≤ rj / ri := le_div_self hrj_nonneg hri_pos hri_lt_one.le
      have hdiv2 : rj / ri ≤ (rj + θ) / (ri + θ) :=
        div_le_add_div_add_of_le hri_pos hrj_lt.le hθ_pos.le
      linarith [show (rj + θ) / (ri + θ) = (θ + rj) / (θ + ri) by ring]
    · have hden_pos : 0 < θ + ri := add_pos_of_pos_of_nonneg hθ_pos hri_nonneg
      have hone_le : 1 ≤ (θ + rj) / (θ + ri) :=
        (one_le_div hden_pos).mpr (add_le_add le_rfl hri_le)
      exact hrj_lt_one.le.trans hone_le

private lemma sum_mul_sdd1DetWeight_le_inv_mul_huangWeight [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s)
    (i : Fin n) :
    (∑ j ∈ tailSet i, ‖A i j‖ * sdd1DetWeight A s j) ≤
      (1 / huangWeight A i) * ∑ j ∈ tailSet i, ‖A i j‖ * huangWeight A j := by
  have h1 : (∑ j ∈ tailSet i, ‖A i j‖ * sdd1DetWeight A s j) ≤
      ∑ j ∈ tailSet i, ‖A i j‖ * (huangWeight A j / huangWeight A i) :=
    Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (sdd1DetWeight_le_huangWeight_div hA hs (mem_tailSet.mp hj))
        (norm_nonneg _)
  have h2 : (∑ j ∈ tailSet i, ‖A i j‖ * (huangWeight A j / huangWeight A i)) =
      (1 / huangWeight A i) * ∑ j ∈ tailSet i, ‖A i j‖ * huangWeight A j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact h1.trans_eq h2

/-- Entrywise lower-factor comparison: `huangLowerFactor A i ≤ sdd1DetLowerFactor A s i`
for every row `i`. -/
theorem huangLowerFactor_le_sdd1DetLowerFactor [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s)
    (i : Fin n) :
    huangLowerFactor A i ≤ sdd1DetLowerFactor A s i := by
  have hle := sum_mul_sdd1DetWeight_le_inv_mul_huangWeight hA hs i
  change ‖A i i‖ - (1 / huangWeight A i) * ∑ j ∈ tailSet i, ‖A i j‖ * huangWeight A j ≤
    ‖A i i‖ - ∑ j ∈ tailSet i, ‖A i j‖ * sdd1DetWeight A s j
  linarith

/-- Entrywise upper-factor comparison: `sdd1DetUpperFactor A s i ≤ huangUpperFactor A i`
for every row `i`. -/
theorem sdd1DetUpperFactor_le_huangUpperFactor [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s)
    (i : Fin n) :
    sdd1DetUpperFactor A s i ≤ huangUpperFactor A i := by
  have hle := sum_mul_sdd1DetWeight_le_inv_mul_huangWeight hA hs i
  change ‖A i i‖ + ∑ j ∈ tailSet i, ‖A i j‖ * sdd1DetWeight A s j ≤
    ‖A i i‖ + (1 / huangWeight A i) * ∑ j ∈ tailSet i, ‖A i j‖ * huangWeight A j
  linarith

/-- In $D_1$-ordering, the Schur-complement determinant lower bound improves upon the Huang–Liu
lower bound: `∏ i, huangLowerFactor A i ≤ ∏ i, sdd1DetLowerFactor A s i`. -/
theorem prod_huangLowerFactor_le_prod_sdd1DetLowerFactor [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s) :
    (∏ i : Fin n, huangLowerFactor A i) ≤ ∏ i : Fin n, sdd1DetLowerFactor A s i :=
  finset_prod_le_prod_of_nonneg Finset.univ (fun i _ ↦ huangLowerFactor_nonneg hA i)
    fun i _ ↦ huangLowerFactor_le_sdd1DetLowerFactor hA hs i

/-- In $D_1$-ordering, the Schur-complement determinant upper bound improves upon the Huang–Liu
upper bound: `∏ i, sdd1DetUpperFactor A s i ≤ ∏ i, huangUpperFactor A i`. -/
theorem prod_sdd1DetUpperFactor_le_prod_huangUpperFactor [SeminormedAddCommGroup K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s) :
    (∏ i : Fin n, sdd1DetUpperFactor A s i) ≤ ∏ i : Fin n, huangUpperFactor A i :=
  finset_prod_le_prod_of_nonneg Finset.univ
    (fun _ _ ↦ add_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (sdd1DetWeight_nonneg A s j)))
    fun i _ ↦ sdd1DetUpperFactor_le_huangUpperFactor hA hs i

/-- For every $\mathrm{SDD}_1$ matrix `A` in $D_1$-ordering at `s`, the Schur-complement
determinant bounds sandwich `‖A.det‖` inside the Huang–Liu determinant bounds. -/
theorem sdd1Det_bounds_refines_huang_bounds [NormedField K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSDD1 A) {s : ℕ} (hs : IsD1Ordering A s) :
    (∏ i : Fin n, huangLowerFactor A i) ≤ (∏ i : Fin n, sdd1DetLowerFactor A s i) ∧
    (∏ i : Fin n, sdd1DetLowerFactor A s i) ≤ ‖A.det‖ ∧
    ‖A.det‖ ≤ (∏ i : Fin n, sdd1DetUpperFactor A s i) ∧
    (∏ i : Fin n, sdd1DetUpperFactor A s i) ≤ (∏ i : Fin n, huangUpperFactor A i) :=
  ⟨prod_huangLowerFactor_le_prod_sdd1DetLowerFactor hA hs,
   (prod_sdd1DetLowerFactor_le_norm_det_le_prod_sdd1DetUpperFactor hA hs).1,
   (prod_sdd1DetLowerFactor_le_norm_det_le_prod_sdd1DetUpperFactor hA hs).2,
   prod_sdd1DetUpperFactor_le_prod_huangUpperFactor hA hs⟩

/-- Concrete $6 \times 6$ decimal $\mathrm{SDD}_1$ matrix in $D_1$-ordering at $s = 3$
illustrating strict two-sided improvement of the Schur-complement determinant bounds over the
Huang–Liu bounds. -/
noncomputable def section6DecimalExampleMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![3 / 2, 3 / 10, 3 / 10, 3 / 5, 3 / 10, 3 / 10],
      ![3 / 10, 3 / 2, 3 / 10, 3 / 10, 3 / 5, 3 / 10],
      ![3 / 10, 0, 3 / 2, 3 / 5, 0, 3 / 5],
      ![3 / 10, 0, 3 / 10, 3, 0, 0],
      ![3 / 10, 0, 0, 0, 3 / 2, 3 / 10],
      ![0, 0, 3 / 10, 0, 0, 3 / 2]]

private lemma section6DecimalExampleMatrix_apply (i j : Fin 6) :
    section6DecimalExampleMatrix i j =
      ![![3 / 2, 3 / 10, 3 / 10, 3 / 5, 3 / 10, 3 / 10],
        ![3 / 10, 3 / 2, 3 / 10, 3 / 10, 3 / 5, 3 / 10],
        ![3 / 10, 0, 3 / 2, 3 / 5, 0, 3 / 5],
        ![3 / 10, 0, 3 / 10, 3, 0, 0],
        ![3 / 10, 0, 0, 0, 3 / 2, 3 / 10],
        ![0, 0, 3 / 10, 0, 0, 3 / 2]] i j := rfl

private lemma section6Decimal_offDiagRowSum (i : Fin 6) :
    section6DecimalExampleMatrix.offDiagRowSum i =
      ![9 / 5, 9 / 5, 3 / 2, 3 / 5, 3 / 5, 3 / 10] i := by
  fin_cases i <;>
    simp [offDiagRowSum_def, Fin.sum_univ_six, Finset.sum_erase_eq_sub,
      section6DecimalExampleMatrix_apply] <;>
    norm_num

private lemma section6Decimal_nondomRowSet :
    nondomRowSet section6DecimalExampleMatrix = {0, 1, 2} := by
  ext i
  rw [mem_nondomRowSet, section6Decimal_offDiagRowSum, section6DecimalExampleMatrix_apply]
  fin_cases i <;> norm_num

private lemma section6Decimal_domRowSet :
    domRowSet section6DecimalExampleMatrix = {3, 4, 5} := by
  ext i
  rw [mem_domRowSet, section6Decimal_offDiagRowSum, section6DecimalExampleMatrix_apply]
  fin_cases i <;> norm_num

private lemma section6Decimal_sdd1RowSum (i : Fin 6) :
    sdd1RowSum section6DecimalExampleMatrix i =
      ![9 / 10, 24 / 25, 27 / 50, 3 / 5, 9 / 25, 3 / 10] i := by
  rw [sdd1RowSum_def, subsetOffDiagRowSum_def, subsetScaledRowSum_def,
    section6Decimal_nondomRowSet, section6Decimal_domRowSet]
  simp_rw [section6Decimal_offDiagRowSum, section6DecimalExampleMatrix_apply]
  fin_cases i <;> simp <;> norm_num

private lemma section6Decimal_huangTheta :
    huangTheta section6DecimalExampleMatrix = 9 / 20 := by
  have hne : (nondomRowSet section6DecimalExampleMatrix).Nonempty :=
    ⟨0, by simp [section6Decimal_nondomRowSet]⟩
  rw [huangTheta_def, dite_eq_left hne]
  simp [section6Decimal_nondomRowSet, sdd1DomMargin_def, subsetOffDiagRowSum_def,
    section6Decimal_domRowSet, section6Decimal_sdd1RowSum, section6DecimalExampleMatrix_apply]
  norm_num

private lemma section6Decimal_huangWeight (i : Fin 6) :
    huangWeight section6DecimalExampleMatrix i =
      ![1, 1, 1, 13 / 20, 17 / 20, 13 / 20] i := by
  rw [huangWeight_def, section6Decimal_nondomRowSet, section6Decimal_huangTheta,
    section6Decimal_offDiagRowSum, section6DecimalExampleMatrix_apply]
  fin_cases i <;> simp <;> norm_num

private lemma section6Decimal_sdd1DetWeight (i : Fin 6) :
    sdd1DetWeight section6DecimalExampleMatrix 3 i =
      ![3 / 5, 16 / 25, 9 / 25, 1 / 5, 2 / 5, 1 / 5] i := by
  rw [sdd1DetWeight_def, section6Decimal_sdd1RowSum, section6Decimal_offDiagRowSum,
    section6DecimalExampleMatrix_apply]
  fin_cases i <;> simp <;> norm_num

/-- Exact rational evaluations and strict two-sided refinement on `section6DecimalExampleMatrix`:
it is $\mathrm{SDD}_1$ in $D_1$-ordering at $s = 3$ with `huangTheta = 9 / 20`, Huang–Liu bounds
`19683 / 265625` and `299306259 / 2125000`, Schur-complement bounds `5924583 / 781250` and
`78877071 / 1562500`, and exact determinant `8844957 / 500000`. -/
theorem section6DecimalExample_bounds :
    IsSDD1 section6DecimalExampleMatrix ∧
    IsD1Ordering section6DecimalExampleMatrix 3 ∧
    huangTheta section6DecimalExampleMatrix = 9 / 20 ∧
    (∏ i : Fin 6, huangLowerFactor section6DecimalExampleMatrix i) = 19683 / 265625 ∧
    (∏ i : Fin 6, sdd1DetLowerFactor section6DecimalExampleMatrix 3 i) = 5924583 / 781250 ∧
    ‖section6DecimalExampleMatrix.det‖ = 8844957 / 500000 ∧
    (∏ i : Fin 6, sdd1DetUpperFactor section6DecimalExampleMatrix 3 i) = 78877071 / 1562500 ∧
    (∏ i : Fin 6, huangUpperFactor section6DecimalExampleMatrix i) = 299306259 / 2125000 ∧
    (∏ i : Fin 6, huangLowerFactor section6DecimalExampleMatrix i) <
      (∏ i : Fin 6, sdd1DetLowerFactor section6DecimalExampleMatrix 3 i) ∧
    (∏ i : Fin 6, sdd1DetUpperFactor section6DecimalExampleMatrix 3 i) <
      (∏ i : Fin 6, huangUpperFactor section6DecimalExampleMatrix i) := by
  have hSDD1 : IsSDD1 section6DecimalExampleMatrix := fun i ↦ by
    rw [section6Decimal_sdd1RowSum, section6DecimalExampleMatrix_apply]
    fin_cases i <;> norm_num
  have hord : IsD1Ordering section6DecimalExampleMatrix 3 := by
    refine ⟨by norm_num, by norm_num, fun i ↦ ?_⟩
    rw [section6Decimal_nondomRowSet]
    fin_cases i <;> simp
  have hl_val : ∀ i : Fin 6,
      huangLowerFactor section6DecimalExampleMatrix i =
        ![3 / 50, 3 / 10, 18 / 25, 3, 108 / 85, 3 / 2] i := fun i ↦ by
    dsimp only [huangLowerFactor]
    simp only [Finset.sum_filter, Fin.sum_univ_six, section6Decimal_huangWeight,
      section6DecimalExampleMatrix_apply]
    fin_cases i <;> norm_num
  have hu_val : ∀ i : Fin 6,
      huangUpperFactor section6DecimalExampleMatrix i =
        ![147 / 50, 27 / 10, 57 / 25, 3, 147 / 85, 3 / 2] i := fun i ↦ by
    dsimp only [huangUpperFactor]
    simp only [Finset.sum_filter, Fin.sum_univ_six, section6Decimal_huangWeight,
      section6DecimalExampleMatrix_apply]
    fin_cases i <;> norm_num
  have hf_val : ∀ i : Fin 6,
      sdd1DetLowerFactor section6DecimalExampleMatrix 3 i =
        ![9 / 10, 129 / 125, 63 / 50, 3, 36 / 25, 3 / 2] i := fun i ↦ by
    dsimp only [sdd1DetLowerFactor]
    simp only [Finset.sum_filter, Fin.sum_univ_six, section6Decimal_sdd1DetWeight,
      section6DecimalExampleMatrix_apply]
    fin_cases i <;> norm_num
  have hg_val : ∀ i : Fin 6,
      sdd1DetUpperFactor section6DecimalExampleMatrix 3 i =
        ![21 / 10, 246 / 125, 87 / 50, 3, 39 / 25, 3 / 2] i := fun i ↦ by
    dsimp only [sdd1DetUpperFactor]
    simp only [Finset.sum_filter, Fin.sum_univ_six, section6Decimal_sdd1DetWeight,
      section6DecimalExampleMatrix_apply]
    fin_cases i <;> norm_num
  have hprod_l : (∏ i : Fin 6, huangLowerFactor section6DecimalExampleMatrix i) =
      19683 / 265625 := by
    rw [Fin.prod_univ_six]; simp only [hl_val]; norm_num
  have hprod_u : (∏ i : Fin 6, huangUpperFactor section6DecimalExampleMatrix i) =
      299306259 / 2125000 := by
    rw [Fin.prod_univ_six]; simp only [hu_val]; norm_num
  have hprod_f : (∏ i : Fin 6, sdd1DetLowerFactor section6DecimalExampleMatrix 3 i) =
      5924583 / 781250 := by
    rw [Fin.prod_univ_six]; simp only [hf_val]; norm_num
  have hprod_g : (∏ i : Fin 6, sdd1DetUpperFactor section6DecimalExampleMatrix 3 i) =
      78877071 / 1562500 := by
    rw [Fin.prod_univ_six]; simp only [hg_val]; norm_num
  have hdet_eq : section6DecimalExampleMatrix.det = 8844957 / 500000 := by
    rw [Matrix.det_succ_row section6DecimalExampleMatrix 5, Fin.sum_univ_six]
    have h52 : (section6DecimalExampleMatrix.submatrix (Fin.succAbove 5)
        (Fin.succAbove 2)).det = 256851 / 50000 := by
      rw [Matrix.det_succ_column _ 1, Fin.sum_univ_five]
      simp only [submatrix_apply, section6DecimalExampleMatrix_apply, Matrix.det_succ_row_zero,
        Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.det_unique]
      norm_num [Fin.succAbove]
    have h55 : (section6DecimalExampleMatrix.submatrix (Fin.succAbove 5)
        (Fin.succAbove 5)).det = 320517 / 25000 := by
      rw [Matrix.det_succ_column _ 1, Fin.sum_univ_five]
      simp only [submatrix_apply, section6DecimalExampleMatrix_apply, Matrix.det_succ_row_zero,
        Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.det_unique]
      norm_num [Fin.succAbove]
    simp only [section6DecimalExampleMatrix_apply, h52, h55]
    norm_num [Fin.succAbove]
  have hnorm_det : ‖section6DecimalExampleMatrix.det‖ = 8844957 / 500000 := by
    rw [hdet_eq, Real.norm_of_nonneg (by norm_num)]
  exact ⟨hSDD1, hord, section6Decimal_huangTheta, hprod_l, hprod_f, hnorm_det, hprod_g, hprod_u,
    by rw [hprod_l, hprod_f]; norm_num, by rw [hprod_g, hprod_u]; norm_num⟩

/-- Entry specification for a concrete $6 \times 6$ integer $\mathrm{SDD}_1$ matrix whose
Huang–Liu lower determinant bound degenerates to zero. -/
def example4Entry (i j : ℕ) : ℝ :=
  match i, j with
  | 0, 0 => 3 | 0, 2 => 1 | 0, 3 => 2 | 0, 5 => 2
  | 1, 0 => 1 | 1, 1 => 2 | 1, 3 => 1
  | 2, 0 => 1 | 2, 2 => 2 | 2, 3 => 1
  | 3, 1 => 1 | 3, 3 => 3
  | 4, 4 => 3 | 4, 5 => 1
  | 5, 3 => 1 | 5, 5 => 3
  | _, _ => 0

/-- Concrete $6 \times 6$ real $\mathrm{SDD}_1$ matrix in $D_1$-ordering at $s = 3$ for which the
Huang–Liu determinant lower bound vanishes while the Schur-complement lower bound remains strictly
positive. -/
def example4Matrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ example4Entry i.val j.val

private lemma example4Matrix_apply (i j : Fin 6) :
    example4Matrix i j = example4Entry i.val j.val := rfl

private lemma example4_offDiagRowSum (i : Fin 6) :
    example4Matrix.offDiagRowSum i = ![5, 2, 2, 1, 1, 1] i := by
  fin_cases i <;>
    simp [offDiagRowSum_def, Fin.sum_univ_six, Finset.sum_erase_eq_sub, example4Matrix_apply] <;>
    norm_num [example4Entry]

private lemma example4_nondomRowSet : nondomRowSet example4Matrix = {0, 1, 2} := by
  ext i
  rw [mem_nondomRowSet, example4_offDiagRowSum, example4Matrix_apply]
  fin_cases i <;> norm_num [example4Entry]

private lemma example4_domRowSet : domRowSet example4Matrix = {3, 4, 5} := by
  ext i
  rw [mem_domRowSet, example4_offDiagRowSum, example4Matrix_apply]
  fin_cases i <;> norm_num [example4Entry]

private lemma example4_sdd1RowSum (i : Fin 6) :
    sdd1RowSum example4Matrix i = ![7 / 3, 4 / 3, 4 / 3, 1, 1 / 3, 1 / 3] i := by
  rw [sdd1RowSum_def, subsetOffDiagRowSum_def, subsetScaledRowSum_def,
    example4_nondomRowSet, example4_domRowSet]
  fin_cases i <;>
    simp [example4_offDiagRowSum, example4Matrix_apply] <;>
    norm_num [example4Entry]

private lemma example4_huangTheta : huangTheta example4Matrix = 1 / 6 := by
  have hne : (nondomRowSet example4Matrix).Nonempty := ⟨0, by simp [example4_nondomRowSet]⟩
  rw [huangTheta_def, dite_eq_left hne]
  simp [example4_nondomRowSet, sdd1DomMargin_def, subsetOffDiagRowSum_def,
    example4_domRowSet, example4_sdd1RowSum, example4Matrix_apply]
  norm_num [example4Entry]

private lemma example4_huangWeight (i : Fin 6) :
    huangWeight example4Matrix i = ![1, 1, 1, 1 / 2, 1 / 2, 1 / 2] i := by
  rw [huangWeight_def, example4_nondomRowSet, example4_huangTheta, example4_offDiagRowSum,
    example4Matrix_apply]
  fin_cases i <;> simp <;> norm_num [example4Entry]

private lemma example4_sdd1DetWeight (i : Fin 6) :
    sdd1DetWeight example4Matrix 3 i = ![7 / 9, 2 / 3, 2 / 3, 1 / 3, 1 / 3, 1 / 3] i := by
  rw [sdd1DetWeight_def, example4_sdd1RowSum, example4_offDiagRowSum, example4Matrix_apply]
  fin_cases i <;> simp <;> norm_num [example4Entry]

/-- For the $6 \times 6$ $\mathrm{SDD}_1$ matrix `example4Matrix` in $D_1$-ordering at $s = 3$,
the Huang–Liu determinant lower bound vanishes (`∏ i, huangLowerFactor example4Matrix i = 0`),
whereas the Schur-complement determinant lower bound is strictly positive and equals `200 / 3`
(with `‖example4Matrix.det‖ = 240`). -/
theorem example4_huang_vanishes_sdd1Det_pos :
    IsSDD1 example4Matrix ∧
    IsD1Ordering example4Matrix 3 ∧
    (∏ i : Fin 6, huangLowerFactor example4Matrix i = 0) ∧
    (0 < ∏ i : Fin 6, sdd1DetLowerFactor example4Matrix 3 i) ∧
    (∏ i : Fin 6, sdd1DetLowerFactor example4Matrix 3 i = 200 / 3) ∧
    (‖example4Matrix.det‖ = 240) := by
  have hSDD1 : IsSDD1 example4Matrix := fun i ↦ by
    rw [example4_sdd1RowSum, example4Matrix_apply]
    fin_cases i <;> norm_num [example4Entry]
  have hord : IsD1Ordering example4Matrix 3 := by
    refine ⟨by norm_num, by norm_num, fun i ↦ ?_⟩
    rw [example4_nondomRowSet]
    fin_cases i <;> simp
  have hl0 : huangLowerFactor example4Matrix 0 = 0 := by
    dsimp only [huangLowerFactor]
    simp only [Finset.sum_filter, Fin.sum_univ_six, example4_huangWeight, example4Matrix_apply]
    norm_num [example4Entry]
  have hprod_huang : (∏ i : Fin 6, huangLowerFactor example4Matrix i) = 0 := by
    rw [Fin.prod_univ_six, hl0, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]
  have hf_val : ∀ i : Fin 6,
      sdd1DetLowerFactor example4Matrix 3 i = ![1, 5 / 3, 5 / 3, 3, 8 / 3, 3] i := fun i ↦ by
    dsimp only [sdd1DetLowerFactor]
    simp only [Finset.sum_filter, Fin.sum_univ_six, example4_sdd1DetWeight, example4Matrix_apply]
    fin_cases i <;> norm_num [example4Entry]
  have hprod_sdd1 : (∏ i : Fin 6, sdd1DetLowerFactor example4Matrix 3 i) = 200 / 3 := by
    rw [Fin.prod_univ_six]
    simp only [hf_val]
    norm_num
  have hdet_eq : example4Matrix.det = 240 := by
    rw [Matrix.det_succ_column example4Matrix 4, Fin.sum_univ_six]
    have h44 : (example4Matrix.submatrix (Fin.succAbove 4) (Fin.succAbove 4)).det = 80 := by
      rw [Matrix.det_succ_row _ 4, Fin.sum_univ_five]
      simp only [submatrix_apply, example4Matrix_apply, Matrix.det_succ_row_zero,
        Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.det_unique]
      norm_num [example4Entry, Fin.succAbove]
    simp only [example4Matrix_apply, h44]
    norm_num [example4Entry]
  have hnorm_det : ‖example4Matrix.det‖ = 240 := by
    rw [hdet_eq, Real.norm_of_nonneg (by norm_num)]
  exact ⟨hSDD1, hord, hprod_huang, hprod_sdd1 ▸ by norm_num, hprod_sdd1, hnorm_det⟩

/-- Exact determinant upper-bound products on `example4Matrix`: the Schur-complement upper bound
equals `2450 / 3`, strictly improving upon the Huang–Liu upper bound `1350`. -/
theorem example4_upper_bounds :
    (∏ i : Fin 6, sdd1DetUpperFactor example4Matrix 3 i) = 2450 / 3 ∧
    (∏ i : Fin 6, huangUpperFactor example4Matrix i) = 1350 ∧
    (∏ i : Fin 6, sdd1DetUpperFactor example4Matrix 3 i) <
      (∏ i : Fin 6, huangUpperFactor example4Matrix i) := by
  have hg_val : ∀ i : Fin 6,
      sdd1DetUpperFactor example4Matrix 3 i = ![5, 7 / 3, 7 / 3, 3, 10 / 3, 3] i := fun i ↦ by
    dsimp only [sdd1DetUpperFactor]
    simp only [Finset.sum_filter, Fin.sum_univ_six, example4_sdd1DetWeight, example4Matrix_apply]
    fin_cases i <;> norm_num [example4Entry]
  have hu_val : ∀ i : Fin 6,
      huangUpperFactor example4Matrix i = ![6, 5 / 2, 5 / 2, 3, 4, 3] i := fun i ↦ by
    dsimp only [huangUpperFactor]
    simp only [Finset.sum_filter, Fin.sum_univ_six, example4_huangWeight, example4Matrix_apply]
    fin_cases i <;> norm_num [example4Entry]
  have hprod_g : (∏ i : Fin 6, sdd1DetUpperFactor example4Matrix 3 i) = 2450 / 3 := by
    rw [Fin.prod_univ_six]; simp only [hg_val]; norm_num
  have hprod_u : (∏ i : Fin 6, huangUpperFactor example4Matrix i) = 1350 := by
    rw [Fin.prod_univ_six]; simp only [hu_val]; norm_num
  exact ⟨hprod_g, hprod_u, by rw [hprod_g, hprod_u]; norm_num⟩

end ComparisonAndExample4

end Papers.arxiv_2504_14308
